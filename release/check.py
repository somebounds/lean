"""Read-only release check in a new consumer with no Lake manifest."""
from pathlib import Path
from bundle import create, unpack, encode, identity, digest, require
import json, os, re, shutil, subprocess, sys, tempfile

HERE = Path(__file__).resolve().parent
SOURCE = "https://github.com/somebounds/lean.git"

CONSUMER_TESTS = ("Forward", "Example", "ConsumerTests", "PermutationExample")

def snapshot(index, log):
    api = [json.loads(line) for line in index.read_text().splitlines()]
    require(all(len(x) == 7 for x in api) and len({x[1] for x in api}) == len(api), "API rows")
    matches = re.findall(r"'([^\n]+?)'\s*(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", log.read_text())
    axioms = sorted([key, sorted(x.strip() for x in raw.split(",") if x.strip())] for key, raw in matches)
    require(all(set(row) <= {"Classical.choice","Quot.sound","propext"} for key,row in axioms), "new axiom")
    return dict(entries=len(api), theorems=sum(x[3]=="theorem" for x in api), api=digest(encode(sorted(api))),
                audits=len(axioms), axioms=digest(encode(axioms)))

def checked_git(repo, *args):
    return subprocess.check_output(["git","-C",repo,*args], text=True).strip()

def locked(root, expected):
    rows = json.loads((root/"lake-manifest.json").read_text())["packages"]
    refs = {x["name"]:[x["url"],x["rev"]] for x in rows}
    require(len(rows)==len(refs) and all(x["type"]=="git" and re.fullmatch(
        r"https://github\.com/[\w.-]+/[\w.-]+", x["url"]) and re.fullmatch("[0-9a-f]{40}",x["rev"]) for x in rows), "non-hosted pin")
    require(refs==expected, "pins differ")
    return refs

def run(cons, *argv, save=None):
    if save is None:
        subprocess.run(argv,cwd=cons,check=True)
    else:
        with save.open("w") as f:
            subprocess.run(argv,cwd=cons,stdout=f,stderr=subprocess.STDOUT,check=True)

def verify(checkout, dest, sha):
    require(re.fullmatch("[0-9a-f]{40}",sha) and checked_git(checkout,"rev-parse","HEAD")==sha, "source revision")
    require(not checked_git(checkout,"status","--porcelain"), "uncommitted inputs")
    expected = json.loads((HERE/"expected.json").read_text())
    refs = locked(checkout, expected["refs"])
    toolchain = (checkout/"lean-toolchain").read_text()
    require(toolchain.strip()=="leanprover/lean4:v4.36.0", "toolchain")
    for key in ("LEAN_PATH","LEAN_SRC_PATH","LAKE_PACKAGES_DIR","LAKE_CACHE_DIR"):
        require(not os.getenv(key), "local override "+key)
    with tempfile.TemporaryDirectory() as work:
        consumer = Path(work).resolve()
        (consumer/"lean-toolchain").write_text(toolchain)
        (consumer/"lakefile.toml").write_text('name = "Reader"\n\n[[require]]\nname = "SomeBounds"\ngit = "'+SOURCE+'"\nrev = "'+sha+'"\n')
        run(consumer, "lake", "update")
        pkgs = consumer/".lake/packages"
        actual = locked(consumer,dict(refs,SomeBounds=[SOURCE,sha]))
        for key,(url,rev) in actual.items():
            p = pkgs/key
            require(checked_git(p,"rev-parse","HEAD")==rev and checked_git(p,"remote","get-url","origin").removesuffix(".git")==url.removesuffix(".git"), key)
        sb = pkgs/"SomeBounds"
        locked(sb,refs)
        modules = expected["modules"]
        packages = {key:pkgs/key for key in modules}
        for key,p in packages.items():
            require(not (p/".lake/build").exists(), "unexpected build "+key)
            require(not checked_git(p,"status","--porcelain"), "dirty dependency "+key)
            if key!="SomeBounds":
                require((p/"LICENSE").read_bytes()==(sb/"licenses"/(key+"-LICENSE")).read_bytes(),key+" license")
        declared = sorted(str(f.relative_to(sb).with_suffix("")).replace("/",".") for f in (sb/"SomeBounds").rglob("*.lean"))
        require(["SomeBounds"]+declared==sorted(modules["SomeBounds"]), "source scope")
        run(consumer,"lake","exe","cache","get")
        targets = ["+"+name for names in modules.values() for name in names]
        run(consumer,"lake","build",*targets)
        for test in (*CONSUMER_TESTS, "Index"):
            run(consumer,"lake","env","lean",HERE/(test+".lean"))
        audit = consumer/"axioms.log"
        run(consumer,"lake","env","lean",sb/"SomeBounds/Audit/AllAxioms.lean",save=audit)
        observed = snapshot(consumer/"api.jsonl",audit)
        require(observed==expected["checks"], ("API or axioms changed",observed))
        info = identity(sha, refs, modules)
        target = dest/("SomeBounds-"+sha[:12]+"-"+info["platform"]+"-"+info["machine"]+".tar.gz")
        checksum = create(target,packages,info)
        count = unpack(target,checksum,packages,info)
        for key,p in packages.items():
            build = p/".lake/build"
            require(build.resolve()==build and p.parent==pkgs, "unexpected build location")
            shutil.rmtree(build)
        unpack(target,checksum,packages,info,packages)
        run(consumer,"lake","build","--no-build",*targets)
        for test in CONSUMER_TESTS:
            run(consumer,"lake","env","lean",HERE/(test+".lean"))
        (dest/"SHA256SUMS").write_text(checksum+"  "+target.name+"\n")
        print("Verified",target.name,checksum,count,observed)

if __name__=="__main__":
    verify(HERE.parent,Path(sys.argv[1]).resolve(),sys.argv[2])
