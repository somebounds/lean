"""Build and check a portable Lake archive for the reviewed roots."""
from pathlib import Path
import tarfile, json, hashlib, io, gzip, platform

def require(ok, context):
    if not ok:
        raise ValueError(context)

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def file_hash(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(1024*1024), b""):
            h.update(block)
    return h.hexdigest()

def clean(raw):
    return all(token not in raw for token in
               [b"file://", b"/Users/", b"/home/", b"/private/var/", b"/scratch/",
                b"/dev/shm/", b"/runner/", b"/__w/", b"/tmp/", b"/var/folders/"])

def trace(raw, source):
    data = json.loads(raw)
    for entry in data["log"]:
        if not clean(entry["message"].encode()):
            require(entry["level"] == "trace", "unexpected absolute path in diagnostic")
    data["log"] = [entry for entry in data["log"] if clean(entry["message"].encode())]
    for item in data["inputs"]:
        if item[0].startswith("/"):
            require(item[0].endswith("/"+source), "unexpected absolute input")
            item[0] = source
    return json.dumps(data, ensure_ascii=False).encode()

def encode(obj):
    return json.dumps(obj, sort_keys=True, indent=2).encode()+b"\n"

def notices(packages):
    result = {}
    for key, root in packages.items():
        filenames = ["LICENSE", "README.md"]
        if key == "SomeBounds":
            filenames += ["PROVENANCE.md", "lean-toolchain"]
            filenames += [str(p.relative_to(root)) for p in sorted((root/"licenses").iterdir())]
        else:
            filenames += ["SOURCE.json"]
            if (root/"Apache-2.0.txt").exists():
                filenames += ["Apache-2.0.txt"]
        for name in filenames:
            result["notices/"+key+"/"+name] = (root/name).read_bytes()
    return result

def entries(modules):
    for name, roots in modules.items():
        for mod in roots:
            rel = mod.replace(".", "/")
            for ext in ["olean", "ilean", "olean.hash", "ilean.hash", "trace"]:
                yield name, "lib/lean/"+rel+"."+ext, rel
            for ext in ["c", "c.hash"]:
                yield name, "ir/"+rel+"."+ext, rel
            for ext in ["ir", "ir.sig", "olean.server", "olean.private"]:
                for suffix in ["", ".hash"]:
                    yield name, "lib/lean/"+rel+"."+ext+suffix, rel

def layout(modules):
    required, extra = set(), set()
    for name, part, rel in entries(modules):
        key = name+"/.lake/build/"+part
        group = extra if part.startswith("lib/") and part.split(".", 1)[1].removesuffix(".hash") in (
            "ir", "ir.sig", "olean.server", "olean.private") else required
        group.add(key)
    return required, extra

def identity(rev, refs, modules):
    return dict(lean="4.36.0", platform=platform.system(), machine=platform.machine(),
                source=rev, dependencies=refs, modules=modules)

def create(target, packages, info):
    required, extra = layout(info["modules"])
    hashes = {}
    with target.open("xb") as stream, gzip.GzipFile(filename="", fileobj=stream, mode="wb", mtime=0, compresslevel=3) as gz, tarfile.open(mode="w|", fileobj=gz) as tf:
        def emit(name, raw):
            require(clean(raw) and name not in hashes, name)
            member = tarfile.TarInfo(name)
            member.size = len(raw)
            tf.addfile(member, io.BytesIO(raw))
            hashes[name] = digest(raw)
        for key in sorted(required | extra):
            pkg, rel = key.split("/",1)
            source = packages[pkg]/rel
            if key in extra and not source.exists():
                continue
            raw = source.read_bytes()
            if key.endswith(".trace"):
                raw = trace(raw, rel.split("lib/lean/")[1][:-6]+".lean")
            emit(key, raw)
        for name, raw in sorted(notices(packages).items()):
            emit(name, raw)
        emit("BUILD.json", encode(dict(info, artifacts=hashes)))
    return file_hash(target)

def unpack(target, expected, packages, info, destination=None):
    require(file_hash(target) == expected, "archive checksum")
    required, extra = layout(info["modules"])
    docs = notices(packages)
    with tarfile.open(target, "r:gz") as tf:
        names = set(tf.getnames())
        require(len(names) == len(tf.getmembers()) and all(m.isfile() for m in tf), "duplicate or non-file")
        require("BUILD.json" in names, "missing manifest")
        raw = tf.extractfile("BUILD.json").read()
        require(clean(raw), "manifest paths")
        meta = json.loads(raw)
        checks = meta.pop("artifacts")
        require(meta == info, "target identity")
        require(names - {"BUILD.json"} == set(checks), "file inventory")
        artifacts = set(checks)-set(docs)
        require(set(docs) <= set(checks) and required <= artifacts <= required|extra, "unexpected payload")
        for key in sorted(checks):
            raw = tf.extractfile(key).read()
            require(clean(raw) and digest(raw) == checks[key], key)
            if key in docs:
                require(raw == docs[key], key)
            elif destination is not None:
                pkg, rel = key.split("/", 1)
                out = destination[pkg]/rel
                out.parent.mkdir(parents=True, exist_ok=True)
                with out.open("xb") as f:
                    f.write(raw)
    return len(checks)
