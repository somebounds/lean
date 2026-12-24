import SomeBounds
import SomeBounds.Audit.AllAxioms
import SomeBounds.Gaussian.GaussianComparisonAudit
import SomeBounds.Vendor.SLT.GaussianLSIAudit
import SomeBounds.Gaussian.GaussianChevetGramAudit
import SomeBounds.Decoupling.Examples.DualFamilySmoke
import SomeBounds.Decoupling.Examples.ConsumerTests
import SomeBounds.Analysis.ConvexDualityAudit
open Lean Elab Command
set_option maxHeartbeats 0
set_option pp.universes false

run_cmd liftTermElabM do
  let env ← getEnv
  let out ← IO.FS.Handle.mk "api.jsonl" .write
  let mut n := 0
  for (name, ci) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`SomeBounds).isPrefixOf mod || (`SLT).isPrefixOf mod || (`FoML).isPrefixOf mod || (`FLTCompat).isPrefixOf mod || (`StatLeanCompat).isPrefixOf mod do continue
    if isPrivateName name || name.isInternal then continue
    let some loc ← findDeclarationRanges? name | continue
    let ty := (← Meta.ppExpr ci.type).pretty 97
    let doc := (← findDocString? env name).getD ""
    let kind := match ci with
      | .thmInfo _ => "theorem"
      | .inductInfo _ => "type"
      | .ctorInfo _ => "constructor"
      | .defnInfo _ => "definition"
      | .opaqueInfo _ => "opaque"
      | .axiomInfo _ => "axiom"
      | _ => "other"
    out.putStrLn (toJson (#[mod.toString, name.toString, toString loc.range.pos.line, kind, ty, doc, toString (hash ci.type)])).compress
    n := n + 1
  out.flush
  IO.println s!"DECLARATIONS {n}"
