import DiskDet
import Lean.Util.CollectAxioms

/-! Fast development audit. Use Lean's dependency traversal with one shared
visited set for the union of all project declarations, including auxiliaries.
The release verifier separately records the exact type and dependencies of
each declaration. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let modules := env.header.moduleNames
  let localModule := modules.map fun n => n == `DiskDet || n.toString.startsWith "DiskDet."
  let mut names : Array Name := #[]
  let mut theorems := 0
  for (name, info) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if localModule[idx.toNat]! then
        if info.isUnsafe then throwError "Unsafe declaration {name}"
        if info.isAxiom then throwError "Project axiom {name}"
        if let .thmInfo _ := info then theorems := theorems + 1
        names := names.push name
  if names.isEmpty then throwError "Missing project declarations"
  let (_, s) := ((names.forM CollectAxioms.collect).run env).run {}
  for n in s.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do
      throwError "Unexpected axiom {n}"
  let summary := Json.mkObj [
    ("modules", toJson ((modules.filter fun n => n.toString.startsWith "DiskDet.").map Name.toString)),
    ("declarations", toJson names.size), ("theorems_including_auxiliaries", toJson theorems),
    ("axioms", toJson (s.axioms.map Name.toString))]
  liftIO <| IO.println summary.compress
