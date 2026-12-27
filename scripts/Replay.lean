import Lean
import Lean.Replay

/-! Recheck the project proof terms, module by module. Run with lake env lean --run scripts/Replay.lean
after lake build. Only external dependencies enter the initial kernel
environment. Each local declaration must be present after replay. -/
open Lean

private def localName (m : Name) : Bool :=
  m == `DiskDet || m.toString.startsWith "DiskDet."

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let original ← importModules #[{module := `DiskDet}] {}
  let names := original.header.moduleNames
  let mut imports : Array Import := #[]
  let mut seen : NameSet := {}
  let mut work : Array (Name × Std.HashMap Name ConstantInfo) := #[]
  let mut total := 0
  let mut partialCount := 0
  for idx in [:names.size] do
    let m := names[idx]!
    if localName m then
      let md := original.header.moduleData[idx]!
      for imp in md.imports do
        if !localName imp.module && !seen.contains imp.module then
          imports := imports.push imp
          seen := seen.insert imp.module
      let mut batch : Std.HashMap Name ConstantInfo := {}
      for n in md.constNames do
        if (original.getModuleIdxFor? n).map (·.toNat) == some idx then
          if let some ci := original.find? n then
            if ci.isAxiom || ci.isUnsafe then
              throw <| IO.userError s!"Disallowed declaration {n}"
            if ci.isPartial then
              unless n.toString.endsWith "._unsafe_rec" do
                throw <| IO.userError s!"Unexpected partial declaration {n}"
              IO.println s!"Compiler-generated partial implementation {n} is outside kernel replay."
              partialCount := partialCount + 1
            else
              batch := batch.insert n ci
      total := total + batch.size
      work := work.push (m, batch)
  let mut count := 0
  for (n, _) in original.constants.toList do
    if let some idx := original.getModuleIdxFor? n then
      if localName names[idx.toNat]! then count := count + 1
  if count != total + partialCount then
    throw <| IO.userError s!"Expected {count} project declarations, found {total} and {partialCount} implementation helpers"
  if total == 0 then throw <| IO.userError "No project declarations"
  IO.println s!"Inventory includes {partialCount} compiler-generated partial implementations."
  let mut env ← importModules imports {}
  if env.header.moduleNames.any localName then
    throw <| IO.userError "Project found in external imports"
  IO.println s!"Replaying {total} declarations in {work.size} modules including the root."
  -- Some congruence lemmas can be generated separately by an external
  -- module. A fresh name keeps the second proof in the kernel check.
  let mut batches := #[]
  for (m, batch) in work do
    let mut fresh := batch
    for (n, ci) in batch do
      if let some old := env.toKernelEnv.find? n then
        let .thmInfo v := ci | throw <| IO.userError s!"Conflicting definition {n}"
        unless old.type == v.type && old.levelParams == v.levelParams do
          throw <| IO.userError s!"Conflicting type {n}"
        let checkName := `_diskReplay ++ n
        IO.println s!"Rechecking shared theorem {n} as {checkName}"
        fresh := (fresh.erase n).insert checkName (.thmInfo {v with name := checkName})
    batches := batches.push (m, fresh)
  let mut done := 0
  let mut modules := 0
  for (m, batch) in batches do
    for (n, _) in batch do
      if (env.toKernelEnv.find? n).isSome then throw <| IO.userError s!"Duplicate declaration {n}"
    try
      env ← Environment.replay batch env
      -- Carry the checked kernel environment to the next module. Private
      -- names can have identical short forms in different modules.
      env := Environment.ofKernelEnv env.toKernelEnv
    catch ex =>
      throw <| IO.userError s!"Replay failed at {m}\n{ex}"
    for (n, _) in batch do
      unless (env.toKernelEnv.find? n).isSome do throw <| IO.userError s!"Missing declaration {n}"
    done := done + batch.size
    modules := modules + 1
    if modules % 50 == 0 then
      IO.println s!"Checked {modules} modules, {done} declarations through {m}"
      (← IO.getStdout).flush
  if done != total then throw <| IO.userError "Declaration count mismatch"
  IO.println s!"Kernel replay passed for {done} declarations in {modules} modules including the root."
