import DiskDet
import Lean.Util.CollectAxioms
import Lean.Meta.Tactic.Grind.ExprPtr

set_option maxRecDepth 100000

namespace KernelTypeAudit
open Lean

-- An anonymous name has no components. Numeric and string components remain distinct.
private def nameParts : Name → Array Json
  | .anonymous => #[]
  | .str p s => (nameParts p).push (.str s)
  | .num p n => (nameParts p).push (toJson n)

private def nameJson (n : Name) : Json := .arr (nameParts n)

private def levelJson : Level → Json
  | .zero => .arr #["zero"]
  | .succ l => .arr #["succ", levelJson l]
  | .max l r => .arr #["max", levelJson l, levelJson r]
  | .imax l r => .arr #["imax", levelJson l, levelJson r]
  | .param n => .arr #["param", nameJson n]
  | .mvar id => .arr #["mvar", nameJson id.name]

private def substringJson (s : Substring) : Json :=
  .arr #[.str s.str, toJson s.startPos.byteIdx, toJson s.stopPos.byteIdx]

private def sourceJson : SourceInfo → Json
  | .none => .arr #["none"]
  | .original l p t e => .arr #["original", substringJson l, toJson p.byteIdx,
      substringJson t, toJson e.byteIdx]
  | .synthetic p e c => .arr #["synthetic", toJson p.byteIdx, toJson e.byteIdx, toJson c]

private def prerefJson : Syntax.Preresolved → Json
  | .namespace n => .arr #["namespace", nameJson n]
  | .decl n fields => .arr #["decl", nameJson n, toJson fields]

private partial def syntaxJson : Syntax → Json
  | .missing => .arr #["missing"]
  | .node info kind args => .arr #["node", sourceJson info, nameJson kind, .arr (args.map syntaxJson)]
  | .atom info val => .arr #["atom", sourceJson info, .str val]
  | .ident info raw val pre => .arr #["ident", sourceJson info, substringJson raw, nameJson val,
      .arr (pre.toArray.map prerefJson)]

private def dataJson : DataValue → Json
  | .ofString s => .arr #["ofString", .str s]
  | .ofBool b => .arr #["ofBool", toJson b]
  | .ofName n => .arr #["ofName", nameJson n]
  | .ofNat n => .arr #["ofNat", toJson n]
  | .ofInt n => .arr #["ofInt", toJson n]
  | .ofSyntax s => .arr #["ofSyntax", syntaxJson s]

private def metadataJson (m : MData) : Json :=
  .arr (m.entries.toArray.map fun (n, v) => .arr #[nameJson n, dataJson v])

private def binderJson : BinderInfo → Json
  | .default => "default"
  | .implicit => "implicit"
  | .strictImplicit => "strictImplicit"
  | .instImplicit => "instImplicit"

private def literalJson : Literal → Json
  | .natVal n => .arr #["natVal", toJson n]
  | .strVal s => .arr #["strVal", .str s]

private structure Dag where
  nodes : Array Json := #[]
  -- Exact constructor keys include all binder information, metadata, and ordered child indices.
  byNode : Std.HashMap Json Nat := {}
  -- This cache avoids revisiting already shared input subtrees. Distinct pointers always go
  -- through constructor-key interning, so runtime sharing and addresses do not affect output.
  byPtr : Std.HashMap Meta.Grind.ExprPtr Nat := {}
  deriving Inhabited

private partial def visit (e : Expr) : StateM Dag Nat := do
  if let some i := (← get).byPtr[Meta.Grind.ExprPtr.mk e]? then return i
  let row : Json ← match e with
    | .bvar i => pure <| .arr #["bvar", toJson i]
    | .fvar id => pure <| .arr #["fvar", nameJson id.name]
    | .mvar id => pure <| .arr #["mvar", nameJson id.name]
    | .sort l => pure <| .arr #["sort", levelJson l]
    | .const n us => pure <| .arr #["const", nameJson n, .arr (us.toArray.map levelJson)]
    | .app f x => pure <| .arr #["app", toJson (← visit f), toJson (← visit x)]
    | .lam n t b bi => pure <| .arr #["lam", nameJson n, toJson (← visit t), toJson (← visit b),
        binderJson bi]
    | .forallE n t b bi => pure <| .arr #["forallE", nameJson n, toJson (← visit t),
        toJson (← visit b), binderJson bi]
    | .letE n t v b nd => pure <| .arr #["letE", nameJson n, toJson (← visit t),
        toJson (← visit v), toJson (← visit b), toJson nd]
    | .lit l => pure <| .arr #["lit", literalJson l]
    | .mdata m x => pure <| .arr #["mdata", metadataJson m, toJson (← visit x)]
    | .proj n i x => pure <| .arr #["proj", nameJson n, toJson i, toJson (← visit x)]
  if let some i := (← get).byNode[row]? then
    modify fun d => { d with byPtr := d.byPtr.insert ⟨e⟩ i }
    return i
  let i := (← get).nodes.size
  modify fun d => { nodes := d.nodes.push row, byNode := d.byNode.insert row i,
                    byPtr := d.byPtr.insert ⟨e⟩ i }
  return i

def encode (e : Expr) : Json :=
  let (root, d) := (visit e).run {}
  Json.mkObj [("format", "lean-expr-dag-v1"), ("nodes", .arr d.nodes), ("root", toJson root)]

def universeNames (ns : List Name) : Json := .arr (ns.toArray.map nameJson)

/-- Reverse exactly the kernel dependency edges traversed by Lean's
`collectAxioms`. Reachability from each axiom gives its users, even across
cycles among inductive declarations. This avoids starting 30,000 searches. -/
private def usersOfAxioms (env : Environment) (roots : Array Name) :
    Array (Name × NameSet) := Id.run do
  let (_, state) := ((roots.forM CollectAxioms.collect).run env).run {}
  let mut parents : Std.HashMap Name (List Name) := {}
  for n in state.visited do
    if let some ci := env.checked.get.find? n then
      let edges : NameSet := match ci with
        | .quotInfo _ => {}
        | .recInfo r => r.type.getUsedConstantsAsSet
        | .ctorInfo c => c.type.getUsedConstantsAsSet
        | _ => ci.getUsedConstantsAsSet
      for d in edges do
        parents := parents.insert d (n :: parents.getD d [])
  let mut result := #[]
  for ax in state.axioms do
    let mut todo := [ax]
    let mut seen : NameSet := {}
    repeat
      let n :: rest := todo | break
      todo := rest
      if seen.contains n then continue
      seen := seen.insert n
      for parent in parents.getD n [] do
        if !seen.contains parent then todo := parent :: todo
    result := result.push (ax, seen)
  return result

end KernelTypeAudit

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let modules := env.header.moduleNames
  let localModules := modules.map fun n => n == `DiskDet || n.toString.startsWith "DiskDet."
  let mut decls : Array (Name × ConstantInfo × Name) := #[]
  for (name, info) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if localModules[idx.toNat]! then
        if info.isAxiom || info.isUnsafe then throwError "Untrusted declaration {name}"
        decls := decls.push (name,info,modules[idx.toNat]!)
  let reaches := KernelTypeAudit.usersOfAxioms env (decls.map Prod.fst)
  for (name, info, modName) in decls do
    let axs := reaches.filterMap fun (ax, seen) =>
      if seen.contains name then some ax else none
    let pretty ← liftCoreM <| Meta.MetaM.run' (Meta.ppExpr info.type)
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .axiomInfo _ => "axiom"
      | .defnInfo _ => "definition"
      | .opaqueInfo _ => "opaque"
      | .inductInfo _ => "inductive"
      | .ctorInfo _ => "constructor"
      | .recInfo _ => "recursor"
      | .quotInfo _ => "quotient"
    let row := Json.mkObj [("name", toJson name.toString), ("module", toJson modName.toString),
      ("kind", toJson kind), ("unsafe", toJson info.isUnsafe), ("axioms", toJson (axs.map Name.toString)),
      ("universe_parameters", toJson (info.levelParams.map Name.toString)),
      ("universe_parameter_names", KernelTypeAudit.universeNames info.levelParams),
      ("type_expression", KernelTypeAudit.encode info.type), ("readable_type", toJson pretty.pretty)]
    liftIO <| IO.println ("DECL " ++ row.compress)
  liftIO <| IO.println ("TOTAL " ++ toString decls.size)
