import Lean
import Lean.Meta.Tactic.Grind.ExprPtr

/-! Independently check stored expression DAGs against the types of all declarations
in the compiled disk library. From the project directory run
`lake env lean --run scripts/check_type_encoding.lean rows.jsonl`, where each line
is one JSON audit record from the decompressed archive. The checker walks the saved
graph and the kernel expression together. It compares constructor fields, including
binder names, let flags, and source positions in metadata. -/

open Lean
namespace CheckTypeEncoding

private abbrev Check := Except String

private def require (ok : Bool) (msg : String) : Check Unit :=
  if ok then pure () else throw msg

private def fields (j : Json) (tag : String) (count : Nat) : Check (Array Json) := do
  let a ← j.getArr?
  require (a.size == count + 1 && a[0]? == some (.str tag)) s!"expected {tag} with {count} fields"
  pure a

private def readName (j : Json) : Check Name := do
  let mut n := Name.anonymous
  for p in ← j.getArr? do
    n ← match p with
      | .str s => pure (.str n s)
      | _ => Name.num n <$> p.getNat?
  pure n

private def nameField (j : Json) (n : Name) : Check Unit := do
  require ((← readName j) == n) s!"name differs from {n}"

private def scalar [ToJson α] (j : Json) (expected : α) : Check Unit :=
  require (j == toJson expected) "scalar differs"

private def listFields (j : Json) (values : Array α) (check : Json → α → Check Unit) : Check Unit := do
  let a ← j.getArr?
  require (a.size == values.size) "list lengths differ"
  for (part, value) in a.zip values do check part value

private def level (j : Json) : Level → Check Unit
  | .zero => do let _ ← fields j "zero" 0
  | .succ x => do let a ← fields j "succ" 1; level a[1]! x
  | .max x y => do let a ← fields j "max" 2; level a[1]! x; level a[2]! y
  | .imax x y => do let a ← fields j "imax" 2; level a[1]! x; level a[2]! y
  | .param n => do let a ← fields j "param" 1; nameField a[1]! n
  | .mvar n => do let a ← fields j "mvar" 1; nameField a[1]! n.name

private def substringField (j : Json) (s : Substring) : Check Unit := do
  let a ← j.getArr?
  require (a.size == 3) "invalid substring"
  scalar a[0]! s.str
  scalar a[1]! s.startPos.byteIdx
  scalar a[2]! s.stopPos.byteIdx

private def source (j : Json) : SourceInfo → Check Unit
  | .none => do let _ ← fields j "none" 0
  | .original l p t e => do
    let a ← fields j "original" 4
    substringField a[1]! l; scalar a[2]! p.byteIdx
    substringField a[3]! t; scalar a[4]! e.byteIdx
  | .synthetic p e canonical => do
    let a ← fields j "synthetic" 3
    scalar a[1]! p.byteIdx; scalar a[2]! e.byteIdx; scalar a[3]! canonical

private def preref (j : Json) : Syntax.Preresolved → Check Unit
  | .namespace n => do let a ← fields j "namespace" 1; nameField a[1]! n
  | .decl n ss => do let a ← fields j "decl" 2; nameField a[1]! n; scalar a[2]! ss

private partial def syntaxField (j : Json) : Syntax → Check Unit
  | .missing => do let _ ← fields j "missing" 0
  | .node i k args => do
    let a ← fields j "node" 3
    source a[1]! i; nameField a[2]! k; listFields a[3]! args syntaxField
  | .atom i s => do let a ← fields j "atom" 2; source a[1]! i; scalar a[2]! s
  | .ident i raw n rs => do
    let a ← fields j "ident" 4
    source a[1]! i; substringField a[2]! raw; nameField a[3]! n; listFields a[4]! rs.toArray preref

private def dataValue (j : Json) : DataValue → Check Unit
  | .ofBool v => do let a ← fields j "ofBool" 1; scalar a[1]! v
  | .ofInt v => do let a ← fields j "ofInt" 1; scalar a[1]! v
  | .ofNat v => do let a ← fields j "ofNat" 1; scalar a[1]! v
  | .ofString v => do let a ← fields j "ofString" 1; scalar a[1]! v
  | .ofName v => do let a ← fields j "ofName" 1; nameField a[1]! v
  | .ofSyntax v => do let a ← fields j "ofSyntax" 1; syntaxField a[1]! v

private def metadata (j : Json) (m : MData) : Check Unit :=
  listFields j m.entries.toArray fun entry (key, v) => do
    let a ← entry.getArr?
    require (a.size == 2) "invalid metadata entry"
    nameField a[0]! key; dataValue a[1]! v

private def binder (j : Json) (b : BinderInfo) : Check Unit :=
  scalar j (match b with
    | .default => "default" | .implicit => "implicit"
    | .strictImplicit => "strictImplicit" | .instImplicit => "instImplicit")

private abbrev Edge := Nat × Expr

private def children (j : Json) : Expr → Check (List Edge)
  | .bvar n => do let a ← fields j "bvar" 1; scalar a[1]! n; pure []
  | .fvar v => do let a ← fields j "fvar" 1; nameField a[1]! v.name; pure []
  | .mvar v => do let a ← fields j "mvar" 1; nameField a[1]! v.name; pure []
  | .sort u => do let a ← fields j "sort" 1; level a[1]! u; pure []
  | .const n us => do
    let a ← fields j "const" 2
    nameField a[1]! n; listFields a[2]! us.toArray level; pure []
  | .app f x => do let a ← fields j "app" 2; pure [(← a[1]!.getNat?, f), (← a[2]!.getNat?, x)]
  | .lam n ty body bi => do
    let a ← fields j "lam" 4
    nameField a[1]! n; binder a[4]! bi; pure [(← a[2]!.getNat?, ty), (← a[3]!.getNat?, body)]
  | .forallE n ty body bi => do
    let a ← fields j "forallE" 4
    nameField a[1]! n; binder a[4]! bi; pure [(← a[2]!.getNat?, ty), (← a[3]!.getNat?, body)]
  | .letE n ty v body nd => do
    let a ← fields j "letE" 5
    nameField a[1]! n; scalar a[5]! nd
    pure [(← a[2]!.getNat?, ty), (← a[3]!.getNat?, v), (← a[4]!.getNat?, body)]
  | .lit (.natVal n) => do
    let a ← fields j "lit" 1; let v ← fields a[1]! "natVal" 1; scalar v[1]! n; pure []
  | .lit (.strVal s) => do
    let a ← fields j "lit" 1; let v ← fields a[1]! "strVal" 1; scalar v[1]! s; pure []
  | .mdata m x => do let a ← fields j "mdata" 2; metadata a[1]! m; pure [(← a[2]!.getNat?, x)]
  | .proj n i x => do
    let a ← fields j "proj" 3
    nameField a[1]! n; scalar a[2]! i; pure [(← a[3]!.getNat?, x)]

private def checkRow (row : Json) (info : ConstantInfo) : Check Unit := do
  listFields (← row.getObjVal? "universe_parameter_names") info.levelParams.toArray nameField
  let dag ← row.getObjVal? "type_expression"
  scalar (← dag.getObjVal? "format") "lean-expr-dag-v1"
  let nodes ← (← dag.getObjVal? "nodes").getArr?
  let root ← (← dag.getObjVal? "root").getNat?
  let mut pending : List Edge := [(root, info.type)]
  -- The same saved node can be reached from two different kernel subtrees.
  -- Reuse a comparison only when both the node and the actual subtree agree.
  let mut seen : Std.HashSet (Nat × Meta.Grind.ExprPtr) := {}
  let mut reached : Std.HashSet Nat := {}
  repeat
    let (id, expr) :: rest := pending | break
    pending := rest
    let key : Nat × Meta.Grind.ExprPtr := (id, ⟨expr⟩)
    if seen.contains key then continue
    seen := seen.insert key
    reached := reached.insert id
    let some node := nodes[id]? | throw s!"no node {id}"
    let edges ← (children node expr).mapError fun msg => s!"node {id}: {msg}"
    for (child, actual) in edges do
      require (child < id) s!"forward edge from {id} to {child}"
      pending := (child, actual) :: pending
  require (reached.size == nodes.size) "unreachable DAG nodes"

def run (path : System.FilePath) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `DiskDet}] {}
  let mut expected : Std.HashMap String ConstantInfo := {}
  for (n, info) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[i.toNat]!
      if m == `DiskDet || m.toString.startsWith "DiskDet." then
        if expected.contains n.toString then throw <| IO.userError s!"ambiguous declaration name {n}"
        expected := expected.insert n.toString info
  let count := expected.size
  let file ← IO.FS.Handle.mk path .read
  repeat
    let line ← file.getLine
    if line.isEmpty then break
    let row ← IO.ofExcept (Json.parse line)
    let name ← IO.ofExcept (row.getObjValAs? String "name")
    let some info := expected[name]? | throw <| IO.userError s!"unknown or duplicate declaration {name}"
    if let .error msg := checkRow row info then throw <| IO.userError s!"{name}: {msg}"
    expected := expected.erase name
  unless expected.isEmpty do throw <| IO.userError s!"{expected.size} kernel declarations missing"
  IO.println s!"CHECKED {count}"

end CheckTypeEncoding

def main : List String → IO Unit
  | [path] => CheckTypeEncoding.run path
  | _ => throw <| IO.userError "usage: check_type_encoding.lean rows.jsonl"
