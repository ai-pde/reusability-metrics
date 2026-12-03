/-
Depth-1 usage EDGES from a set of consumer modules into a library namespace,
plus a full inventory of that namespace.

This is the raw-data tool of the toolkit. It deliberately applies
NO name-folding policy: it emits raw constant names together with everything a
consumer needs to fold them (private user-name, kind, module, structural
parent), so that the folding/exclusion policy lives in one place — `names.py` —
and can be audited and changed without re-running Lean.

Measure: for every constant `c` declared in the consumer modules, the constants
of `ns.*` that appear in `c`'s elaborated TYPE or VALUE. Depth 1 only: what the
consumer's own terms name, never what those library declarations rest on.

    lake env lean --run edges.lean --module-membership \
      --ns MyLib \
      --modules .lake/build/lib/lean/Problems/P1.olean \
      --pool $(find .lake/build/lib/lean/MyLib -name '*.olean')

With `--module-membership`, a constant is library iff it (or a prefix of its
name) is compiled from a `--pool` module; without it, iff it has the `ns.` prefix.

Output: one JSON object on stdout.
  pool        — every constant of `ns.*` in the pool: name, userName, kind, module
  consumers   — every constant of the consumer modules, with its edges
  edges       — [consumerRaw, targetRaw, occurrences]

`--pool` is used for the inventory and for kind lookup. It is never traversed,
so nothing here is transitive.
-/
import Lean
open Lean

def userName (n : Name) : Name := (privateToUserName? n).getD n

def kindOf : ConstantInfo → String
  | .axiomInfo _  => "axiom"
  | .defnInfo _   => "def"
  | .thmInfo _    => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _   => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _   => "ctor"
  | .recInfo _    => "rec"

/--
`Expr.getUsedConstants` folds over `Expr.const` nodes only.  Two channels carry a
constant name without being a `.const` node, and a measure built on it alone
under-counts through both:

  * `Expr.proj S i e` — a structure projection stores `S` as a bare `Name`.
    A consumer that projects a library structure would not be charged for it.
  * `inductInfo.ctors` / `ctorInfo.induct` / recursor rule right-hand sides —
    links `ConstantInfo.value?` never exposes (it returns `none` for recursors).

This walk visits both.  A library that exports a structure or a class would be
mis-measured without it,
so `deepDelta` in the output reports how many pairs the shallow measure misses.
-/
-- Visited-set by pointer: a proof term is a DAG with heavy subterm sharing, and
-- walking it as a tree is exponential (real proofs took hours). Skipping a subterm
-- already visited (same pointer => same subterm => same constants) gives the same set.
unsafe def collectConstsGo (e : Expr) (st : PtrSet Expr × NameSet) : PtrSet Expr × NameSet :=
  if st.1.contains e then st else
  let st := (st.1.insert e, st.2)
  match e with
  | .const n _        => (st.1, st.2.insert n)
  | .proj s _ b       => collectConstsGo b (st.1, st.2.insert s)
  | .app f a          => collectConstsGo a (collectConstsGo f st)
  | .lam _ t b _      => collectConstsGo b (collectConstsGo t st)
  | .forallE _ t b _  => collectConstsGo b (collectConstsGo t st)
  | .letE _ t v b _   => collectConstsGo b (collectConstsGo v (collectConstsGo t st))
  | .mdata _ b        => collectConstsGo b st
  | _                 => st

unsafe def collectConsts (e : Expr) (acc : NameSet) : NameSet :=
  (collectConstsGo e (mkPtrSet, acc)).2

/-- Structure names appearing in `Expr.proj` nodes.  Reported separately because
a projection reached this way attributes to the STRUCTURE, not to the field:
`.proj MyLib.Point 0 p` carries the name `MyLib.Point`, never `MyLib.Point.x`.  When this is
empty for the namespace, every projection use in the module went through the
projection constant and was attributed to the field. -/
unsafe def collectProjsGo (e : Expr) (st : PtrSet Expr × NameSet) : PtrSet Expr × NameSet :=
  if st.1.contains e then st else
  let st := (st.1.insert e, st.2)
  match e with
  | .proj s _ b       => collectProjsGo b (st.1, st.2.insert s)
  | .app f a          => collectProjsGo a (collectProjsGo f st)
  | .lam _ t b _      => collectProjsGo b (collectProjsGo t st)
  | .forallE _ t b _  => collectProjsGo b (collectProjsGo t st)
  | .letE _ t v b _   => collectProjsGo b (collectProjsGo v (collectProjsGo t st))
  | .mdata _ b        => collectProjsGo b st
  | _                 => st

unsafe def collectProjs (e : Expr) (acc : NameSet) : NameSet :=
  (collectProjsGo e (mkPtrSet, acc)).2

/-- Constant links a `ConstantInfo` carries outside its type and value. -/
def structuralLinks (ci : ConstantInfo) : Array Name :=
  match ci with
  | .inductInfo iv => iv.ctors.toArray ++ iv.all.toArray
  | .ctorInfo cv   => #[cv.induct]
  | .recInfo rv    => rv.all.toArray
  | _              => #[]

/-- Theorem values are not exposed through `ConstantInfo.value?` on this
toolchain; read them explicitly. -/
def valueOf (ci : ConstantInfo) : Option Expr :=
  match ci with
  | .thmInfo tv  => some tv.value
  | .defnInfo dv => some dv.value
  | _            => ci.value?

def esc (s : String) : String :=
  s.foldl (fun acc c =>
    acc ++ (match c with
      | '"'  => "\\\""
      | '\\' => "\\\\"
      | '\n' => "\\n"
      | '\r' => "\\r"
      | '\t' => "\\t"
      | c    => toString c)) ""

def q (s : String) : String := "\"" ++ esc s ++ "\""

/-- Some prefix of `n` (or `n` itself) is in `s` (`--module-membership`).
`names.fold` only ever truncates a name, so every folded library target has a
prefix in the pool; Python then keeps exactly those with `fold(t)` in the pool. -/
def hasPrefixIn (s : NameSet) : Name → Bool
  | .anonymous => false
  | n@(.str p _) => s.contains n || hasPrefixIn s p
  | n@(.num p _) => s.contains n || hasPrefixIn s p

unsafe def main (args : List String) : IO Unit := do
  let mut ns : Name := `Library
  let mut modules : Array System.FilePath := #[]
  let mut pool : Array System.FilePath := #[]
  let mut byModule := false   -- library = constants of the pool modules
  let mut mode := 0   -- 0 = ns, 1 = modules, 2 = pool
  for a in args do
    if a == "--module-membership" then byModule := true
    else if a == "--ns" then mode := 0
    else if a == "--modules" then mode := 1
    else if a == "--pool" then mode := 2
    else if mode == 0 then ns := a.toName
    else if mode == 1 then modules := modules.push ⟨a⟩
    else pool := pool.push ⟨a⟩

  -- ---- inventory of the library namespace (never traversed) ----------------
  let mut poolRows : Array String := #[]
  let mut poolSeen : NameSet := {}
  let mut poolUser : NameSet := {}
  let mut poolModules := 0
  for path in pool do
    poolModules := poolModules + 1
    let (md, _) ← readModuleData path
    let modName := md.imports.foldl (fun acc _ => acc) Name.anonymous  -- unused
    let _ := modName
    for ci in md.constants do
      let un := userName ci.name
      if !byModule && !ns.isPrefixOf un then continue
      if poolSeen.contains ci.name then continue
      poolSeen := poolSeen.insert ci.name
      poolUser := poolUser.insert un
      poolRows := poolRows.push <|
        "{" ++ q "name" ++ ":" ++ q ci.name.toString
            ++ "," ++ q "user" ++ ":" ++ q un.toString
            ++ "," ++ q "kind" ++ ":" ++ q (kindOf ci)
            ++ "," ++ q "private" ++ ":" ++ (if un != ci.name then "true" else "false")
            ++ "," ++ q "olean" ++ ":" ++ q path.toString
            ++ "}"

  -- ---- depth-1 edges from the consumer modules -----------------------------
  -- The library test used for every edge below.
  let inLib : Name → Bool := fun c =>
    if byModule then hasPrefixIn poolUser (userName c) else ns.isPrefixOf (userName c)
  let mut consRows : Array String := #[]
  let mut edgeRows : Array String := #[]
  let mut declsScanned := 0
  let mut deepOnly : Std.HashSet (Name × Name) := {}
  let mut projNames : NameSet := {}
  let mut projAll : NameSet := {}
  for path in modules do
    let (md, _) ← readModuleData path
    for ci in md.constants do
      declsScanned := declsScanned + 1
      let un := userName ci.name
      let shallowTy := ci.type.getUsedConstants
      let shallowVl := match valueOf ci with | some v => v.getUsedConstants | none => #[]
      let tyUsed := (collectConsts ci.type {}).toArray
      let vlUsed := (match valueOf ci with
                      | some v => collectConsts v {}
                      | none   => {}).toArray
                    ++ structuralLinks ci
      let projs := collectProjs ci.type (match valueOf ci with
                                          | some v => collectProjs v {}
                                          | none   => {})
      for pn in projs.toList do
        projAll := projAll.insert pn
        if inLib pn then projNames := projNames.insert pn
      -- what the shallow `getUsedConstants` measure would have missed
      let shallow : NameSet :=
        (shallowTy ++ shallowVl).foldl (fun (a : NameSet) c => a.insert c) {}
      for c in tyUsed ++ vlUsed do
        if inLib c && !shallow.contains c then
          deepOnly := deepOnly.insert (ci.name, c)
      -- occurrence multiplicity, and whether the edge came from the type
      let mut occ : NameMap Nat := {}
      let mut fromType : NameSet := {}
      let mut fromValue : NameSet := {}
      for c in tyUsed do
        if inLib c then
          occ := occ.insert c (occ.getD c 0 + 1); fromType := fromType.insert c
      for c in vlUsed do
        if inLib c then
          occ := occ.insert c (occ.getD c 0 + 1); fromValue := fromValue.insert c
      consRows := consRows.push <|
        "{" ++ q "name" ++ ":" ++ q ci.name.toString
            ++ "," ++ q "user" ++ ":" ++ q un.toString
            ++ "," ++ q "kind" ++ ":" ++ q (kindOf ci)
            ++ "," ++ q "olean" ++ ":" ++ q path.toString
            ++ "}"
      for (t, k) in occ.toList do
        edgeRows := edgeRows.push <|
          "[" ++ q ci.name.toString ++ "," ++ q t.toString ++ "," ++ toString k
              ++ "," ++ (if fromType.contains t then "true" else "false")
              ++ "," ++ (if fromValue.contains t then "true" else "false")
              ++ "]"

  IO.println <| "{"
    ++ q "namespace" ++ ":" ++ q ns.toString ++ ","
    ++ q "poolModules" ++ ":" ++ toString poolModules ++ ","
    ++ q "consumerModules" ++ ":" ++ toString modules.size ++ ","
    ++ q "declsScanned" ++ ":" ++ toString declsScanned ++ ","
    ++ q "deepDelta" ++ ":" ++ toString deepOnly.size ++ ","
    ++ q "projInNamespace" ++ ":[" ++ String.intercalate ","
         (projNames.toList.map (fun n => q n.toString)) ++ "],"
    ++ q "projAny" ++ ":[" ++ String.intercalate ","
         (projAll.toList.map (fun n => q n.toString)) ++ "],"
    ++ q "pool" ++ ":[" ++ String.intercalate "," poolRows.toList ++ "],"
    ++ q "consumers" ++ ":[" ++ String.intercalate "," consRows.toList ++ "],"
    ++ q "edges" ++ ":[" ++ String.intercalate "," edgeRows.toList ++ "]"
    ++ "}"
