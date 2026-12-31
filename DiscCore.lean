import Thm13CMFields


open Lean HypothesisTransfer
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000000

namespace BUFM.Disc
universe u
def Near (p : ℕ) (H : Type u) [Field H] (t : H) : Prop :=
  ∀ v : Place H, Primes.below v = p → PositiveBG.Specialization.Small v t 1

structure Step where
  p : Nat
  ht : Nat
  fld : Nat
  deriving Inhabited

abbrev Series := Std.HashMap Name Step
abbrev Map := Std.HashMap Name Name

def openBody (d : DefinitionVal) : Array Arg × Array Arg × Expr :=
  let (params,_) := expose d.type `outer
  let body := stripFront (d.value.beta (params.map (·.x)))
  let (vs,q) := expose body `guards
  (params,vs,q)

def rules (env : Environment) (names : Array Name) : CoreM Series := do
  let mut s : Series := {}
  for n in names do
    let some (.defnInfo d) := env.toKernelEnv.find? n | throwError "not a predicate {n}"
    let (xs,vs,_) := openBody d
    let k := xs.findIdx fun r ↦ (r.n == `ℓ || r.n == `p) && r.d.isConstOf `Nat
    let j := vs.findIdx (·.d.isAppOf `Ne)
    let f := vs.findIdx (·.d.isAppOf `Field)
    unless k < xs.size && j < vs.size && j > 0 && f < j do
      throwError "unrecognized parameter {n}"
    s := s.insert n ⟨k,j,f⟩
  return s

def near (a : Step) (us : List Level) (xs vs : Array Expr) : Expr :=
  mkApp4 (mkConst `BUFM.Disc.Near us) xs[a.p]! vs[0]! vs[a.fld]! vs[a.ht-1]!

def atDisc (a : Step) (d : DefinitionVal) : Expr :=
  let (xs,vs,q) := openBody d
  let req := near a (d.levelParams.map Level.param) (xs.map (·.x)) (vs.map (·.x))
  let cols := vs.insertIdx! (a.ht+1) ⟨mkFVar ⟨`here⟩,`small,.default,req⟩
  HypothesisTransfer.bind xs (HypothesisTransfer.bind cols q) true


def holder (x : Expr) : Expr := mkFVar ⟨x.fvarId!.name ++ `needs⟩

abbrev Context := Std.HashMap FVarId Expr

def use? (s : Series) (Γ : Context) (t : Expr) : Option Expr := do
  let head := t.getAppFn
  unless head.isFVar do return ← none
  let mut d ← Γ[head.fvarId!]?
  let vs := t.getAppArgs
  let mut k := 0
  while d.isForall && k < vs.size do
    d := d.bindingBody!.instantiate1 vs[k]!
    k := k+1
  let .const p us := d.getAppFn | return ← none
  let a ← s[p]?
  if vs.size != k + a.ht + 1 || !vs.back!.isFVar then return ← none
  let req := near a us d.getAppArgs (vs.extract k vs.size)
  return mkApp t (mkApp (holder vs.back!) req)

def discharge (x b : Expr) (reuse : Bool) : Expr := Id.run do
  let held := holder x
  if !b.containsFVar held.fvarId! then return b
  let isHit := fun (e : Expr) ↦ e.isApp && e.appFn! == held
  let some req := b.find? isHit | return b
  let y := mkFVar ⟨x.fvarId!.name ++ `localProof⟩
  let replace := fun body : Expr ↦ body.replace fun e ↦ if isHit e then some y else none
  if reuse && b.isLambda then
    return mkLambda b.bindingName! b.binderInfo b.bindingDomain!
      ((replace (b.bindingBody!.instantiate1 y)).abstract #[y])
  return mkLambda `small .default req.appArg! ((replace b).abstract #[y])

partial def walk (s : Series) (reuse : Bool) (Γ : Context) (i : Nat) (t : Expr) : Expr :=
  t.replace fun e ↦
    if !e.hasFVar && !e.isLambda && !e.isLet && !e.hasLooseBVars &&
        (e.isConst || e.isForall || e.isSort) then some e else
    match e with
    | .lam n d body bi =>
        let x := mkFVar ⟨.num `view i⟩
        let b := walk s reuse (Γ.insert x.fvarId! d) (i+1) (body.instantiate1 x)
        some <| mkLambda n bi d ((discharge x b reuse).abstract #[x])
    | .letE n d v body flag =>
        let x := mkFVar ⟨.num `view i⟩
        let b := walk s reuse (Γ.insert x.fvarId! d) (i+1) (body.instantiate1 x)
        some <| mkLet n d (walk s reuse Γ i v) (b.abstract #[x]) flag
    | .forallE .. => some e
    | .app .. => if e.getAppNumArgs ≥ 9 then use? s Γ e else none
    | _ => none

def rewriteDecl (s : Series)  (env : Environment) (dst : Name → Name) (h : Map) (c : ConstantInfo) :
    CoreM (Declaration × Map) := do
  let n := c.name
  let name := dst n
  let mut h := h.insert n name
  if let .inductInfo v := c then
    unless v.all == [n] do throwError "mutual inductive {n}"
    for k in v.ctors do h := h.insert k (dst k)
    h := h.insert (n ++ `rec) (name ++ `rec)
  let type := DworkPass.sub h c.type
  let names := fun (l : List Name) ↦ l.map fun k ↦ (h[k]?).getD k
  let d ← match c with
    | .thmInfo v => pure (.thmDecl {v with name, type, value := DworkPass.sub h (if (v.value.find? fun e ↦ e.isConst && s.contains e.constName!).isSome then walk s (n == `BUFM.PositiveBG.CharacterPair.SmoothSections.periods) {} 0 v.value else v.value), all := names v.all} : Declaration)
    | .defnInfo v => pure (.defnDecl {v with name, type, value := DworkPass.sub h (if let some a := s[n]? then atDisc a v else v.value), all := names v.all})
    | .inductInfo v => do
      let ctors ← v.ctors.mapM fun k => do
        let a ← DworkPass.getC env k
        pure ({name := dst k, type := DworkPass.sub h a.type} : Constructor)
      let info : InductiveType := {name, type, ctors}
      pure (.inductDecl v.levelParams v.numParams [info] false)
    | _ => throwError "unexpected kind {n}"
  return (d,h)

def build (s : Series) (dst : Name → Name) (fix : Array (Name × Name)) (todo : Array Name) :
    CoreM Map := do
  let env ← getEnv
  let mut h : Map := {}
  for (u,v) in fix do
    let _ ← DworkPass.getC env u
    let _ ← DworkPass.getC env v
    h := h.insert u v
  let mut pending : Array Name := #[]
  let mut count := 0
  for k in todo do
    if h.contains k then continue
    let c ← DworkPass.getC env k
    if c matches .ctorInfo _ | .recInfo _ then
      pending := pending.push k
      continue
    let (d,h') ← rewriteDecl s env dst h c
    if d.hasSorry then throwError "incomplete term {k}"
    try
      addDecl d
    catch err =>
      throwError "failure at index {count} on {k}\n{err.toMessageData}"
    let v ← DworkPass.getC (← getEnv) (dst k)
    unless v.type == DworkPass.sub h' c.type && v.levelParams == c.levelParams do
      throwError "type mismatch for {v.name}"
    h := h'
    count := count+1
  for k in pending do
    unless h.contains k do throwError "orphan {k}"
  logInfo m!"Checked {count} declarations, using {fix.size} replacements"
  return h
end BUFM.Disc
