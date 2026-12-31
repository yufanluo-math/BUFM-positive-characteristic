import HypothesisTransfer
import CoreBatch10687


-- CMShrink
section


/-!
The new odd-prime branch uses potential automorphy after a CM extension.
In the successive reductions we keep only those hypotheses used by the resulting
proof or its type.  Each change gives a new kernel declaration with the original
conclusion.  A single temporary hypothesis records the remaining local input,
until it is discharged by the two period comparisons.
-/

open Lean HypothesisTransfer
set_option maxHeartbeats 2000000000
set_option maxRecDepth 65000
set_option Elab.async false

namespace CMReduction

def cm := `BUFM.PositiveBG.PotentialCM
def oldOdd := `BUFM.FrameFull.BUFM.PositiveBG.odd_of_traces
def extra := mkFVar ⟨`localInput⟩

structure Record where
  name : Name
  orig : Name
  levels : List Name
  arity : Nat
  keep : Array Nat
  expected : Option Expr
  deriving Inhabited

def theoremAt (e : Environment) (k : Name) : CoreM TheoremVal := do
  let some (.thmInfo c) := e.toKernelEnv.find? k | throwError "not a theorem {k}"
  return c

def takeArg (args : Array Arg) (n : Name) : CoreM Arg := do
  let some a := args.find? (·.n == n) | throwError "no binder {n}"
  return a

def term (args : Array Arg) (n : Name) : CoreM Expr := do
  return (← takeArg args n).x

def atArgs (args : Array Arg) (h : Expr) (ns : Array Name) : CoreM Expr := do
  return mkAppN h (← ns.mapM (term args))

def rew (e a b : Expr) : Expr :=
  e.replace fun x ↦ if x == a then some b else none

def splice (env : Environment) (prev : Record) (i : Nat) (args : Array Arg)
    (proof : Expr) : CoreM (Expr × Option Expr) := do
  let val := if #[146,389,550,556,562].contains i then proof else stripFront proof
  if i == 0 then
    let some occurrence := val.find? (·.isAppOfArity oldOdd 4) | throwError "odd branch absent"
    let c ← theoremAt env oldOdd
    let (xs,t) := expose c.type `odd
    let ty := t.replaceFVars (xs.map (·.x)) occurrence.getAppArgs
    return (rew val occurrence extra, some ty)
  let some call := val.find? (·.isAppOfArity prev.orig prev.arity)
    | throwError "application absent at {i}"
  let us := call.getAppFn.constLevels!
  let vs := call.getAppArgs
  let f := mkAppN (mkConst prev.name us) (prev.keep.map fun j ↦ vs[j]!)
  let some old := prev.expected | return (rew val call f,none)
  let req := (old.instantiateLevelParams prev.levels us).instantiateRev vs
  let named := fun n ↦ mkConst (cm ++ n) us
  let apply := fun h ↦ rew val call (mkApp f h)
  match i with
  | 7 =>
    let need ← atArgs args (named `Pending) #[`Λ,`B]
    let give ← atArgs args (named `supply) #[`A₀,`Λ,`B,`E,`C,`M,`h,`A,`I]
    return (apply (mkApp give extra), some need)
  | 32 =>
    let need ← atArgs args (named `RingStage) #[`Φ]
    let give ← atArgs args extra #[`Ω₀,`B,`R]
    return (apply give,some need)
  | 78 =>
    let need ← atArgs args (named `UniformStage) #[`Φ]
    let give ← atArgs args (named `ring_stage) #[`Φ,`R₁,`R₃,`R₄,`e]
    return (apply (mkApp give extra), some need)
  | 135 =>
    let need ← atArgs args (named `TateStage) #[`Φ]
    return (apply (mkApp extra (← term args `hT)),some need)
  | 246 =>
    let h ← takeArg args `hP
    unless h.d.getAppNumArgs == 3 do throwError "comparison data not found"
    let give := mkApp (mkAppN (named `tate_stage) h.d.getAppArgs) h.x
    return (apply give,none)
  | _ =>
    if req.hasLooseBVars then throwError "escaping variable at {i}"
    return (apply extra,some req)

def retain (args : Array Arg) (q v : Expr) (d : Option Expr) : Array Nat := Id.run do
  let mut terms := #[q,v] ++ d.toArray
  let mut ids := #[]
  for j in [:args.size] do
    let i := args.size-1-j
    let a := args[i]!
    if terms.any (·.containsFVar a.x.fvarId!) then
      terms := terms.push a.d
      ids := ids.push i
  return ids.reverse

def run (src : Array Name) (stem : Name) (lo := 0) (lim := 1000)
    (prev : Record := default) (out : String := "") : CoreM Record := do
  let env ← getEnv
  let mut prev := prev
  let mut log := ""
  for i in [lo:min lim src.size] do
    let c ← theoremAt env src[i]!
    let (a,q) := expose c.type `inputs
    let xs := a.map (·.x)
    let (v,d) ← splice env prev i a (c.value.beta xs)
    let keep := retain a q v d
    let mut args := keep.map (fun j ↦ a[j]!)
    if let some r := d then args := args.push ⟨extra,`localFamilies,.default,r⟩
    let key := if i+1 == src.size then stem else Name.str stem s!"part{i}"
    let ty := HypothesisTransfer.bind args q
    let pr := HypothesisTransfer.bind args v true
    if ty.hasLooseBVars || pr.hasLooseBVars || ty.hasSorry || pr.hasSorry then
      throwError "unfinished term at {i}"
    try
      register {name := key, levelParams := c.levelParams, type := ty, value := pr}
    catch err =>
      throwError "stage {i} in {c.name.getString!} failed\n{err.toMessageData}"
    prev := ⟨key,c.name,c.levelParams,a.size,keep,d.map (·.abstract xs)⟩
    let dropped := (Array.range a.size).filter (fun k ↦ !keep.contains k)
    let message := s!"{i} {c.name.getString!} {keep.size}/{a.size} omit {dropped.map fun k ↦ a[k]!.n}"
    if !out.isEmpty then log := log ++ message ++ "\n"
    if #[0,7,12,32,78,135,246,389,550,556,563].contains i then logInfo message
  if !out.isEmpty then IO.FS.writeFile out log
  return prev

end CMReduction


end


-- TwiceReduction
section

/-! Keep the CM potential automorphy theorem at a chosen coefficient comparison
until it is used twice, the second time after the real field has been chosen. -/
open Lean HypothesisTransfer
set_option maxHeartbeats 2000000000
set_option maxRecDepth 65000
set_option Elab.async false

open CMReduction
namespace TwiceReduction

def localNamespace := `BUFM.PositiveBG.AfterPotential
def source := `BUFM.Theorem13.via_potential

def splice (env : Environment) (prev : Record) (i : Nat) (args : Array Arg)
    (proof : Expr) : CoreM (Expr × Option Expr) := do
  let val := if #[146,389,550,556,562].contains i then proof else stripFront proof
  if i == 63 then
    let entry := localNamespace ++ `from_reusable
    let c ← CMReduction.theoremAt env entry
    let (xs,_) := expose c.type `fresh
    let a ← takeArg xs `A
    let vs ← xs.mapM (fun y ↦ if y.n == `A then pure extra else term args y.n)
    return (mkAppN (mkConst entry (c.levelParams.map Level.param)) vs,
      some (a.d.replaceFVars (xs.map (·.x)) vs))
  let some call := val.find? (·.isAppOfArity prev.orig prev.arity)
    | throwError "application absent at {i}"
  let us := call.getAppFn.constLevels!
  let vs := call.getAppArgs
  let f := mkAppN (mkConst prev.name us) (prev.keep.map fun j ↦ vs[j]!)
  let some old := prev.expected | return (rew val call f,none)
  let req := (old.instantiateLevelParams prev.levels us).instantiateRev vs
  let named := fun n ↦ mkConst (localNamespace ++ n) us
  let apply := fun h ↦ rew val call (mkApp f h)
  match i with
  | 186 =>
    let some inst := val.find? (·.isAppOfArity `BUFM.FrameAll.BUFM.PositiveBG.SinglePlace.Potential.CMTheorem.traces 9)
      | throwError "missing fixed comparison"
    let ys := inst.getAppArgs
    let give := mkApp (mkAppN (named `use_again) ys) extra
    let c ← CMReduction.theoremAt env (localNamespace ++ `use_again)
    let (xs,_) := expose (c.type.instantiateLevelParams c.levelParams us) `fresh
    let d := (← takeArg xs `hc).d.replaceFVars (xs.map (·.x)) (ys.push extra)
    return (apply give,some d)
  | 195 =>
    let give ← atArgs args (named `crossing) #[`Φ,`hΦ]
    return (apply give,none)
  | _ =>
    if req.hasLooseBVars then throwError "escaping variable at {i}"
    return (apply extra,some req)

def run (stem : Name) (lo := 63) (lim := 564)
    (prev : Record := default) (out : String := "") : CoreM Record := do
  let src := ((Array.range 563).map fun n ↦ Name.str source s!"part{n}").push source
  let env ← getEnv
  let mut prev := prev
  let mut log := ""
  for i in [lo:min lim src.size] do
    let c ← CMReduction.theoremAt env src[i]!
    let (a,q) := expose c.type `inputs
    let xs := a.map (·.x)
    let (v,d) ← TwiceReduction.splice env prev i a (c.value.beta xs)
    let keep := retain a q v d
    let mut args := keep.map (fun j ↦ a[j]!)
    if let some r := d then args := args.push ⟨extra,(if i < 186 then `useTwice else `crossing),.default,r⟩
    let key := if i+1 == src.size then stem else Name.str stem s!"part{i}"
    let ty := HypothesisTransfer.bind args q
    let pr := HypothesisTransfer.bind args v true
    if ty.hasLooseBVars || pr.hasLooseBVars || ty.hasSorry || pr.hasSorry then
      throwError "unfinished term at {i}"
    try
      register {name := key, levelParams := c.levelParams, type := ty, value := pr}
    catch err =>
      throwError "stage {i} in {c.name.getString!} failed\n{err.toMessageData}"
    prev := ⟨key,c.name,c.levelParams,a.size,keep,d.map (·.abstract xs)⟩
    let dropped := (Array.range a.size).filter (fun k ↦ !keep.contains k)
    let message := s!"{i} {c.name.getString!} {keep.size}/{a.size} omit {dropped.map fun k ↦ a[k]!.n}"
    if !out.isEmpty then log := log ++ message ++ "\n"
    if #[63,75,86,146,185,186,195,389,550,556,563].contains i then logInfo message
  if !out.isEmpty then IO.FS.writeFile out log
  return prev

end TwiceReduction



end


-- NarrowCM
section



/-! Specialize the hierarchy of automorphic attachments to CM representations.
For each listed conjunction, remove only the real-base field of its sole
constructor and adjust the indices of its remaining projections. All rebuilt
declarations, including the new structures, are checked in the kernel. -/
open Lean
namespace NarrowCM
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536

abbrev Map := Std.HashMap Name Name


open HypothesisTransfer
set_option maxHeartbeats 3200000000
abbrev Cuts := Std.HashMap Name (Nat × Nat)

def indices (env : Environment) (ls : Array Name) : CoreM Cuts := do
  let mut h := {}
  for n in ls do
    let some (.inductInfo d) := env.toKernelEnv.find? n | throwError "not an inductive {n}"
    unless d.ctors == [n ++ `mk] do throwError "not a structure {n}"
    let c ← DworkPass.getC env (n ++ `mk)
    let (xs,_) := expose c.type `slot
    let i := xs.findIdx (·.n == `real)
    unless i < xs.size && i ≥ d.numParams do throwError "missing real clause {n}"
    h := h.insert n (d.numParams,i-d.numParams)
  return h

partial def replace (cuts : Cuts) (m : Map) (t : Expr) : Expr :=
  t.replace fun
    | .const n us => (m[n]?).map fun k ↦ mkConst k us
    | .proj n i b => (m[n]?).map fun k ↦
        let j := if let some (_,p) := cuts[n]? then if p < i then i-1 else i else i
        .proj k j (replace cuts m b)
    | e@(.app ..) => Id.run do
        let .const n us := e.getAppFn | return none
        let .str k "mk" := n | return none
        let some (p,i) := cuts[k]? | return none
        let some y := m[n]? | return none
        let vs := e.getAppArgs
        if p+i ≥ vs.size then return none
        return some <| mkAppN (mkConst y us) ((vs.eraseIdx! (p+i)).map (replace cuts m))
    | _ => none

def cutConstructor (cuts : Cuts) (n : Name) (t : Expr) : Expr := Id.run do
  let some (p,i) := cuts[n]? | return t
  let (xs,q) := expose t `slot
  return HypothesisTransfer.bind (xs.eraseIdx! (p+i)) q

def rewriteDecl (cuts : Cuts) (env : Environment) (dst : Name → Name) (h : Map) (c : ConstantInfo) :
    CoreM (Declaration × Map) := do
  let n := c.name
  let name := dst n
  let mut h := h.insert n name
  if let .inductInfo v := c then
    unless v.all == [n] do throwError "mutual inductive {n}"
    for k in v.ctors do h := h.insert k (dst k)
    h := h.insert (n ++ `rec) (name ++ `rec)
  let type := replace cuts h c.type
  let names := fun (l : List Name) ↦ l.map fun k ↦ (h[k]?).getD k
  let d ← match c with
    | .thmInfo v => pure (.thmDecl {v with name, type, value := replace cuts h v.value, all := names v.all} : Declaration)
    | .defnInfo v => pure (.defnDecl {v with name, type, value := replace cuts h v.value, all := names v.all})
    | .inductInfo v => do
      let ctors ← v.ctors.mapM fun k => do
        let a ← DworkPass.getC env k
        pure ({name := dst k, type := replace cuts h (cutConstructor cuts n a.type)} : Constructor)
      let info : InductiveType := {name, type, ctors}
      pure (.inductDecl v.levelParams v.numParams [info] false)
    | _ => throwError "unexpected kind {n}"
  return (d,h)

def build (dst : Name → Name) (ls todo : Array Name) :
    CoreM Map := do
  let env ← getEnv
  let cuts ← indices env ls
  let place := `BUFM.PositiveBG.SinglePlace.BaseChange.LocalComparison.Common.AmbientFamilies
  let base := `BUFM.PositiveBG.AfterPotential
  let fix := #[(place,base ++ `OnlyCM),(place ++ `mk,base ++ `OnlyCM.of_cm),
    (base ++ `from_reusable,base ++ `cm_only)]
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
    let (d,h') ← rewriteDecl cuts env dst h c
    if d.hasSorry then throwError "incomplete term {k}"
    try
      addDecl d
    catch err =>
      throwError "failure at index {count} on {k}\n{err.toMessageData}"
    let v ← DworkPass.getC (← getEnv) (dst k)
    unless v.type == replace cuts h' c.type && v.levelParams == c.levelParams do
      throwError "type mismatch for {v.name}"
    h := h'
    count := count+1
  for k in pending do
    unless h.contains k do throwError "orphan {k}"
  logInfo m!"Checked {count} declarations, using {fix.size} replacements"
  return h
end NarrowCM



end
