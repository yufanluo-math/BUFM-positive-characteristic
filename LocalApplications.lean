import CurrentApplications



/-! # Local applications of the common arithmetic input -/

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime

set_option synthInstance.maxHeartbeats 800000

open BaseChange.Satake.Cuspidal Crystalline
open Published
open Rational.Logarithm.Change.Ground.Radicals
open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport

open Rational.Logarithm.Change Rational.Logarithm.Change.Ground
open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
open SinglePlace.Hodge.TateFixed.Inertial
open LocalModel.ScalarPeriods.FieldData
open PlaceRing.DirectArtin
set_option maxHeartbeats 19000000
set_option maxRecDepth 8192

namespace UniformPeriod
def AtAllPrimes (T : Ground.Rings.{u}) (Q : LocalSymbols.{u}) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
    let H := T.atPrime p
    Shared.agrees H.period ∧
    Shared.injectiveSemistable H.period ∧
    (Shared.injectiveSemistable H.period ↔ H.algebraicRatios) ∧
    ∀ (hs : senRational) (hf : completedFixed p),
      let Φ := T.family.base.rings.periods
      let P := (T.family.order p).asPeriods hs hf
      let W := (T.family.order p).asValuation hs hf
      relativePeriod Φ Q P W ∧
      ∀ (R : LocalSymbols.{u}), R.FiniteNorm →
        (relativePeriod Φ Q P W ↔ relativePeriod Φ R P W)

theorem common (T : Ground.Rings.{u}) (h : TestsOnConstants T) (s : senRational)
    (Q : LocalSymbols.{u}) (N : Q.FiniteNorm) : AtAllPrimes T Q := by
  intro p _ H
  have ha : Shared.agrees H.period := Shared.agrees_of_residue (h.2.1 p)
  have hj : Shared.injectiveSemistable H.period := (h.assemble s).1 p
  refine ⟨ha,hj,⟨?_,?_⟩,?_⟩
  · intro hi
    exact DeRham.only_constants (ratioTest.of_tensor hi ha)
  · intro he
    exact (DeRham.with_logarithm he).tensor H.parameter s (h.2.2.1 p)
  intro hs hf
  refine ⟨(h.2.2.2 p hs hf).2.fixed N,fun R NR ↦ ⟨?_,?_⟩⟩
  · intro hQ
    exact (relativePeriod.separate N hQ).fixed NR
  intro hR
  exact (relativePeriod.separate NR hR).fixed N

end UniformPeriod

end BUFM.PositiveBG

end

noncomputable section
open Lean HypothesisTransfer CommonCheck
open BUFM BUFM.PositiveBG BUFM.Primes BUFM.StageTransfer BUFM.Dwork BUFM.TameGeometry
open BUFM.PositiveBG.PlaceRing.DirectArtin
set_option maxHeartbeats 800000000
set_option maxRecDepth 8192
universe u
namespace LocalApplication

def stagesNow : CoreM (Array Arg × Array Expr) := do
  let env ← getEnv
  let first ← theoremAt env initial
  let (start,_) := expose first.type `start
  let tr ← theoremAt env `BUFM.CommonProof.transfer
  let body := stripFront (mkAppN (mkApp2 tr.value Q K) (start.map (·.x)))
  unless body.getAppFn == K && body.getAppNumArgs == 23 do throwError "continuation not found"
  return (start,body.getAppArgs)

def appl (n : Name) (xs : Array Expr) : Expr :=
  mkAppN (mkConst n [Level.param `u]) xs

def data (i : Nat) (common : Array Expr) : CoreM (Name × Expr × Array Arg × Expr) := do
  let (orig,idx,_,cnt,_) := table[i-1]!
  let n := if idx == 0 then orig else fresh "applyTogether" idx
  let (v,t) ← specialized (← getEnv) n
  let xs := if idx == 0 then #[] else common
  let (args,g) := expose (← applyInputs t xs) `locals
  unless args.size == cnt do throwError "unexpected number of binders for {orig}"
  return (orig,mkAppN v xs,args,g)

def findArg (a : Array Arg) (h : Name) (k : Expr) : CoreM Expr := do
  for x in a do
    if x.d.isAppOf h && x.d.getAppArgs[0]? == some k then return x.x
  throwError "no {h} hypothesis"

def prime (a : Array Arg) (p : Expr) : CoreM Expr := do
  for x in a do
    if x.d.isAppOf `Fact && x.d.appArg!.isAppOf `Nat.Prime && x.d.appArg!.appArg! == p then return x.x
  throwError "missing primality instance"

def chosen : Array Nat :=
  #[80,82,83,142,145,156,282,295,308,309,310,311,324,325,326,327,328,356,400,402,427,436]

/-- Specializations on number fields and on the totally real fields used by the duality argument. -/
def replacement (a : Array Arg) (common : Array Expr) (x : Arg) : CoreM (Option (Expr × Option Arg)) := do
  let some n := x.d.getAppFn.constName? | return none
  let xs := x.d.getAppArgs
  let E := common[1]!
  let ar := appl `BUFM.StageTransfer.input6 common
  let localMap := appl `BUFM.StageTransfer.arg103_1 common
  let norm := appl `BUFM.StageTransfer.arg103_12 common
  let group := appl `BUFM.StageTransfer.input41 common
  let direct (z : Expr) : Option (Expr × Option Arg) := some (z,none)
  if n == `BUFM.Primes.Chebotarev then
    let ty := appl `NumberField xs
    let existsNF := a.find? fun y ↦ y.d == ty
    let u := existsNF.getD ⟨mkFVar ⟨`extraNF⟩,`numberField,.instImplicit,ty⟩
    let ps := xs.push u.x
    let den := appl `BUFM.PositiveBG.Published.PerPlaceArithmetic.split (#[E]++ps)
    return some (appl `BUFM.Primes.IntegralLevels.InfiniteFrobenius.quotients (ps.push den),
      if existsNF.isSome then none else some u)
  if n == `BUFM.Primes.ClassicalPrimes then
    return direct (appl `BUFM.PositiveBG.Arithmetic.primes (#[ar]++xs))
  if n == `BUFM.Curves.Normalize || n == `BUFM.TameGeometry.OldInputs then
    let p := xs[0]!
    let h ← prime a p
    let charts := appl `BUFM.PositiveBG.Arithmetic.charts #[ar,p,h]
    let law := if n == `BUFM.Curves.Normalize then `BUFM.Primes.Marking.ChartLaws.normalize
      else `BUFM.Primes.Marking.ChartLaws.tame
    return direct (appl law #[p,h,charts])
  if n == `BUFM.TameGeometry.MatrixTheorem.FixedResidue.UnitType.Theorem then
    let p := xs[1]!
    let h := xs[2]!
    let old := appl `BUFM.PositiveBG.Published.PerPlaceArithmetic.old #[E,p,h]
    return direct (appl `BUFM.TameGeometry.MatrixTheorem.FixedResidue.UnitType.Separate.fixed
      #[p,h,old,localMap,norm])
  if n == `BUFM.Dwork.Kantor || n == `BUFM.Dwork.PrimeKantor then
    let hk ← findArg a `Finite xs[1]!
    let init := (#[group]++xs.extract 0 5).push hk
    if n == `BUFM.Dwork.Kantor then
      return direct (appl `BUFM.Dwork.TransvectionLaws.dyadic (init.push xs[5]!))
    let p := xs[5]!
    let hp ← prime a p
    let hc ← findArg a `CharP xs[1]!
    return direct (appl `BUFM.Dwork.TransvectionLaws.prime (init++#[p,hp,hc]))
  if n == `BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global.NormTheorem then
    return direct (mkAppN (appl `BUFM.StageTransfer.arg103_9 common) (xs.extract 1 4))
  let short := n == `BUFM.PositiveBG.PlaceRing.DirectArtin.RingPairings ||
      n == `BUFM.PositiveBG.PlaceRing.DirectArtin.FinitePairings
  if short || n == `BUFM.Primes.Catalogue.CompactSecond.Infinite.Separate ||
      n == `BUFM.Primes.Catalogue.CompactSecond.FiniteRing.EachRing then
    let ys := if short then xs.extract 1 4 else xs.extract 0 3
    let dual := appl `BUFM.PositiveBG.Published.PerPlaceArithmetic.dual (#[E]++ys)
    let z := #[localMap]++ys
    let rp := appl `BUFM.PositiveBG.PlaceRing.DirectArtin.PerPlacePairings.fixed (z++#[dual,norm])
    let fp := appl `BUFM.PositiveBG.PlaceRing.DirectArtin.RingPairings.finiteTraces (z.push rp)
    if short then
      return direct (if n == `BUFM.PositiveBG.PlaceRing.DirectArtin.RingPairings then rp else fp)
    let hr : Arg := ⟨mkFVar ⟨`extraReal⟩,`totallyReal,.default,
      appl `BUFM.PositiveBG.Completions.RealBase (xs.extract 0 2)⟩
    let last := #[hr.x,xs[3]!,xs[4]!]
    let v := if n == `BUFM.Primes.Catalogue.CompactSecond.FiniteRing.EachRing then
        appl `BUFM.PositiveBG.PlaceRing.DirectArtin.PerPlacePairings.cups (ys++#[dual]++last)
      else appl `BUFM.PositiveBG.PlaceRing.DirectArtin.FinitePairings.cups (z++#[fp]++last)
    return some (v,some hr)
  return none

def onRationalBase (F : Type u) [Field F] [NumberField F] : Prop :=
  Module.finrank ℚ F = 1

def rationalInput (a : Array Arg) (common : Array Expr) (x : Arg) : CoreM (Option (Expr × Option Arg)) := do
  let n := x.d.getAppFn.constName?
  if n != some `BUFM.Reduction.SinglePrime.FullInertia && n != some `BUFM.PositiveBG.IsolatingPrime.FullInertia then
    return ← replacement a common x
  let xs := x.d.getAppArgs
  let nf ← findArg a `NumberField xs[0]!
  let ground := #[xs[0]!,xs[1]!,nf]
  let mut hf := none
  for v in a do
    if v.d.isAppOfArity `Eq 3 then
      let l := v.d.getAppArgs[1]!
      if l.isAppOf `Module.finrank && l.getAppArgs[1]? == some xs[0]! && (toString v.n) == "hF" then
        hf := some v
  let z := hf.getD ⟨mkFVar ⟨`degOne⟩,`rationalBase,.default,appl `LocalApplication.onRationalBase ground⟩
  let term := appl `BUFM.Primes.Rational.rational_inertia (ground ++ #[z.x,xs[2]!,xs[3]!])
  return some (term,if hf.isSome then none else some z)

def onBase : Array Nat :=
  #[343,349,350,351,352,353,354,355,356,357,358,363,371,373,391,392,393,394,396,397,398,399]

def specializedProof (st : Array Arg) (common : Array Expr) (i : Nat) :
    CoreM (TheoremVal × Array String) := do
  let (orig,v,args,g) ← data i common
  let mut fix := #[]
  let mut keep := #[]
  let mut vals := #[]
  let mut rows := #[]
  let name := Name.str `BUFM.CommonProof s!"atLocalParameters{i}"
  for x in args, j in [:args.size] do
    if let some (value,extra) ← rationalInput args common x then
      fix := fix.push x.x
      vals := vals.push value
      if let some b := extra then keep := keep.push b
      let cond := (extra.map fun a ↦ toString a.n).getD "-"
      rows := rows.push s!"{i}\t{orig}\t{j+1}\t{x.n}\t{x.d.getAppFn.constName!}\t{value.getAppFn.constName!}\t{cond}\t{name}"
    else keep := keep.push x
  if fix.isEmpty then throwError "no new applications in {orig}"
  let subst (t : Expr) := (t.abstract fix).instantiateRev vals
  let vars := keep.map fun b ↦ { b with d := subst b.d }
  let conclusion := bind vars (subst g)
  let proof := bind vars (subst (mkAppN v (args.map (·.x)))) true
  let th : TheoremVal :=
    {name := name, type := bind st conclusion, value := bind st proof true, levelParams := [`u]}
  return (th,rows)

def checkApplications : CoreM Unit := do
  let (st,common) ← stagesNow
  let actual := st.map (·.x)
  let mut names := #[]
  let mut out := #[]
  let mut v := #[]
  for i in (chosen ++ onBase).toList.eraseDups.toArray do
    let (th,rows) ← specializedProof st common i
    register th
    names := names.push th.name
    out := out ++ rows
    v := v.push (← applyInputs th.type actual, appl th.name actual)
  unless out.size == 45 && names.size == 43 do throwError "unexpected number of positions {out.size}"
  let extra (b : String) := (out.filter fun r ↦ (r.splitOn "\t")[6]? == some b).size
  logInfo m!"Applications {names.size}. Supplied positions {out.size}. Additional NumberField {extra "numberField"}, RealBase {extra "totallyReal"}, rational base {extra "rationalBase"}."
  let T := common[8]!
  let G := appl `BUFM.StageTransfer.arg103_1 common
  let N := appl `BUFM.StageTransfer.arg103_12 common
  let S := appl `BUFM.StageTransfer.input37 common
  let tt := appl `BUFM.PositiveBG.UniformPeriod.AtAllPrimes #[T,G]
  let pr := appl `BUFM.PositiveBG.UniformPeriod.common #[T,common[10]!,S,G,N]
  let n := `BUFM.CommonProof.localPeriods
  register {name := n,levelParams := [`u],type := bind st tt,value := bind st pr true}
  names := names.push n
  v := v.push (tt,appl n actual)
  let (ty,proof) := conjunction v
  let propName := `BUFM.CommonProof.LocalApplications
  let _ ← storeTerm propName (bind st (mkSort .zero)) (bind st ty true)
  let goal := appl propName actual
  let main := `BUFM.CommonProof.localApplications
  register {name := main,levelParams := [`u],type := bind st goal,value := bind st proof true}
  let ax ← audit #[main]
  for b in names do
    unless ax.visited.contains b do throwError "missing proof {b}"
  for b in #[`BUFM.CommonProof.results, `BUFM.PositiveBG.Boston.FullResults,
        `BUFM.PositiveBG.Boston.Inertial,`BUFM.PositiveBG.Boston.FiniteImage] do
    if ax.visited.contains b then throwError "final assertion used {b}"
  logInfo m!"Local application dependencies {ax.axioms}"
  let (val,typ) ← specialized (← getEnv) `BUFM.CommonProof.results
  let final := pair (← applyInputs typ actual,mkAppN val actual) (goal,appl main actual)
  register { name := `BUFM.CommonProof.resultsWithApplications, levelParams := [`u],
             type := bind st final.1,value := bind st final.2 true }
  saveRows "local-uses.tsv" "index\toriginal\tlocalBinder\tname\tinput\targument\tnewRequirement\tcertificate" out
  logInfo m!"Combined result over {st.size} shared parameters."

run_cmd Elab.Command.liftCoreM checkApplications

end LocalApplication
end

#print axioms BUFM.CommonProof.resultsWithApplications
