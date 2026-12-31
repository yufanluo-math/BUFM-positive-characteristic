import SGLift
import CoreBatch16104
import CoreBatch18110
import CoreBatch18130
import CoreBatch19172
import SignedBundles
import CoreBatch19170
import CoreBatch19124
import RedSSurface
import CoreBatch16199
import CoreBatch19152
import CoreBatch19187
import HZFull


-- FrameSign
section


/-! # Substitution of the orthogonal auxiliary representation
Only declarations affected by the revised hypotheses are rebuilt.
The level parameters and the translated expressions are checked on insertion.
-/
open Lean
namespace FrameSign
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000000
open RebuildArithmetic (getOld readName translate Refs)

def target (n : Name) :=
  if (`BUFM.FrameAll).isPrefixOf n then n.replacePrefix `BUFM.FrameAll `BUFM.FrameSign
  else if (`BUFM.FrameFull).isPrefixOf n then n.replacePrefix `BUFM.FrameFull `BUFM.FrameSign
  else `BUFM.FrameSign ++ n

def inputs : Array (Name × Name) := #[
  (`BUFM.Dwork.Binary.LargeEllipticImages, `BUFM.SignedAux.Split),
  (`BUFM.Dwork.Binary.Elliptic.BoundedIndex, `BUFM.SignedAux.Split),
  (`BUFM.Dwork.Binary.Elliptic.Curve.Serre, `BUFM.SignedAux.Split),
  (`BUFM.Dwork.Binary.Elliptic.Curve.SerreExterior, `BUFM.SignedAux.Split),
  (`BUFM.Dwork.Binary.Elliptic.Curve.TorsionArithmetic, `BUFM.SignedAux.Split),
  (`BUFM.Dwork.Binary.Elliptic.BoundedIndex.images, `BUFM.SignedAux.Split.pass),
  (`BUFM.Dwork.Binary.Elliptic.Curve.Serre.bounded, `BUFM.SignedAux.Split.pass),
  (`BUFM.Dwork.Binary.Elliptic.Curve.SerreExterior.serre, `BUFM.SignedAux.Split.pass),
  (`BUFM.FrameFull.BUFM.Dwork.Binary.Elliptic.Curve.TorsionArithmetic.exterior, `BUFM.SignedAux.Split.both),
  (`BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Realization.Families, `BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Realization.SignedFamilies),
  (`BUFM.PositiveBG.DyadicFamilies, `BUFM.PositiveBG.SignedSystems),
  (`BUFM.FrameFull.BUFM.PositiveBG.dyadic_from_systems, `BUFM.FrameFull.BUFM.PositiveBG.signed_from_systems),
  (`BUFM.FrameFull.BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Realization.Families.trace, `BUFM.FrameFull.BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Realization.SignedFamilies.trace),
  (`BUFM.FrameFull.BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Realization.Families.marked, `BUFM.FrameFull.BUFM.Reduction.InductionDomain.LaunchAny.AuxiliaryCM.Realization.SignedFamilies.marked)]

def setup : CoreM Refs := do
  let env ← getEnv
  let mut m : Refs := {}
  for (a,b) in inputs do
    let _ ← getOld env a
    let _ ← getOld env b
    m := m.insert a b
  return m

def generate (items : String) : CoreM Unit := do
  let origin ← getEnv
  let fixed ← setup
  let mut m := fixed
  let mut count := 0
  for part in items.splitOn "\n" do
    if part.trim.isEmpty then continue
    let n := readName part.trim
    let c ← getOld origin n
    let env ← getEnv
    let mut h := m
    let mut inputs := c.getUsedConstantsAsSet
    if let .inductInfo v := c then
      for q in v.ctors do
        inputs := inputs ++ (← getOld origin q).getUsedConstantsAsSet
        h := h.insert q (target q)
    for k in inputs do
      if !h.contains k && env.contains (target k) then h := h.insert k (target k)
    h := h.insert n (target n)
    m := h
    let t := translate h
    let name := target n
    let type := t c.type
    let allNames := fun (l : List Name) => l.map (fun k => (h[k]?).getD k)
    let d ← match c with
      | .defnInfo v => do
        let value := t v.value
        pure (.defnDecl {v with name, type, value, all := allNames v.all} : Declaration)
      | .thmInfo v => do
        let value := t v.value
        pure (.thmDecl {v with name, type, value, all := allNames v.all} : Declaration)
      | .inductInfo v => do
        unless v.all == [n] do throwError "unexpected mutual inductive {n}"
        let ctors ← v.ctors.mapM fun k => do
          let a ← getOld origin k
          pure ({ name := target k, type := t a.type } : Constructor)
        let info : InductiveType := {name, type, ctors}
        pure (.inductDecl v.levelParams v.numParams [info] false)
      | _ => throwError "unexpected declaration {n}"
    if d.hasSorry then throwError "incomplete term at {n}"
    try
      addDecl d
    catch err =>
      throwError "failed after {count} at {n}\n{err.toMessageData}"
    let v ← getOld (← getEnv) name
    unless v.type == type && v.levelParams == c.levelParams do throwError "changed statement {n}"
    count := count + 1
  logInfo m!"Checked {count} statements and proofs."

end FrameSign


end


-- PeriodPackage
section
















/-! # Substituting the checked arithmetic, monodromy and topology proofs

The auxiliary statements range over unrestricted residue fields. In both versions the seven field
conclusions must be closed and identical to the original expressions.
No original field proof is used as a hypothesis.
-/
open Lean HypothesisTransfer
namespace PeriodPackage
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 2200000000

def fields : Array Name :=
  #[`away_from_all_depths, `torsion_from_all_depths, `chosen_from_all_depths,
    `separated_away_from_all_depths, `separated_torsion_from_all_depths,
    `separated_chosen_from_all_depths, `universal_from_all_depths]

def src (n : Name) := `BUFM.PositiveBG ++ n

def target (an : Bool) (n : Name) : Name :=
  (if an then `BUFM.PositiveBG.PeriodAnalytic else `BUFM.PositiveBG.Period) ++ n

def domain (ty : Expr) : Expr := Id.run do
  let mut ty := ty
  for _ in [:25] do ty := ty.bindingBody!
  return ty

def substitute (e : Expr) (a : Array Arg) (xs : Array Expr) :=
  (e.abstract (a.map (·.x))).instantiateRev xs

def analyticPath := `BUFM.PositiveBG.Published.CuspidalModel.Adelic.CyclicForms.Journal
def localPath := `BUFM.PositiveBG.PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
def oddPath := `BUFM.PositiveBG.CharacterPair

def specialize (an : Bool) (n : Name) : CoreM Unit := do
  let env ← getEnv
  let frame := FrameSign.target
  let c ← RebuildArithmetic.getOld env (frame (src n))
  let orig ← RebuildArithmetic.getOld env (src n)
  unless c.isTheorem && c.levelParams == orig.levelParams && !c.levelParams.isEmpty do
    throwError "unexpected source at {n}"
  let ls := c.levelParams.map Level.param
  let (a,ty) := expose c.type `framePack
  unless a.size == 25 do throwError "unexpected arity at {n}"
  let mut vals := a.map (·.x)
  let us := a[0]!.d.constLevels!
  let pureD := `BUFM.PositiveBG.Published ++ `SignedData
  let anaD := `BUFM.PositiveBG.Published ++ `SignedAnalyticData
  let D := if an then anaD else pureD
  let rx := mkFVar ⟨`inputContinuation⟩
  let rs := mkApp (mkConst (analyticPath ++ `RankinContinuation.full) us) rx
  let recip := mkApp (mkConst (localPath ++ `Single.NormalizedSymbols.complete) us) vals[0]!
  let Btype := mkConst `BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global.NormClasses.Fundamental.ArithmeticSymbols us
  vals := vals.set! 9 (mkApp2 (mkConst `BUFM.PositiveBG.Direct.artin us) recip vals[9]!)
  unless a[10]!.d.isConstOf `BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.FundamentalSequence do
    throwError "wrong position of the fundamental sequence"
  vals := vals.set! 10 (mkConst `BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.Fundamental.proved)
  let aux := if an then mkApp4 (mkConst (anaD ++ `complete) us) recip vals[3]! rs vals[9]! else vals[3]!
  let ram := mkApp2 (mkConst (pureD ++ `complete) us) recip aux
  let den := mkApp2 (mkConst (pureD ++ `split) us) recip aux
  vals := (vals.set! 0 recip).set! 3 ram
  vals := vals.set! 5 (mkApp (mkConst `BUFM.PositiveBG.Grunwald.solubleOne us) den)
  if an then
    let hG := Expr.proj `And 0 (Expr.proj `And 1 vals[12]!)
    let arch := mkConst (analyticPath ++ `Whittaker.archimedean_uniqueness) us
    let mat := mkApp5 (mkConst (analyticPath ++ `Whittaker.from_admissible) us) hG arch rs vals[2]! vals[6]!
    vals := vals.set! 8 mat
  unless a[15]!.d.isConstOf `BUFM.SignedAux.Split do throwError "expected split hypothesis"
  vals := vals.set! 15 den
  let appr := `BUFM.PositiveBG.Specialization.Approx
  vals := vals.set! 24 (mkApp2 (mkConst (appr ++ `one_of_real_plane) us) den vals[24]!)
  vals := vals.set! 17 (mkConst `BUFM.Singular.Central.Join.fermat_trace us)
  vals := vals.set! 18 (mkConst `BUFM.Singular.Central.Join.fermat_topology us)
  vals := vals.set! 21 (mkConst `BUFM.PositiveBG.SinglePlace.LargeResidual.Auxiliary.criterion us)
  let oldG := substitute a[19]!.d a vals
  unless oldG.isAppOfArity `And 2 && oldG.appArg!.isAppOfArity (oddPath ++ `PencilCheckOdd) 4 do
    throwError "unexpected odd pencil at {n}: {oldG}"
  let odd := oldG.appArg!
  let S := oldG.appFn!.appArg!
  let newG := mkAppN (mkConst (oddPath ++ `PencilCheckOddReduced) us) odd.getAppArgs
  let xg := vals[19]!
  let sur := mkConst `BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting.RegularDisc.sectionlessSurface_proved us
  let g := mkApp4 (mkConst `And.intro) S odd sur
    (mkApp (mkAppN (mkConst (oddPath ++ `PencilCheckOddReduced.restore) us) odd.getAppArgs) xg)
  vals := vals.set! 19 g
  let oldE := substitute a[23]!.d a vals
  let even := `BUFM.PositiveBG.RealCohomology.IntegralPencil
  unless oldE.isAppOfArity (even ++ `PencilCheckEven) 3 do
    throwError "unexpected even pencil at {n}: {oldE}"
  let newE := mkAppN (mkConst (even ++ `PencilCheckEvenReduced) us) oldE.getAppArgs
  let e := mkApp (mkAppN (mkConst (even ++ `PencilCheckEvenReduced.restore) us) oldE.getAppArgs) vals[23]!
  vals := vals.set! 23 e
  let mut args : Array Arg := #[]
  for i in [:25] do
    if #[5,10,15,17,18,21].contains i || (an && i == 9) then continue
    let p := a[i]!
    if an && i == 3 then
      args := args.push ⟨rx,`rs,.default,mkConst (analyticPath ++ `RankinContinuation) us⟩
      args := args.push {a[9]! with d := Btype}
    if !(an && i == 8) then
      let nd := if i == 0 then mkConst (localPath ++ `Single.NormalizedSymbols) us
        else if i == 3 then mkApp (mkConst D us) recip
        else if i == 9 then Btype
        else if i == 19 then newG
        else if i == 23 then newE
        else if i == 24 then mkConst (appr ++ `RealPlane) us
        else substitute p.d a vals
      args := args.push {p with d := nd}
  unless args.size == 19 do throwError "input count"
  if n == fields[0]! then
    for b in args do logInfo m!"{b.n} {b.d.getAppFn.constName?.getD `expr}"
  if fields.contains n then
    unless !ty.hasFVar && domain orig.type == ty do throwError "changed conclusion {n}"
  let proof := mkAppN (mkConst c.name ls) vals
  register { name := target an n, levelParams := c.levelParams, type := bind args (substitute ty a vals), value := bind args proof true }
  logInfo m!"Checked {target an n}."

def checkClosure (roots denied : Array Name) : CoreM Unit := do
  let env ← getEnv
  let mut st : CollectAxioms.State := {}
  for n in roots do st := (((CollectAxioms.collect n).run env).run st).2
  for n in st.axioms do
    unless #[`propext,`Quot.sound,`Classical.choice].contains n do throwError "extra axiom {n}"
  for n in denied do
    if st.visited.contains n then throwError "closure includes {n}"
  logInfo m!"Joint axioms {st.axioms}. Verified all {denied.size} exclusions."

def excluded : Array Name :=
    FrameRoute.renamings.map Prod.fst ++ FrameAll.inputs.map Prod.fst ++ FrameSign.inputs.map Prod.fst ++
    (fields.push `all_at_every_level).map (fun n ↦ FrameAll.target (src n)) ++
    (fields.push `all_at_every_level).map (fun n ↦ FrameFull.target (src n)) ++ ((fields.push `all_at_every_level).map src) ++
    #[`BUFM.Patch.RestrictedBurnside, `BUFM.Patch.OpenPowers,
      `BUFM.Primes.IntegralLevels.ConjugacyDensity, `BUFM.PositiveBG.Published.SupportArithmetic] ++
    #[`BUFM.PositiveBG.SinglePlace.LargeResidual.WithMaximum,
      `BUFM.PositiveBG.SinglePlace.LargeResidual.WithMaximum.all,
      `BUFM.PositiveBG.SinglePlace.LargeResidual.LargePrimeTheorem,
      `BUFM.PositiveBG.SinglePlace.LargeResidual.bound,
      `BUFM.PositiveBG.SinglePlace.LargeResidual.adequate,
      `BUFM.PositiveBG.SinglePlace.Seed.trace_lifting] ++
    (fields.push `all_at_every_level).map (fun n ↦ RebuildArithmetic.target (src n)) ++
    #[`BUFM.PositiveBG.Dual,`BUFM.PositiveBG.Trace,`BUFM.PositiveBG.Monomial,
      `BUFM.PositiveBG.SingleSymbol,`BUFM.PositiveBG.RegularBase,`BUFM.PositiveBG.FermatBase,
      `BUFM.PositiveBG.MapBase,
      `BUFM.PositiveBG.AnalyticBase].flatMap (fun b ↦ (fields.push `all_at_every_level).map (fun n ↦ b ++ n))

def check : CoreM Unit := do
  let roots := fields.push `all_at_every_level
  for an in [false,true] do
    for n in roots do specialize an n
  -- The numbered supplement also retains the old conditional comparison lemmas.
  -- Check the stronger independence assertion for the seven field results.
  checkClosure ((fields.map (target false)) ++ (fields.map (target true)))
    (excluded ++ #[`BUFM.Dwork.Binary.EllipticTarget,`BUFM.Dwork.Binary.elliptic_target,`BUFM.Dwork.Binary.preserve_shears])
  checkClosure ((roots.map (target false)) ++ (roots.map (target true))) excluded

end PeriodPackage

end
