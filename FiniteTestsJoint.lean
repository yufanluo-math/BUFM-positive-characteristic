import PlacewiseJoint
import CoreBatch10902
import CoreBatch16198
import CoreBatch16133
import SpecLawSpectrum
import CoreBatch18125
import CoreBatch16184









/-! # Application of the comparisons to all the field statements
The dependent arguments are reconstructed in order. Each new argument
is converted once and that very expression is used in every later type.
-/
open Lean HypothesisTransfer

namespace FiniteTestsApplication
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 24000
set_option Elab.async false

def targets : Array (Name × Name) := #[
  (`BUFM.PositiveBG.torsion_from_placewise, `BUFM.PositiveBG.torsion_from_finite_tests),
  (`BUFM.PositiveBG.away_from_placewise, `BUFM.PositiveBG.away_from_finite_tests),
  (`BUFM.PositiveBG.separated_torsion_from_placewise, `BUFM.PositiveBG.separated_torsion_from_finite_tests),
  (`BUFM.PositiveBG.separated_away_from_placewise, `BUFM.PositiveBG.separated_away_from_finite_tests),
  (`BUFM.PositiveBG.chosen_from_placewise, `BUFM.PositiveBG.chosen_from_finite_tests),
  (`BUFM.PositiveBG.separated_chosen_from_placewise, `BUFM.PositiveBG.separated_chosen_from_finite_tests),
  (`BUFM.PositiveBG.universal_from_placewise, `BUFM.PositiveBG.universal_from_finite_tests),
  (`BUFM.PositiveBG.all_from_placewise, `BUFM.PositiveBG.all_from_finite_tests)]

def apply (p q : Name) : CoreM Unit := do
  let env ← getEnv
  let prev ← theoremAt env p
  let (start,goal) := expose prev.type `finiteInputs
  unless prev.levelParams == [`u] && start.size == 25 do throwError "unexpected type at {p}"
  let xs := start.map (·.x)
  let atU := fun n ↦ mkConst n [Level.param `u]
  let mut args := start
  let mut old := xs
  let f := mkApp (atU `BUFM.PositiveBG.PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent.FiniteReciprocity.every) xs[0]!
  for i in [:25] do
    let d := (start[i]!.d.abstract xs).instantiateRev old
    let x := xs[i]!
    let k := d.getAppArgs
    let (dom,term) ← match i with
    | 9 => pure (atU `BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global.NormClasses.FiniteArtin, mkApp2 (atU `BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global.NormClasses.FiniteArtin.toGlobal) f x)
    | 11 => do
        unless d.isAppOfArity `BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.UnramifiedPeriods 4 && k[0]! == f do
          throwError "unexpected domain of the period hypothesis"
        let t := k.extract 1 4
        pure (mkAppN (atU `BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.FiniteSymbolPeriods) t,
          mkAppN (atU `BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.FiniteSymbolPeriods.toUnramified) (t ++ #[f,x]))
    | 18 => pure (atU `BUFM.Singular.Central.LocalTopology, mkApp (atU `BUFM.Singular.Central.LocalTopology.closed) x)
    | 12 => do
        unless d.isAppOfArity `BUFM.PositiveBG.Published.CuspidalModel.RestrictedTransfer 3 do
          throwError "expected three transfer parameters"
        pure (mkAppN (atU `BUFM.PositiveBG.Published.CuspidalModel.SpehTransfer) k,
          mkAppN (atU `BUFM.PositiveBG.Published.CuspidalModel.SpehTransfer.current) (k ++ #[x,old[0]!,old[3]!,old[9]!]))
    | 2 => pure (atU `BUFM.PositiveBG.Published.CuspidalModel.Adelic.ArchAtPlace.HigherCharacters, mkApp (atU `BUFM.PositiveBG.Published.CuspidalModel.Adelic.ArchAtPlace.HigherCharacters.all) x)
    | 6 => pure (mkApp (atU `BUFM.PositiveBG.Published.CuspidalModel.Adelic.ArchAtPlace.HigherCharacters.SpectrumLaws) xs[2]!,
       mkApp2 (atU `BUFM.PositiveBG.Published.CuspidalModel.Adelic.ArchAtPlace.HigherCharacters.SpectrumLaws.arithmetic) xs[2]! x)
    | 19 => do
        unless d.isAppOfArity `And 2 do throwError "expected odd pencil and surface"
        let ps := k[1]!.getAppArgs
        let o := mkAppN (atU `BUFM.PositiveBG.CharacterPair.PencilCheckOdd) ps
        let h := mkAppN (atU `BUFM.PositiveBG.CharacterPair.PencilCheckOdd.single) (ps.push (mkProj `And 1 x))
        pure (mkApp2 (mkConst `And) k[0]! o,
          mkApp4 (mkConst `And.intro) k[0]! k[1]! (mkProj `And 0 x) h)
    | 23 => pure (mkAppN (atU `BUFM.PositiveBG.RealCohomology.IntegralPencil.PencilCheckEven) k,
       mkAppN (atU `BUFM.PositiveBG.RealCohomology.IntegralPencil.PencilCheckEven.maps) (k.push x))
    | _ => pure (d,x)
    args := args.set! i {start[i]! with d := dom}
    old := old.set! i term
  let newGoal := (goal.abstract xs).instantiateRev old
  let term := mkAppN (atU p) old
  register {name := q, levelParams := [`u], type := bind args newGoal, value := bind args term true}

run_cmd Elab.Command.liftCoreM do
  for (p,q) in targets do
    apply p q
  logInfo "Applied the comparisons in all seven theorems and the complete joint statement."

end FiniteTestsApplication




