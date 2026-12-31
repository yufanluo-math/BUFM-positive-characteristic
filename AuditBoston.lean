import BostonFromOrigins
import FullDiscComparison
import DirectTest

/-! # Type and axiom audit of the conditional implications

Check the exact prefix of the combined theorem against the dependent type
of the original positive-characteristic theorem, including universe levels.
No new hypotheses are declared by this file.
-/
open Lean HypothesisTransfer
set_option maxRecDepth 65000
set_option maxHeartbeats 2000000000
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let pos ← CMReduction.theoremAt env `BUFM.Theorem13.via_origins
  let all ← CMReduction.theoremAt env `BUFM.Full.boston_conditional
  let (ps, pc) := expose pos.type `input
  let (as', ac) := expose all.type `input
  let levels := pos.levelParams.map Level.param
  let [u,v] := levels | throwError "Expected two universes"
  unless u != v && all.levelParams == pos.levelParams &&
      pc == mkConst `BUFM.Theorem13.Statement levels &&
      ac == mkConst `BUFM.Full.Boston levels do
    throwError "Conclusion or universes have changed"
  let names := #[
    `BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport.LocalLanglands.Family,
    `BUFM.Jacquet.Transpose.GeometricTransferRest,
    `BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Polar.FinitePairs.CMAttachment,
    `BUFM.PositiveBG.SinglePlace.Potential.FrobeniusPotential,
    `BUFM.PositiveBG.CharacterPair.TaylorAway,
    `BUFM.PositiveBG.RealCohomology.IntegralPencil.TaylorEvenAway]
  unless ps.size == 6 && as'.size == 7 do throwError "Unexpected parameter count"
  for i in [:6] do
    let x := ps[i]!
    unless x.d.getAppFn.constName? == some names[i]! && x.d == as'[i]!.d do
      throwError "Parameter {i+1} has changed"
    logInfo m!"Input {i+1} ({x.n}) {names[i]!}"
  unless as'[6]!.d == mkConst `BUFM.Full.ArithmeticTest [u] do
    throwError "Expected exactly the rational test as the last input"
  logInfo m!"Six inputs imply {pc}. Adding {as'[6]!.d} implies {ac}."
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut state : CollectAxioms.State := {}
  for name in #[pos.name, all.name, `BUFM.Full.uniform_kernel, `BUFM.Full.of_tests,
      `BUFM.PoleProof.Jacobi.Local.odd_local, `BUFM.PoleProof.Jacobi.Local.even_local,
      `BUFM.PositiveBG.AtCoefficient.FlagCriterion.crystals_iff,
      `BUFM.Theorem13.Direct.prime_test_iff] do
    state := (((CollectAxioms.collect name).run env).run state).2
    unless state.axioms.all allowed.contains do throwError "Extra axiom in {name}"
    logInfo m!"Checked {name}"
  logInfo m!"Axioms in the union of these proofs: {state.axioms}"

#print BUFM.Theorem13.Statement
#print BUFM.Full.ArithmeticTest
#print BUFM.Full.RationalTest
#print BUFM.Full.Boston
#check @BUFM.Full.uniform_kernel
#check @BUFM.Full.of_tests

