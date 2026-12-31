import BostonAll
import Thm13Origins

/-! # The six-input positive-characteristic proof followed by the rational test

Use the *actual* dependent telescope of via_origins, in its original order.
Construct the explicit application of of_tests, leaving ArithmeticTest as the
last parameter. The kernel checks this theorem declaration.
-/

open Lean HypothesisTransfer
set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 2000000000

run_cmd Lean.Elab.Command.liftCoreM do
  let info ← CMReduction.theoremAt (← getEnv) `BUFM.Theorem13.via_origins
  let (xs,target) := expose info.type `formal
  let levels := info.levelParams.map Level.param
  let [u,_] := levels | throwError "Expected independent universes for fields and rings"
  unless xs.size == 6 && target == mkConst `BUFM.Theorem13.Statement levels do
    throwError "Unexpected type for the positive-characteristic theorem"
  let rational : Arg := ⟨mkFVar ⟨`rational⟩, `hQ, .default, mkConst `BUFM.Full.ArithmeticTest [u]⟩
  let inputs := xs.push rational
  let positive := mkAppN (mkConst info.name levels) (xs.map (·.x))
  let proof := mkApp2 (mkConst `BUFM.Full.of_tests levels) positive rational.x
  register {
    name := `BUFM.Full.boston_conditional
    levelParams := info.levelParams
    type := HypothesisTransfer.bind inputs (mkConst `BUFM.Full.Boston levels)
    value := HypothesisTransfer.bind inputs proof true }

#print axioms BUFM.Full.uniform_kernel
#print axioms BUFM.Full.of_tests
#print axioms BUFM.Theorem13.via_origins
#print axioms BUFM.Full.boston_conditional

