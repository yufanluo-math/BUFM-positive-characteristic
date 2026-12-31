import QuantifiersJoint
import CoreBatch10535




/-! # The actual definite catalogue for the joint arithmetic inputs -/
open Lean HypothesisTransfer
namespace MarkingApplication
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 300000000
set_option maxRecDepth 32768

open NumberedGenerator in
def applyShared (origin : Name) : CoreM Unit := do
  let env ← getEnv
  let prev ← theoremAt env origin
  let (start,old) := expose prev.type `graph
  let xs := start.map (·.x)
  unless xs.size == 25 do throwError "wrong initial context"
  let previous : Result := (old,mkAppN (NumberedGenerator.atU prev.name) xs)
  let mut cursor ← NumberedGenerator.select (← NumberedGenerator.select previous false) false
  for _ in [:5] do cursor ← NumberedGenerator.select cursor false
  for _ in [:7] do cursor ← NumberedGenerator.select cursor true
  let supp ← NumberedGenerator.select cursor false
  unless supp.1.isAppOfArity `BUFM.CommonProof.FieldSupplements 27 do
    throwError "unexpected field list"
  let ys := supp.1.getAppArgs
  let bridge ← theoremAt env `BUFM.CommonProof.transfer
  let trace := stripFront (mkAppN (mkApp2 bridge.value Q K) ys)
  unless trace.getAppFn == K && trace.getAppNumArgs == 23 do throwError "wrong source system"
  let given := trace.getAppArgs
  let ref := `BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue.restricted.controlAtEveryMarking
  let entry ← theoremAt env ref
  let args := #[`BUFM.StageTransfer.arg174_9,`BUFM.StageTransfer.arg364_1,
                `BUFM.StageTransfer.arg267_9,`BUFM.StageTransfer.arg371_14].map fun n =>
                mkAppN (NumberedGenerator.atU n) given
  let t ← CommonCheck.applyInputs entry.type args
  unless t.isAppOfArity `BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue.controlAtEveryMarking 3 do
    throwError "Unexpected control target {t.getAppFn}"
  let term := mkAppN (NumberedGenerator.atU ref) args
  register {name := `BUFM.PositiveBG.control_at_every_marking, levelParams := [`u], type := bind start t, value := bind start term true}
  logInfo m!"Ordinary control from stage 371 on the same {start.size} parameters."

run_cmd Elab.Command.liftCoreM <| applyShared `BUFM.PositiveBG.all_through_quantifiers
end MarkingApplication



