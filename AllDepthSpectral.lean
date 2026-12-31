import QuantifiersJoint
import CoreBatch10695




/-! # Applications at every split auxiliary family on the common arithmetic inputs -/
open Lean HypothesisTransfer
namespace GlobalSplitApplication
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
  let ref := `BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue.spectral.everySplitLevel
  let entry ← theoremAt env ref
  let args := #[`BUFM.StageTransfer.arg174_9,`BUFM.StageTransfer.arg364_1,
                `BUFM.StageTransfer.arg267_9,`BUFM.StageTransfer.arg366_14,
                `BUFM.StageTransfer.arg267_10,`BUFM.StageTransfer.arg366_17].map fun n =>
                mkAppN (NumberedGenerator.atU n) given
  let t ← CommonCheck.applyInputs entry.type args
  unless t.isAppOfArity `BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue.everySplitLevel 5 do
    throwError "Unexpected split target {t.getAppFn} with {t.getAppNumArgs} arguments"
  let term := mkAppN (NumberedGenerator.atU ref) args
  register {name := `BUFM.PositiveBG.at_every_split_support, levelParams := [`u], type := bind start t, value := bind start term true}
  let q := `BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue.everySplitLevel.full
  let full ← theoremAt env q
  let args' := #[args[0]!,args[1]!,args[2]!,args[3]!,args[4]!,mkAppN (NumberedGenerator.atU `BUFM.PositiveBG.at_every_split_support) xs]
  let t' ← CommonCheck.applyInputs full.type args'
  unless t'.isAppOfArity `BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue.everySplitDepth 5 &&
      t'.getAppArgs == t.getAppArgs do throwError "The two catalogues differ."
  register {name := `BUFM.PositiveBG.at_every_split_depth, levelParams := [`u], type := bind start t', value := bind start (mkAppN (NumberedGenerator.atU q) args') true}
  logInfo m!"Every split support and all depths on the same {start.size} arguments."

run_cmd Elab.Command.liftCoreM <| applyShared `BUFM.PositiveBG.all_through_quantifiers
end GlobalSplitApplication




