import CommonGraphJoint
import CoreBatch10867




/-! # The two initial classes and their entire families of towers

The joint statement is extended by a proof about the very same
cuspidal spectrum, with every input supplied from its original domain.
-/
open Lean HypothesisTransfer
namespace PacketApplication
set_option autoImplicit false
set_option maxHeartbeats 300000000
set_option maxRecDepth 32768

open NumberedGenerator in
def package (origin dest : Name) : CoreM Unit := do
  let env ← getEnv
  let prev ← theoremAt env origin
  let (start,old) := expose prev.type `graph
  let xs := start.map (·.x)
  unless xs.size == 25 do throwError "wrong initial context"
  let previous : Result := (old,mkAppN (NumberedGenerator.atU prev.name) xs)
  let mut cursor ← NumberedGenerator.select (← NumberedGenerator.select previous false) false
  for _ in [:2] do cursor ← NumberedGenerator.select cursor false
  for _ in [:7] do cursor ← NumberedGenerator.select cursor true
  let supp ← NumberedGenerator.select cursor false
  unless supp.1.isAppOfArity `BUFM.CommonProof.FieldSupplements 27 do
    throwError "unexpected field list"
  let ys := supp.1.getAppArgs
  let bridge ← theoremAt env `BUFM.CommonProof.transfer
  let trace := stripFront (mkAppN (mkApp2 bridge.value Q K) ys)
  unless trace.getAppFn == K && trace.getAppNumArgs == 23 do throwError "wrong source system"
  let given := trace.getAppArgs
  let src := `BUFM.PositiveBG.SameSpectrum.both_cusps_and_their_base_changes
  let name := `BUFM.PositiveBG.towers_from_one_class
  let h ← theoremAt env src
  let (args,goal) := expose h.type `input
  unless args.size == 22 && h.levelParams == [`u] do throwError "unexpected arity in {src}"
  let aligned ← theoremAt env `BUFM.StageTransfer.together6
  let row := stripFront (mkAppN (mkApp2 aligned.value Q K) given)
  unless row.getAppFn == K && row.getAppNumArgs == 23 do throwError "unexpected spectrum level"
  let applied := row.getAppArgs.eraseIdx! 2
  let t := (goal.abstract (args.map (·.x))).instantiateRev applied
  let value := mkAppN (NumberedGenerator.atU src) applied
  register {name,levelParams := [`u],type := bind start t,value := bind start value true}
  let tower := (t,mkAppN (NumberedGenerator.atU name) xs)
  let (tt,hh) := CommonCheck.pair previous tower
  register {name := dest,levelParams := [`u],type := bind start tt,value := bind start hh true}
  logInfo "The same classes, both coefficient cases and all their quantitative towers. All 22 arguments supplied from the 25 original domains."

run_cmd Elab.Command.liftCoreM <|
  package `BUFM.PositiveBG.all_from_common_graph `BUFM.PositiveBG.all_from_one_class
end PacketApplication



