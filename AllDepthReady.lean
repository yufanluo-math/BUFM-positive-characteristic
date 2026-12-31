import AllDepthTerms
import CoreBatch10551




/-! # Local comparison for every marked definite space -/
open Lean HypothesisTransfer
namespace CongruenceWitness
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 430000000
set_option maxRecDepth 32768

open NumberedGenerator in
def withComparison : CoreM Unit := do
  let env ← getEnv
  let h ← theoremAt env `BUFM.PositiveBG.control_at_every_marking
  let (start,goal) := expose h.type `definite
  let xs := start.map (·.x)
  unless xs.size == 25 && goal.isAppOfArity `BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue.controlAtEveryMarking 3 do
    throwError "expected the control statement on the same catalogue"
  let a := goal.getAppArgs
  let t := mkAppN (NumberedGenerator.atU `BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue.readyAtEveryMarking) a
  let pr := mkAppN (NumberedGenerator.atU h.name) xs
  let pf := mkApp4 (NumberedGenerator.atU `BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue.controlAtEveryMarking.ready)
    a[0]! a[2]! a[1]! pr
  register {name := `BUFM.PositiveBG.ready_at_every_marking, levelParams := [`u], type := bind start t, value := bind start pf true}
  logInfo m!"Local comparisons and all markings on the same {start.size} arguments."

run_cmd Elab.Command.liftCoreM withComparison
end CongruenceWitness

