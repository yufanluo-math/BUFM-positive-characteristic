import AllDepthSpectral
import CoreBatch10695




/-! # The integral comparison for all auxiliary choices on the original inputs -/
open Lean HypothesisTransfer
namespace AuxiliaryWitness
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 430000000
set_option maxRecDepth 32768

open NumberedGenerator in
def applyIntegral : CoreM Unit := do
  let env ← getEnv
  let h ← theoremAt env `BUFM.PositiveBG.at_every_split_depth
  let (start,goal) := expose h.type `definite
  let xs := start.map (·.x)
  unless xs.size == 25 && goal.isAppOfArity `BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue.everySplitDepth 5 do
    throwError "expected the control statement on the same catalogue"
  let a := goal.getAppArgs
  let t := mkAppN (NumberedGenerator.atU `BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue.everySplitIntegral) a
  let pr := mkAppN (NumberedGenerator.atU h.name) xs
  let f := NumberedGenerator.atU `BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue.everySplitDepth.coherent
  let g := NumberedGenerator.atU `BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue.everySplitControl.integral
  let applyProof := fun f q ↦ mkAppN f #[a[0]!,a[3]!,a[1]!,a[4]!,a[2]!,q]
  let pf := applyProof g (applyProof f pr)
  register {name := `BUFM.PositiveBG.at_every_split_integral, levelParams := [`u], type := bind start t, value := bind start pf true}
  logInfo m!"All integral and ordinary flag comparisons on the same {start.size} arguments."

run_cmd Elab.Command.liftCoreM applyIntegral
end AuxiliaryWitness

