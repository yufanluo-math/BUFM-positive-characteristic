import NumberedProofs
import CoreBatch10929




/-! # Local cohomology in the joint proof

The fourth input has no Mayer–Vietoris field. Apply the proven
construction to this input before using the dependent transfer theorem.
The substitution is made throughout the other domains and the conclusion.
-/
open Lean HypothesisTransfer

namespace LocalSequenceApplication
set_option autoImplicit false
set_option maxHeartbeats 9500000

def targets : Array (Name × Name) := #[
  (`BUFM.PositiveBG.torsion_from_maximal_field, `BUFM.PositiveBG.torsion_from_local_sequence),
  (`BUFM.PositiveBG.away_from_maximal_field, `BUFM.PositiveBG.away_from_local_sequence),
  (`BUFM.PositiveBG.separated_torsion_from_maximal_field, `BUFM.PositiveBG.separated_torsion_from_local_sequence),
  (`BUFM.PositiveBG.separated_away_from_maximal_field, `BUFM.PositiveBG.separated_away_from_local_sequence),
  (`BUFM.PositiveBG.chosen_from_maximal_field, `BUFM.PositiveBG.chosen_from_local_sequence),
  (`BUFM.PositiveBG.separated_chosen_from_maximal_field, `BUFM.PositiveBG.separated_chosen_from_local_sequence),
  (`BUFM.PositiveBG.universal_from_maximal_field, `BUFM.PositiveBG.universal_from_local_sequence),
  (`BUFM.PositiveBG.all_from_numbered_proofs, `BUFM.PositiveBG.all_from_local_sequence)]

def apply (p q : Name) : CoreM Unit := do
  let env ← getEnv
  let prev ← theoremAt env p
  let (start,goal) := expose prev.type `atSequence
  unless prev.levelParams == [`u] && start.size == 25 do throwError "unexpected type at {p}"
  let xs := start.map (·.x)
  let d := xs[0]!
  let original := start[3]!
  unless original.d == mkApp (mkConst `BUFM.PositiveBG.Published.ResidueArithmetic [.param `u]) d do
    throwError "unexpected arithmetic input at {p}"
  let smaller := mkApp (mkConst `BUFM.PositiveBG.Published.SupportArithmetic [.param `u]) d
  let recovered := mkApp2 (mkConst `BUFM.PositiveBG.Published.SupportArithmetic.residue [.param `u])
    d original.x
  let replace := fun (t : Expr) ↦ (t.abstract #[original.x]).instantiate1 recovered
  let mut args := start.set! 3 { original with d := smaller }
  for i in [4:args.size] do
    let b := args[i]!
    args := args.set! i { b with d := replace b.d }
  let term := mkAppN (mkConst p [.param `u]) (xs.set! 3 recovered)
  register {name := q, levelParams := [`u], type := bind args (replace goal), value := bind args term true}

run_cmd Elab.Command.liftCoreM do
  for (p,q) in targets do
    apply p q
  logInfo "Applied the proved exact sequence to seven field theorems and the entire numbered conjunction."

end LocalSequenceApplication




