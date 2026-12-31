import MaximalFieldJoint
import NumberFieldApplications




/-! # The joint theorem with the arithmetic specializations
The two final conjuncts are the new field corollaries and the complete
preceding joint theorem. The latter retains all the older, more general
lemmas and all the local applications. -/

open Lean HypothesisTransfer
namespace FieldApplications

set_option maxRecDepth 16384
set_option maxHeartbeats 900000000
set_option synthInstance.maxHeartbeats 900000

def fieldTheorems : Array Name := #[
  `BUFM.PositiveBG.torsion_from_maximal_field,
  `BUFM.PositiveBG.away_from_maximal_field,
  `BUFM.PositiveBG.separated_torsion_from_maximal_field,
  `BUFM.PositiveBG.separated_away_from_maximal_field,
  `BUFM.PositiveBG.chosen_from_maximal_field,
  `BUFM.PositiveBG.separated_chosen_from_maximal_field,
  `BUFM.PositiveBG.universal_from_maximal_field
]

def withApplications : CoreM Unit := do
  let env ← getEnv
  let first ← theoremAt env `BUFM.PositiveBG.away_from_maximal_field
  let (start,_) := expose first.type `joint
  let xs := start.map (·.x)
  unless xs.size == 25 do throwError "The field result must have 25 arguments"
  let base ← theoremAt env `BUFM.PositiveBG.all_from_prime_torsion
  let old ← CommonCheck.applyInputs base.type xs
  let prev := mkAppN (atLevel base.name) xs
  let mut g := stripFront old
  let mut h := prev
  -- W ∧ (FullResults ∧ FullWittCorollary ∧ Supplements) ∧ LocalApplications
  for right in #[true,false,true,true] do
    unless g.isAppOfArity `And 2 do throwError "Expected a conjunction"
    let matched := g.getAppArgs
    let proj := if right then `And.right else `And.left
    h := mkApp3 (mkConst proj) matched[0]! matched[1]! h
    g := if right then matched[1]! else matched[0]!
  unless g.isAppOfArity `BUFM.CommonProof.Supplements 27 do
    throwError "Unexpected target after projecting the earlier statement"
  let xa := g.getAppArgs
  let newGoal := mkAppN (atLevel `BUFM.CommonProof.FieldSupplements) xa
  let newProof := mkApp (mkAppN (atLevel `BUFM.CommonProof.onNumberFields) xa) h
  let mut out := CommonCheck.pair (newGoal,newProof) (old,prev)
  for name in fieldTheorems.reverse do
    let a ← theoremAt env name
    unless (columns a.type).size == start.size do throwError "Unexpected arity at {name}"
    out := CommonCheck.pair (← CommonCheck.applyInputs a.type xs,mkAppN (atLevel name) xs) out
  register { name := `BUFM.PositiveBG.all_from_number_fields, levelParams := [`u],
             type := bind start out.1, value := bind start out.2 true }
  logInfo "Joint statement checked with 25 inputs, 7 field results, field corollaries and the previous conjunction."

run_cmd Elab.Command.liftCoreM withApplications
end FieldApplications


