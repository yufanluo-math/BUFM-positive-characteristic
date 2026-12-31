import QuantifiersJoint
import CoreBatch10535




/-! # Retaining ordinary control before using the finite definite levels
The substitutions preserve all eight preceding types.
-/
open Lean HypothesisTransfer

namespace CongruenceApplication
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1700000000
set_option maxRecDepth 32768

def changed : Array (Name × Name) := #[
  (`BUFM.PositiveBG.torsion_from_quantifiers, `BUFM.PositiveBG.torsion_from_all_depths),
  (`BUFM.PositiveBG.away_from_quantifiers, `BUFM.PositiveBG.away_from_all_depths),
  (`BUFM.PositiveBG.separated_torsion_from_quantifiers, `BUFM.PositiveBG.separated_torsion_from_all_depths),
  (`BUFM.PositiveBG.separated_away_from_quantifiers, `BUFM.PositiveBG.separated_away_from_all_depths),
  (`BUFM.PositiveBG.chosen_from_quantifiers, `BUFM.PositiveBG.chosen_from_all_depths),
  (`BUFM.PositiveBG.separated_chosen_from_quantifiers, `BUFM.PositiveBG.separated_chosen_from_all_depths),
  (`BUFM.PositiveBG.universal_from_quantifiers, `BUFM.PositiveBG.universal_from_all_depths),
  (`BUFM.PositiveBG.all_from_quantifiers, `BUFM.PositiveBG.all_through_all_depths)]

def changes : Array (Name × Name) := #[
  (`BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue.adeles.levels,
   `BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue.adeles.levels_via_control)]

def originalTypes : CoreM Unit := do
  let env ← getEnv
  for (a,b) in changes do
    let t ← theoremAt env a
    let u ← theoremAt env b
    unless t.type == u.type && t.levelParams == u.levelParams do
      throwError "statement changed at {a}"

def bindCongruences (requested : Array (Name × Name)) : CoreM Unit := do
  originalTypes
  let env ← getEnv
  let dest := `BUFM.CongruenceProof
  let mut rename : Std.HashMap Name Name := {}
  for (a,b) in changes do rename := rename.insert a b
  let order ← ProofRouting.postorder env (requested.map Prod.fst)
  for n in order do
    if rename.contains n then continue
    let a ← theoremAt env n
    unless a.value.getUsedConstants.any rename.contains do continue
    if a.type.getUsedConstants.any rename.contains then
      throwError "unexpected occurrence in the statement of {n}"
    let g := rename
    let val := a.value.replace fun
      | .const k us => (g[k]?).map fun j => mkConst j us
      | _ => none
    let name := ((requested.find? (fun p => p.1 == n)).map Prod.snd).getD (dest ++ n)
    ProofRouting.put { name, type := a.type, value := val, levelParams := a.levelParams }
    rename := rename.insert n name
  for (n,m) in requested do
    unless rename[n]? == some m do throwError "missing route from {n} via ordinary control at all congruence depths"
  logInfo m!"{requested.size} conclusions, {rename.size - changes.size} new proof terms."


run_cmd Elab.Command.liftCoreM <| bindCongruences changed

end CongruenceApplication





