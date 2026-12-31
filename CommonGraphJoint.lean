import NormalizedJoint
import CoreBatch10530
import CoreBatch10513





/-! # From the chosen common graphs to the joint theorem

There are two proof replacements. One supplies the finite-level
objects. The other uses only the positive traces in the passage to
the special fibre. Their statements are checked before either is used.
-/
open Lean HypothesisTransfer

namespace GraphApplication
set_option autoImplicit false
set_option maxHeartbeats 1700000000
set_option maxRecDepth 32768

def changed : Array (Name × Name) := #[
  (`BUFM.PositiveBG.torsion_from_normalized_support, `BUFM.PositiveBG.torsion_from_common_graph),
  (`BUFM.PositiveBG.away_from_normalized_support, `BUFM.PositiveBG.away_from_common_graph),
  (`BUFM.PositiveBG.separated_torsion_from_normalized_support, `BUFM.PositiveBG.separated_torsion_from_common_graph),
  (`BUFM.PositiveBG.separated_away_from_normalized_support, `BUFM.PositiveBG.separated_away_from_common_graph),
  (`BUFM.PositiveBG.chosen_from_normalized_support, `BUFM.PositiveBG.chosen_from_common_graph),
  (`BUFM.PositiveBG.separated_chosen_from_normalized_support, `BUFM.PositiveBG.separated_chosen_from_common_graph),
  (`BUFM.PositiveBG.universal_from_normalized_support, `BUFM.PositiveBG.universal_from_common_graph),
  (`BUFM.PositiveBG.all_from_normalized_support, `BUFM.PositiveBG.all_through_common_graph)]

def originalsForCheck : Array (Name × Name) := #[
  (`BUFM.Primes.Marking.Ambient.Projection.towers,
    `BUFM.Primes.Marking.Ambient.Projection.towers_on_graphs),
  (`BUFM.NormalizedProof.BUFM.PureTrace.BUFM.Primes.Marking.Ambient.Projection.finite_from_towers,
    `BUFM.Primes.Marking.Ambient.Projection.finite_from_exact_towers)]

/- Give both replacements the exact statement, including the old binders.
Each term is checked by Lean before the original comparison runs. -/
def changes : Array (Name × Name) :=
  originalsForCheck.map fun (a,b) ↦ (a,`BUFM.CheckedStatements.CommonGraphJoint ++ b)

run_cmd Elab.Command.liftCoreM do
  for (a,b) in originalsForCheck do
    let t ← ProofRouting.theoremAt (← getEnv) a
    ProofRouting.put {
      name := `BUFM.CheckedStatements.CommonGraphJoint ++ b, levelParams := t.levelParams, type := t.type,
      value := mkConst b (t.levelParams.map Level.param) }

def originalTypes : CoreM Unit := do
  let env ← getEnv
  for (a,b) in changes do
    let t ← theoremAt env a
    let u ← theoremAt env b
    unless t.type == u.type && t.levelParams == u.levelParams do
      throwError "statement changed at {a}"

def bindBoth (requested : Array (Name × Name)) : CoreM Unit := do
  originalTypes
  let env ← getEnv
  let dest := `BUFM.GraphProof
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
    unless rename[n]? == some m do throwError "missing route from {n} via both comparison arguments"
  logInfo m!"{requested.size} conclusions, {rename.size - changes.size} new proof terms."

open NumberedGenerator in
def package (origin dest : Name) : CoreM Unit := do
  let env ← getEnv
  let prev ← theoremAt env origin
  let (start,old) := expose prev.type `normalized
  let xs := start.map (·.x)
  unless xs.size == 25 do throwError "wrong initial context"
  let previous : Result := (old,mkAppN (NumberedGenerator.atU prev.name) xs)
  let mut cursor ← NumberedGenerator.select (← NumberedGenerator.select previous false) false
  cursor ← NumberedGenerator.select cursor false
  for _ in [:7] do cursor ← NumberedGenerator.select cursor true
  let supp ← NumberedGenerator.select cursor false
  unless supp.1.isAppOfArity `BUFM.CommonProof.FieldSupplements 27 do
    throwError "unexpected field list"
  let ys := supp.1.getAppArgs
  let bridge ← theoremAt env `BUFM.CommonProof.transfer
  let trace := stripFront (mkAppN (mkApp2 bridge.value Q K) ys)
  unless trace.getAppFn == K && trace.getAppNumArgs == 23 do throwError "wrong source system"
  let given := trace.getAppArgs
  let mut claims : Array Result := #[]
  let pieces := #[
    (`BUFM.Primes.Marking.Ambient.Projection.exact_towers,
      `BUFM.PositiveBG.all_levels_on_graphs),
    (`BUFM.Primes.Marking.Ambient.Projection.two_actions,
      `BUFM.PositiveBG.pair_of_limits),
    (`BUFM.Primes.Marking.Ambient.Projection.finite_along_sequences,
      `BUFM.PositiveBG.finite_with_moving_traces)]
  for (src,name) in pieces do
    let ((t,h),k,notes) ← NumberedGenerator.specializeLeaf env src given
    unless notes.size > 0 do throwError "incomplete arithmetic specialization at {src}"
    register {name, levelParams := [`u], type := bind start t, value := bind start h true}
    logInfo m!"Applied {name} to the same data. {notes} among {k} arguments."
    claims := claims.push (t,mkAppN (NumberedGenerator.atU name) xs)
  for src in #[`BUFM.Patch.FiniteHecke.fullAction,`BUFM.Diagonal.commonPolynomial_formula] do
    let proof ← theoremAt env src
    unless proof.levelParams == [`u] do throwError "universes at {src}"
    claims := claims.push (proof.type,NumberedGenerator.atU src)
  let (tt,hh) := CommonCheck.pair previous (CommonCheck.conjunction claims)
  register {name := dest, levelParams := [`u], type := bind start tt, value := bind start hh true}

run_cmd Elab.Command.liftCoreM <| bindBoth changed
run_cmd Elab.Command.liftCoreM <|
  package `BUFM.PositiveBG.all_through_common_graph `BUFM.PositiveBG.all_from_common_graph

end GraphApplication




