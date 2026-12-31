import OneClassJoint
import CoreBatch10515




/-! # Two global paths in the two motions of the finite-image argument

The two statements are unchanged. We replace both proofs and rebuild
their consumers, checking all seven field conclusions over the same
ordered list of inputs. The two quantified path theorems are also
retained in full in the final conjunction.
-/
open Lean HypothesisTransfer

namespace DiskApplication
set_option autoImplicit false
set_option maxHeartbeats 1700000000
set_option maxRecDepth 32768

def changed : Array (Name × Name) := #[
  (`BUFM.PositiveBG.torsion_from_common_graph, `BUFM.PositiveBG.torsion_from_disk_lift),
  (`BUFM.PositiveBG.away_from_common_graph, `BUFM.PositiveBG.away_from_disk_lift),
  (`BUFM.PositiveBG.separated_torsion_from_common_graph, `BUFM.PositiveBG.separated_torsion_from_disk_lift),
  (`BUFM.PositiveBG.separated_away_from_common_graph, `BUFM.PositiveBG.separated_away_from_disk_lift),
  (`BUFM.PositiveBG.chosen_from_common_graph, `BUFM.PositiveBG.chosen_from_disk_lift),
  (`BUFM.PositiveBG.separated_chosen_from_common_graph, `BUFM.PositiveBG.separated_chosen_from_disk_lift),
  (`BUFM.PositiveBG.universal_from_common_graph, `BUFM.PositiveBG.universal_from_disk_lift),
  (`BUFM.PositiveBG.all_from_one_class, `BUFM.PositiveBG.all_through_disk_lift)]

def originalsForCheck : Array (Name × Name) := #[
  (`BUFM.Polar.Tower.direct_route, `BUFM.Polar.Tower.direct_route_on_disks),
  (`BUFM.Polar.Tower.route, `BUFM.Polar.Tower.route_on_disks)]

/- Give both replacements the exact statement, including the old binders.
Each term is checked by Lean before the original comparison runs. -/
def changes : Array (Name × Name) :=
  originalsForCheck.map fun (a,b) ↦ (a,`BUFM.CheckedStatements.DiskLiftJoint ++ b)

run_cmd Elab.Command.liftCoreM do
  for (a,b) in originalsForCheck do
    let t ← ProofRouting.theoremAt (← getEnv) a
    ProofRouting.put {
      name := `BUFM.CheckedStatements.DiskLiftJoint ++ b, levelParams := t.levelParams, type := t.type,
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
  let dest := `BUFM.DiskProof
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
  let mut claims : Array Result := #[]
  for src in #[`BUFM.Polar.Presentation.global_path, `BUFM.Polar.Presentation.consecutive_paths] do
    let proof ← theoremAt env src
    unless proof.levelParams == [`u] do throwError "universes at {src}"
    claims := claims.push (proof.type,NumberedGenerator.atU src)
  let (tt,hh) := CommonCheck.pair previous (CommonCheck.conjunction claims)
  register {name := dest, levelParams := [`u], type := bind start tt, value := bind start hh true}


run_cmd Elab.Command.liftCoreM <| bindBoth changed
run_cmd Elab.Command.liftCoreM <|
  package `BUFM.PositiveBG.all_through_disk_lift `BUFM.PositiveBG.all_from_disk_lift

end DiskApplication



