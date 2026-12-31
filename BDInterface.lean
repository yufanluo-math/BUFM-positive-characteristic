import RebuildArithmetic
import CoreBatch10549




/-! # A checked replacement of the five structural group interfaces

The entire set of claims needed downstream comes from Direct.frames.
We compare each replacement with the original statement after the change
of interface. The compiler checks each new proof in dependency order.
-/
open Lean RebuildArithmetic
namespace FrameRoute
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000000

def pairs : Array (Name × Name) := #[
  (`BUFM.SingleBlock.Components.StructuralTheorems, `BUFM.SingleBlock.Direct.FrameFacts),
  (`BUFM.SingleBlock.Components.BorelStructure, `BUFM.SingleBlock.Direct.FrameFacts),
  (`BUFM.SingleBlock.Components.GeometricLaws, `BUFM.SingleBlock.Direct.FrameFacts),
  (`BUFM.SingleBlock.BorelLaws, `BUFM.SingleBlock.Direct.FrameFacts),
  (`BUFM.SingleBlock.LinearGroups, `BUFM.SingleBlock.Direct.FrameFacts),
  (`BUFM.SingleBlock.Components.StructuralTheorems.borel, `BUFM.SingleBlock.Direct.FrameFacts.keep),
  (`BUFM.SingleBlock.Components.BorelStructure.complete, `BUFM.SingleBlock.Direct.FrameFacts.keep),
  (`BUFM.SingleBlock.Components.GeometricLaws.laws, `BUFM.SingleBlock.Direct.FrameFacts.keep),
  (`BUFM.PositiveBG.groups_of_borel, `BUFM.SingleBlock.Direct.FrameFacts.keep),
  (`BUFM.SingleBlock.flag_component, `BUFM.SingleBlock.Direct.regular_frame),
  (`BUFM.SingleBlock.on_component, `BUFM.SingleBlock.Direct.regular_power),
  (`BUFM.SingleBlock.open_kernel_cosets, `BUFM.SingleBlock.Direct.open_kernel_cosets),
  (`BUFM.SingleBlock.common_block_flag, `BUFM.SingleBlock.Direct.common_block_flag),
  (`BUFM.SingleBlock.single_monodromy_cosets, `BUFM.SingleBlock.Direct.single_monodromy_cosets)]

def initial : Refs := pairs.foldl (init:={}) (fun m p ↦ m.insert p.1 p.2)

def checkHeads : CoreM Unit := do
  let e ← getEnv
  for (a,b) in pairs do
    let d ← getOld e a
    let c ← getOld e b
    let expected := translate initial d.type
    unless c.levelParams.length == d.levelParams.length do
      throwError "Universe mismatch {a} {d.levelParams} vs {c.levelParams}"
    if c.isTheorem then
      let name := `FrameRoute.Homologous ++ a
      let v : TheoremVal :=
        { name := name, levelParams := d.levelParams, type := expected, value := mkConst b (d.levelParams.map Level.param), all := [name] }
      addDecl (.thmDecl v)
    else
      unless c.type == expected do throwError "interface type mismatch {a}"
  logInfo m!"All {pairs.size} interfaces match."

run_cmd Lean.Elab.Command.liftCoreM checkHeads

def prefixName (n : Name) := `BUFM.SingleBlock.Replaced ++ n

def generate (items : String) : CoreM Unit := do
  let env ← getEnv
  let mut names := initial
  for s in items.splitOn "\n" do
    if s.trim.isEmpty then continue
    let n := readName s.trim
    let .thmInfo v ← getOld env n | throwError "not a theorem {n}"
    let name := prefixName n
    let type := translate names v.type
    let value := translate names v.value
    let d := Declaration.thmDecl {v with name, type, value, all := [name]}
    if d.hasSorry then throwError "incomplete term at {n}"
    try
      addDecl d
    catch err =>
      throwError "while submitting {n}: {err.toMessageData}"
    names := names.insert n name

def preceding : String := "BUFM.SingleBlock.flag_coset
BUFM.SingleBlock.regular_coset
BUFM.SingleBlock.single_block_extension
BUFM.SingleBlock.FreePair.hit
BUFM.SingleBlock.Pair.open_hit
BUFM.Polar.dense_positive
BUFM.SingleBlock.Pair.hit
BUFM.Polar.Presentation.distinct_near
BUFM.SingleBlock.Pair.dense
BUFM.Polar.Presentation.open_dense
BUFM.SingleBlock.dense_ground
BUFM.Primes.Marking.DominantChart.dense
BUFM.Primes.Marking.FullSystem.regions
BUFM.Primes.Marking.FullSystem.select
BUFM.Primes.Marking.FullSystem.enlarge"

run_cmd Lean.Elab.Command.liftCoreM <| generate preceding

def renamings := pairs ++ ((preceding.splitOn "\n").toArray.map fun s ↦
  let n := readName s
  (n,prefixName n))

end FrameRoute
