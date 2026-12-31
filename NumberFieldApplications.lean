import CurrentApplications
import UniformArithmetic




/-! # Deriving local arithmetic hypotheses from the shared data

The proof visits a branch only if it contains one of the selected leaves.
The names, positions, arities and heads are checked against the preceding
440 statements. Four lemmas had allowed general characteristic-zero fields.
Their number-field corollaries retain that extra structure explicitly.
-/
open Lean HypothesisTransfer
namespace FieldApplications

set_option maxRecDepth 16384
set_option maxHeartbeats 900000000
set_option synthInstance.maxHeartbeats 900000

structure Assignment where
  i : Nat
  original : Name
  k : Nat
  arity : Nat
  head : Name
  witness : Name
  addNumberField : Bool
  deriving Inhabited

def selected : Array Assignment := #[
  ⟨80, `BUFM.PositiveBG.PlaceRing.DirectArtin.FinitePairings.cochain, 4, 4,
    `BUFM.PositiveBG.PlaceRing.DirectArtin.FinitePairings, `BUFM.Uniform.traces, false⟩,
  ⟨82, `BUFM.PositiveBG.PlaceRing.DirectArtin.RingPairings.cochain, 4, 4,
    `BUFM.PositiveBG.PlaceRing.DirectArtin.RingPairings, `BUFM.Uniform.duality, false⟩,
  ⟨83, `BUFM.PositiveBG.PlaceRing.DirectArtin.RingPairings.separate, 4, 4,
    `BUFM.PositiveBG.PlaceRing.DirectArtin.RingPairings, `BUFM.Uniform.duality, false⟩,
  ⟨142, `BUFM.PositiveBG.SignedCyclotomic.dyadic_image, 21, 22,
    `BUFM.Primes.Chebotarev, `BUFM.Uniform.density, true⟩,
  ⟨145, `BUFM.PositiveBG.SinglePlace.BaseChange.LocalComparison.Common.FromGood.at_place_together, 13, 21,
    `BUFM.Primes.Chebotarev, `BUFM.Uniform.density, false⟩,
  ⟨156, `BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global.NormTheorem.subgroups, 4, 4,
    `BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global.NormTheorem, `BUFM.Uniform.norms, false⟩,
  ⟨282, `BUFM.Primes.Catalogue.CompactSecond.FiniteRing.EachRing.middle, 6, 6,
    `BUFM.Primes.Catalogue.CompactSecond.FiniteRing.EachRing, `BUFM.Uniform.compact, false⟩,
  ⟨295, `BUFM.Primes.Catalogue.CompactSecond.Infinite.Separate.middle, 6, 6,
    `BUFM.Primes.Catalogue.CompactSecond.Infinite.Separate, `BUFM.Uniform.separate, false⟩,
  ⟨308, `BUFM.Primes.Marking.Ambient.Projection.DiscretePlaces.System.isomorphic, 35, 36,
    `BUFM.Primes.Chebotarev, `BUFM.Uniform.density, false⟩,
  ⟨309, `BUFM.Primes.Marking.Ambient.Projection.DiscreteSource.avoid_simultaneously, 35, 37,
    `BUFM.Primes.Chebotarev, `BUFM.Uniform.density, false⟩,
  ⟨310, `BUFM.Primes.Marking.Ambient.Projection.DiscreteSource.compare_away, 41, 51,
    `BUFM.Primes.Chebotarev, `BUFM.Uniform.density, false⟩,
  ⟨311, `BUFM.Primes.Marking.Ambient.Projection.DiscreteSource.compare_primary, 41, 60,
    `BUFM.Primes.Chebotarev, `BUFM.Uniform.density, false⟩,
  ⟨324, `BUFM.Primes.Marking.Ambient.Projection.RealizedPacket.global_comparison, 36, 39,
    `BUFM.Primes.Chebotarev, `BUFM.Uniform.density, true⟩,
  ⟨325, `BUFM.Primes.Marking.Ambient.Projection.RealizedPacket.surviving, 36, 39,
    `BUFM.Primes.Chebotarev, `BUFM.Uniform.density, true⟩,
  ⟨326, `BUFM.Primes.Marking.Ambient.Projection.TestPoint.through, 23, 76,
    `BUFM.Primes.ClassicalPrimes, `BUFM.Uniform.places, false⟩,
  ⟨327, `BUFM.Primes.Marking.Ambient.Projection.every_label, 22, 48,
    `BUFM.Primes.ClassicalPrimes, `BUFM.Uniform.places, false⟩,
  ⟨328, `BUFM.Primes.Marking.Ambient.Projection.surviving_semisimplification, 29, 32,
    `BUFM.Primes.Chebotarev, `BUFM.Uniform.density, true⟩,
  ⟨400, `BUFM.SectionNine.finite_stable_fibre, 81, 91,
    `BUFM.Curves.Normalize, `BUFM.Uniform.normalization, false⟩,
  ⟨402, `BUFM.SectionTen.involutive_dimension_bound, 82, 95,
    `BUFM.Curves.Normalize, `BUFM.Uniform.normalization, false⟩,
  ⟨427, `BUFM.TameGeometry.JordanLabel.labelled_components_at_every_extension, 21, 25,
    `BUFM.TameGeometry.OldInputs, `BUFM.Uniform.components, false⟩,
  ⟨436, `BUFM.TameGeometry.MatrixTheorem.FixedResidue.UnitType.Theorem.separate, 3, 3,
    `BUFM.TameGeometry.MatrixTheorem.FixedResidue.UnitType.Theorem, `BUFM.Uniform.localTypes, false⟩
]

def atLevel (n : Name) := mkConst n [Level.param `u]

def instanceFor (r : Assignment) (ys : Array Expr) (args : Array Arg) :
    CoreM (Expr × Option Arg) := do
  let dropped := args[r.k - 1]!
  let h := dropped.d.consumeMData
  unless h.isAppOf r.head do throwError "Unexpected head in {r.original}: {h.getAppFn}"
  let fields := h.getAppArgs
  let A := mkAppN (atLevel `BUFM.StageTransfer.input6) ys
  let E := mkAppN (atLevel `BUFM.StageTransfer.input32) ys
  let P := mkAppN (atLevel `BUFM.StageTransfer.arg103_1) ys
  let N := mkAppN (atLevel `BUFM.StageTransfer.arg103_12) ys
  let mk := mkAppN (atLevel r.witness)
  if r.witness == `BUFM.Uniform.density then
    unless fields.size == 2 do throwError "Chebotarev arity in {r.original}"
    let fieldType := mkAppN (atLevel `NumberField) fields
    let prev := (args.extract 0 (r.k-1)).find? fun x =>
      x.d.isAppOf `NumberField && x.d.getAppArgs[0]? == some fields[0]!
    if r.addNumberField then
      if prev.isSome then throwError "Duplicate number field in {r.original}"
      let x := mkFVar ⟨`baseNumberField⟩
      return (mk (#[A] ++ fields ++ #[x]), some ⟨x,`numberField,.instImplicit,fieldType⟩)
    let some f := prev | throwError "Number field not found in {r.original}"
    return (mk (#[A] ++ fields ++ #[f.x]),none)
  if r.addNumberField then throwError "Unexpected number-field request"
  if #[`BUFM.Uniform.places,`BUFM.Uniform.normalization,`BUFM.Uniform.components].contains r.witness then
    return (mk (#[A] ++ fields),none)
  if #[`BUFM.Uniform.compact,`BUFM.Uniform.separate].contains r.witness then
    return (mk (#[E,P,N] ++ fields),none)
  unless #[`BUFM.Uniform.norms,`BUFM.Uniform.duality,`BUFM.Uniform.traces,
           `BUFM.Uniform.localTypes].contains r.witness do throwError "Unknown witness"
  let base := if r.witness == `BUFM.Uniform.norms then ys[7]! else E
  return (mk (#[base,P,N] ++ fields.extract 1 fields.size),none)

def atLeaf (r : Assignment) (ys : Array Expr) (t proof : Expr) : CoreM (Expr × Expr) := do
  let (orig,_,_,arity,item) := CommonCheck.table[r.i-1]!
  let (args,goal) := expose t `inLeaf
  unless orig == r.original && args.size == arity && arity == r.arity &&
      r.k > 0 && r.k <= arity do throwError "Unexpected position {r.i}"
  let drop := args[r.k-1]!
  let (value,extra) ← instanceFor r ys args
  let plug := fun e : Expr => (e.abstract #[drop.x]).instantiate1 value
  let mut keep : Array Arg := #[]
  for a in args do
    if a.x == drop.x then
      if let some f := extra then keep := keep.push f
    else
      keep := keep.push {a with d := plug a.d}
  let vs := args.map (fun a => if a.x == drop.x then value else a.x)
  let target := bind keep (plug goal)
  let result := bind keep (mkAppN proof vs) true
  let wanted := if r.addNumberField then arity else arity-1
  unless (columns target).size == wanted do throwError "Incorrect resulting arity in {orig}"
  logInfo m!"Applied {r.i} [{item}] {orig} slot {r.k} via {r.witness} from {arity} to {wanted}"
  return (target,result)

partial def visit (ys : Array Expr) (t proof : Expr) (off len : Nat) :
    CoreM (Expr × Expr) := do
  let some r := selected.find? (fun x => off <= x.i && x.i < off + len) | return (t,proof)
  if len == 1 then return ← atLeaf r ys t proof
  unless t.isAppOfArity `And 2 do throwError "Unexpected node at {off}, length {len}"
  let a := t.getAppArgs
  let sub := fun n => mkApp3 (mkConst n) a[0]! a[1]! proof
  let cut := len/2
  let l ← visit ys a[0]! (sub `And.left) off cut
  let r ← visit ys a[1]! (sub `And.right) (off + cut) (len - cut)
  return CommonCheck.pair l r

def go : CoreM Unit := do
  let env ← getEnv
  let first ← theoremAt env CommonCheck.initial
  let (start,_) := expose first.type `source
  let xs := start.map (·.x)
  let bridge ← theoremAt env `BUFM.CommonProof.transfer
  let body := stripFront (mkAppN (mkApp2 bridge.value Q K) xs)
  unless body.getAppFn == K && body.getAppNumArgs == 23 && xs.size == 27 do
    throwError "wrong continuation"
  let mut last := 0
  for r in selected do
    unless last < r.i && r.i <= CommonCheck.table.size do throwError "Bad index {r.i}"
    last := r.i
  unless CommonCheck.table.size == 440 && selected.size == 21 &&
      (selected.filter (·.addNumberField)).size == 4 do throwError "Wrong index totals"
  let key := `BUFM.CommonProof.Supplements
  let some (.defnInfo c) := env.find? key | throwError "Missing old supplements"
  let out := (mkAppN c.value xs).headBeta
  let old := mkAppN (atLevel key) xs
  let z := mkFVar ⟨`allPrevious⟩
  let (ty,pr) ← visit body.getAppArgs out z 1 CommonCheck.table.size
  let propName := `BUFM.CommonProof.FieldSupplements
  if ← CommonCheck.storeTerm propName (bind start (mkSort .zero)) (bind start ty true) then
    throwError "Expected a proposition family"
  let t := mkAppN (atLevel propName) xs
  register { name := `BUFM.CommonProof.onNumberFields, levelParams := [`u],
             type := bind start (mkForall `earlier .default old t),
             value := bind start (mkLambda `earlier .default old (pr.abstract #[z])) true}
  logInfo "440 statements retained. 21 arithmetic positions supplied, 4 new number-field instances."

run_cmd Elab.Command.liftCoreM go
end FieldApplications
