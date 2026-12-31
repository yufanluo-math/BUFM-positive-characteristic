import CoreBatch10017
import RowRegrouping
import CoreBatch00464
import CoreBatch10015
import CoreBatch00610
import CoreBatch00639


-- BlockReassociation
section





/-! # Intertwining the refined tensor representation and the normalized block actions -/

noncomputable section
namespace BUFM.Jacquet.Parabolic.Blocks.Nested
open Matrix Module Control
open scoped Classical TensorProduct Multiplicative
universe u
set_option maxHeartbeats 4900000
set_option synthInstance.maxHeartbeats 480000
set_option linter.unusedSectionVars false
variable {I : Type u} [LinearOrder I] [Fintype I] {J : I → Type u}
    [∀ i, LinearOrder (J i)] [∀ i, Fintype (J i)]
variable {ι : Type u} [LinearOrder ι] [Fintype ι]
    {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]
    {A : ∀ i, J i → Type u} [∀ i j, LinearOrder (A i j)] [∀ i j, Fintype (A i j)]
    (d : Blocks ι D) (b : ∀ i, Blocks (D i) (A i))
    (P : Panel.Place.{u})
    (v : P.Valuation) {F : Type u} [Field F] (μ : Multiplicative ℤ →* Fˣ)
    (C : ∀ i j, CompactModule F (P.hyp (A i j)))
    (r : ∀ i j, GL (A i j) P.F →* Module.End F (C i j).space)
abbrev inducedRows (i : I) :=
  (b i).tensor (P:=P) (C i) (r i) ((b i).normalize P v 0) μ

abbrev inducedFlat :=
  (refineBlocks d b).tensor (P:=P) (fun t ↦ C t.1 t.2) (fun t ↦ r t.1 t.2)
    ((refineBlocks d b).normalize P v 0) μ

abbrev collect :=
  Iterated.regroup F (fun t : Σ i, J i ↦ (C t.1 t.2).space)

variable [∀ i j, Nonempty (A i j)]

theorem regroup_action (p : d.group P) (q : (refineBlocks d b).group P)
    (s : ∀ i, (b i).group P)
    (h : p.val * changeMatrix d b P = changeMatrix d b P * q.val)
    (hs : ∀ i, d.project P i p = (s i).val)
    (x : ⨂[F] t : (Σₗ i, J i), (C t.1 t.2).space) :
    collect P C (inducedFlat d b P v μ C r q x) =
      (μ (d.normalize P v 0 p)).val •
        PiTensorProduct.map (fun i ↦ inducedRows b P v μ C r i (s i)) (collect P C x) := by
  let z := fun t : Σ i, J i ↦ r t.1 t.2 ((refineBlocks d b).project P t q)
  let t := fun i j ↦ r i j ((b i).project P j (s i))
  let u := fun i ↦ (μ ((b i).normalize P v 0 (s i))).val
  change collect P C ((μ ((refineBlocks d b).normalize P v 0 q)).val •
    PiTensorProduct.map z x) =
    _ • PiTensorProduct.map (fun i ↦ u i • PiTensorProduct.map (t i)) (collect P C x)
  have hz : (fun i ↦ PiTensorProduct.map (fun j ↦ z ⟨i,j⟩)) =
      fun i ↦ PiTensorProduct.map (t i) := by
    funext i
    apply congrArg PiTensorProduct.map
    funext j
    exact congrArg (r i j) (projects d b P s h hs i j)
  rw [map_smul,scale d b P v μ p q s h hs,MulAction.mul_smul,scalar_maps]
  unfold collect
  rw [Iterated.regroup_acts,hz]

end BUFM.Jacquet.Parabolic.Blocks.Nested
end

end


-- TwoParabolicLevels
section





/-! # The transitivity isomorphism for normalized general linear induction -/

noncomputable section
namespace BUFM.Jacquet.Parabolic.Blocks.Nested
open Matrix Module Control
open scoped Classical TensorProduct Multiplicative
universe u
set_option maxHeartbeats 4900000
set_option synthInstance.maxHeartbeats 480000
set_option linter.unusedSectionVars false
variable {I : Type u} [LinearOrder I] [Fintype I] {J : I → Type u}
    [∀ i, LinearOrder (J i)] [∀ i, Fintype (J i)]
variable {ι : Type u} [LinearOrder ι] [Fintype ι]
    {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]
    {A : ∀ i, J i → Type u} [∀ i j, LinearOrder (A i j)] [∀ i j, Fintype (A i j)]
    (d : Blocks ι D) (b : ∀ i, Blocks (D i) (A i))
    (P : Panel.Place.{u})
    (v : P.Valuation) {F : Type u} [Field F] (μ : Multiplicative ℤ →* Fˣ)
    (C : ∀ i j, CompactModule F (P.hyp (A i j)))
    (r : ∀ i j, GL (A i j) P.F →* Module.End F (C i j).space)
open Iterated
variable (T : PositiveBG.PlaceRing.PanelTopology P)

def twoLevel :=
  letI := T.top
  letI := T.ring
  let M := inducedRows b P v μ C r
  d.tensor (P:=P)
    (fun i ↦ ⟨smoothVectors (M i), (translate (M i)).comp (P.hyp (D i)).subtype⟩)
    (fun i ↦ translate (M i)) (d.normalize P v 0) μ

variable [∀ i j, Nonempty (A i j)]

def tower :
    letI := T.top
    letI := T.ring
    Tower (inducedRows b P v μ C r) (twoLevel d b P v μ C r T)
      (inducedFlat d b P v μ C r) := by
  letI := T.top
  letI := T.ring
  exact {
    sectionMap := d.put P
    cont := d.put_cont P
    proj := tuple d P
    right := tuple_put d P
    χ := μ.comp (d.normalize P v 0)
    locally := normalized_locally d P v T μ
    compact := fun i ↦ compact (b i) P v T
    change := changeMatrix d b P
    same := towards d b P
    back := backwards d b P
    regroup := collect P C
    small := fun p q s h hs ↦ regroup_action d b P v μ C r p q s h (fun i ↦ congrFun hs i)
    large := fun p x ↦ rfl }

end BUFM.Jacquet.Parabolic.Blocks.Nested
end

end
