import CoreBatch00650
import CoreBatch10193
import CoreBatch00256





/-! # The compact subgroup in the ordered integral coordinates -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.Reflection.Hyperbolic
open Matrix HalfCuts
open scoped Classical
universe u v
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 430000
set_option linter.unusedSectionVars false
variable {n c N : ℕ}
attribute [local instance 4000] coordinateOrder
open BUFM.Control Panel PlaceRing
variable {P : Panel.Place.{u}} {ι : Type u} [Fintype ι] [LinearOrder ι]
    (d : P.Valuation) (τ : P.F ≃+* P.F) (B : GL ι P.F) (e : Fin N ≃ ι)

namespace Coordinates

abbrev lattice (P : Panel.Place.{u}) (τ : P.F ≃+* P.F)
    (ι : Type u) [Fintype ι] [LinearOrder ι] :=
  (P.hyp ι).comap (Hermitian.subgroup τ ι).subtype

def image : Hermitian.subgroup τ ι →* Matrix (Fin N) (Fin N) P.F :=
  letI := d.absolute.toNormedField
  action B e τ

theorem image_entry (g : Hermitian.subgroup τ ι) (i j : Fin N) :
    image d τ B e g i j = (B.inv*g.val.val*B.val) (e i) (e j) := rfl

theorem integral_image (g : Hermitian.subgroup τ ι) :
    letI := d.absolute.toNormedField
    HalfCuts.integral (image d τ B e g) ↔ Isobaric.Chamber.integral P (B⁻¹*g.val*B) := by
  constructor
  · intro h i j
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    exact (d.unit_ball _).mp (h i j)
  intro h i j
  exact (d.unit_ball _).mpr (h _ _)

theorem conjugate_mem (g : Hermitian.subgroup τ ι) (hb : B ∈ P.hyp ι) :
    g ∈ lattice P τ ι ↔ B⁻¹*g.val*B ∈ P.hyp ι := by
  constructor
  · exact fun h ↦ (P.hyp ι).mul_mem ((P.hyp ι).mul_mem ((P.hyp ι).inv_mem hb) h) hb
  intro h
  have hi := (P.hyp ι).mul_mem ((P.hyp ι).mul_mem hb h) ((P.hyp ι).inv_mem hb)
  rw [← mul_assoc B,← mul_assoc,mul_inv_cancel,one_mul,mul_inv_cancel_right] at hi
  exact hi

theorem compact (hb : B ∈ P.hyp ι) (g : Hermitian.subgroup τ ι) :
    letI := d.absolute.toNormedField
    g ∈ lattice P τ ι ↔ HalfCuts.integral (image d τ B e g) ∧
      HalfCuts.integral (image d τ B e (g⁻¹)) := by
  rw [conjugate_mem τ B g hb,Isobaric.Chamber.hyp_iff,integral_image,integral_image]
  rw [_root_.mul_inv_rev,_root_.mul_inv_rev,inv_inv,Subgroup.coe_inv]
  simp only [mul_assoc]

theorem old_coordinate (D : PanelTopology P) (i j : ι) :
    letI := D.top
    letI := D.ring
    Continuous (fun g : Hermitian.subgroup τ ι ↦ (B.inv*g.val.val*B.val) i j) := by
  letI := D.top
  letI := D.ring
  have hg : Continuous (fun g : Hermitian.subgroup τ ι ↦ g.val.val) :=
    Units.continuous_val.comp continuous_subtype_val
  exact ((continuous_const.mul hg).mul continuous_const).matrix_elem i j

def normTopology : TopologicalSpace P.F :=
  letI := d.absolute.toNormedField
  inferInstance

theorem continuous_image (D : PanelTopology P) :
    letI := D.top
    letI := D.ring
    letI : TopologicalSpace (Hermitian.subgroup τ ι) := inferInstance
    letI := normTopology d
    Continuous (image d τ B e) := by
  letI := D.top
  letI := D.ring
  letI : TopologicalSpace (Hermitian.subgroup τ ι) := inferInstance
  letI := normTopology d
  apply continuous_matrix
  intro i j
  exact d.continuous_coordinates D (old_coordinate τ B D (e i) (e j))

end Coordinates

end BUFM.PositiveBG.SignedSatake.Reflection.Hyperbolic
end
