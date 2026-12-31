import PencilCurveOrder
import BUFM.FrobeniusPlace

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof.Fox.Plane
open Polynomial AdjoinRoot Function Module
open scoped Classical nonZeroDivisors
universe u v w
variable {k : Type u} [Field k] {R : Type u} [CommRing R] {S : Type v} [CommRing S]
    {m n : ℕ}
open NumberField BUFM.Primes
open scoped NumberField
variable {L : Type u} [Field L] [NumberField L] (z : Frobenius L)
    {D : Type u} [Field D] [NumberField D] [Algebra L D]
    [Algebra D (AlgebraicClosure L)] [IsScalarTower L D (AlgebraicClosure L)]

def geo : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L := z.φ⁻¹
def res : (𝓞 (AlgebraicClosure L)) →+* (𝓞 (AlgebraicClosure L)) ⧸ z.w :=
  Ideal.Quotient.mk z.w

theorem over (a : 𝓞 L) : res z (algebraMap (𝓞 L) (𝓞 (AlgebraicClosure L)) a) = 0 ↔ a ∈ z.v.val := by
  rw [res,Ideal.Quotient.eq_zero_iff_mem,z.frob.1.2]
  exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨b,hb,e⟩ =>
    (show b = algebraMap (𝓞 L) (𝓞 (AlgebraicClosure L)) a from Subtype.ext e) ▸ hb⟩

def above (D : Type u) [Field D] [Algebra D (AlgebraicClosure L)] :
    Ideal (𝓞 D) := Ideal.comap (algebraMap (𝓞 D) (𝓞 (AlgebraicClosure L))) z.w

theorem above_iff (a : 𝓞 D) :
    a ∈ above z D ↔ res z (algebraMap (𝓞 D) (𝓞 (AlgebraicClosure L)) a) = 0 :=
  (Ideal.Quotient.eq_zero_iff_mem (I:=z.w) (a:=algebraMap (𝓞 D) (𝓞 (AlgebraicClosure L)) a)).symm

theorem top_comm (a : 𝓞 L) :
    algebraMap (𝓞 D) (𝓞 (AlgebraicClosure L)) (algebraMap (𝓞 L) (𝓞 D) a) =
      algebraMap (𝓞 L) (𝓞 (AlgebraicClosure L)) a :=
  Subtype.ext (IsScalarTower.algebraMap_apply L D (AlgebraicClosure L) (a:L)).symm

theorem above_ne (D : Type u) [Field D] [NumberField D] [Algebra L D]
    [Algebra D (AlgebraicClosure L)] [IsScalarTower L D (AlgebraicClosure L)] :
    above z D ≠ ⊥ := by
  obtain ⟨a,ha,ha'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot z.v.property.2
  have he : algebraMap (𝓞 L) (𝓞 D) a ∈ above z D := by
    rw [above_iff,top_comm,over];exact ha
  intro e; rw [e,Ideal.mem_bot] at he
  exact ha' ((map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 L) (𝓞 D))).mp he)

instance above_max : (above z D).IsMaximal := by
  haveI : (show Ideal (𝓞 (AlgebraicClosure L)) from z.w).IsPrime := z.frob.1.1
  exact (Ideal.comap_isPrime _ z.w).isMaximal (above_ne z D)


end BUFM.PoleProof.Fox.Plane
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof.Fox.Plane
open Polynomial AdjoinRoot Function Module
open scoped Classical nonZeroDivisors
universe u v w
variable {k : Type u} [Field k] {R : Type u} [CommRing R] {S : Type v} [CommRing S]
    {m n : ℕ}
open NumberField BUFM.Primes
open scoped NumberField
variable {L : Type u} [Field L] [NumberField L] (z : Frobenius L)
    {D : Type u} [Field D] [NumberField D] [Algebra L D]
    [Algebra D (AlgebraicClosure L)] [IsScalarTower L D (AlgebraicClosure L)]

variable [IsGalois L D]

def frobLift (D : Type u) [Field D] [Algebra L D]
    [Algebra D (AlgebraicClosure L)] [IsScalarTower L D (AlgebraicClosure L)]
    [IsGalois L D] : 𝓞 D →+* 𝓞 D :=
  let u := ((geo z).restrictNormal D).toRingEquiv.toRingHom
  (u.comp (algebraMap (𝓞 D) D)).codRestrict (integralClosure ℤ D)
    (fun a => (show IsIntegral ℤ (a:D) from a.property).map u.toIntAlgHom)

theorem lift_geo (a : 𝓞 D) :
    geo z (algebraMap D (AlgebraicClosure L) (algebraMap (𝓞 D) D a)) =
    algebraMap D (AlgebraicClosure L) (algebraMap (𝓞 D) D (frobLift z D a)) :=
  ((geo z).restrictNormal_commutes D (a:D)).symm

theorem lift_q (a : 𝓞 D) : Ideal.Quotient.mk (above z D) (frobLift z D a)^(norm z.v) =
      Ideal.Quotient.mk (above z D) a := by
  rw [←map_pow,←sub_eq_zero,←map_sub,Ideal.Quotient.eq_zero_iff_mem,above_iff]
  let j := algebraMap (𝓞 D) (𝓞 (AlgebraicClosure L))
  obtain ⟨y,hy,he⟩ := z.frob.2 (j (frobLift z D a))
  have he' : (show AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L from z.φ)
       (algebraMap D (AlgebraicClosure L) (frobLift z D a:D)) =
         algebraMap D (AlgebraicClosure L) (a:D) :=
    (geo z).symm_apply_eq.mpr (lift_geo z a).symm
  have eq : (y:𝓞 (AlgebraicClosure L)) = j (a - (frobLift z D a) ^ norm z.v) := by
    apply Subtype.ext
    rw [he,map_sub,map_pow]
    exact congrArg (· - ((j (frobLift z D a)):AlgebraicClosure L) ^ norm z.v) he'
  rw [map_sub,map_pow,map_sub,map_pow,sub_eq_zero]
  have h : res z (j (a - (frobLift z D a)^norm z.v)) = 0 := by
    rw [←eq];exact Ideal.Quotient.eq_zero_iff_mem.mpr hy
  rw [map_sub,map_pow,map_sub,map_pow,sub_eq_zero] at h
  exact h.symm


end BUFM.PoleProof.Fox.Plane
end

#print axioms BUFM.PoleProof.Fox.Plane.lift_q
