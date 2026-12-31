import PencilRHSpecialize
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Finiteness

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
namespace RH

namespace Coords
open Polynomial
variable {m : ℕ} [NeZero m]

variable {A : Type v} [CommRing A] {B : Type w} [CommRing B]
    (S T : Type u) [CommRing S] [CommRing T]
    [Algebra (Polynomial A) S] [Algebra (Polynomial B) T]
    [IsLocalization.Away ((X : Polynomial A)^m-1) S]
    [IsLocalization.Away ((X : Polynomial B)^m-1) T]

theorem same_universe (D : Type) [CommRing D] (d : D) :
    ∃ Q : Type u, ∃ _ : CommRing Q, ∃ _ : Algebra D Q, IsLocalization.Away d Q := by
  let L := Localization.Away d
  let Q := ULift.{u} L
  let e : L ≃+* Q := ULift.ringEquiv.symm
  exact ⟨Q,inferInstance,_,(IsLocalization.isLocalization_iff_of_ringEquiv
    (Submonoid.powers d) e).mp inferInstance⟩

theorem denominator_ne (A : Type v) [CommRing A] [IsDomain A] (m : ℕ) [NeZero m] :
    Submonoid.powers ((X : Polynomial A)^m-1) ≤ nonZeroDivisors (Polynomial A) := by
  have hh : (X : Polynomial A)^m-1 ≠ 0 := by
    intro he
    have h := congrArg (Polynomial.eval 0) he
    simp [zero_pow (NeZero.ne m)] at h
  rintro _ ⟨n,rfl⟩
  exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ hh)

variable (m)

include m in
theorem domain [IsDomain A] : IsDomain S :=
  IsLocalization.isDomain_of_le_nonZeroDivisors _ (denominator_ne A m)

def change (f : A →+* B) : S →+* T :=
  IsLocalization.Away.lift ((X : Polynomial A)^m-1)
    (g:=(algebraMap (Polynomial B) T).comp (Polynomial.mapRingHom f)) (by
      change IsUnit (algebraMap (Polynomial B) T (Polynomial.map f ((X:Polynomial A)^m-1)))
      simpa only [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_one,Polynomial.map_X] using
        (IsLocalization.Away.algebraMap_isUnit (S:=T) ((X : Polynomial B)^m-1)))

theorem change_poly (f : A →+* B) (p : Polynomial A) :
    change m S T f (algebraMap (Polynomial A) S p) =
    algebraMap (Polynomial B) T (p.map f) := IsLocalization.Away.lift_eq _ _ _

theorem change_den (f : A →+* B) :
    change m S T f (algebraMap (Polynomial A) S (X^m-1)) =
    algebraMap (Polynomial B) T (X^m-1) := by
  rw [change_poly,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_one]

theorem injective [IsDomain B] {f : A →+* B} (hf : Injective f) :
    Injective (change m S T f) := by
  refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
  obtain ⟨n,p,hp⟩ := IsLocalization.Away.surj ((X : Polynomial A)^m-1) z
  have hh := congrArg (change m S T f) hp
  rw [map_mul,hz,zero_mul,change_poly] at hh
  have ht : p.map f = 0 := (IsLocalization.injective T (denominator_ne B m))
    (by rw [map_zero,←hh])
  have hu : p = 0 := Polynomial.map_injective f hf (by rw [ht,Polynomial.map_zero])
  apply ((IsLocalization.Away.algebraMap_isUnit (S:=S) ((X : Polynomial A)^m-1)).pow n).mul_left_inj.mp
  rw [hp,hu,map_zero,zero_mul]
end Coords
end RH
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
namespace RH

namespace Coords
open Polynomial
variable {m : ℕ} [NeZero m]

variable (R : Type u) [CommRing R] [Algebra (Polynomial ℂ) R]
  [IsLocalization.Away ((X : Polynomial ℂ)^m-1) R] (m)

theorem finite_source (W : Finset R) :
    ∃ Z : Finset ℂ, ∀ A : Subring ℂ, (∀ z ∈ Z, z ∈ A) →
      ∀ S : Type u, ∀ [CommRing S] [Algebra (Polynomial A) S]
        [IsLocalization.Away ((X : Polynomial A)^m-1) S],
      ∀ r ∈ W, r ∈ Set.range (change m S R A.subtype) := by
  choose n p hp using fun r : R => IsLocalization.Away.surj ((X : Polynomial ℂ)^m-1) r
  let C (r : R) := (p r).support.image (p r).coeff
  refine ⟨W.biUnion C,fun A hA S _ _ _ r hr => ?_⟩
  have hv : p r ∈ Polynomial.lifts A.subtype := by
    rw [lifts_iff_coeff_lifts]
    intro i
    by_cases hi : i ∈ (p r).support
    · exact ⟨⟨_,hA _ (Finset.mem_biUnion.mpr ⟨r,hr,Finset.mem_image.mpr ⟨i,hi,rfl⟩⟩)⟩,rfl⟩
    · have he : (p r).coeff i = 0 := by simpa using hi
      exact ⟨0,by rw [he,map_zero]⟩
  obtain ⟨q,hq⟩ : ∃ q, Polynomial.map A.subtype q = p r := hv
  let d := (X:Polynomial A)^m-1
  let u := algebraMap (Polynomial A) S d ^ n r
  have hu : IsUnit u := (IsLocalization.Away.algebraMap_isUnit d).pow _
  refine ⟨algebraMap _ S q * Ring.inverse u,?_⟩
  apply (hu.map (change m S R A.subtype)).mul_left_inj.mp
  rw [←map_mul,mul_assoc,Ring.inverse_mul_cancel _ hu,mul_one,change_poly,hq]
  unfold u d
  rw [map_pow,change_den,hp]

theorem coefficients {K : Type v} [Field K] [IsAlgClosed K] (β : K →+* ℂ) (W : Finset R) :
    ∃ A : Subring ℂ, Dense.Approx β A ∧
      ∀ S : Type u, ∀ [CommRing S] [Algebra (Polynomial A) S]
        [IsLocalization.Away ((X : Polynomial A)^m-1) S],
      ∀ r ∈ W, r ∈ Set.range (change m S R A.subtype) := by
  obtain ⟨Z,hZ⟩ := finite_source m R W
  obtain ⟨A,hA,h⟩ := Dense.enough β Z
  exact ⟨A,hA,hZ _ h⟩
end Coords
end RH
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
namespace RH

namespace Coords
open Polynomial
variable {m : ℕ} [NeZero m]

variable {A : Type v} [CommRing A] {B : Type w} [CommRing B]
    (S T : Type u) [CommRing S] [CommRing T]
    [Algebra (Polynomial A) S] [Algebra (Polynomial B) T]
    [IsLocalization.Away ((X : Polynomial A)^m-1) S]
    [IsLocalization.Away ((X : Polynomial B)^m-1) T]

variable (m)
variable (F : ℕ → S →+* ℂ) (G : S →+* ℂ)

include m in
theorem joint [IsDomain A] (α : ℕ → A →+* ℂ) (β : A →+* ℂ)
    (u : ℕ → ℂ) (z : ℂ)
    (hF : ∀ n p, F n (algebraMap (Polynomial A) S p) = p.eval₂ (α n) (u n))
    (hG : ∀ p, G (algebraMap (Polynomial A) S p) = p.eval₂ β z)
    (h : ∀ a, Tendsto (fun n => α n a) atTop (𝓝 (β a)))
    (hu : Tendsto u atTop (𝓝 z)) (x : S) :
    Tendsto (fun n => F n x) atTop (𝓝 (G x)) := by
  let d := (X:Polynomial A)^m-1
  obtain ⟨k,p,hp⟩ := IsLocalization.Away.surj d x
  let r := algebraMap (Polynomial A) S d ^ k
  have hr : IsUnit r := (IsLocalization.Away.algebraMap_isUnit d).pow k
  have hd (p : Polynomial A) :
      Tendsto (fun n => F n (algebraMap (Polynomial A) S p))
        atTop (𝓝 (G (algebraMap (Polynomial A) S p))) := by
    simp only [hF,hG]
    exact Dense.eval_limit _ _ h _ hu p
  have ht : Tendsto (fun n => F n r) atTop (𝓝 (G r)) := by
    simp only [r,map_pow]
    exact (hd d).pow k
  have hh (φ : S →+* ℂ) : φ (algebraMap (Polynomial A) S p) / φ r = φ x := by
    rw [←show x * r = algebraMap _ _ p from hp,map_mul,mul_div_cancel_right₀ _
      (isUnit_iff_ne_zero.mp (hr.map φ))]
  simpa only [Pi.div_def,hh] using (hd p).div ht (isUnit_iff_ne_zero.mp (hr.map G))

include m in
theorem at_zero (α β : A →+* ℂ) (hβ : Injective β)
    (φ : S →+* ℂ)
    (hF : ∀ p, φ (algebraMap (Polynomial A) S p) = p.eval₂ α 0)
    (hG : ∀ p, G (algebraMap (Polynomial A) S p) = p.eval₂ β 0)
    (x : S) (hx : G x = 0) : φ x = 0 := by
  let d := (X:Polynomial A)^m-1
  obtain ⟨k,p,hp⟩ := IsLocalization.Away.surj d x
  have he := congrArg G hp
  rw [map_mul,hx,zero_mul,hG,eval₂_at_zero] at he
  have hz : p.coeff 0 = 0 := hβ (by rw [←he,map_zero])
  apply (((IsLocalization.Away.algebraMap_isUnit (S:=S) d).pow k).map φ).mul_left_inj.mp
  rw [←map_mul,hp,zero_mul,hF,eval₂_at_zero,hz,map_zero]
end Coords
end RH
end BUFM.PoleProof
end
#print axioms BUFM.PoleProof.RH.Coords.coefficients
#print axioms BUFM.PoleProof.RH.Coords.joint
#print axioms BUFM.PoleProof.RH.Coords.at_zero
