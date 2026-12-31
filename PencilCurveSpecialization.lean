import PencilCurveLimit

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 115000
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
variable [Nontrivial R] [NeZero m]
open Finset
variable [IsDomain R] [IsNoetherianRing R] {π : R} (hp : ¬ IsUnit π)
variable {D : Type v} [Field D] [NeZero (m:D)] [Algebra R D] [IsLocalization.Away π D]

theorem loc_surj (π : R) [IsLocalization.Away π D] (f : RingAt D m) :
    ∃ n a, f * coeffMap (algebraMap R D) m (base R m π)^n = coeffMap (algebraMap R D) m a := by
  induction f using plane_induction with
  | add a b ha hb =>
    obtain ⟨i,x,hx⟩ := ha
    obtain ⟨j,y,hy⟩ := hb
    refine ⟨i+j, x*base R m π^j + y*base R m π^i,?_⟩
    rw [map_add,map_mul,map_mul,map_pow,map_pow,add_mul,pow_add,←mul_assoc,hx,
      mul_comm (_ ^ i),←mul_assoc b,hy]
  | mon c i j =>
    obtain ⟨s,y,hy⟩ := IsLocalization.Away.surj π c
    refine ⟨s,base R m y*x R m^i*Plane.y R m^j,?_⟩
    rw [coeffMap_base,map_mul,map_mul,coeffMap_base,map_pow,map_pow,coeffMap_x,coeffMap_y,
      mul_right_comm,mul_right_comm (base D m c),←map_pow,←map_mul,hy]

theorem away_realize {A B : Type*} [CommRing A] [CommRing B] (ν : A →+* B) (hν : Injective ν)
    (t : A) (ht : IsUnit (ν t)) (h : ∀ s, ∃ n a, s*ν t^n=ν a) :
    letI := ν.toAlgebra
    IsLocalization.Away t B := by
  letI := ν.toAlgebra
  exact IsLocalization.Away.mk _ ht h (fun a b he => ⟨0,by rw [hν he]⟩)

theorem loc_affine (h : π ≠ 0) :
    letI := (coeffMap (algebraMap R D) m).toAlgebra
    IsLocalization.Away (base R m π) (RingAt D m) := by
  have hi := IsLocalization.injective D (powers_le_nonZeroDivisors_of_noZeroDivisors h)
  refine away_realize (coeffMap (algebraMap R D) m) (cmap_inj _ m hi) _ ?_ (loc_surj π)
  rw [coeffMap_base]
  exact (IsLocalization.Away.algebraMap_isUnit (S:=D) π).map _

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
variable [Nontrivial R] [NeZero m]
open Finset
variable [IsDomain R] [IsNoetherianRing R] {π : R} (hp : ¬ IsUnit π)
variable {D : Type v} [Field D] [NeZero (m:D)] [Algebra R D] [IsLocalization.Away π D]
variable [NeZero (m:k)] [IsDedekindDomain (RingAt k m)] (ν : R →+* k) (hν : Surjective ν)
    (hπ : ∀ t, ν t = 0 ↔ π ∣ t)

theorem base_inj (R : Type u) [CommRing R] [IsDomain R] (m : ℕ) [NeZero m] :
    Injective (base R m) := (injection R m).comp C_injective

include hπ in
theorem prime_lift (h : π ≠ 0) : Prime (base R m π) := by
  have he := cmap_ker (m:=m) ν hπ
  refine ⟨(map_ne_zero_iff _ (base_inj R m)).mpr h,?_,?_⟩
  · intro hu
    exact (hu.map (coeffMap ν m)).ne_zero ((he _).mpr (dvd_refl _))
  · intro x y
    rw [←he,←he,←he,map_mul]
    exact mul_eq_zero.mp

include hν hπ in
theorem extend_chart (h : π ≠ 0) (hn : n ≠ 0) {f : RingAt R m}
    (hf : coeffMap ν m f ≠ 0) (he : Power n (coeffMap (algebraMap R D) m f)) :
    Power n f := by
  have hi := IsLocalization.injective D (powers_le_nonZeroDivisors_of_noZeroDivisors h)
  haveI : IsDomain (RingAt R m) := (cmap_inj (algebraMap R D) m hi).isDomain _
  letI := (coeffMap (algebraMap R D) m).toAlgebra
  haveI : IsLocalization.Away (base R m π) (RingAt D m) := loc_affine h
  exact power_extend (D:=RingAt D m) (coeffMap ν m) (cmap_surj ν m hν) (cmap_ker ν hπ)
    (prime_lift ν hπ h) hn hf he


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
variable [NeZero m] [Nontrivial S] [Algebra k S] [IsAlgClosed k]
open Finset

theorem cmap_id (f : RingAt k m) : coeffMap (RingHom.id k) m f = f := by
  have e : coeffMap (RingHom.id k) m = RingHom.id _ :=
    plane_ext (by intro; simp) (by simp) (by simp)
  rw [e,RingHom.id_apply]

theorem closed_root {f : RingAt k m} {y : RingAt S m}
    (hy : y^n = coeffMap (algebraMap k S) m f) : ∃ z : RingAt k m, z^n=f := by
  obtain ⟨T,hT,z,hz⟩ := generated k y
  have e : z^n = coeffMap (algebraMap k T) m f := by
    apply cmap_inj T.val.toRingHom m (show Injective T.val.toRingHom from Subtype.val_injective)
    rw [map_pow,hz,hy,cmap_comp]
    rfl
  obtain ⟨u⟩ := finite_point k T
  have h : u.toRingHom.comp (algebraMap k T) = RingHom.id k :=
    RingHom.ext fun a => (u.commutes a).trans rfl
  exact ⟨coeffMap u.toRingHom m z,by rw [←map_pow,e,cmap_comp,h,cmap_id]⟩

omit [Algebra k S] in
theorem closed_root' {f : RingAt k m} (ν : k →+* S) {y : RingAt S m}
    (hy : y^n = coeffMap ν m f) : ∃ z : RingAt k m, z^n=f := by
  letI := ν.toAlgebra
  exact closed_root (k:=k) (f:=f) hy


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
variable [Nontrivial R] [NeZero m]
open Finset
variable [IsDomain R] [IsNoetherianRing R] {π : R} (hp : ¬ IsUnit π)
variable {K : Type v} [Field K] [IsAlgClosed K] [Algebra R K]
  [NoZeroSMulDivisors R K] [Algebra.IsAlgebraic R K]

theorem push_root (f : RingAt R m) {T : Type w} [Field T] (j : R →+* T) (hj : Injective j)
    {y : RingAt T m} (hy : y^n=coeffMap j m f) :
    ∃ z : RingAt K m, z^n = coeffMap (algebraMap R K) m f := by
  let E := AlgebraicClosure T
  let i := algebraMap T E
  let g := i.comp j
  letI := g.toAlgebra
  haveI : NoZeroSMulDivisors R E :=
    NoZeroSMulDivisors.iff_algebraMap_injective.mpr (show Injective g from i.injective.comp hj)
  let e := IsAlgClosed.lift (M:=E) (S:=K) (R:=R)
  have he : e.toRingHom.comp (algebraMap R K) = g := RingHom.ext (fun t => e.commutes t)
  apply closed_root' e.toRingHom (y:=coeffMap i m y)
  rw [←map_pow,hy,cmap_comp,cmap_comp,he]

include hp in
theorem actual_root (f : RingAt R m) {N : ℕ}
    (h : ∀ l, ∃ c : Fin m → ℕ → R, base R m π ^ l ∣ (expandAt c N)^n-f) :
    ∃ z : RingAt K m, z^n = coeffMap (algebraMap R K) m f := by
  obtain ⟨T,hT,j,hj,y,hy⟩ := formal_root hp f h
  exact push_root f j hj hy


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
variable [Nontrivial R] [NeZero m]
open Finset
variable [IsDomain R] [IsNoetherianRing R] {π : R} (hp : ¬ IsUnit π)
variable {D : Type v} [Field D] [NeZero (m:D)] [Algebra R D] [IsLocalization.Away π D]
variable [NeZero (m:k)] [IsDedekindDomain (RingAt k m)] (ν : R →+* k) (hν : Surjective ν)
    (hπ : ∀ t, ν t = 0 ↔ π ∣ t)
variable {K : Type w} [Field K] [IsAlgClosed K] [Algebra R K]
  [NoZeroSMulDivisors R K] [Algebra.IsAlgebraic R K]

include hπ hν in
theorem specialization (D : Type v) [Field D] [NeZero (m:D)] [Algebra R D]
    [IsLocalization.Away π D] (h : π ≠ 0) (hn : (n:k) ≠ 0)
    {ζ : R} (hζ : ζ^m = -1) {N : ℕ} {f g : RingAt R m} (hF : Flip ζ (N*n) f g)
    (h₁ : Power n (coeffMap (algebraMap R D) m f))
    (h₂ : Power n (coeffMap (algebraMap R D) m g))
    (hf : coeffMap ν m f ≠ 0) {z : RingAt k m} (hz : coeffMap ν m f = z^n) :
    ∃ t : RingAt K m, t^n = coeffMap (algebraMap R K) m f := by
  have hi := IsLocalization.injective D (powers_le_nonZeroDivisors_of_noZeroDivisors h)
  haveI : IsDomain (RingAt R m) := (cmap_inj (algebraMap R D) m hi).isDomain _
  have hu : IsUnit (n:RingAt k m) := by
    rw [←map_natCast (base k m)]
    exact (isUnit_iff_ne_zero.mpr hn).map _
  have hn' : n ≠ 0 := fun e => hn (by rw [e,Nat.cast_zero])
  have hp := prime_lift (m:=m) ν hπ h
  have hg := Flip.nonzero (hF.map ν) (by rw [←map_pow,hζ,map_neg,map_one]) hf
  have h₁' := extend_chart ν hν hπ h hn' hf h₁
  have h₂' := extend_chart ν hν hπ h hn' hg h₂
  exact actual_root (fun e => hp.not_unit (e.map _)) f
    (bounded_lifts ν hν hπ hp hζ hu hF h₁' h₂' hf hz)


end BUFM.PoleProof.Fox.Plane
end

#print axioms BUFM.PoleProof.Fox.Plane.specialization
