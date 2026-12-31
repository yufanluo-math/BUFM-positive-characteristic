import BlkTransport



/-! # Matrix subgroups defined by equations over domains -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.SingleBlock.Direct
universe u v w
open scoped BigOperators Classical
open Function
open Matrix MvPolynomial
variable {k ι : Type u} [Field k] [Fintype ι] [LinearOrder ι]
    {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
variable {F : Type u} [Field F] [Algebra k F] {U : Subalgebra k F}
    {H T : Subgroup (GL ι k)} {A B M P x y : GL ι k}

theorem Over.map {A : GL ι R} (h : Over H A) (f : R →ₐ[k] S) :
    Over H (gl f.toRingHom A) := by
  intro p hp
  rw [← comp_eval,h _ hp,map_zero]

theorem Over.of_map {A : GL ι R} (f : R →ₐ[k] S) (hf : Injective f)
    (h : Over H (gl f.toRingHom A)) : Over H A := by
  intro p hp
  apply hf
  rw [comp_eval,map_zero]
  exact h p hp

theorem overBase (R : Type u) [CommRing R] [Algebra k R] (h : A ∈ H) : Over H (base R A) :=
  (show Over H A from fun _ hp ↦ hp A h).map (Algebra.ofId k R)

theorem overOne (H : Subgroup (GL ι k)) : Over H (1 : GL ι R) := by
  simpa only [map_one] using overBase R H.one_mem

theorem Over.field_mul [IsAlgClosed k] (hH : hull H = H) {A B : GL ι F}
    (ha : Over H A) (hb : Over H B) : Over H (A*B) := by
  intro p hp
  have he := (nearSelf H H 1).extend hH hH ha hb p
    (fun a xa b xb ↦ hp _ (H.mul_mem (H.mul_mem xa H.one_mem) xb))
  simpa only [map_one,mul_one] using he

theorem Over.field_inv [IsAlgClosed k] (hH : hull H = H) {A : GL ι F}
    (ha : Over H A) : Over H A⁻¹ := by
  apply overBy Set.finite_empty
  intro U _ P e φ
  have e' : gl U.val.toRingHom (P⁻¹) = A := by rw [map_inv,e,inv_inv]
  have h₀ := (le_of_eq hH) ((ha.descend e').point φ)
  rw [map_inv] at h₀
  exact H.inv_mem_iff.mp h₀

theorem Over.mul [IsAlgClosed k] [IsDomain R] (hH : hull H = H) {A B : GL ι R}
    (ha : Over H A) (hb : Over H B) : Over H (A*B) := by
  let f := IsScalarTower.toAlgHom k R (FractionRing R)
  apply Over.of_map f (IsFractionRing.injective _ _)
  rw [map_mul]
  exact (ha.map f).field_mul hH (hb.map f)

theorem Over.inv [IsAlgClosed k] [IsDomain R] (hH : hull H = H) {A : GL ι R}
    (ha : Over H A) : Over H A⁻¹ := by
  let f := IsScalarTower.toAlgHom k R (FractionRing R)
  apply Over.of_map f (IsFractionRing.injective _ _)
  rw [map_inv]
  exact (ha.map f).field_inv hH

theorem Supported.overSeries [IsAlgClosed k] {a : ι → ℤ} (h : Supported H a) (z : (PS k)ˣ) :
    Over H (ray a z) := by
  apply Over.of_map (IsScalarTower.toAlgHom k (PS k) (FF k)) (IsFractionRing.injective _ _)
  rw [ray_gl]
  exact h.over _


end BUFM.SingleBlock.Direct
end
