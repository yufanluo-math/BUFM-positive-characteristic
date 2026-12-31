import PencilCurveTorus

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
variable {A B : k}
variable {r d : ℕ} [NeZero m] [NeZero (m:k)] [NeZero d] [NeZero (d:k)] (hd : r*d=m)
variable {F : Type w} [Field F] [Fintype F] [DecidableEq F] (j : F →+* k)
    (hc : Fintype.card Fˣ = m)
open Finset
variable {D : Type u} [Field D] (i : k →+* D) {a b : D} (e : RingAt k d →+* D)
    (hf : ∀ c, e (base k d c) = i c)
    (hx : e (x k d) = a^r) (hy : e (y k d) = b^r) (h : a^m+b^m=1)

include hf hx hy h in
theorem eval_power [IsDedekindDomain (RingAt D m)] (hm : ∀ u, a^m ≠ i (j u))
    (σ : k →+* k) (hσ : ∀ c, σ c ^ (m+1) = c) {f : RingAt k d} (h₀ : Power n f) :
    ∃ w : D, e (numerator hd j hc σ f) / e (denominator hd j hc f) = w ^ n := by
  obtain ⟨w,hw⟩ := jacobi_power (i.comp j) hc i h hm hd h₀
  refine ⟨w,?_⟩
  rw [←hw,numerator,denominator,map_mul,map_prod,map_prod,
    frob_eval hd j hc i e hf hx hy h σ hσ f]
  have ht := torus_eval hd j hc i e hf hx hy h
  apply congrArg₂ (· / ·)
  · congr 1
    apply prod_congr rfl
    intro u hu
    rw [ht,δ_eq u (mem_erase.mp hu).1]
    rfl
  · apply prod_congr rfl
    intro u _
    rw [ht,Units.val_neg,map_neg,map_neg,mul_neg,neg_mul]
    rfl


end BUFM.PoleProof.Fox.Plane
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 165000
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
variable {A B : k}
variable {r d : ℕ} [NeZero m] [NeZero (m:k)] [NeZero d] [NeZero (d:k)] (hd : r*d=m)
variable {F : Type w} [Field F] [Fintype F] [DecidableEq F] (j : F →+* k)
    (hc : Fintype.card Fˣ = m)
open Finset

variable {D : Type u} [Field D] (ν : RingAt k m →+* D) (hν : Injective ν)
include hν

theorem generic_x (t : k) : (ν (x k m))^m ≠ ν (base k m t) := by
  intro he
  rw [←map_pow] at he
  have h := hν he
  rw [x,←map_pow] at h
  have e : (X:k[X])^m=C t := injection k m h
  have h₁ := congrArg natDegree e
  rw [natDegree_X_pow,natDegree_C] at h₁
  exact NeZero.ne _ h₁

theorem generic_power [IsDedekindDomain (RingAt D m)]
    (σ : k →+* k) (hσ : ∀ c, σ c ^ (m+1) = c) {f : RingAt k d} (h₀ : Power n f) :
    ∃ w : D, ν (pull (RingHom.id k) m r hd (numerator hd j hc σ f)) /
      ν (pull (RingHom.id k) m r hd (denominator hd j hc f)) = w ^ n := by
  let i := ν.comp (base k m)
  let e := ν.comp (pull (RingHom.id k) m r hd)
  have h : ν (x k m)^m+ν (y k m)^m=1 := by
    rw [←map_pow,←map_pow,←map_add,curve,map_one]
  have hf (c : k) : e (base k d c) = i c := by simp only [i,e,RingHom.comp_apply,pull,point_base,RingHom.id_apply]
  have hx : e (x k d) = ν (x k m)^r := by simp only [e,RingHom.comp_apply,pull,point_x,point_y,map_pow]
  have hy : e (y k d) = ν (y k m)^r := by simp only [e,RingHom.comp_apply,pull,point_x,point_y,map_pow]
  exact eval_power (a:=ν (x k m)) (b:=ν (y k m)) hd j hc i e hf hx hy h (fun u => generic_x ν hν (j u)) σ hσ h₀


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
variable {A B : k}
variable {r d : ℕ} [NeZero m] [NeZero (m:k)] [NeZero d] [NeZero (d:k)] (hd : r*d=m)
variable {F : Type w} [Field F] [Fintype F] [DecidableEq F] (j : F →+* k)
    (hc : Fintype.card Fˣ = m)
open Finset

include j hc hd in
theorem exists_root : ∃ ζ : k, IsPrimitiveRoot ζ r := by
  obtain ⟨z,hz⟩ := IsCyclic.exists_generator (α:=Fˣ)
  have hm : orderOf z = m := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hz,Nat.card_eq_fintype_card,hc]
  have he : IsPrimitiveRoot (z:F) m := IsPrimitiveRoot.coe_units_iff.mpr
    (hm ▸ IsPrimitiveRoot.orderOf z)
  have h₁ := (he.map_of_injective j.injective).pow_of_dvd (NeZero.ne d)
    (show d ∣ m from ⟨r, hd.symm.trans (Nat.mul_comm _ _)⟩)
  rw [←hd,Nat.mul_div_cancel _ (NeZero.pos d)] at h₁
  exact ⟨_,h₁⟩

theorem jacobi_relation [IsIntegrallyClosed (RingAt k m)]
    [IsDedekindDomain (RingAt (Fld k m) m)] (hn : (n:k) ≠ 0)
    (σ : k →+* k) (hσ : ∀ c, σ c ^ (m+1) = c) {f : RingAt k d}
    (h₀ : Power n f) (hf : f ≠ 0) :
    ratioPower n (numerator hd j hc σ f) (denominator hd j hc f) := by
  obtain ⟨ζ,hζ⟩ := exists_root hd j hc
  obtain ⟨w,hw⟩ := generic_power hd j hc (inc k m) (inc_inj k m) σ hσ h₀
  exact descend hd hζ hn (num_power hd j hc σ h₀) (den_power hd j hc h₀) (den_nz hd j hc hf)
    (z:=w) hw


end BUFM.PoleProof.Fox.Plane
end

#print axioms BUFM.PoleProof.Fox.Plane.jacobi_relation
