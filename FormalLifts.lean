import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-! Formal lifts of points of a finite étale algebra to a power series disc. -/

set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Etale
open scoped Classical
open PowerSeries
universe u
set_option maxHeartbeats 1300000
set_option linter.unusedSectionVars false
variable {R A B K : Type u} [CommRing R] [CommRing A] [CommRing B] [Field K]
  [Algebra R A] [Algebra.Etale R A]

section
variable [Algebra R B] [Algebra R K] (π : B →ₐ[R] K)
open Algebra

theorem nil_quotient {k : ℕ} (hk : k ≠ 0) :
    ∃ f : (B ⧸ (RingHom.ker π)^k) →ₐ[R] K,
      (∀ b, f (Ideal.Quotient.mk _ b) = π b) ∧ IsNilpotent (RingHom.ker f) := by
  let I := RingHom.ker π
  let q := Ideal.Quotient.mk (I ^ k)
  let f := Ideal.Quotient.liftₐ (I^k) π (fun _ h ↦ RingHom.mem_ker.mp (Ideal.pow_le_self hk h))
  have eq : Ideal.comap q (RingHom.ker f) = I := by ext; rfl
  have e : Ideal.map q I = RingHom.ker f :=
    (congrArg (Ideal.map q) eq.symm).trans
      (Ideal.map_comap_of_surjective q Ideal.Quotient.mk_surjective _)
  refine ⟨f,fun _ ↦ rfl,k,?_⟩
  rw [← e,← Ideal.map_pow]
  exact Ideal.map_quotient_self _

theorem lifts (hπ : Function.Surjective π) (z : A →ₐ[R] K) (n : ℕ) :
    ∃ F : A →ₐ[R] (B ⧸ (RingHom.ker π)^(n+1)), ∃ f : A → B,
      (∀ x, Ideal.Quotient.mk _ (f x) = F x) ∧ ∀ x, π (f x) = z x := by
  obtain ⟨g,hg,hgn⟩ := nil_quotient π (Nat.succ_ne_zero n)
  have hs : Function.Surjective g := by
    intro y
    obtain ⟨x,hx⟩ := hπ y
    exact ⟨_,(hg x).trans hx⟩
  let F := FormallySmooth.liftOfSurjective z g hs hgn
  choose f hf using fun x ↦ Ideal.Quotient.mk_surjective (F x)
  refine ⟨F,f,hf,fun x ↦ ?_⟩
  rw [← hg,hf]
  exact FormallySmooth.liftOfSurjective_apply z g hs hgn x

theorem jet_unique (n : ℕ) {m : ℕ} (h : n ≤ m)
    {F : A →ₐ[R] (B ⧸ (RingHom.ker π)^(n+1))}
    {G : A →ₐ[R] (B ⧸ (RingHom.ker π)^(m+1))}
    {f g : A → B} (hf : ∀ x, Ideal.Quotient.mk _ (f x) = F x)
    (hg : ∀ x, Ideal.Quotient.mk _ (g x) = G x) (he : ∀ x, π (f x) = π (g x)) :
    ∀ x, Ideal.Quotient.mk ((RingHom.ker π)^(n+1)) (g x) = F x := by
  let I := RingHom.ker π
  let q := Ideal.Quotient.mk (I^(n+1))
  let v := Ideal.Quotient.liftₐ (I^(m+1)) (Ideal.Quotient.mkₐ R (I^(n+1)))
    (fun _ a ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_le_pow_right (Nat.succ_le_succ h) a))
  have hv (x : A) : v.comp G x = q (g x) := by rw [AlgHom.comp_apply,← hg];rfl
  obtain ⟨φ,hφ,hφ'⟩ := nil_quotient π (Nat.succ_ne_zero n)
  have ee : v.comp G = F := by
    apply FormallyUnramified.ext' φ.toRingHom hφ'
    intro x
    change φ (v.comp G x) = φ (F x)
    rw [hv,← hf]
    exact (hφ _).trans ((he x).symm.trans (hφ _).symm)
  intro x
  exact (hv x).symm.trans (DFunLike.congr_fun ee x)
end

end BUFM.Motion.Etale
end



set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Etale
open scoped Classical
open PowerSeries
universe u
set_option maxHeartbeats 1300000
set_option linter.unusedSectionVars false
variable {R A B K : Type u} [CommRing R] [CommRing A] [CommRing B] [Field K]
  [Algebra R A] [Algebra.Etale R A]

section
variable [Algebra R K⟦X⟧] [Algebra R K] (π : K⟦X⟧ →ₐ[R] K)
    (hc : ∀ x, π x = constantCoeff K x)
include hc
theorem jet_eq (n : ℕ) {x y : K⟦X⟧} :
    Ideal.Quotient.mk ((RingHom.ker π)^(n+1)) x = Ideal.Quotient.mk _ y ↔
    ∀ i ≤ n, coeff K i x = coeff K i y := by
  have e : RingHom.ker π = Ideal.span {(X:K⟦X⟧)} := by
    ext f
    rw [RingHom.mem_ker,Ideal.mem_span_singleton,X_dvd_iff,hc]
  rw [Ideal.Quotient.eq,e,Ideal.span_singleton_pow,Ideal.mem_span_singleton,X_pow_dvd_iff]
  simp only [Nat.lt_succ_iff,map_sub,sub_eq_zero]

theorem lift_series (z : A →ₐ[R] K) : ∃ F : A →ₐ[R] K⟦X⟧, ∀ x, constantCoeff K (F x) = z x := by
  have sur : Function.Surjective π := by intro y;exact ⟨C K y,(hc _).trans (constantCoeff_C _)⟩
  choose F f hf he using lifts π sur z
  let U (x : A) := PowerSeries.mk (fun i ↦ coeff K i (f i x))
  let q (n : ℕ) := Ideal.Quotient.mk ((RingHom.ker π)^(n+1))
  have hu (n : ℕ) (x : A) : q n (U x) = F n x := by
    rw [← hf]
    apply (jet_eq π hc n).mpr
    intro i hi
    have eq := jet_unique π i hi (hf i) (hf n) (fun a ↦ (he i a).trans (he n a).symm) x
    rw [← hf] at eq
    unfold U
    rw [coeff_mk]
    exact ((jet_eq π hc i).mp eq i le_rfl).symm
  have extq (x y : K⟦X⟧) (h : ∀ n, q n x = q n y) : x = y := by
    ext i
    exact (jet_eq π hc i).mp (h i) i le_rfl
  refine ⟨{
    toFun := U
    map_one' := extq _ _ (fun n ↦ by rw [hu,map_one,map_one])
    map_zero' := extq _ _ (fun n ↦ by rw [hu,map_zero,map_zero])
    map_add' := fun a b ↦ extq _ _ (fun n ↦ by rw [map_add,hu,hu,hu,map_add])
    map_mul' := fun a b ↦ extq _ _ (fun n ↦ by rw [map_mul,hu,hu,hu,map_mul])
    commutes' := fun r ↦ extq _ _ (fun n ↦ by rw [hu,(F n).commutes];rfl)
  },fun x ↦ ?_⟩
  change constantCoeff K (U x) = _
  rw [← coeff_zero_eq_constantCoeff]
  exact (coeff_mk _ _).trans (by rw [coeff_zero_eq_constantCoeff,← hc,he])
end

end BUFM.Motion.Etale
end



set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Etale
open scoped Classical
open PowerSeries
universe u
set_option maxHeartbeats 1300000
set_option linter.unusedSectionVars false
variable {R A B K : Type u} [CommRing R] [CommRing A] [CommRing B] [Field K]
  [Algebra R A] [Algebra.Etale R A]

open scoped TensorProduct
variable {L : Type u} [Field L]

theorem finite_factor [Module.Finite R A] [Algebra B L]
    (t : R →+* B) (f : A →+* L)
    (h : ∀ r, f (algebraMap R A r) = algebraMap B L (t r)) :
    ∃ D : Subalgebra B L, Module.Finite B D ∧ ∀ a, f a ∈ D := by
  letI := t.toAlgebra
  letI := ((algebraMap B L).comp t).toAlgebra
  letI : IsScalarTower R B L := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  let g : A →ₐ[R] L := ⟨f,h⟩
  let F : B ⊗[R] A →ₐ[B] L :=
    Algebra.TensorProduct.lift (Algebra.ofId B L) g (fun _ _ ↦ Commute.all _ _)
  refine ⟨F.range,Module.Finite.of_surjective F.rangeRestrict.toLinearMap F.rangeRestrict_surjective,?_⟩
  intro a
  refine ⟨1 ⊗ₜ[R] a,?_⟩
  change F _ = g a
  unfold F
  rw [Algebra.TensorProduct.lift_tmul,map_one,one_mul]

theorem separated [IsNoetherianRing B] [IsDomain B] (t : R →+* B)
    (f g : A →+* B) (hf : ∀ r, f (algebraMap R A r) = t r)
    (hg : ∀ r, g (algebraMap R A r) = t r) (v : B →+* K) (he : ∀ a, v (f a) = v (g a)) :
    f = g := by
  letI := t.toAlgebra
  let F : A →ₐ[R] B := ⟨f,hf⟩
  let G : A →ₐ[R] B := ⟨g,hg⟩
  have hu : F = G := by
    apply Algebra.FormallyUnramified.ext_of_iInf (RingHom.ker v)
      (Ideal.iInf_pow_eq_bot_of_isDomain _ (RingHom.ker_ne_top _))
    intro a
    change Ideal.Quotient.mk _ (f a) = Ideal.Quotient.mk _ (g a)
    rw [Ideal.Quotient.eq,RingHom.mem_ker,map_sub,he,sub_self]
  exact congrArg AlgHom.toRingHom hu

end BUFM.Motion.Etale
end



set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Etale
open scoped Classical
open PowerSeries
universe u
set_option maxHeartbeats 1300000
set_option linter.unusedSectionVars false
variable {R A B K : Type u} [CommRing R] [CommRing A] [CommRing B] [Field K]
  [Algebra R A] [Algebra.Etale R A]

theorem formal (t : R →+* K⟦X⟧) (z : A →+* K)
    (hz : ∀ r, z (algebraMap R A r) = constantCoeff K (t r)) :
    ∃! f : A →+* K⟦X⟧, (∀ r, f (algebraMap R A r) = t r) ∧ ∀ a, constantCoeff K (f a) = z a := by
  letI := t.toAlgebra
  letI := ((constantCoeff K).comp t).toAlgebra
  let π : K⟦X⟧ →ₐ[R] K := ⟨constantCoeff K,fun _ ↦ rfl⟩
  let Z : A →ₐ[R] K := ⟨z,hz⟩
  obtain ⟨F,hF⟩ := lift_series π (fun _ ↦ rfl) Z
  refine ⟨F.toRingHom,⟨F.commutes,hF⟩,fun g hg ↦ ?_⟩
  exact separated t g F.toRingHom hg.1 F.commutes (constantCoeff K)
    (fun x ↦ (hg.2 x).trans (hF x).symm)

end BUFM.Motion.Etale
end



#print axioms BUFM.Motion.Etale.formal

