import CoreBatch18159
import WittStalk
import CoreBatch00293

/-! # Purity of the normalized Jacobi scalars from finite Fourier sums -/


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1460000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false
set_option maxRecDepth 4300
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function Finset Matrix BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.Control.Adeles.Pieces BUFM.PositiveBG.RealCohomology.Descent
open Fermat
namespace Jacobi
namespace Archimedean
variable {F L : Type u} [Field F] [Fintype F] [Field L] (φ : L →+* ℂ)

theorem finite_inv {x : L} {n : ℕ} (hn : 0 < n) (h : x ^ n = 1) :
    starRingEnd ℂ (φ x) = φ (x⁻¹) := by
  have ho : IsOfFinOrder (φ x) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,by rw [←map_pow,h,map_one]⟩
  rw [map_inv₀]
  symm
  apply inv_eq_of_mul_eq_one_right
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,ho.norm_eq_one,one_pow,Complex.ofReal_one]

theorem star_add (ψ : AddChar F L) (x : F) :
    starRingEnd ℂ (φ (ψ x)) = φ (ψ⁻¹ x) := by
  rw [AddChar.inv_apply,AddChar.map_neg_eq_inv]
  apply finite_inv φ (Fintype.card_pos (α:=F))
  rw [← AddChar.map_nsmul_eq_pow,card_nsmul_eq_zero,AddChar.map_zero_eq_one]

theorem star_mulchar (χ : MulChar F L) (x : F) :
    starRingEnd ℂ (φ (χ x)) = φ (χ⁻¹ x) := by
  rw [MulChar.inv_apply,Ring.inverse_eq_inv]
  rw [show χ x⁻¹ = (χ x)⁻¹ from map_inv₀ χ.toMonoidWithZeroHom x]
  by_cases h : x = 0
  · simp [h,MulChar.map_zero]
  apply finite_inv φ (Nat.sub_pos_of_lt (Fintype.one_lt_card (α:=F)))
  rw [← map_pow,FiniteField.pow_card_sub_one_eq_one _ h,map_one]

theorem gauss_abs {χ : MulChar F L} {ψ : AddChar F L} (hχ : χ ≠ 1) (hψ : ψ.IsPrimitive) :
    ‖φ (gaussSum χ ψ)‖ ^ 2 = (Fintype.card F : ℝ) := by
  have he : starRingEnd ℂ (φ (gaussSum χ ψ)) = φ (gaussSum χ⁻¹ ψ⁻¹) := by
    simp only [gaussSum,map_sum,map_mul,star_add,star_mulchar]
  rw [sq]
  conv_lhs => rhs; rw [←Complex.norm_conj]
  rw [← norm_mul,he,← map_mul,gaussSum_mul_gaussSum_eq_card hχ hψ,map_natCast,Complex.norm_natCast]

end Archimedean
end Jacobi
end BUFM.PoleProof
end




set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1460000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false
set_option maxRecDepth 4300
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function Finset Matrix BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.Control.Adeles.Pieces BUFM.PositiveBG.RealCohomology.Descent
open Fermat
namespace Jacobi
namespace Archimedean
variable {F L : Type u} [Field F] [Fintype F] [Field L] (φ : L →+* ℂ)

variable {J K E : Type u} [Fintype J] {m : ℕ} [NeZero m]
  [Field K] [Field E] {p : ℕ} [Fact p.Prime] [IsAlgClosed L] [CharZero L]
  [IsAlgClosed E] (e : F ≃+* ZMod p) (j : K →+* L)
  (ρ : rootsOfUnity m K ≃* rootsOfUnity m E)

theorem product_abs {χ : AddChar (ZMod m) (MulChar F L)}
    (hc : Injective χ) {ψ : AddChar F L} (hψ : ψ.IsPrimitive)
    (s : Characters J m) :
    ‖φ (∏ i, gauss χ ψ (s.val i))‖ ^ 2 =
      (Fintype.card F:ℝ)^Fintype.card J := by
  rw [map_prod,norm_prod,← Finset.prod_pow]
  have he (i : J) : ‖φ (gauss χ ψ (s.val i))‖ ^ 2 = (Fintype.card F:ℝ) := by
    rw [gauss,if_neg (s.prop.1 i),map_neg,norm_neg]
    exact gauss_abs φ (character_nontrivial hc (s.prop.1 i)) hψ
  simp only [he,Finset.prod_const,Finset.card_univ]

include e in
theorem scalar_abs (r : F →+* E) (d : m ∣ Fintype.card F-1)
    (hc : Fintype.card J = m) (s : Characters J m) :
    ((p:ℝ) * ‖φ (scalar j ρ p s)‖)^2 = (p:ℝ)^m := by
  haveI : Nonempty J := Fintype.card_pos_iff.mp (hc.symm ▸ NeZero.pos m)
  obtain ⟨ψ,hψ⟩ := exists_primitive F L
  have hp : Fintype.card F = p := (Fintype.card_congr e.toEquiv).trans (ZMod.card p)
  have H := gauss_coeff r d _ (faithful j ρ) s.prop.1 s.prop.2 hψ (kappa_value j ρ s.val)
    (ambient m p)
  rw [hp] at H
  change (p:L) * Fourier.coeff (fun g => (middle p (change J ρ g) : L))
    (Diamond.value (label j s.val)) = _ at H
  have hg : (Fintype.card (J → rootsOfUnity m K) : L) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have he : (p:L) * scalar j ρ p s =
      -((-1:L)^Fintype.card J * ∏ i, gauss (orbit r d (kappa j ρ)) ψ (s.val i)) := by
    rw [scalar,←mul_div_assoc,H,neg_mul,neg_div,mul_div_cancel_left₀ _ hg]
  have h := congrArg (fun a ↦ ‖φ a‖ ^ 2) he
  dsimp only at h
  rw [map_mul,map_natCast,norm_mul,Complex.norm_natCast,map_neg,norm_neg,map_mul,
    norm_mul,map_pow,norm_pow,map_neg,map_one,norm_neg,norm_one,one_pow,one_mul,
    product_abs φ (orbit_distinct r d (faithful j ρ)) hψ s,hp,hc] at h
  exact h

end Archimedean
end Jacobi
end BUFM.PoleProof
end




set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1460000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false
set_option maxRecDepth 4300
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function Finset Matrix BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.Control.Adeles.Pieces BUFM.PositiveBG.RealCohomology.Descent
open Fermat
namespace Jacobi
namespace Archimedean
open BUFM.PositiveBG SinglePlace.Hodge.TateFixed
open BUFM.PositiveBG.Crystalline.Rational.Logarithm.Change.Ground.Radicals.Tilt.Division.Fontaine.Ordinary

theorem archimedean (p : ℕ) [Fact p.Prime] : Nonempty (A p →+* ℂ) := by
  letI : Algebra.IsAlgebraic ℤ_[p] ℚ_[p] :=
    IsLocalization.isAlgebraic ℚ_[p] (nonZeroDivisors ℤ_[p])
  letI := Algebra.IsAlgebraic.trans ℤ_[p] ℚ_[p] (A p)
  letI : Finite (IsLocalRing.ResidueField ℤ_[p]) :=
    Finite.of_injective (PadicInt.residueField (p:=p)) PadicInt.residueField.injective
  have hi : Injective (algebraMap ℤ_[p] (A p)) :=
    (algebraMap ℚ_[p] (A p)).injective.comp (FaithfulSMul.algebraMap_injective _ ℚ_[p])
  obtain ⟨y⟩ := Coefficient.complex hi
  exact ⟨y.symm.toRingHom⟩

variable {F J K E L : Type u} [Field F] [Fintype F] [Fintype J] [Field L] [Field E]
  [Field K] [CharZero L] [IsAlgClosed L] [IsAlgClosed E] {m : ℕ} [NeZero m]
  {p : ℕ} [Fact p.Prime] (e : F ≃+* ZMod p) (r : F →+* E)
  (j : K →+* L) (ρ : rootsOfUnity m K ≃* rootsOfUnity m E)
  (δ : L →+* A p) (b : ℚ_[p] →+* L)

include e r δ in
theorem pure (d : m ∣ Fintype.card F-1)
    (hc : Fintype.card J = m) {n : Characters J m → ℕ} {a : Characters J m → ℤ_[p]ˣ}
    (h : ∀ t, b (slope_eigenvalue (a t) (n t)) = scalar j ρ p t) :
    same_weight a n := by
  obtain ⟨i⟩ := archimedean p
  let φ := i.comp δ
  intro x y _
  refine ⟨φ.comp b,1,Nat.one_pos,?_⟩
  simp only [pow_one,RingHom.comp_apply,h]
  have h₁ := (scalar_abs φ e j ρ r d hc x).trans (scalar_abs φ e j ρ r d hc y).symm
  have hp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  exact mul_left_cancel₀ hp.ne' ((sq_eq_sq₀ (by positivity) (by positivity)).mp h₁)

end Archimedean
end Jacobi
end BUFM.PoleProof
end




#print axioms BUFM.PoleProof.Jacobi.Archimedean.gauss_abs

#print axioms BUFM.PoleProof.Jacobi.Archimedean.scalar_abs

#print axioms BUFM.PoleProof.Jacobi.Archimedean.pure

