import LocalSpecialization
import CoreBatch00752

/-! # Specializing at an arbitrarily prescribed depth while preserving avoidance -/


set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open BUFM.Motion BUFM.Motion.Disc BUFM.Motion.Local BUFM.Motion.Etale
universe u v w
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
set_option linter.unusedSectionVars false
variable {k H K : Type u} [Field k] [NumberField k] [Field H] [NumberField H] [Algebra k H]
   [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharZero K]
   {m : ℕ} [NeZero m] {U : Base k m} {t : H} {ht : t^m ≠ 1}

section
variable (F : Type) [NormedField F] [IsUltrametricDist F]
open IsUltrametricDist

def ball : ValuationSubring F where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' := by
    intro a b ha hb
    change ‖a*b‖ ≤ 1
    rw [norm_mul]
    exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := norm_one.le
  add_mem' ha hb := (norm_add_le_max _ _).trans (max_le ha hb)
  zero_mem' := norm_zero.le.trans zero_le_one
  neg_mem' hx := (norm_neg _).le.trans hx
  mem_or_inv_mem' x := by
    by_cases h : ‖x‖ ≤ 1
    · exact Or.inl h
    · exact Or.inr (show ‖x⁻¹‖ ≤ 1 by rw [norm_inv];exact inv_le_one_of_one_le₀ (not_le.mp h).le)

theorem small_integral {F : Type} [NormedField F] [IsUltrametricDist F]
    {x : F} (hx : IsIntegral ℤ x) : ‖x‖ ≤ 1 := by
  let R := ball F
  have h : IsIntegral R x := hx.tower_top
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  rw [← ha]
  exact a.property
end

end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
end



set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open BUFM.Motion BUFM.Motion.Disc BUFM.Motion.Local BUFM.Motion.Etale
universe u v w
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
set_option linter.unusedSectionVars false
variable {k H K : Type u} [Field k] [NumberField k] [Field H] [NumberField H] [Algebra k H]
   [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharZero K]
   {m : ℕ} [NeZero m] {U : Base k m} {t : H} {ht : t^m ≠ 1}

open BUFM.PositiveBG.SinglePlace.Hodge.TateFixed
variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
  (e : AlgebraicClosure k →+* A ℓ)

variable (D : Cp.{0} ℓ) (f : AlgebraicClosure H →+* A ℓ)
open IsUltrametricDist

def localValue : H →+* D.C := (localEmbed f D).comp (algebraMap H (AlgebraicClosure H))

theorem local_integral (a : OK H) : ‖localValue D f a.val‖ ≤ 1 := by
  letI := ultra_cp D
  exact small_integral (IsIntegral.map (localValue D f).toIntAlgHom
    (show IsIntegral ℤ a.val from a.property))

def contraction : Ideal (OK H) := by
  letI := ultra_cp D
  refine { carrier := {a | ‖localValue D f a.val‖ < 1}, zero_mem' := ?_, add_mem' := ?_, smul_mem' := ?_ }
  · intro a b ha hb
    change ‖localValue D f (a.val+b.val)‖ < 1
    rw [map_add]
    exact (norm_add_le_max _ _).trans_lt (max_lt ha hb)
  · change ‖localValue D f 0‖ < 1
    rw [map_zero,norm_zero]
    exact zero_lt_one
  · intro a b hb
    change ‖localValue D f (a.val*b.val)‖ < 1
    rw [map_mul,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (local_integral D f a)).trans_lt hb

theorem contraction_prime : (contraction D f).IsPrime := by
  refine ⟨fun ht ↦ ?_,fun {a b} h ↦ ?_⟩
  · have h : (1:OK H) ∈ contraction D f := ht.symm ▸ Submodule.mem_top
    change ‖localValue D f 1‖ < 1 at h
    rw [map_one,norm_one] at h
    exact lt_irrefl _ h
  · change ‖localValue D f (a.val*b.val)‖ < 1 at h
    rw [map_mul,norm_mul] at h
    by_contra! hn
    exact not_le.mpr h (one_le_mul_of_one_le_of_one_le (not_lt.mp hn.1) (not_lt.mp hn.2))

theorem prime_mem : (ℓ : OK H) ∈ contraction D f := by
  change ‖localValue D f ((OK H).val (ℓ : OK H))‖ < 1
  rw [map_natCast,map_natCast,magnitude D,PadicInt.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hℓ.out.one_lt)

end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
end




set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open BUFM.Motion BUFM.Motion.Disc BUFM.Motion.Local BUFM.Motion.Etale
universe u v w
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
set_option linter.unusedSectionVars false
variable {k H K : Type u} [Field k] [NumberField k] [Field H] [NumberField H] [Algebra k H]
   [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharZero K]
   {m : ℕ} [NeZero m] {U : Base k m} {t : H} {ht : t^m ≠ 1}

open BUFM.PositiveBG.SinglePlace.Hodge.TateFixed
variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
  (e : AlgebraicClosure k →+* A ℓ)

variable (D : Cp.{0} ℓ) (f : AlgebraicClosure H →+* A ℓ)
open IsUltrametricDist

def valuation : Place H :=
  ⟨contraction D f,contraction_prime D f,by
    intro hz
    have h := prime_mem D f
    rw [hz,Ideal.mem_bot] at h
    exact (show (ℓ:OK H) ≠ 0 by exact_mod_cast hℓ.out.ne_zero) h⟩

theorem below_valuation : Primes.below (valuation D f) = ℓ := by
  let P := (valuation D f).val
  letI : P.IsPrime := (valuation D f).property.1
  have h : (ℓ : (OK H) ⧸ P) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk P)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (prime_mem D f)
  letI := (CharP.charP_iff_prime_eq_zero hℓ.out).mpr h
  exact ringChar.eq ((OK H) ⧸ P) ℓ

theorem lt_of_small {x y : H} (h : Specialization.Small (valuation D f) x y) :
    ‖localValue D f x‖ < ‖localValue D f y‖ := by
  obtain ⟨hy,a,b,ha,hb,hab⟩ := h
  have h₁ : ‖localValue D f a.val‖ < 1 := ha
  have h₂ : ‖localValue D f b.val‖ = 1 := le_antisymm
    (local_integral D f b) (not_lt.mp hb)
  have hh := congrArg (fun z ↦ ‖localValue D f z‖) hab
  dsimp only at hh
  rw [map_mul,map_mul,norm_mul,norm_mul,h₂,mul_one] at hh
  rw [hh]
  exact mul_lt_of_lt_one_right (norm_pos_iff.mpr ((map_ne_zero _).mpr hy)) h₁

theorem depth_of_small {N : ℕ}
    (h : ∀ v : Place H, Primes.below v = ℓ → Specialization.Small v t ((ℓ:H)^N)) :
    depth D f t N := by
  have h₁ := lt_of_small D f (h _ (below_valuation D f))
  rw [map_pow,map_natCast] at h₁
  exact h₁

end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
end



set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open BUFM.Motion BUFM.Motion.Disc BUFM.Motion.Local BUFM.Motion.Etale
universe u v w
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
set_option linter.unusedSectionVars false
variable {k H K : Type u} [Field k] [NumberField k] [Field H] [NumberField H] [Algebra k H]
   [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharZero K]
   {m : ℕ} [NeZero m] {U : Base k m} {t : H} {ht : t^m ≠ 1}

open Specialization Completions Avoidance
variable {p ℓ r : ℕ} {bad : Set ℕ}
  {F : Type u} [Field F] [NumberField F] [Algebra F k]
  {B : AlgebraicField k} {C : AlgebraicField F}
  (X : Specialization.Family k) (N : ℕ)


def Close (ℓ N : ℕ) (t : H) := ∀ v : Place H, Primes.below v = ℓ →
    Specialization.Small v t ((ℓ : H)^N)

theorem Close.basic (h : Close ℓ N t) : ∀ v : Place H, Primes.below v = ℓ →
    Specialization.Small v t 1 := by
  intro v hv
  obtain ⟨_,a,b,ha,hb,he⟩ := h v hv
  refine ⟨one_ne_zero, (ℓ : OK H)^N*a,b, Ideal.mul_mem_left _ _ ha,hb,?_⟩
  rw [he,one_mul]
  change _ = (OK H).val ((ℓ : OK H)^N*a)
  rw [map_mul,map_pow,map_natCast]
  rfl

def denom (ℓ q : ℕ) : X.A := if q = ℓ then (ℓ:X.A)^N else X.t

theorem witnesses (hp : p.Prime) (hl : ℓ.Prime) (hr : r.Prime) :
    ∀ q ∈ ({p,ℓ,r} : Finset ℕ), q.Prime ∧
      ∃ P : X.A →ₐ[k] AlgebraicClosure k,
      P (denom X N ℓ q) ≠ 0 ∧
      P (X.num ℓ q) = (q : AlgebraicClosure k) * P (denom X N ℓ q) := by
  intro q hq
  have h : q.Prime := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl <;> assumption
  refine ⟨h,?_⟩
  by_cases he : q = ℓ
  · subst q
    simp only [denom,Specialization.Family.num,if_true,map_pow,map_natCast]
    have hx : ((ℓ : AlgebraicClosure k)^(N+1))^X.degree ≠ 1 := by
      rw [← pow_mul,← Nat.cast_pow,← Nat.cast_one (R:=AlgebraicClosure k),Ne,Nat.cast_inj]
      exact (one_lt_pow₀ hl.one_lt (Nat.mul_pos (Nat.succ_pos _) X.pos).ne').ne'
    obtain ⟨P,hP⟩ := X.onto _ hx
    exact ⟨P,pow_ne_zero _ (by exact_mod_cast hl.ne_zero),hP.trans (pow_succ' _ _)⟩
  simp only [denom,Specialization.Family.num,if_neg he]
  exact X.negative h

end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
end




set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open BUFM.Motion BUFM.Motion.Disc BUFM.Motion.Local BUFM.Motion.Etale
universe u v w
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
set_option linter.unusedSectionVars false
variable {k H K : Type u} [Field k] [NumberField k] [Field H] [NumberField H] [Algebra k H]
   [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharZero K]
   {m : ℕ} [NeZero m] {U : Base k m} {t : H} {ht : t^m ≠ 1}

open Specialization Completions Avoidance
variable {p ℓ r : ℕ} {bad : Set ℕ}
  {F : Type u} [Field F] [NumberField F] [Algebra F k]
  {B : AlgebraicField k} {C : AlgebraicField F}
  (X : Specialization.Family k) (N : ℕ)

open IntermediateField
theorem select (M : Approximation.{u}) (hK : RealBase k) (hX : RealPoints k X.A)
    (hp : p.Prime) (hl : ℓ.Prime) (hne : p ≠ ℓ) (hr : Further p ℓ X.degree bad r)
    (hf : FiniteDimensional k B) (hg : IsGalois k B) :
    ∃ (L : Type u) (_ : Field L) (_ : NumberField L) (_ : Algebra k L)
      (_ : IsGalois k L) (W : FieldView k L) (P : X.A →ₐ[k] L),
      RealBase L ∧ W.subfield.fieldRange ⊓ B = ⊥ ∧ Signs p ℓ r (P X.t) ∧ Close ℓ N (P X.t) := by
  obtain ⟨L,f,n,a,g,W,P,hL,hd,hs⟩ :=
    M k hK X.A X.smooth X.connected hX _ _ _ (witnesses X N hp hl hr.prime) B hf hg
  refine ⟨L,f,n,a,g,W,P,hL,hd,?_⟩
  have ht : Close ℓ N (P X.t) := by
    simpa [Close,Specialization.Family.num,denom] using hs ℓ (by simp)
  refine ⟨⟨?_,?_,ht.basic N⟩,ht⟩
  · simpa only [Specialization.Family.num,denom,if_neg hne,map_one] using hs p (by simp)
  · simpa only [Specialization.Family.num,denom,if_neg hr.aux,map_one] using hs r (by simp)

theorem select_above (M : Approximation.{u}) (W : FieldView F k)
    (hK : RealBase k) (hX : RealPoints k X.A)
    (hp : p.Prime) (hl : ℓ.Prime) (hne : p ≠ ℓ) (hr : Further p ℓ X.degree bad r)
    (hC : FiniteDimensional F C) (hW : W.subfield.fieldRange ⊓ C = ⊥)
    (hB : FiniteDimensional k B) :
    ∃ (L : Type u) (_ : Field L) (_ : NumberField L) (_ : Algebra k L)
      (_ : Algebra F L) (_ : IsScalarTower F k L) (_ : IsGalois k L)
      (V : FieldView k L) (P : X.A →ₐ[k] L), RealBase L ∧
      V.subfield.fieldRange ⊓ B = ⊥ ∧ (W.tower V).subfield.fieldRange ⊓ C = ⊥ ∧
      Signs p ℓ r (P X.t) ∧ Close ℓ N (P X.t) := by
  obtain ⟨D,hD,h⟩ := W.simultaneous_avoidance hW hC hB
  let D' := normalClosure k D (AlgebraicClosure k)
  haveI : FiniteDimensional k D' := by unfold D'; infer_instance
  haveI : IsGalois k D' := by unfold D'; infer_instance
  obtain ⟨L,f,n,a,g,V,P,hL,hd,hs⟩ :=
    select X N M hK hX hp hl hne hr (B := D') inferInstance inferInstance
  letI : Algebra F L := Algebra.compHom L (algebraMap F k)
  letI : IsScalarTower F k L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hi : V.subfield.fieldRange ⊓ D = ⊥ :=
    eq_bot_iff.mpr ((inf_le_inf_left _ (le_normalClosure D)).trans hd.le)
  obtain ⟨h₁,h₂⟩ := h L V hi
  exact ⟨L,f,n,a,inferInstance,inferInstance,g,V,P,hL,h₁,h₂,hs⟩


end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
end



set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open BUFM.Motion BUFM.Motion.Disc BUFM.Motion.Local BUFM.Motion.Etale
universe u v w
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
set_option linter.unusedSectionVars false
variable {k H K : Type u} [Field k] [NumberField k] [Field H] [NumberField H] [Algebra k H]
   [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharZero K]
   {m : ℕ} [NeZero m] {U : Base k m} {t : H} {ht : t^m ≠ 1}

open BUFM.PositiveBG.SinglePlace.Hodge.TateFixed
variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
  (e : AlgebraicClosure k →+* A ℓ)

open BUFM.Sen BUFM.Sen.Rational
universe w₁
variable (D : Cp.{0} ℓ)
  {ι : Type w₁} [Fintype ι] [DecidableEq ι]
  {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ]
  (a : Γ ≃ₜ* Aut (fibre U)) (p₀ : Path U (initial k m))
  (ρ : Γ →* Matrix ι ι ℚ_[ℓ]) (n : ι → ℕ)

open Specialization Completions Avoidance
variable {p r : ℕ} {bad : Set ℕ}
  {F : Type u} [Field F] [NumberField F] [Algebra F k]
  {B : AlgebraicField k} {C : AlgebraicField F}

theorem choose_specialization (X : Specialization.Family k)
    (M : Approximation.{u}) (W : FieldView F k)
    (hK : RealBase k) (hX : RealPoints k X.A)
    (hp : p.Prime) (hne : p ≠ ℓ) (hr : Further p ℓ X.degree bad r)
    (hC : FiniteDimensional F C) (hW : W.subfield.fieldRange ⊓ C = ⊥)
    (hB : FiniteDimensional k B) (hm : X.degree = m)
    (R : (k →+* A ℓ) → Γ →* Matrix ι ι ℚ_[ℓ]) (w : (k →+* A ℓ) → ι → ℕ)
    (hs : ∀ j : k →+* A ℓ, ∃ N, around (viewpoint j) D a p₀ (R j) (w j) N) :
    ∃ (L : Type u) (_ : Field L) (_ : NumberField L) (_ : Algebra k L)
      (_ : Algebra F L) (_ : IsScalarTower F k L) (_ : IsGalois k L)
      (V : FieldView k L) (P : X.A →ₐ[k] L), RealBase L ∧
      V.subfield.fieldRange ⊓ B = ⊥ ∧ (W.tower V).subfield.fieldRange ⊓ C = ⊥ ∧
      Signs p ℓ r (P X.t) ∧ ∃ ht : (P X.t)^m ≠ 1, ∀ (f : AlgebraicClosure L →+* A ℓ)
      (q : Path U ht), matched (centre f k) a p₀
        (R (baseOf k f)) (w (baseOf k f)) f q (centre_spec f) := by
  obtain ⟨N,hN⟩ := uniform D a p₀ R w hs
  obtain ⟨L,f,n,b,c,s,g,V,P,hL,h₁,h₂,ht,h₀⟩ :=
    select_above X N M W hK hX hp hℓ.out hne hr hC hW hB
  refine ⟨L,f,n,b,c,s,g,V,P,hL,h₁,h₂,ht,by rw [← hm]; exact X.smooth_parameter P,?_⟩
  intro e q
  exact hN e (depth_of_small D e h₀) q

end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
end



#print axioms BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath.depth_of_small

#print axioms BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath.select_above

#print axioms BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath.choose_specialization

