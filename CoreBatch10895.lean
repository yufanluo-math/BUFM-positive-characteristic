import CoreBatch10770
import CoreBatch10889
import CoreBatch00682


-- ClassNormImage
section



/-! The idèle class group norm image in the notation of global class field theory. -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000

namespace LocalWD
variable {K : Type u} [Field K] [NumberField K]
open Dwork.Hecke SinglePlace.Induction GlobalArtin
open scoped NumberField SinglePlace.Induction.QuadraticData
open scoped ComplexConjugate
namespace Infinity
open DirectArtin
open SinglePlace.Induction.CMNorm NormSymbol
namespace Global
variable {P : LocalSymbols.{u}} {L : Type u} [Field L] [NumberField L] [Algebra K L]
    {Z : FieldView K L} {C : ClassChar K}

namespace NormClasses

def classNorm (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] : Subgroup (classes K) :=
  (productClass K L).range.comap (extendClass K L)

variable [IsGalois K L]

theorem classNorm_iff (a : fullGroup K) :
    project K a ∈ classNorm K L ↔ PrincipalNorm L a := by
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective (principal L).range z
    obtain ⟨u,hu⟩ := norm_descent a b hz.symm
    exact ⟨u,b,hu⟩
  · rintro ⟨u,b,h⟩
    refine ⟨project L b,?_⟩
    rw [product_project,← (norm_formula _ _).mp h,← extend_project,
      map_div,project_principal,div_one]

theorem classNorm_eq : classNorm K L = image K L := by
  ext z
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (principal K).range z
  exact (classNorm_iff a).trans (project_mem a).symm

end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- ClassNormLaw
section


/-! Global reciprocity and existence for the norm on idèle classes. -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000

namespace LocalWD
variable {K : Type u} [Field K] [NumberField K]
open Dwork.Hecke SinglePlace.Induction GlobalArtin
open scoped NumberField SinglePlace.Induction.QuadraticData
open scoped ComplexConjugate
namespace Infinity
open DirectArtin
open SinglePlace.Induction.CMNorm NormSymbol
namespace Global
variable {P : LocalSymbols.{u}} {L : Type u} [Field L] [NumberField L] [Algebra K L]
    {Z : FieldView K L} {C : ClassChar K}

namespace NormClasses

structure ClassNormLaw (P : LocalSymbols.{u}) (K : Type u) [Field K] [NumberField K] : Prop where
  symbol : ∀ (L : Type u) [Field L] [NumberField L] [Algebra K L] [IsGalois K L],
    commutative K L → ∃ Z : FieldView K L,
    InQuotient (T:=(L ≃ₐ[K] L)) (classNorm K L) (fun e ↦
      ∀ (v : Place K) (x : (panel v).Fˣ), ∃ σ : GK K,
        projection (GK K) σ = P.contribution v x ∧
        e (project K (finitePart K (slot v x))) =
          Step.restriction Z σ)
  existence : ∀ (D : Subgroup (classes K)), D.FiniteIndex → IsClosed (D : Set (classes K)) →
    ∃ (L : Type u) (_ : Field L) (_ : NumberField L) (_ : Algebra K L)
      (_ : IsGalois K L), commutative K L ∧ D = classNorm K L


theorem ClassNormLaw.quotients (R : ClassNormLaw P K) : ClassFieldTheorems P K where
  symbol L _ _ _ _ Z hc := by
    obtain ⟨Y,ho,e,he⟩ := R.symbol L hc
    rw [← classNorm_eq]
    refine ⟨ho,e,?_⟩
    intro v x τ hτ
    obtain ⟨σ,hσ,k⟩ := he v x
    exact k.trans (unique_symbol Y Z hc (hσ.trans hτ.symm))
  existence D hi ho := by
    obtain ⟨E,f,n,a,i,h,hD⟩ := R.existence D hi (D.isClosed_of_isOpen ho)
    exact ⟨E,f,n,a,i,h,hD.trans classNorm_eq⟩

theorem allQuotients (R : ∀ (E : Type u) [Field E] [NumberField E], ClassNormLaw P E) :
    ∀ (E : Type u) [Field E] [NumberField E], ClassFieldTheorems P E :=
  fun E _ _ ↦ (R E).quotients

end NormClasses
end Global
end Infinity
end LocalWD
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

end


-- EulerCoordinate
section


/-! # The diagonal Lefschetz factor in one coordinate -/
noncomputable section
namespace BUFM.Singular.Central.Fourier
open Matrix Module Finset
open BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.PositiveBG.RealCohomology.Descent
open BUFM.Control.Adeles.Pieces
open scoped Classical
universe u
set_option maxHeartbeats 5250000
set_option synthInstance.maxHeartbeats 430000

variable {K E J W : Type u} [Field K] [Field E] [Fintype J] [Fintype W] [DecidableEq W]
    {m : ℕ} [NeZero m] {ξ : Kˣ} (j : K →+* E) (hx : IsPrimitiveRoot ξ m)

theorem weight_zero (z : rootsOfUnity m K) : eigenvalue j (0 : ZMod m) z = 1 := by
  change j (z.val.val ^ (0 : ZMod m).val) = 1
  rw [ZMod.val_zero,pow_zero,map_one]

include hx in
theorem weight_sum (b : ZMod m) :
    ∑ z : rootsOfUnity m K, eigenvalue j b z⁻¹ = if b = 0 then (m:E) else 0 := by
  by_cases hb : b = 0
  · simp [hb,weight_zero,hx.card_rootsOfUnity']
  rw [if_neg hb,← Equiv.sum_comp (Equiv.inv (rootsOfUnity m K))]
  simp only [Equiv.inv_apply,inv_inv]
  apply sum_hom_units_eq_zero
  intro h
  apply hb
  apply Dwork.Fermat.injective_of_differences (separates j.injective hx)
  exact h.trans (MonoidHom.ext fun z ↦ (weight_zero j z).symm)

def kernel (a z : rootsOfUnity m K) : E :=
  (if z = a then (m:E) else 0) - 1

include hx in
theorem local_sum (b : ZMod m) (a : rootsOfUnity m K) :
    (∑ z, eigenvalue j b z⁻¹ * kernel a z) =
      if b = 0 then 0 else (m:E) * eigenvalue j b a⁻¹ := by
  simp only [kernel,mul_sub,mul_one,mul_ite,mul_zero,sum_sub_distrib,
    sum_ite_eq',mem_univ,if_true,weight_sum j hx]
  by_cases hb : b = 0
  · simp [hb,weight_zero]
  · simp [hb,mul_comm]

end BUFM.Singular.Central.Fourier
end

end


-- EulerProduct
section


/-! # Fourier transform of the product over all coordinates -/
noncomputable section
namespace BUFM.Singular.Central.Fourier
open Matrix Module Finset
open BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.PositiveBG.RealCohomology.Descent
open BUFM.Control.Adeles.Pieces
open scoped Classical
universe u
set_option maxHeartbeats 5250000
set_option synthInstance.maxHeartbeats 430000

variable {K E J W : Type u} [Field K] [Field E] [Fintype J] [Fintype W] [DecidableEq W]
    {m : ℕ} [NeZero m] {ξ : Kˣ} (j : K →+* E) (hx : IsPrimitiveRoot ξ m)

omit [NeZero m] in
theorem eval (t : J → ZMod m) (z : J → rootsOfUnity m K) :
    Diamond.value (label j t) z = ∏ i, eigenvalue j (t i) (z i) := by
  change j (∏ i, eigenvalue (RingHom.id K) (t i) (z i)) = _
  rw [map_prod]
  rfl

include hx in
theorem one_colour (t : J → ZMod m) (ht : ∑ i, t i = 0) (a : rootsOfUnity m K) :
    (∑ z : J → rootsOfUnity m K, Diamond.value (label j t) z⁻¹ *
      (∏ i, kernel a (z i) : E)) =
      if ∀ i, t i ≠ 0 then (Fintype.card (J → rootsOfUnity m K) : E) else 0 := by
  simp only [eval,Pi.inv_apply,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i z ↦ eigenvalue j (t i) z⁻¹ * kernel a z)]
  simp only [local_sum j hx]
  by_cases h : ∀ i, t i ≠ 0
  · simp only [if_neg (h _),prod_mul_distrib,prod_const,card_univ,if_pos h,Fintype.card_fun,
      hx.card_rootsOfUnity',Nat.cast_pow]
    have hh := ProjectiveBetti.neutral (t:=t) j ht
      (show ProjectiveBetti.constant J m K a⁻¹ ∈ (ProjectiveBetti.constant J m K).range from
        ⟨a⁻¹,rfl⟩)
    have hs : (∏ i, eigenvalue j (t i) a⁻¹) = 1 := by
      change (∏ i, eigenvalue j (t i) (ProjectiveBetti.constant J m K a⁻¹ i)) = _
      rw [←eval]
      exact congrArg Units.val (show label j t _ = 1 from hh)
    rw [hs,mul_one]
  · rw [if_neg h]
    push_neg at h
    obtain ⟨i,hi⟩ := h
    exact prod_eq_zero (mem_univ i) (if_pos hi)

def EulerSum (E : Type u) [Field E] (z : J → rootsOfUnity m K) : E :=
  ∑ a, ∏ i, kernel a (z i)

include hx in
theorem all_colours (t : J → ZMod m) (ht : ∑ i, t i = 0) :
    (∑ z, Diamond.value (label j t) z⁻¹ * EulerSum E z) =
    (m:E) * (if ∀ i, t i ≠ 0 then (Fintype.card (J → rootsOfUnity m K) : E) else 0) := by
  simp only [EulerSum,mul_sum]
  rw [sum_comm]
  simp only [one_colour j hx t ht,sum_const,card_univ,hx.card_rootsOfUnity',
    nsmul_eq_mul]

end BUFM.Singular.Central.Fourier
end

end


-- EulerCounting
section


/-! # Euler characteristic of each homogeneous fixed locus -/
noncomputable section
namespace BUFM.Singular.Central.Fourier
open Matrix Module Finset
open BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.PositiveBG.RealCohomology.Descent
open BUFM.Control.Adeles.Pieces
open scoped Classical
universe u
set_option maxHeartbeats 5250000
set_option synthInstance.maxHeartbeats 430000

variable {K E J W : Type u} [Field K] [Field E] [Fintype J] [Fintype W] [DecidableEq W]
    {m : ℕ} [NeZero m] {ξ : Kˣ} (j : K →+* E) (hx : IsPrimitiveRoot ξ m)

def blockSize (z : J → rootsOfUnity m K) (a : rootsOfUnity m K) : ℕ :=
  (univ.filter fun i ↦ z i = a).card

theorem blocks (z : J → rootsOfUnity m K) :
    ∑ a, blockSize z a = Fintype.card J := by
  rw [← card_univ]
  exact (card_eq_sum_card_fiberwise (f:=z) (fun _ _ ↦ mem_univ _)).symm

def euler (m : ℕ) : ℕ → ℤ
  | 0 => 0
  | n+1 => (m:ℤ) * n + (1 - (m:ℤ)) * euler m n

omit [NeZero m] in
theorem euler_formula (r : ℕ) :
    (m:ℤ) * euler m r = (m:ℤ) * r + (1-(m:ℤ)) ^ r - 1 := by
  induction r with
  | zero => simp [euler]
  | succ r ih =>
    rw [euler,mul_add,mul_left_comm (m:ℤ) (1-(m:ℤ)),ih,pow_succ,Nat.cast_succ]
    ring

omit [NeZero m] in
theorem kernel_prod (hJ : Fintype.card J = m) (ho : Odd m)
    (z : J → rootsOfUnity m K) (a : rootsOfUnity m K) :
    (∏ i, kernel a (z i) : E) = -((1-(m:E)) ^ blockSize z a) := by
  have hg (i : J) : (kernel a (z i) : E) =
      -(if z i = a then (1-(m:E)) else 1) := by
    by_cases hi : z i = a <;> simp [kernel,hi]
  simp_rw [hg]
  rw [prod_neg,card_univ,hJ,ho.neg_one_pow,neg_one_mul]
  congr 1
  rw [← prod_filter,prod_const]
  rfl

include hx in
theorem total (hJ : Fintype.card J = m) (z : J → rootsOfUnity m K) :
    (m:ℤ) * ((m:ℤ)-1 - ∑ a, euler m (blockSize z a)) =
      -∑ a, (1-(m:ℤ)) ^ blockSize z a := by
  rw [mul_sub,mul_sum]
  simp only [euler_formula,sum_sub_distrib,sum_add_distrib,← mul_sum,
    ← Nat.cast_sum,blocks,hJ,sum_const,card_univ,hx.card_rootsOfUnity',nsmul_eq_mul]
  ring

end BUFM.Singular.Central.Fourier
end

end


-- EulerMultiplicity
section


/-! # Fermat multiplicity from the integral Lefschetz identity -/
noncomputable section
namespace BUFM.Singular.Central.Fourier
open Matrix Module Finset
open BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.PositiveBG.RealCohomology.Descent
open BUFM.Control.Adeles.Pieces
open scoped Classical
universe u
set_option maxHeartbeats 5250000
set_option synthInstance.maxHeartbeats 430000

variable {K E J W : Type u} [Field K] [Field E] [Fintype J] [Fintype W] [DecidableEq W]
    {m : ℕ} [NeZero m] {ξ : Kˣ} (j : K →+* E) (hx : IsPrimitiveRoot ξ m)

open BUFM.PositiveBG.SinglePlace.Middle
open BUFM.PositiveBG.RealCohomology.IntegralPencil.RealLabels
open ProjectiveBetti
variable [CharZero E] (A : GroupModScalars J m K →* Matrix W W ℤ)

def TraceIdentity (E : Type u) [Field E] (A : GroupModScalars J m K →* Matrix W W ℤ) : Prop :=
  ∀ z, (m:E) * (bettiAt E (pull A) z).trace = EulerSum E z

include hx in
theorem trace_cut (h : TraceIdentity E A) (t : J → ZMod m) (ht : ∑ i, t i = 0) :
    (cut (bettiAt E (pull A)) (label j t)).trace = if ∀ i, t i ≠ 0 then (1:E) else 0 := by
  let n := Fintype.card (J → rootsOfUnity m K)
  have hn : (n:E) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hm : (m:E) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  apply mul_left_cancel₀ (mul_ne_zero hm hn)
  rw [cut,Matrix.trace_sum,mul_sum]
  calc
    _ = ∑ z, Diamond.value (label j t) z⁻¹ * EulerSum E z := by
      apply sum_congr rfl
      intro z _
      rw [Matrix.trace_smul,smul_eq_mul,←h z]
      change (m:E) * n * (_ / (n:E) * _) = _
      rw [mul_assoc,←mul_assoc (n:E),mul_div_cancel₀ _ hn,mul_left_comm]
    _ = _ := by
      rw [all_colours j hx t ht]
      split <;> simp only [n,mul_one,mul_zero]

include hx in
theorem dimensions_of_trace (h : TraceIdentity E A) : dimensions A j := by
  intro t ht
  rw [← weight_pull]
  apply Nat.cast_injective (R:=E)
  rw [← dimension,trace_cut j hx A h t ht]
  split <;> simp

end BUFM.Singular.Central.Fourier
end

end


-- EulerLefschetz
section



/-! # The integral trace identity and scalar extension -/
noncomputable section
namespace BUFM.Singular.Central.Fourier
open Matrix Module Finset
open BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.PositiveBG.RealCohomology.Descent
open BUFM.Control.Adeles.Pieces
open scoped Classical
universe u
set_option maxHeartbeats 5250000
set_option synthInstance.maxHeartbeats 430000

variable {K E J W : Type u} [Field K] [Field E] [Fintype J] [Fintype W] [DecidableEq W]
    {m : ℕ} [NeZero m] {ξ : Kˣ} (j : K →+* E) (hx : IsPrimitiveRoot ξ m)

open BUFM.PositiveBG.SinglePlace.Middle
open BUFM.PositiveBG.RealCohomology.IntegralPencil.RealLabels
open ProjectiveBetti
variable [CharZero E] (A : GroupModScalars J m K →* Matrix W W ℤ)

def Lefschetz (A : GroupModScalars J m K →* Matrix W W ℤ) : Prop :=
  ∀ z, (pull A z).trace = (m:ℤ)-1 - ∑ a, euler m (blockSize z a)

omit [CharZero E] in
theorem trace_in_field (z : J → rootsOfUnity m K) :
    (bettiAt E (pull A) z).trace = ((pull A z).trace : E) :=
  (AddMonoidHom.map_trace (Int.castRingHom E) (pull A z)).symm

include hx in
theorem trace_identity (hJ : Fintype.card J = m) (ho : Odd m) (h : Lefschetz A) :
    TraceIdentity E A := by
  intro z
  rw [trace_in_field,h z,← Int.cast_natCast (R:=E) m,← Int.cast_mul,total hx hJ]
  simp only [EulerSum,kernel_prod hJ ho,sum_neg_distrib,Int.cast_neg,Int.cast_sum,
    Int.cast_pow,Int.cast_sub,Int.cast_one,Int.cast_natCast]

include hx in
theorem dimensions_of_fixed (hJ : Fintype.card J = m) (ho : Odd m) (h : Lefschetz A) :
    dimensions A j :=
  dimensions_of_trace j hx A (trace_identity hx A hJ ho h)

end BUFM.Singular.Central.Fourier
end

end


-- HomologyQuotient
section



/-! # Descent of singular homology through projective coordinates -/

noncomputable section
namespace BUFM.Singular.Central
open Matrix Fermat
open scoped Classical
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 440000
universe u v w

open BUFM.PositiveBG.RealCohomology.Descent.ProjectiveBetti
variable {α : Type u} [Fintype α]
variable {J W : Type u} [Fintype J] [Fintype W] [DecidableEq W] {m : ℕ} [NeZero m]
  {R : Type u} [Field R] (B : (W → ℤ) ≃+ H (Fibre m J) (m-3))
  (j : R →+* ℂ) (e : J ≃ α)

def relabel (m : ℕ) (R : Type u) [Field R] (e : J ≃ α) :
    (α → rootsOfUnity m R) →* (J → rootsOfUnity m R) where
  toFun z := z ∘ e
  map_one' := rfl
  map_mul' _ _ := rfl

def projectiveAction : GroupModScalars α m R →* Matrix W W ℤ :=
  QuotientGroup.lift (constant α m R).range
    ((diagonalAction B j).comp (relabel m R e)) (by
      rintro z ⟨a,rfl⟩
      exact constant_matrix B j a)

theorem projectiveAction_pull : pull (projectiveAction B j e) =
    (diagonalAction B j).comp (relabel m R e) := by
  exact MonoidHom.ext fun _ ↦ rfl

theorem projectiveAction_apply (z : α → rootsOfUnity m R) :
    pull (projectiveAction B j e) z = diagonalAction B j (z ∘ e) := by
  rw [projectiveAction_pull]
  rfl

end BUFM.Singular.Central
end

end
