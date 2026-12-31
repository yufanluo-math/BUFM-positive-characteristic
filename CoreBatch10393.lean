import CoreBatch10389
import CoreBatch10390
import CoreBatch00331
import Mathlib.LinearAlgebra.Dual.Lemmas


-- Positive.RationalDegreesForAnArbitraryFilteredFrobeniusSpace
section




/-! # The numerical weak admissibility test for any rational filtered space -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000

open BUFM.Periods.Weil.Splitting BUFM.PositiveBG.Crystalline
variable {K L V R D : Type u} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [CommRing R] [Algebra K R] [Field D] [Algebra K D]

def preserved (ψ : V → V) (C : Submodule K V) := ∀ x ∈ C, ψ x ∈ C

def hodge (f : ℤ → Submodule L (L ⊗[K] V)) (C : Submodule K V) : ℚ :=
  ∑ᶠ j : ℤ, (j:ℚ) *
    Coefficient.Source.AllSteps.size (L:=L) (V:=L ⊗[K] V) (C.baseChange L) (f j) (f (j+1))

def newton [FiniteDimensional K V] (v : K → ℚ) (ψ : V → V)
    (C : Submodule K V) (h : preserved ψ C) : ℚ :=
  letI : Module.Free K C := Module.Free.of_divisionRing K C
  let b := Module.finBasis K C
  v (Basis.det (M:=↥C) b (fun i ↦ ⟨ψ (b i).val,h _ (b i).property⟩))

def numerical [FiniteDimensional K V] (v : K → ℚ) (ψ : V → V)
    (f : ℤ → Submodule L (L ⊗[K] V)) (C : Submodule K V) : Prop :=
  ∃ h : preserved ψ C, hodge f C = newton v ψ C h ∧
    ∀ B ≤ C, ∀ hb : preserved ψ B, hodge f B ≤ newton v ψ B hb

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.TheFilteredPeriodTrivializationCriterionInArbitraryDimension
section


/-! # The crystalline criterion on all finite filtered Frobenius modules over a local field -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000

open BUFM.Periods.Weil.Splitting BUFM.PositiveBG.Crystalline
variable {K L V R D : Type u} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [CommRing R] [Algebra K R] [Field D] [Algebra K D]

variable {k : Type v} [Field k] [Algebra k R] [Algebra k K]

def periodStep (l : L →ₐ[K] D) (Λ : ℤ → Set D) (f : ℤ → Submodule L (L ⊗[K] V))
    (a : ℤ) : Set (D ⊗[K] V) :=
  ↑(Submodule.span K {x | ∃ (n : ℤ) (b : D), b ∈ Λ (a - n) ∧
    ∃ y ∈ f n, b • push l y = x})

def scalarRing (i : R →ₐ[K] D) (k : Type v) [Field k] [Algebra k R] : Algebra k D :=
  (i.toRingHom.comp (algebraMap k R)).toAlgebra

def overGround (i : R →ₐ[K] D) (k : Type v) [Field k] [Algebra k R] :
    letI := scalarRing i k
    R →ₐ[k] D :=
  letI := scalarRing i k
  { __ := i.toRingHom
    commutes' _ := rfl }

def criterion (φ : R →ₐ[k] R) (i : R →ₐ[K] D) (l : L →ₐ[K] D)
    (Λ : ℤ → Set D) (σ : K ≃ₐ[k] K) (v : K → ℚ) : Prop :=
  letI := scalarRing i k
  ∀ (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ψ : V → V) (f : ℤ → Submodule L (L ⊗[K] V)),
    Function.Injective ψ → (∀ x y, ψ (x+y) = ψ x + ψ y) →
    (∀ a x, ψ (a • x) = σ a • ψ x) →
    Antitone f → (∃ a, f a = ⊤) → (∃ b, f b = ⊥) →
    ∀ T : (R ⊗[K] V) → (R ⊗[K] V),
      (∀ x y, T (x+y) = T x + T y) →
      (∀ a x, T (a ⊗ₜ[K] x) = φ a ⊗ₜ[K] ψ x) →
      ∀ C : Submodule K V, numerical v ψ f C ↔
        split φ (overGround i k) i Λ T (periodStep l Λ f) C

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.ALastFiltrationVectorOutsideAPrescribedSubspace
section



/-! # A last filtration vector and a separating functional -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000

namespace Retraction
variable {L X : Type u} [Field L] [AddCommGroup X] [Module L X]
    {f : ℤ → Submodule L X} {U : Submodule L X}

theorem last_outside (hf : Antitone f) (lo : ∃ i, f i = ⊤) (hi : ∃ i, f i = ⊥)
    (hu : U ≠ ⊤) :
    ∃ y : X, y ∉ U ∧ ∀ j, f j ≤ U ∨ y ∈ f j := by
  obtain ⟨a,ha⟩ := lo
  obtain ⟨b,hb⟩ := hi
  have h₁ : ∃ i, ¬ f i ≤ U :=
    ⟨a,fun h ↦ hu (eq_top_iff.mpr (ha ▸ h))⟩
  have h₂ : ∃ d, ∀ i : ℤ, (¬ f i ≤ U) → i ≤ d := by
    refine ⟨b,fun i e ↦ le_of_not_ge ?_⟩
    intro h
    exact e (le_trans (hf h) (by rw [hb]; exact bot_le))
  obtain ⟨d,hd,hl⟩ := Int.exists_greatest_of_bdd h₂ h₁
  obtain ⟨y,hy,huy⟩ := Set.not_subset.mp (show ¬ (f d : Set X) ⊆ U from hd)
  exact ⟨y,huy,fun j ↦ or_iff_not_imp_left.mpr (fun e ↦ hf (hl j e) hy)⟩

theorem separator {y : X} (hy : y ∉ U) :
    ∃ a : X →ₗ[L] L, a y = 1 ∧ ∀ x ∈ U, a x = 0 := by
  obtain ⟨b,hb,he⟩ := Submodule.exists_dual_map_eq_bot_of_nmem hy (Module.Free.of_divisionRing _ _)
  refine ⟨(b y)⁻¹ • b,inv_mul_cancel₀ hb,?_⟩
  intro x hx
  have h : b x ∈ U.map b := ⟨_,hx,rfl⟩
  rw [he,Submodule.mem_bot] at h
  rw [LinearMap.smul_apply,h,smul_zero]

end Retraction

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.RemovingOneLineWhilePreservingEveryFiltrationStep
section


/-! # A projection from a one-dimensional extension compatible with the entire filtration -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000

namespace Retraction
variable {L X : Type u} [Field L] [AddCommGroup X] [Module L X]
    {f : ℤ → Submodule L X} {U : Submodule L X}

theorem one_line (hf : Antitone f) (lo : ∃ i, f i = ⊤) (hi : ∃ i, f i = ⊥)
    (hu : U ≠ ⊤) :
    ∃ (Y : Submodule L X) (p : X →ₗ[L] X), U < Y ∧ (∀ x ∈ U, p x = x) ∧
      (∀ x ∈ Y, p x ∈ U) ∧ (∀ i, ∀ x ∈ f i, p x ∈ f i) := by
  obtain ⟨y,hy,he⟩ := last_outside hf lo hi hu
  obtain ⟨a,h₁,h₀⟩ := separator hy
  let p := LinearMap.id - a.smulRight y
  have eq (x : X) : p x = x - a x • y := rfl
  have id (x : X) (hx : x ∈ U) : p x = x := by rw [eq,h₀ x hx,zero_smul,sub_zero]
  refine ⟨U ⊔ L ∙ y,p,lt_of_le_of_ne le_sup_left ?_,id,?_,?_⟩
  · intro h
    exact hy (h.symm.le ((show (L ∙ y) ≤ U ⊔ L ∙ y from le_sup_right)
      (Submodule.mem_span_singleton_self y)))
  · intro x hx
    obtain ⟨z,hz,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [map_add,id z hz,map_smul,eq,h₁,one_smul,sub_self,smul_zero,add_zero]
    exact hz
  · intro i x hx
    rcases he i with h|h
    · rwa [id x (h hx)]
    · rw [eq]
      exact (f i).sub_mem hx ((f i).smul_mem _ h)

end Retraction

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.AProjectionRespectingTheEntireDeRhamFiltration
section


/-! # A filtered retraction onto any subspace of a finite filtered vector space -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000

namespace Retraction
variable {L X : Type u} [Field L] [AddCommGroup X] [Module L X]
    {f : ℤ → Submodule L X} {U : Submodule L X}

theorem respecting [FiniteDimensional L X] (hf : Antitone f)
    (lo : ∃ i, f i = ⊤) (hi : ∃ i, f i = ⊥) (U : Submodule L X) :
    ∃ p : X →ₗ[L] X, (∀ x ∈ U, p x = x) ∧
      (∀ x, p x ∈ U) ∧ ∀ i, ∀ x ∈ f i, p x ∈ f i := by
  suffices h : ∀ (n : ℕ) (U : Submodule L X), finrank L X ≤ finrank L U + n →
      ∃ p : X →ₗ[L] X, (∀ x ∈ U, p x = x) ∧
        (∀ x, p x ∈ U) ∧ ∀ i, ∀ x ∈ f i, p x ∈ f i from
    h (finrank L X) U (Nat.le_add_left _ _)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U hn
    by_cases hu : U = ⊤
    · subst U
      exact ⟨LinearMap.id,fun _ _ ↦ rfl,fun _ ↦ Submodule.mem_top,fun _ _ h ↦ h⟩
    obtain ⟨Y,r,hY,hid,hU,hr⟩ := one_line hf lo hi hu
    have h₁ := Submodule.finrank_lt_finrank_of_lt hY
    have h₂ := Y.finrank_le
    obtain ⟨p,hp,hy,hf⟩ := ih (n-1) (by omega) Y (by omega)
    refine ⟨r.comp p,?_,fun x ↦ hU _ (hy x),fun i x hx ↦ hr i _ (hf i x hx)⟩
    intro x hx
    rw [LinearMap.comp_apply,hp x (hY.le hx),hid x hx]

end Retraction

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.SplittingTheInclusionOfAnInducedFiltration
section



/-! # The retraction with values in the tensor extension of the subspace -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000

open BUFM.Periods.Weil.Splitting BUFM.PositiveBG.Crystalline
variable {K L V R D : Type u} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [CommRing R] [Algebra K R] [Field D] [Algebra K D]

namespace Induced
variable {f : ℤ → Submodule L (L ⊗[K] V)}
    (C : Submodule K V)

def steps (f : ℤ → Submodule L (L ⊗[K] V)) (i : ℤ) :=
  (f i).comap (C.subtype.baseChange L)

theorem bounds (hf : Antitone f) (lo : ∃ i, f i = ⊤) (hi : ∃ i, f i = ⊥) :
    Antitone (steps C f) ∧ (∃ i, steps C f i = ⊤) ∧ (∃ i, steps C f i = ⊥) := by
  obtain ⟨a,ha⟩ := lo
  obtain ⟨b,hb⟩ := hi
  refine ⟨fun _ _ h ↦ Submodule.comap_mono (hf h),⟨a,?_⟩,⟨b,?_⟩⟩
  · rw [steps,ha,Submodule.comap_top]
  · rw [steps,hb,Submodule.comap_bot,LinearMap.ker_eq_bot.mpr (Integral.inject L C)]

theorem section_map [FiniteDimensional K V] (hf : Antitone f)
    (lo : ∃ i, f i = ⊤) (hi : ∃ i, f i = ⊥) :
    ∃ p : (L ⊗[K] V) →ₗ[L] (L ⊗[K] C),
      (∀ y, p (C.subtype.baseChange L y) = y) ∧ ∀ i, ∀ y ∈ f i, p y ∈ steps C f i := by
  obtain ⟨q,hq,he,ht⟩ := Retraction.respecting hf lo hi (C.baseChange L)
  let p := (Integral.inclusionIso L C).symm.toLinearMap.comp (q.codRestrict (C.baseChange L) he)
  have e (x : L ⊗[K] V) : C.subtype.baseChange L (p x) = q x :=
    Integral.inclusionIso_back C _
  refine ⟨p,fun y ↦ Integral.inject L C ?_,?_⟩
  · rw [e]
    exact hq _ ((Integral.inclusionIso L C y).property)
  · intro i y hy
    change C.subtype.baseChange L (p y) ∈ f i
    rw [e]
    exact ht i y hy

end Induced

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.ExtendingALinearMapOnAnIntermediateTensorSpace
section


/-! # Extension of a linear map over the intermediate field to de Rham periods -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000

open BUFM.Periods.Weil.Splitting BUFM.PositiveBG.Crystalline
variable {K L V R D : Type u} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [CommRing R] [Algebra K R] [Field D] [Algebra K D]

namespace Induced
variable {f : ℤ → Submodule L (L ⊗[K] V)}
    (C : Submodule K V)

variable {W : Type u} [AddCommGroup W] [Module K W] (l : L →ₐ[K] D)
    (p : (L ⊗[K] V) →ₗ[L] (L ⊗[K] W))

def extension : (D ⊗[K] V) →ₗ[D] (D ⊗[K] W) :=
  LinearMap.liftBaseChange D
    ((TensorProduct.map l.toLinearMap (LinearMap.id : W →ₗ[K] W)).comp
      ((p.restrictScalars K).comp (TensorProduct.mk K L V 1)))

theorem on_pure (a : D) (x : V) :
    extension l p (a ⊗ₜ[K] x) = a • push l (p ((1:L) ⊗ₜ[K] x)) :=
  LinearMap.liftBaseChange_tmul _ _ _ _

theorem on_tensor (x : L ⊗[K] V) :
    extension l p (push l x) = push l (p x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp [push]
  | add x y hx hy =>
    unfold push at *
    rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul a x =>
    change extension l p (l a ⊗ₜ[K] x) = push l (p (a ⊗ₜ[K] x))
    rw [on_pure,show a ⊗ₜ[K] x = a • ((1:L) ⊗ₜ[K] x) by
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one],map_smul]
    generalize p ((1:L) ⊗ₜ[K] x) = y
    induction y using TensorProduct.induction_on with
    | zero => simp [push]
    | add x y hx hy =>
      unfold push at *
      rw [map_add,smul_add,hx,hy,smul_add,map_add]
    | tmul b y =>
      unfold push
      rw [TensorProduct.smul_tmul',smul_eq_mul,TensorProduct.map_tmul,
        TensorProduct.map_tmul,TensorProduct.smul_tmul',smul_eq_mul]
      simp only [AlgHom.toLinearMap_apply,map_mul]

end Induced

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.StrictExtensionOfAFilteredProjectionToThePeriodField
section


/-! # The retraction and all indexed period steps after scalar extension -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000

open BUFM.Periods.Weil.Splitting BUFM.PositiveBG.Crystalline
variable {K L V R D : Type u} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [CommRing R] [Algebra K R] [Field D] [Algebra K D]

namespace Induced
variable {f : ℤ → Submodule L (L ⊗[K] V)}
    (C : Submodule K V)

variable {W : Type u} [AddCommGroup W] [Module K W] (l : L →ₐ[K] D)
    (p : (L ⊗[K] V) →ₗ[L] (L ⊗[K] W))

theorem respects (Λ : ℤ → Set D) {f' : ℤ → Submodule L (L ⊗[K] W)}
    (q : (D ⊗[K] V) →ₗ[D] (D ⊗[K] W)) (he : ∀ x, q (push l x) = push l (p x))
    (hf : ∀ n, ∀ x ∈ f n, p x ∈ f' n)
    (j : ℤ) {x : D ⊗[K] V} (hx : x ∈ periodStep l Λ f j) :
    q x ∈ periodStep l Λ f' j := by
  unfold periodStep at *
  simp only [SetLike.mem_coe] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨n,b,hb,y,hy,rfl⟩ := h
    exact Submodule.subset_span ⟨n,b,hb,p y,hf n y hy,by rw [map_smul,he]⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    have h := map_smul (q.restrictScalars K) c x
    change q (c • x) = c • q x at h
    rw [h]
    exact Submodule.smul_mem _ _ hx

theorem left_inverse (p : (L ⊗[K] V) →ₗ[L] (L ⊗[K] C))
    (hp : ∀ x, p (C.subtype.baseChange L x) = x) (x : D ⊗[K] C) :
    extension l p (C.subtype.baseChange D x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | tmul a x =>
    rw [LinearMap.baseChange_tmul,on_pure,← LinearMap.baseChange_tmul,hp,
      push_one,TensorProduct.smul_tmul',smul_eq_mul,mul_one]

end Induced

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.TheInducedFiltrationCommutesWithTheDeRhamTensorFiltration
section


/-! # The filtration on the extension of a subspace is the intersection filtration -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000

open BUFM.Periods.Weil.Splitting BUFM.PositiveBG.Crystalline
variable {K L V R D : Type u} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [CommRing R] [Algebra K R] [Field D] [Algebra K D]

namespace Induced
variable {f : ℤ → Submodule L (L ⊗[K] V)}
    (C : Submodule K V)

variable {W : Type u} [AddCommGroup W] [Module K W] (l : L →ₐ[K] D)
    (p : (L ⊗[K] V) →ₗ[L] (L ⊗[K] W))

theorem strict [FiniteDimensional K V] (Λ : ℤ → Set D) (hf : Antitone f)
    (lo : ∃ i, f i = ⊤) (hi : ∃ i, f i = ⊥)
    (j : ℤ) (x : D ⊗[K] C) :
    C.subtype.baseChange D x ∈ periodStep l Λ f j ↔
      x ∈ periodStep l Λ (steps C f) j := by
  constructor
  · intro hx
    obtain ⟨q,hq,h⟩ := section_map C hf lo hi
    have hm := respects l q Λ (extension l q) (on_tensor l q) h j hx
    rwa [left_inverse C l q hq] at hm
  · exact respects l (C.subtype.baseChange L) Λ (C.subtype.baseChange D)
      (fun x ↦ (push_base l C.subtype x).symm) (fun _ _ hx ↦ hx) j

end Induced

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.TheTensorFrobeniusPreservesTheExtendedSubmodule
section


/-! # Semilinearity and stability under extension of Frobenius -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000

open BUFM.Periods.Weil.Splitting BUFM.PositiveBG.Crystalline
variable {K L V R D : Type u} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [CommRing R] [Algebra K R] [Field D] [Algebra K D]

namespace Induced
variable {f : ℤ → Submodule L (L ⊗[K] V)}
    (C : Submodule K V)

variable {k : Type v} [Field k] [Algebra k R] [Algebra k K]
    {σ : K ≃ₐ[k] K} {φ : R →ₐ[k] R} {ψ : V → V}
    {T : (R ⊗[K] V) → (R ⊗[K] V)}

omit [Algebra k K] in
theorem semilinear (hT : ∀ x y, T (x+y) = T x + T y)
    (he : ∀ a x, T (a ⊗ₜ[K] x) = φ a ⊗ₜ[K] ψ x) (a : R) (x : R ⊗[K] V) :
    T (a • x) = φ a • T x := by
  have H : T 0 = 0 := by simpa using hT 0 0
  induction x using TensorProduct.induction_on with
  | zero => rw [smul_zero,H,smul_zero]
  | add x y hx hy => rw [smul_add,hT,hx,hy,hT,smul_add]
  | tmul b v =>
    rw [TensorProduct.smul_tmul',smul_eq_mul,he,map_mul,he,
      TensorProduct.smul_tmul',smul_eq_mul]

omit [Algebra k K] in
theorem stable (h : preserved ψ C) (hT : ∀ x y, T (x+y) = T x + T y)
    (he : ∀ a x, T (a ⊗ₜ[K] x) = φ a ⊗ₜ[K] ψ x) :
    ∀ x ∈ C.baseChange R, T x ∈ C.baseChange R := by
  rw [generators]
  have H : T 0 = 0 := by simpa using hT 0 0
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y,hy,rfl⟩ := hx
    rw [TensorProduct.mk_apply,he,map_one φ]
    exact Submodule.subset_span ⟨_,h y hy,rfl⟩
  | zero => rw [H]; exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => rw [hT]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [semilinear hT he]; exact Submodule.smul_mem _ _ hx

end Induced

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.TheInducedFrobeniusOnTheTensorSpaceOfASubobject
section


/-! # The tensor action restricted to a Frobenius stable subspace -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000

open BUFM.Periods.Weil.Splitting BUFM.PositiveBG.Crystalline
variable {K L V R D : Type u} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [CommRing R] [Algebra K R] [Field D] [Algebra K D]

namespace Induced
variable {f : ℤ → Submodule L (L ⊗[K] V)}
    (C : Submodule K V)

variable {k : Type v} [Field k] [Algebra k R] [Algebra k K]
    {σ : K ≃ₐ[k] K} {φ : R →ₐ[k] R} {ψ : V → V}
    {T : (R ⊗[K] V) → (R ⊗[K] V)}

def subOp (h : preserved ψ C) (x : C) : C := ⟨ψ x,h x x.property⟩

def onPeriods (h : preserved ψ C) (hT : ∀ x y, T (x+y) = T x + T y)
    (he : ∀ a x, T (a ⊗ₜ[K] x) = φ a ⊗ₜ[K] ψ x)
    (x : R ⊗[K] C) : R ⊗[K] C :=
  (Integral.inclusionIso R C).symm ⟨T (C.subtype.baseChange R x),
    stable C h hT he _ (Integral.inclusionIso R C x).property⟩

variable (h : preserved ψ C) (hT : ∀ x y, T (x+y) = T x + T y)
    (he : ∀ a x, T (a ⊗ₜ[K] x) = φ a ⊗ₜ[K] ψ x)

omit [Algebra k K] in
theorem onPeriods_val (x : R ⊗[K] C) :
    C.subtype.baseChange R (onPeriods C h hT he x) = T (C.subtype.baseChange R x) :=
  Integral.inclusionIso_back C _

omit [Algebra k K] in
theorem onPeriods_add (x y : R ⊗[K] C) :
    onPeriods C h hT he (x+y) = onPeriods C h hT he x + onPeriods C h hT he y := by
  apply Integral.inject R C
  rw [onPeriods_val,map_add,map_add,onPeriods_val,onPeriods_val,hT]

omit [Algebra k K] in
theorem onPeriods_pure (a : R) (x : C) :
    onPeriods C h hT he (a ⊗ₜ[K] x) = φ a ⊗ₜ[K] subOp C h x := by
  apply Integral.inject R C
  rw [onPeriods_val,LinearMap.baseChange_tmul,he,LinearMap.baseChange_tmul]
  rfl

end Induced

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.TheChangeOfVolumeForASemilinearEndomorphism
section


/-! # Semilinear change of volume -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000

open BUFM.Periods.Weil.Splitting BUFM.PositiveBG.Crystalline
variable {K L V R D : Type u} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [CommRing R] [Algebra K R] [Field D] [Algebra K D]

namespace Induced
variable {f : ℤ → Submodule L (L ⊗[K] V)}
    (C : Submodule K V)

variable {k : Type v} [Field k] [Algebra k R] [Algebra k K]
    {σ : K ≃ₐ[k] K} {φ : R →ₐ[k] R} {ψ : V → V}
    {T : (R ⊗[K] V) → (R ⊗[K] V)}

variable {v : K → ℚ}
    (hv : ∀ a b, a ≠ 0 → b ≠ 0 → v (a*b) = v a + v b) (hi : ∀ a, v (σ a) = v a)
    (hp : ∀ x y, ψ (x+y) = ψ x + ψ y) (hs : ∀ a x, ψ (a • x) = σ a • ψ x)
    {α : Type w} [Fintype α] [DecidableEq α]

include hp hs in
theorem transform (b : Basis α K V) (t : α → V) :
    b.det (ψ ∘ t) = b.det (ψ ∘ b) * σ (b.det t) := by
  let η : V →+ V :=
    { toFun := ψ
      map_zero' := by simpa using hs 0 (0 : V)
      map_add' := hp }
  have exp (x : V) : ψ x = ∑ i, σ (b.repr x i) • ψ (b i) := by
    change η x = _
    conv_lhs => rw [← b.sum_repr x,map_sum]
    exact Finset.sum_congr rfl (fun i _ ↦ hs _ _)
  have hm : b.toMatrix (ψ ∘ t) = b.toMatrix (ψ ∘ b) * σ.mapMatrix (b.toMatrix t) := by
    ext i j
    rw [Basis.toMatrix_apply,Function.comp_apply,exp,map_sum,
      Finsupp.finset_sum_apply,Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun m _ ↦ ?_)
    rw [map_smul,Finsupp.smul_apply,smul_eq_mul,mul_comm]
    rfl
  rw [Basis.det_apply,hm,Matrix.det_mul,Basis.det_apply,Basis.det_apply,σ.map_det]

end Induced

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.FrobeniusStabilityFollowsFromTheFilteredTrivialization
section


/-! # Stability of any subspace with a compatible trivialization -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000

open BUFM.Periods.Weil.Splitting BUFM.PositiveBG.Crystalline
variable {K L V R D : Type u} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [CommRing R] [Algebra K R] [Field D] [Algebra K D]

namespace Induced
variable {f : ℤ → Submodule L (L ⊗[K] V)}
    (C : Submodule K V)

variable {k : Type v} [Field k] [Algebra k R]
    {φ : R →ₐ[k] R} {ψ : V → V}
    {T : (R ⊗[K] V) → (R ⊗[K] V)}

variable [Algebra k D] {j : R →ₐ[k] D} {l : L →ₐ[K] D} {i : R →ₐ[K] D} {Λ : ℤ → Set D}
    {Y : Type u} [AddCommGroup Y] [Module k Y]
    (h : preserved ψ C) (hT : ∀ x y, T (x+y) = T x + T y)
    (he : ∀ a x, T (a ⊗ₜ[K] x) = φ a ⊗ₜ[K] ψ x)

theorem invariant [Nontrivial R] (he : ∀ a x, T (a ⊗ₜ[K] x) = φ a ⊗ₜ[K] ψ x)
    (h : split φ j i Λ T (periodStep l Λ f) C) : preserved ψ C := by
  obtain ⟨Y,_,_,_,u,w,B⟩ := h
  intro x hx
  rw [← base_change_mem (R:=R),← B.image,← show T ((1:R) ⊗ₜ[K] x) = (1:R) ⊗ₜ[K] ψ x by
      rw [he,map_one φ]]
  have hs : (1:R) ⊗ₜ[K] x ∈ LinearMap.range u := by
    rw [B.image]
    exact Submodule.tmul_mem_baseChange_of_mem _ hx
  obtain ⟨v,hv⟩ := hs
  exact ⟨push φ v,by rw [← hv,B.frobenius]⟩

theorem range_top {X : Type u} [AddCommGroup X] [Module R X] {u : X →ₗ[R] (R ⊗[K] C)}
    (hu : LinearMap.range u = (⊤ : Submodule K C).baseChange R) :
    LinearMap.range ((C.subtype.baseChange R).comp u) = C.baseChange R := by
  rw [LinearMap.range_comp,hu,Submodule.baseChange_top,Submodule.map_top,
    ComparisonMaps.rangeChange,Submodule.range_subtype]

end Induced

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.TheAbsoluteNewtonNumberDoesNotDependOnTheBasis
section


/-! # Basis independence of the valuation of the semilinear determinant -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000

open BUFM.Periods.Weil.Splitting BUFM.PositiveBG.Crystalline
variable {K L V R D : Type u} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [CommRing R] [Algebra K R] [Field D] [Algebra K D]

namespace Induced
variable {f : ℤ → Submodule L (L ⊗[K] V)}
    (C : Submodule K V)

variable {k : Type v} [Field k] [Algebra k R] [Algebra k K]
    {σ : K ≃ₐ[k] K} {φ : R →ₐ[k] R} {ψ : V → V}
    {T : (R ⊗[K] V) → (R ⊗[K] V)}

variable {v : K → ℚ}
    (hv : ∀ a b, a ≠ 0 → b ≠ 0 → v (a*b) = v a + v b) (hi : ∀ a, v (σ a) = v a)
    (hp : ∀ x y, ψ (x+y) = ψ x + ψ y) (hs : ∀ a x, ψ (a • x) = σ a • ψ x)
    {α : Type w} [Fintype α] [DecidableEq α]

include hv hi hp hs in
theorem same_index (b c : Basis α K V) :
    v (b.det (ψ ∘ b)) = v (c.det (ψ ∘ c)) := by
  have h : b.det (ψ ∘ b) * σ (b.det c) = b.det c * c.det (ψ ∘ c) := by
    rw [← transform hp hs]
    exact congrArg (fun F ↦ F (ψ ∘ c)) (b.det.eq_smul_basis_det c)
  have hc := (b.isUnit_det c).ne_zero
  have hc' := (map_ne_zero_iff σ σ.injective).mpr hc
  by_cases h₀ : b.det (ψ ∘ b) = 0
  · rw [h₀,zero_mul] at h
    rw [h₀,(mul_eq_zero.mp h.symm).resolve_left hc]
  have h₁ : c.det (ψ ∘ c) ≠ 0 := by
    intro he
    rw [he,mul_zero] at h
    exact mul_ne_zero h₀ hc' h
  have he := congrArg v h
  rw [hv _ _ h₀ hc',hv _ _ hc h₁,hi,add_comm (v (b.det c))] at he
  exact add_right_cancel he

include hv hi hp hs in
theorem volume {β : Type w} [Fintype β] [DecidableEq β] (b : Basis α K V) (c : Basis β K V) :
    v (b.det (ψ ∘ b)) = v (c.det (ψ ∘ c)) := by
  let e := b.indexEquiv c
  rw [same_index hv hi hp hs b (c.reindex e.symm),Basis.det_reindex]
  congr 2
  ext i
  simp

end Induced

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.TheDimensionOfAnInducedFilteredStepAfterTwoInclusions
section


/-! # Transport of filtered dimensions through a subobject -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000

open BUFM.Periods.Weil.Splitting BUFM.PositiveBG.Crystalline
variable {K L V R D : Type u} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [CommRing R] [Algebra K R] [Field D] [Algebra K D]

namespace Induced
variable {f : ℤ → Submodule L (L ⊗[K] V)}
    (C : Submodule K V)

variable {k : Type v} [Field k] [Algebra k R] [Algebra k K]
    {σ : K ≃ₐ[k] K} {φ : R →ₐ[k] R} {ψ : V → V}
    {T : (R ⊗[K] V) → (R ⊗[K] V)}

theorem map_ext (B : Submodule K C) :
    (B.baseChange L).map (C.subtype.baseChange L) = (B.map C.subtype).baseChange L := by
  conv =>
    lhs
    rw [← B.range_subtype,← ComparisonMaps.rangeChange,← LinearMap.range_comp,
      ← LinearMap.baseChange_comp,ComparisonMaps.rangeChange,LinearMap.range_comp,
      B.range_subtype]

theorem dims (B : Submodule K C) (j : ℤ) :
    finrank L ↥(B.baseChange L ⊓ steps C f j) =
    finrank L ↥((B.map C.subtype).baseChange L ⊓ f j) := by
  rw [← map_ext C,Submodule.map_inf_eq_map_inf_comap]
  exact (Submodule.equivMapOfInjective (C.subtype.baseChange L) (Integral.inject L C)
    (B.baseChange L ⊓ steps C f j)).finrank_eq

end Induced

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.ExtendingTheIntrinsicTrivializationAlongTheSubspaceInclusion
section


/-! # Extension along the crystalline and de Rham inclusion maps -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000

open BUFM.Periods.Weil.Splitting BUFM.PositiveBG.Crystalline
variable {K L V R D : Type u} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [CommRing R] [Algebra K R] [Field D] [Algebra K D]

namespace Induced
variable {f : ℤ → Submodule L (L ⊗[K] V)}
    (C : Submodule K V)

variable {k : Type v} [Field k] [Algebra k R]
    {φ : R →ₐ[k] R} {ψ : V → V}
    {T : (R ⊗[K] V) → (R ⊗[K] V)}

variable [Algebra k D] {j : R →ₐ[k] D} {l : L →ₐ[K] D} {i : R →ₐ[K] D} {Λ : ℤ → Set D}
    {Y : Type u} [AddCommGroup Y] [Module k Y]
    (h : preserved ψ C) (hT : ∀ x y, T (x+y) = T x + T y)
    (he : ∀ a x, T (a ⊗ₜ[K] x) = φ a ⊗ₜ[K] ψ x)

theorem to_image [FiniteDimensional K V] (hf : Antitone f)
    (lo : ∃ a, f a = ⊤) (hi : ∃ b, f b = ⊥)
    (H : split φ j i Λ (onPeriods C h hT he) (periodStep l Λ (steps C f)) ⊤) :
    split φ j i Λ T (periodStep l Λ f) C := by
  obtain ⟨Y,_,_,_,u,w,B⟩ := H
  refine ⟨Y,inferInstance,inferInstance,inferInstance,(C.subtype.baseChange R).comp u,(C.subtype.baseChange D).comp w,
    ⟨(Integral.inject R C).comp B.inject,(Integral.inject D C).comp B.injectD,
    range_top C B.image,range_top C B.imageD,?_,?_,?_⟩⟩
  · intro x
    rw [LinearMap.comp_apply,push_base,B.extend,LinearMap.comp_apply]
  · intro x
    rw [LinearMap.comp_apply,← onPeriods_val C h hT he,B.frobenius,LinearMap.comp_apply]
  · intro a x
    rw [LinearMap.comp_apply,strict C l Λ hf lo hi,B.filtered]

def pull {X : Type u} [AddCommGroup X] [Module R X]
    (u : X →ₗ[R] (R ⊗[K] V)) (hu : LinearMap.range u = C.baseChange R) :
    X →ₗ[R] (R ⊗[K] C) :=
  (Integral.inclusionIso R C).symm.toLinearMap.comp
    (u.codRestrict _ (fun x ↦ hu ▸ (show u x ∈ LinearMap.range u from ⟨x,rfl⟩)))

theorem pull_value {X : Type u} [AddCommGroup X] [Module R X]
    (u : X →ₗ[R] (R ⊗[K] V)) (hu : LinearMap.range u = C.baseChange R) (x : X) :
    C.subtype.baseChange R (pull C u hu x) = u x :=
  Integral.inclusionIso_back C _

end Induced

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end
