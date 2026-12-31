import CoreBatch10428
import CoreBatch10427
import CoreBatch10308
import CoreBatch00494
import Mathlib.Analysis.Normed.Field.Instances
import CoreBatch10417
import CoreBatch00513
import CoreBatch10357
import CoreBatch10276
import CoreBatch00330
import CoreBatch10374
import CoreBatch10381
import CoreBatch10385
import CoreBatch10378
import CoreBatch10391


-- Positive.TheGaloisCharacterOnEachGradedQuotient
section



/-! # The Galois action on residue classes of rational comparison vectors -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
namespace Symbols
variable {k : Type v} [Field k] {W Y : Type u} [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y]
    {D : Type u} [Field D] [Algebra k D] {B : Type w} [Field B] [Algebra k B]

variable {K L V R : Type u} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [CommRing R] [Algebra K R] [Algebra k R] [Algebra K D]
    {i : R →ₐ[K] D} {j : R →ₐ[k] D} {l : L →ₐ[K] D}
    {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)} {d : (D ⊗[K] V) ≃ₗ[D] (D ⊗[k] W)}
    {C : Submodule K V} {U : Submodule k W}

variable [Algebra L B] {Λ : ℤ → Set D} (Q : Leading k l Λ B)
    [FiniteDimensional k W] {n : ℤ} {x : D ⊗[k] W}

variable {f : ℤ → Submodule L (L ⊗[K] V)}
    (hd : ∀ a y, y ∈ periodStep l Λ f a ↔ step Λ a (d y))

variable (hform : ∀ z, d (push i z) = push j (e z))
    {F : ∀ a, B ⊗[L] GradedSpace.degree f a →ₗ[B] (B ⊗[k] W)}
    (rep : ∀ a (y : f a), F a ((1:B) ⊗ₜ[L] GradedSpace.projection f a y) =
      symbol (Q.τ a) (d (push l y.val)))

include Q hd hform rep in
theorem character (σ : D →ₐ[k] D) (s : R →ₐ[k] R)
    (hσ : ∀ a, σ (j a) = j (s a)) (hl : ∀ a, σ (l a) = l a) (b : W →ₗ[k] W)
    (hb : ∀ v, operate s b (value e v) = value e v) (γ : B →ₐ[k] B)
    (a : ℤ) (c : B) (hγ : ∀ z ∈ Λ a, γ (Q.τ a z) = c * Q.τ a (σ z))
    (x : GradedSpace.degree f a) :
    TensorProduct.map γ.toLinearMap b (F a ((1:B) ⊗ₜ[L] x)) =
      c • F a ((1:B) ⊗ₜ[L] x) := by
  obtain ⟨y,rfl⟩ := GradedSpace.onto f a x
  rw [rep,symbol_character _ σ γ c hγ b (symbol_step Q hd y.property),
    fixed σ s hσ hl b hform hb]

end Symbols
end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.AlgebraicityOfTheLiftedRationalClosureOverTheIntegers
section



/-! # Algebraicity of the lifted closure over the valuation ring -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed
open Matrix Module Reduction
universe u v
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 320000
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K]

open Specialization NormExtension UniformSpace

theorem bar_algebraic (p : ℕ) [Fact p.Prime] :
    letI := (inc.{0} p).toAlgebra
    Algebra.IsAlgebraic ℤ_[p] (Bar.{0} p) := by
  letI := (inc.{0} p).toAlgebra
  letI : Algebra.IsAlgebraic ℤ_[p] ℚ_[p] :=
    IsLocalization.isAlgebraic ℚ_[p] (nonZeroDivisors ℤ_[p])
  letI := Algebra.IsAlgebraic.trans ℤ_[p] ℚ_[p] (A p)
  let f : A p ≃ₐ[ℤ_[p]] Bar.{0} p :=
    AlgEquiv.ofRingEquiv (f:=ULift.ringEquiv.symm) fun _ ↦ rfl
  exact f.isAlgebraic

end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed

end
end


-- Positive.TheCompletedAlgebraicClosureWithItsExtendedNorm
section




/-! # The completion of the algebraic closure of the rational local field -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed
open Matrix Module Reduction
universe u v
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 320000
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K]

open Specialization NormExtension UniformSpace

def standardCp (p : ℕ) [Fact p.Prime] : Cp.{0} p := by
  let D : Compatible ℚ_[p] (A p) := Classical.choice Compatible.exists_ring
  letI := D.absolute.toNormedField
  refine {
    C := Completion (A p)
    i := Completion.coeRingHom.comp ULift.ringEquiv.toRingHom
    norm := ?_
    dense := ?_
    algebraic := bar_algebraic p
  }
  · intro z
    change ‖(↑(base p z) : Completion (A p))‖ = ‖z‖
    rw [Completion.norm_coe]
    exact D.isometry (algebraMap ℤ_[p] ℚ_[p] z)
  · intro x
    apply closure_mono _ (Completion.denseRange_coe x)
    rintro _ ⟨y,rfl⟩
    exact ⟨ULift.up y,rfl⟩

end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed

end
end


-- Positive.CayleyHamiltonForTheTraceOfAFixedLeftTranslate
section



/-! # The character recurrence on a coset of a cyclic subgroup -/
noncomputable section
namespace BUFM.Isobaric.WeilFactors
open Matrix Module
open scoped Classical
universe u v
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000
variable {F : Type u} [Field F] {G : Type u} [Group G]
open PositiveBG.TraceCriterion
variable {A B C : Object G F}
open Polynomial
variable {n : ℕ} {r s : G →* Matrix (Fin n) (Fin n) F}
theorem twisted_recurrence (r : G →* Matrix (Fin n) (Fin n) F) (g i : G)
    (p : F[X]) (hp : aeval (r g) p = 0) (z : ℤ) :
    ∑ j ∈ Finset.range (p.natDegree+1), p.coeff j *
      (r (i * g^(z+j))).trace = 0 := by
  have h : (r (i * g^z) * aeval (r g) p).trace = 0 := by rw [hp,mul_zero,trace_zero]
  rw [aeval_eq_sum_range,Finset.mul_sum,trace_sum] at h
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  intro j _
  rw [_root_.zpow_add,_root_.zpow_natCast,← mul_assoc,map_mul r (i * g^z),map_pow,mul_smul_comm,
    trace_smul,smul_eq_mul]

theorem constant_term (r : G →* Matrix (Fin n) (Fin n) F) (g : G) :
    (r g).charpoly.eval 0 ≠ 0 := by
  rw [← coeff_zero_eq_eval_zero]
  intro h
  have he : (r g).det ≠ 0 := (GeneralLinearGroup.det (r.toHomUnits g)).ne_zero
  exact he (by rw [det_eq_sign_charpoly_coeff,h,mul_zero])

end BUFM.Isobaric.WeilFactors

end
end


-- Positive.PositiveTracesDetermineTheEntireTranslatedCyclicSubgroup
section


/-! # The first 2n positive powers recover every integral power -/
noncomputable section
namespace BUFM.Isobaric.WeilFactors
open Matrix Module
open scoped Classical
universe u v
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000
variable {F : Type u} [Field F] {G : Type u} [Group G]
open PositiveBG.TraceCriterion
variable {A B C : Object G F}
open Polynomial
variable {n : ℕ} {r s : G →* Matrix (Fin n) (Fin n) F}
theorem trace_interval (i g : G)
    (h : ∀ j : ℕ, 0 < j → j ≤ 2*n →
      (r (i * g^j)).trace = (s (i * g^j)).trace) (z : ℤ) :
    (r (i * g^z)).trace = (s (i * g^z)).trace := by
  let p := (r g).charpoly * (s g).charpoly
  have h₀ : p.coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero,show p = _ * _ from rfl,eval_mul]
    exact mul_ne_zero (constant_term r g) (constant_term s g)
  have h₁ : p.coeff p.natDegree ≠ 0 :=
    ((charpoly_monic (r g)).mul (charpoly_monic (s g))).coeff_natDegree ▸ one_ne_zero
  have hd : p.natDegree ≤ 2*n := by
    apply le_trans natDegree_mul_le
    rw [charpoly_natDegree_eq_dim,charpoly_natDegree_eq_dim,Fintype.card_fin,two_mul]
  apply sub_eq_zero.mp
  refine finite_window (u:=fun a ↦ (r (i * g^a)).trace - (s (i * g^a)).trace)
    h₀ h₁ ?_ ?_ z
  · intro t
    have hR : aeval (r g) p = 0 := by
      unfold p
      rw [aeval_mul,aeval_self_charpoly,zero_mul]
    have hS : aeval (s g) p = 0 := by
      unfold p
      rw [aeval_mul,aeval_self_charpoly,mul_zero]
    simp only [mul_sub,Finset.sum_sub_distrib,twisted_recurrence r g i p hR,
      twisted_recurrence s g i p hS,sub_self]
  · intro j hj hk
    beta_reduce
    rw [_root_.zpow_natCast,h _ hj (hk.trans hd),sub_self]

end BUFM.Isobaric.WeilFactors

end
end


-- Positive.EveryIntegralCoefficientIsBoundedAtAnyChosenCompletion
section


/-! # Bounded powers of an integral coefficient in a completed algebraic closure -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge
open Matrix Module IsLocalRing Reduction
universe u v
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 450000
namespace CompletionData
variable {p : ℕ} [Fact p.Prime] {E : Type u} [Field E] {κ : ℤ_[p] →+* E}
    (D : CompletionData κ)

theorem integral_bound (x : E) (hx : letI := κ.toAlgebra; IsIntegral ℤ_[p] x) :
    ‖D.i x‖ ≤ 1 := by
  letI := κ.toAlgebra
  change IsIntegral ℤ_[p] x at hx
  haveI := Algebra.finite_adjoin_simple_of_isIntegral hx
  let T := Algebra.adjoin ℤ_[p] ({x} : Set E)
  obtain ⟨n,a,ha⟩ := Module.Finite.exists_fin (R:=ℤ_[p]) (M:=T)
  by_contra! h
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (∑ j, ‖D.i (a j).val‖) h
  let y : T := ⟨x, Algebra.subset_adjoin (by exact Set.mem_singleton x)⟩
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ_[p]).mp
    (show y ^ m ∈ Submodule.span ℤ_[p] (Set.range a) by rw [ha]; trivial)
  have hc' : ∑ j, κ (c j) * (a j).val = x ^ m := by
    have e := congrArg T.val hc
    rw [map_sum,map_pow] at e
    simpa only [map_smul,Algebra.smul_def] using e
  apply not_le_of_gt hm
  rw [← norm_pow,← map_pow,← hc',map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [map_mul,norm_mul,D.norm]
  exact mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)

end CompletionData
end BUFM.PositiveBG.SinglePlace.Hodge

end
end


-- Positive.TheOrderOfAUnitSeenAtAnyCompletion
section



/-! # A valuation equality gives a norm equality and a unit has order zero -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge
open Matrix Module IsLocalRing Reduction
universe u v
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 450000
namespace CompletionData
variable {p : ℕ} [Fact p.Prime] {E : Type u} [Field E] {κ : ℤ_[p] →+* E}
    (D : CompletionData κ)

theorem val_to_norm (A : ValuationSubring E)
    (ha : ∀ x, x ∈ A → (letI := κ.toAlgebra; IsIntegral ℤ_[p] x))
    {x y : E} (h : A.valuation x ≤ A.valuation y) : ‖D.i x‖ ≤ ‖D.i y‖ := by
  by_cases hy : y = 0
  · have hx : x = 0 := A.valuation.zero_iff.mp (by
      rw [hy,map_zero] at h
      exact le_antisymm h zero_le')
    rw [hx,hy]
  have hu : x / y ∈ A := A.mem_of_valuation_le_one _ (by
    rw [map_div₀,div_le_iff₀ (A.valuation.pos_iff.mpr hy),one_mul]
    exact h)
  have he := D.integral_bound _ (ha _ hu)
  rw [map_div₀,norm_div,div_le_iff₀ (norm_pos_iff.mpr (by simpa using hy)),one_mul] at he
  exact he

theorem unit_order (A : ValuationSubring E)
    (ha : ∀ x, x ∈ A → (letI := κ.toAlgebra; IsIntegral ℤ_[p] x))
    {x y : E} {s : ℚ} (h : Coefficient.RationalOrder.HasOrder (A.valuation y) (A.valuation x) s)
    (hx : ‖D.i x‖ = 1) (hy : 0 < ‖D.i y‖) (hy' : ‖D.i y‖ < 1) :
    s = 0 := by
  obtain ⟨m,n,_,hm,rfl⟩ := h
  rw [← map_pow,← map_zpow₀] at hm
  have e := le_antisymm (D.val_to_norm A ha hm.le) (D.val_to_norm A ha hm.ge)
  rw [map_pow,map_zpow₀,norm_pow,norm_zpow,hx,one_pow] at e
  have he : m = 0 := (zpow_right_strictAnti₀ hy hy').injective (e.symm.trans (zpow_zero _).symm)
  rw [he,Int.cast_zero,zero_div]

end CompletionData
end BUFM.PositiveBG.SinglePlace.Hodge

end
end


-- Positive.RationalSubspacesInTheSpecialFibreComparison
section



/-! # Rational subspaces with the fixed period algebra at the given prolongation -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {A : Generators pr} {hz : IsPrimitiveRoot ζ D.m}

open Coefficient Crystalline
variable {B : Rings.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

namespace IntegralStalk
variable {X : Betti A e hz}

open Integral Integral.Diagonal Hypersurface
open RealCohomology.IntegralPencil.PrimeAction
open scoped Classical
variable (T : IntegralStalk X δ p) (C : ScalarChoice hz k p)

open GoodPencil
variable {β t : K} {v : Place K} (J : Path δ pr Q')
attribute [local instance] Middle.fibreResidue'
open Bundle Hodge
variable {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
    {ξ : V.Dˣ} (hx : IsPrimitiveRoot ξ D.m)
    (Φ : RationalTheory.{u})

def rationalSubspaces (Φ : RationalTheory.{u}) (κ : ℤ_[p] ≃+* V.D) (hx : IsPrimitiveRoot ξ D.m) (x : K) : Prop :=
  ∀ (v : atPrime K p) (r : ReductionAt v.val x D.m) (w : RootIdeal K) (hw : Above w v.val),
    letI := res_max v.val
    r.geometric = 0 → ∃ Y : CommonFibre p e (Closure V.D),
      Y.ξ = Units.map (localMap V).toMonoidHom ξ ∧
      Y.rationalAtFermat (Φ.atPlace v w hw) (bettiSymmetries X (fraction_root (localMap V) (inject_local V) hx))
        (fun g : decomp w ↦ (intoClosure (V := V) κ.toRingHom).mapMatrix (T.matrixAt (J.inside g.val)))
        ((Units.map ((localMap V).comp κ.toRingHom).toMonoidHom).comp
          ((epsilon K p).comp (decomp w).subtype))

omit [NumberField L] [NumberField N] [NumberField H] [Algebra L N] [Algebra L H] [Algebra N K] in

theorem rationalSubspaces.degrees {Φ : RationalTheory.{u}} {x : K} (h : T.rationalSubspaces J Φ κ hx x) :
    T.rationalDegrees J κ hx x := by
  intro v r w hw h₀
  obtain ⟨Y,hξ,hY⟩ := h v r w hw h₀
  exact ⟨Y,hξ,hY.graded⟩

end IntegralStalk
end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.OneEmbeddingTestOnFermatReductions
section



/-! # Residue operator at the Fermat reduction -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {A : Generators pr} {hz : IsPrimitiveRoot ζ D.m}

open Coefficient Crystalline
variable {B : Rings.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

namespace IntegralStalk
variable {X : Betti A e hz}

open Integral Integral.Diagonal Hypersurface
open RealCohomology.IntegralPencil.PrimeAction
open scoped Classical
variable (T : IntegralStalk X δ p) (C : ScalarChoice hz k p)

open GoodPencil
variable {β t : K} {v : Place K} (J : Path δ pr Q')
attribute [local instance] Middle.fibreResidue'
open Bundle Hodge
variable {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
    {ξ : V.Dˣ} (hx : IsPrimitiveRoot ξ D.m)
    (Φ : RationalTheory.{u})

def residueSubspaces (Φ : RationalTheory.{u}) (κ : ℤ_[p] ≃+* V.D) (hx : IsPrimitiveRoot ξ D.m) (x : K) : Prop :=
  ∀ (v : atPrime K p) (r : ReductionAt v.val x D.m) (w : RootIdeal K) (hw : Above w v.val),
    letI := res_max v.val
    r.geometric = 0 → ∃ Y : CommonFibre p e (Closure V.D),
      Y.ξ = Units.map (localMap V).toMonoidHom ξ ∧
      Y.residueAtFermat (Φ.atPlace v w hw) (bettiSymmetries X (fraction_root (localMap V) (inject_local V) hx))
        (fun g : decomp w ↦ (intoClosure (V := V) κ.toRingHom).mapMatrix (T.matrixAt (J.inside g.val)))
        ((Units.map ((localMap V).comp κ.toRingHom).toMonoidHom).comp
          ((epsilon K p).comp (decomp w).subtype))

omit [NumberField L] [NumberField N] [NumberField H] [Algebra L N] [Algebra L H] [Algebra N K] in

theorem residueSubspaces.rational {Φ : RationalTheory.{u}} {x : K} (h : T.residueSubspaces J Φ κ hx x) :
    T.rationalSubspaces J Φ κ hx x := by
  intro v r w hw h₀
  obtain ⟨Y,hξ,hY⟩ := h v r w hw h₀
  exact ⟨Y,hξ,hY.rational⟩

end IntegralStalk
end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.TheRationalIsocrystalComparisonOverConstantExtensions
section



/-! # The rational comparison over the same constant extensions -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {A : Generators pr} {hz : IsPrimitiveRoot ζ D.m}

open Coefficient Crystalline
variable {B : Rings.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

namespace IntegralStalk
variable {X : Betti A e hz}

open Integral Integral.Diagonal Hypersurface
open RealCohomology.IntegralPencil.PrimeAction
open scoped Classical
variable (T : IntegralStalk X δ p) (C : ScalarChoice hz k p)

open GoodPencil
variable {β t : K} {v : Place K} (J : Path δ pr Q')
attribute [local instance] Middle.fibreResidue'
open Bundle Hodge
variable {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
    {ξ : V.Dˣ} (hx : IsPrimitiveRoot ξ D.m)
    (Φ : RationalTheory.{u})

def rationalFibrePeriods (Φ : RationalTheory.{u}) (hn : Nonreal N) (P : LinePaths pr D.m)
    (T : IntegralStalk X (quadraticSign Q d) p) : Prop :=
  ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [IsGalois L H] [Algebra N K] [Algebra H K] [Algebra L K]
    [IsScalarTower L H K] [IsScalarTower L N K]
    (w : FieldView L H) (Q' : FieldView H K),
    RealBase H → finrank H K = 2 →
    ∀ hs : FieldView.Rigidity.Constants Q w Q',
    ∀ (t : H) (ht : t ^ D.m ≠ 1),
      letI := matrixOrder ι
      let J := sectionAt P Q d hn w (FieldView.Rigidity.vertical hs) Q' hs.restriction t ht
      T.rationalSmooth J Φ (algebraMap H K t) ∧
        ∀ {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
          {ξ : V.Dˣ} (hx : IsPrimitiveRoot ξ D.m),
        T.rationalHodge J (algebraMap N K ζ) κ hx ∧
        T.rationalSubspaces J Φ κ hx (algebraMap H K t)

omit [NumberField N] in
theorem rationalFibrePeriods.graded {T : IntegralStalk X (quadraticSign Q d) p}
    (h : T.rationalFibrePeriods Φ hn P) : T.gradedPeriods Φ hn P := by
  intro H K _ _ _ _ _ _ _ _ _ _ _ w Q' hr hd hs t ht
  obtain ⟨ha,hb⟩ := h w Q' hr hd hs t ht
  refine ⟨ha,?_⟩
  intro V _ κ ξ hx
  obtain ⟨hu,hv⟩ := hb κ hx
  exact ⟨hu,hv.degrees⟩

end IntegralStalk
end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.OneEmbeddingTestOverConstantExtensions
section



/-! # Residue operator over all constant extensions -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {A : Generators pr} {hz : IsPrimitiveRoot ζ D.m}

open Coefficient Crystalline
variable {B : Rings.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

namespace IntegralStalk
variable {X : Betti A e hz}

open Integral Integral.Diagonal Hypersurface
open RealCohomology.IntegralPencil.PrimeAction
open scoped Classical
variable (T : IntegralStalk X δ p) (C : ScalarChoice hz k p)

open GoodPencil
variable {β t : K} {v : Place K} (J : Path δ pr Q')
attribute [local instance] Middle.fibreResidue'
open Bundle Hodge
variable {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
    {ξ : V.Dˣ} (hx : IsPrimitiveRoot ξ D.m)
    (Φ : RationalTheory.{u})

def residueFibrePeriods (Φ : RationalTheory.{u}) (hn : Nonreal N) (P : LinePaths pr D.m)
    (T : IntegralStalk X (quadraticSign Q d) p) : Prop :=
  ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [IsGalois L H] [Algebra N K] [Algebra H K] [Algebra L K]
    [IsScalarTower L H K] [IsScalarTower L N K]
    (w : FieldView L H) (Q' : FieldView H K),
    RealBase H → finrank H K = 2 →
    ∀ hs : FieldView.Rigidity.Constants Q w Q',
    ∀ (t : H) (ht : t ^ D.m ≠ 1),
      letI := matrixOrder ι
      let J := sectionAt P Q d hn w (FieldView.Rigidity.vertical hs) Q' hs.restriction t ht
      T.rationalSmooth J Φ (algebraMap H K t) ∧
        ∀ {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
          {ξ : V.Dˣ} (hx : IsPrimitiveRoot ξ D.m),
        T.rationalHodge J (algebraMap N K ζ) κ hx ∧
        T.residueSubspaces J Φ κ hx (algebraMap H K t)

omit [NumberField N] in
theorem residueFibrePeriods.rational {T : IntegralStalk X (quadraticSign Q d) p}
    (h : T.residueFibrePeriods Φ hn P) : T.rationalFibrePeriods Φ hn P := by
  intro H K _ _ _ _ _ _ _ _ _ _ _ w Q' hr hd hs t ht
  obtain ⟨ha,hb⟩ := h w Q' hr hd hs t ht
  refine ⟨ha,?_⟩
  intro V _ κ ξ hx
  obtain ⟨hu,hv⟩ := hb κ hx
  exact ⟨hu,hv.rational⟩

end IntegralStalk
end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.UsingTheCoefficientFieldInTheSpecialFibre
section



/-! # A finite coefficient field on the constituent -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {A : Generators pr} {hz : IsPrimitiveRoot ζ D.m}

open Coefficient Crystalline
variable {B : Rings.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

namespace IntegralStalk
variable {X : Betti A e hz}

open Integral Integral.Diagonal Hypersurface
open RealCohomology.IntegralPencil.PrimeAction
open scoped Classical
variable (T : IntegralStalk X δ p) (C : ScalarChoice hz k p)

open GoodPencil
variable {β t : K} {v : Place K} (J : Path δ pr Q')
attribute [local instance] Middle.fibreResidue'
open Bundle Hodge
variable {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
    {ξ : V.Dˣ} (hx : IsPrimitiveRoot ξ D.m)
    (Φ : RationalTheory.{u})

def fieldSubspaces (Φ : RationalTheory.{u}) (κ : ℤ_[p] ≃+* V.D) (hx : IsPrimitiveRoot ξ D.m) (x : K) : Prop :=
  ∀ (v : atPrime K p) (r : ReductionAt v.val x D.m) (w : RootIdeal K) (hw : Above w v.val),
    letI := res_max v.val
    r.geometric = 0 → ∃ Y : CommonFibre p e (Closure V.D),
      Y.ξ = Units.map (localMap V).toMonoidHom ξ ∧
      Y.fieldAtFermat (Φ.atPlace v w hw) (bettiSymmetries X (fraction_root (localMap V) (inject_local V) hx))
        (fun g : decomp w ↦ (intoClosure (V := V) κ.toRingHom).mapMatrix (T.matrixAt (J.inside g.val)))
        ((Units.map ((localMap V).comp κ.toRingHom).toMonoidHom).comp
          ((epsilon K p).comp (decomp w).subtype))

omit [NumberField L] [NumberField N] [NumberField H] [Algebra L N] [Algebra L H] [Algebra N K] in

theorem fieldSubspaces.residue {Φ : RationalTheory.{u}} {x : K} (h : T.fieldSubspaces J Φ κ hx x) :
    T.residueSubspaces J Φ κ hx x := by
  intro v r w hw h₀
  obtain ⟨Y,hξ,hY⟩ := h v r w hw h₀
  exact ⟨Y,hξ,hY.residue⟩

end IntegralStalk
end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.TheIntegralGradingConditionAtAllPlaces
section



/-! # Comparison over a complete interval of weights -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {A : Generators pr} {hz : IsPrimitiveRoot ζ D.m}

open Coefficient Crystalline
variable {B : Rings.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

namespace IntegralStalk
variable {X : Betti A e hz}

open Integral Integral.Diagonal Hypersurface
open RealCohomology.IntegralPencil.PrimeAction
open scoped Classical
variable (T : IntegralStalk X δ p) (C : ScalarChoice hz k p)

open GoodPencil
variable {β t : K} {v : Place K} (J : Path δ pr Q')
attribute [local instance] Middle.fibreResidue'
open Bundle Hodge
variable {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
    {ξ : V.Dˣ} (hx : IsPrimitiveRoot ξ D.m)
    (Φ : RationalTheory.{u})

def integerSubspaces (Φ : RationalTheory.{u}) (κ : ℤ_[p] ≃+* V.D) (hx : IsPrimitiveRoot ξ D.m) (x : K) : Prop :=
  ∀ (v : atPrime K p) (r : ReductionAt v.val x D.m) (w : RootIdeal K) (hw : Above w v.val),
    letI := res_max v.val
    r.geometric = 0 → ∃ Y : CommonFibre p e (Closure V.D),
      Y.ξ = Units.map (localMap V).toMonoidHom ξ ∧
      Y.integerAtFermat (Φ.atPlace v w hw) (bettiSymmetries X (fraction_root (localMap V) (inject_local V) hx))
        (fun g : decomp w ↦ (intoClosure (V := V) κ.toRingHom).mapMatrix (T.matrixAt (J.inside g.val)))
        ((Units.map ((localMap V).comp κ.toRingHom).toMonoidHom).comp
          ((epsilon K p).comp (decomp w).subtype))

omit [NumberField L] [NumberField N] [NumberField H] [Algebra L N] [Algebra L H] [Algebra N K] in

theorem integerSubspaces.fields {Φ : RationalTheory.{u}} {x : K} (h : T.integerSubspaces J Φ κ hx x) :
    T.fieldSubspaces J Φ κ hx x := by
  intro v r w hw h₀
  obtain ⟨Y,hξ,hY⟩ := h v r w hw h₀
  exact ⟨Y,hξ,hY.fields⟩

end IntegralStalk
end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.UsingFiniteCoefficientFieldsInTheFamily
section



/-! # The comparison after constant field extensions -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {A : Generators pr} {hz : IsPrimitiveRoot ζ D.m}

open Coefficient Crystalline
variable {B : Rings.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

namespace IntegralStalk
variable {X : Betti A e hz}

open Integral Integral.Diagonal Hypersurface
open RealCohomology.IntegralPencil.PrimeAction
open scoped Classical
variable (T : IntegralStalk X δ p) (C : ScalarChoice hz k p)

open GoodPencil
variable {β t : K} {v : Place K} (J : Path δ pr Q')
attribute [local instance] Middle.fibreResidue'
open Bundle Hodge
variable {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
    {ξ : V.Dˣ} (hx : IsPrimitiveRoot ξ D.m)
    (Φ : RationalTheory.{u})

def fieldFibrePeriods (Φ : RationalTheory.{u}) (hn : Nonreal N) (P : LinePaths pr D.m)
    (T : IntegralStalk X (quadraticSign Q d) p) : Prop :=
  ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [IsGalois L H] [Algebra N K] [Algebra H K] [Algebra L K]
    [IsScalarTower L H K] [IsScalarTower L N K]
    (w : FieldView L H) (Q' : FieldView H K),
    RealBase H → finrank H K = 2 →
    ∀ hs : FieldView.Rigidity.Constants Q w Q',
    ∀ (t : H) (ht : t ^ D.m ≠ 1),
      letI := matrixOrder ι
      let J := sectionAt P Q d hn w (FieldView.Rigidity.vertical hs) Q' hs.restriction t ht
      T.rationalSmooth J Φ (algebraMap H K t) ∧
        ∀ {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
          {ξ : V.Dˣ} (hx : IsPrimitiveRoot ξ D.m),
        T.rationalHodge J (algebraMap N K ζ) κ hx ∧
        T.fieldSubspaces J Φ κ hx (algebraMap H K t)

omit [NumberField N] in
theorem fieldFibrePeriods.residue {T : IntegralStalk X (quadraticSign Q d) p}
    (h : T.fieldFibrePeriods Φ hn P) : T.residueFibrePeriods Φ hn P := by
  intro H K _ _ _ _ _ _ _ _ _ _ _ w Q' hr hd hs t ht
  obtain ⟨ha,hb⟩ := h w Q' hr hd hs t ht
  refine ⟨ha,?_⟩
  intro V _ κ ξ hx
  obtain ⟨hu,hv⟩ := hb κ hx
  exact ⟨hu,hv.residue⟩

end IntegralStalk
end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.SpecialFibreComparisonOnRationalMaps
section



/-! # The natural maps in the comparison at each special fibre -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {A : Generators pr} {hz : IsPrimitiveRoot ζ D.m}

open Coefficient Crystalline
variable {B : Rings.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

namespace IntegralStalk
variable {X : Betti A e hz}

open Integral Integral.Diagonal Hypersurface
open RealCohomology.IntegralPencil.PrimeAction
open scoped Classical
variable (T : IntegralStalk X δ p) (C : ScalarChoice hz k p)

open GoodPencil
variable {β t : K} {v : Place K} (J : Path δ pr Q')
attribute [local instance] Middle.fibreResidue'
open Bundle Hodge
variable {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
    {ξ : V.Dˣ} (hx : IsPrimitiveRoot ξ D.m)
    (Φ : RationalTheory.{u})

def functorialSubspaces (Φ : RationalTheory.{u}) (κ : ℤ_[p] ≃+* V.D) (hx : IsPrimitiveRoot ξ D.m) (x : K) : Prop :=
  ∀ (v : atPrime K p) (r : ReductionAt v.val x D.m) (w : RootIdeal K) (hw : Above w v.val),
    letI := res_max v.val
    r.geometric = 0 → ∃ Y : CommonFibre p e (Closure V.D),
      Y.ξ = Units.map (localMap V).toMonoidHom ξ ∧
      Y.functorialAtFermat (Φ.atPlace v w hw) (bettiSymmetries X (fraction_root (localMap V) (inject_local V) hx))
        (fun g : decomp w ↦ (intoClosure (V := V) κ.toRingHom).mapMatrix (T.matrixAt (J.inside g.val)))
        ((Units.map ((localMap V).comp κ.toRingHom).toMonoidHom).comp
          ((epsilon K p).comp (decomp w).subtype))

omit [NumberField L] [NumberField N] [NumberField H] [Algebra L N] [Algebra L H] [Algebra N K] in

theorem functorialSubspaces.integer {Φ : RationalTheory.{u}} {x : K} (h : T.functorialSubspaces J Φ κ hx x) :
    T.integerSubspaces J Φ κ hx x := by
  intro v r w hw h₀
  obtain ⟨Y,hξ,hY⟩ := h v r w hw h₀
  exact ⟨Y,hξ,hY.integer⟩

end IntegralStalk
end CharacterPair
end BUFM.PositiveBG

end
end
