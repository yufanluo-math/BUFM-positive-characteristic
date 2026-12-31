import CoreBatch16110
import CoreBatch10201
import CoreBatch16187
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.Determinant
import CompatLubinSymbol


-- PeriodSubobject
section



/-! # A period basis on a subobject and its consequences for the dimension of solutions -/

noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct InvariantBasis Canonical
open Polynomial
universe u v
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 320000
attribute [local instance] Canonical.restricted Canonical.tower
namespace FilteredTest
variable {k : Type v} {K R D L V : Type u}
    [Field k] [Field K] [CommRing R] [Field D] [Field L]
    [Algebra k R] [Algebra K R] [Algebra K D] [Algebra K L]
    [AddCommGroup V] [Module K V]

namespace Operators

/-- Matrix assertion proved in Colmez–Fontaine, proof of Proposition 4.5.
The index set is that of the solutions, with no assumption about its size. -/
def solutionSubobject (S : Submodule k (R ⊗[K] V)) : Prop :=
  ∃ (W : Submodule K V) (I : Type u) (_ : Fintype I)
    (b : Basis I k S) (c : Basis I K W) (A : Matrix I I R),
    IsUnit A.det ∧ ∀ i, (b i).val = ∑ j, A i j • ((1 : R) ⊗ₜ[K] (c j).val)

variable {S : Submodule k (R ⊗[K] V)}

theorem solutionSubobject.finite (h : solutionSubobject S) : FiniteDimensional k S := by
  obtain ⟨W,I,f,b,c,A,_,_⟩ := h
  exact FiniteDimensional.of_fintype_basis b

theorem solutionSubobject.le [FiniteDimensional K V] (h : solutionSubobject S) :
    finrank k S ≤ finrank K V := by
  obtain ⟨W,I,f,b,c,A,_,_⟩ := h
  rw [finrank_eq_card_basis b,← finrank_eq_card_basis c]
  exact W.finrank_le

theorem full_subspace [FiniteDimensional K V] {W : Submodule K V} {I : Type u}
    [Fintype I] (b : Basis I k S) (c : Basis I K W) (he : finrank k S = finrank K V) :
    W = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_eq_card_basis c,← finrank_eq_card_basis b,he]

theorem solutionSubobject.fills [FiniteDimensional K V] (h : solutionSubobject S)
    (he : finrank k S = finrank K V) : fills S := by
  obtain ⟨W,I,f,b,c,A,hA,ha⟩ := h
  let U := Submodule.span R (S : Set (R ⊗[K] V))
  have hs : ∀ i, ((1 : R) ⊗ₜ[K] (c i).val) ∈ U := by
    apply solved_coordinates A hA U
    intro i
    rw [← ha]
    exact Submodule.subset_span (b i).property
  have hw := full_subspace b c he
  intro v
  let w : W := ⟨v,hw.symm ▸ Submodule.mem_top⟩
  have hu : ∑ i, c.repr w i • (c i).val = v := by
    simpa only [map_sum,map_smul,Submodule.subtype_apply] using
      congrArg W.subtype (c.sum_repr w)
  rw [← hu,TensorProduct.tmul_sum]
  refine U.sum_mem (fun i _ ↦ ?_)
  rw [TensorProduct.tmul_smul,TensorProduct.smul_tmul',Algebra.smul_def (c.repr w i), mul_one]
  simpa only [TensorProduct.smul_tmul',smul_eq_mul,mul_one] using
    U.smul_mem (algebraMap K R (c.repr w i)) (hs i)

end Operators
end FilteredTest
end BUFM.Periods.Weil.RationalDescent.Trivialization
end

end


-- SubobjectNumerical
section


/-! # Colmez–Fontaine through the subobject in Proposition 4.5 -/

noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct InvariantBasis Canonical
open Polynomial
universe u v
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 320000
attribute [local instance] Canonical.restricted Canonical.tower
namespace FilteredTest
variable {k : Type v} {K R D L V : Type u}
    [Field k] [Field K] [CommRing R] [Field D] [Field L]
    [Algebra k R] [Algebra K R] [Algebra K D] [Algebra K L]
    [AddCommGroup V] [Module K V]

variable [Algebra k K]
namespace Operators
variable {δ : R →ₗ[k] R} {φ : R →ₐ[k] R} {σ : K ≃ₐ[k] K}

variable (h : Compatible δ φ σ) (ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V) (A : V →ₗ[K] V)



/-- Finiteness in the necessary direction, the period basis on a subobject,
and the dimension criterion (Colmez–Fontaine, §§4–5). -/
def subobjectTest (p : ℕ) (i : R →ₐ[K] D) (l : L →ₐ[K] D)
    (Λ : ℤ → Set D) (v : K → ℚ) : Prop :=
  ∀ (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V],
    0 < finrank K V →
    ∀ (ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V) (A : V →ₗ[K] V) (f : ℤ → Submodule L (L ⊗[K] V)),
    Function.Bijective ψ → (∀ x, A (ψ x) = (p:K) • ψ (A x)) →
    IsNilpotent (A : Module.End K V) →
    Antitone f → (∃ a, f a = ⊤) → (∃ b, f b = ⊥) →
    let S := space h ψ A i l Λ f

    (FiniteDimensional k S → inequalities v ψ A f) ∧
    (inequalities v ψ A f → solutionSubobject S) ∧
    (∀ _ : FiniteDimensional k S, ∀ u : preserved ψ (⊤ : Submodule K V),
      hodge f ⊤ = newton v ψ ⊤ u ↔ finrank k S = finrank K V)

theorem subobjectTest.numerical {p : ℕ} {i : R →ₐ[K] D} {l : L →ₐ[K] D}
    {Λ : ℤ → Set D} {v : K → ℚ} (H : subobjectTest h p i l Λ v) :
    numerical h p i l Λ v := by
  intro V _ _ _ hd ψ A f hb hN hn hd' ha hz
  obtain ⟨hfin,hsub,hnum⟩ := H V hd ψ A f hb hN hn hd' ha hz
  refine ⟨⟨hfin,fun he ↦ (hsub he).finite⟩,?_⟩
  intro hs
  have hW := hsub (hfin hs)
  refine ⟨hW.le,fun u ↦ ⟨(hnum hs u).mpr,fun he ↦ ?_⟩⟩
  exact hW.fills ((hnum hs u).mp he)

end Operators
end FilteredTest
end BUFM.Periods.Weil.RationalDescent.Trivialization
end

end


-- SubobjectCriterion
section


/-! # The subobject form of the comparison test on a shared period field -/

noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open IntermediateField
open scoped Classical
universe u v w
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 460000
variable {p : ℕ} [Fact p.Prime] {B : Model p}
    {D : Logarithm B} {L : IntermediateField ℚ_[p] (A p)}
namespace Logarithm.Change

open SinglePlace.Induction
variable {K : Type u} [Field K] [NumberField K] {v : PointAt K p}
    (d : Position v) (hB : Laws B) (h : FixedLaws D)

open Kummer CharacterPair.IntegralStalk
variable (T : CrystallineRings) (hT : T.BaseLaws) (h₀ : Valid T.cris)

open SinglePlace.OrdinaryGrading AtCoefficient.PrimitiveDescent

open BUFM.Periods.Weil.RationalDescent
open BUFM.Periods.Weil.RationalDescent.Trivialization
open LocalModel LocalModel.PeriodField LocalModel.ScalarPeriods.FieldData
open scoped TensorProduct
namespace Shared
attribute [local instance] PeriodField.fieldBase
variable (P : PeriodField.{u} D) (W : P.Parameter)
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 850000
open FilteredTest Polynomial

open FilteredTest.Operators

def SubobjectCriterion : Prop :=
  ∀ {M M₀ : Type u} [Field M] [Field M₀] [Algebra ℚ_[p] M] [Algebra ℚ_[p] M₀]
    [FiniteDimensional ℚ_[p] M] [FiniteDimensional ℚ_[p] M₀]
    (b : M →ₐ[ℚ_[p]] A p) (e : M₀ →ₐ[ℚ_[p]] M)
    (j : M₀ →ₐ[ℚ_[p]] ULift.{u} B.R) (σ : M₀ ≃ₐ[ℚ_[p]] M₀),
    (∀ y, b y ∈ maximalUnramified p ↔ ∃ x, e x = y) →
    ∀ hσ : (∀ x, copyOp (frobenius D) (Polynomial.C (j x)) = Polynomial.C (j (σ x))),
    letI := e.toRingHom.toAlgebra
    letI := (Polynomial.C.comp j.toRingHom).toAlgebra
    ∀ [Algebra M₀ P.Y] (i : Polynomial (ULift.{u} B.R) →ₐ[M₀] P.Y)
        (l : M →ₐ[M₀] P.Y), (∀ a, i a = P.j a) → (∀ y, l y = P.ι (b y)) →
      FilteredTest.Operators.subobjectTest (compatibility j σ hσ) p i l (step P W) (degree p)

theorem SubobjectCriterion.numeric (H : SubobjectCriterion P W) : NumericalCriterion P W := by
  intro M M₀ _ _ _ _ _ _ b e j σ he hσ
  letI := e.toRingHom.toAlgebra
  letI := (Polynomial.C.comp j.toRingHom).toAlgebra
  intro _ i l hi hl
  exact FilteredTest.Operators.subobjectTest.numerical _ (H b e j σ he hσ i l hi hl)



end Shared
end Logarithm.Change
end BUFM.PositiveBG.Crystalline.Rational
end

end


-- SubobjectComparison
section



/-! # The equality case of the subobject criterion in the shared comparison -/

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Module IsLocalRing Reduction PositiveBG
universe u
set_option maxHeartbeats 6900000
set_option synthInstance.maxHeartbeats 700000
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open SinglePlace SinglePlace.Hodge.TateFixed SinglePlace.Hodge.TateFixed.Inertial
open Crystalline Rational.AtLabel Rational.Logarithm Rational.OverUnramified Rational.RationalLT
open Rational.Logarithm.Change LocalModel.ScalarPeriods.FieldData Rational.Logarithm.LocalCrystal
open LocalIndices.Roster.CMFactors
namespace LocalIndices.Roster.CMFactors
namespace SplitComparison
namespace AtPrime
variable {p : ℕ} [Fact p.Prime]
open Ground.Radicals Tilt.InertialTensors


open DirectArtin.FiniteComparison.FiniteExtensions.Independent
open StructuralFactor.Coordinates


structure SubobjectComparison (F : EveryField.{u}) (hs : senRational)
    (hf : ∀ (p : ℕ) [Fact p.Prime], completedFixed p) (T : Ground.Rings.{u}) : Prop where
  criterion : ∀ (p : ℕ) [Fact p.Prime], Shared.SubobjectCriterion (T.family.field p) (T.family.order p)
  lubinTate : ∀ (p : ℕ) [Fact p.Prime],
    let Y := (T.family.order p).asPeriods hs (hf p)
    let V₀ := (T.family.order p).asValuation hs (hf p)
    normalizedPeriod F T.family.base.rings.periods Y V₀

theorem SubobjectComparison.projected {F : EveryField.{u}} {hs : senRational}
    {hf : ∀ (p : ℕ) [Fact p.Prime], completedFixed p} {T : Ground.Rings.{u}}
    (h : SubobjectComparison F hs hf T) : ProjectedComparison F hs hf T where
  criterion p _ := Shared.SubobjectCriterion.numeric _ _ (h.criterion p)
  lubinTate := h.lubinTate


end AtPrime
end SplitComparison
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- PeriodRange
section




/-! # Descending the range of the canonical semistable comparison -/

noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct InvariantBasis Canonical
open Polynomial
universe u v
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 320000
attribute [local instance] Canonical.restricted Canonical.tower
namespace FilteredTest
variable {k : Type v} {K R D L V : Type u}
    [Field k] [Field K] [CommRing R] [Field D] [Field L]
    [Algebra k R] [Algebra K R] [Algebra K D] [Algebra K L]
    [AddCommGroup V] [Module K V]

namespace Operators

def constantVectors (U : Submodule R (R ⊗[K] V)) : Submodule K V where
  carrier := {v | (1 : R) ⊗ₜ[K] v ∈ U}
  zero_mem' := by simp
  add_mem' := by
    rintro x y (hx : (1 : R) ⊗ₜ[K] x ∈ U) (hy : (1 : R) ⊗ₜ[K] y ∈ U)
    change (1 : R) ⊗ₜ[K] (x + y) ∈ U
    rw [tmul_add]
    exact U.add_mem hx hy
  smul_mem' := by
    intro a x hx
    change (1 : R) ⊗ₜ[K] x ∈ U at hx
    change (1 : R) ⊗ₜ[K] (a • x) ∈ U
    rw [tmul_smul,smul_tmul',Algebra.smul_def a, mul_one]
    simpa only [smul_tmul',smul_eq_mul,mul_one] using U.smul_mem (algebraMap K R a) hx

theorem baseChangeRange (W : Submodule K V) :
    LinearMap.range (W.subtype.baseChange R) = W.baseChange R := by
  apply le_antisymm
  · rintro _ ⟨z,rfl⟩
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | tmul a w =>
      rw [LinearMap.baseChange_tmul]
      exact Submodule.tmul_mem_baseChange_of_mem a w.property
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨w,hw,rfl⟩
    exact ⟨(1 : R) ⊗ₜ[K] (⟨w,hw⟩ : W),rfl⟩

theorem baseChangeInclusion (W : Submodule K V) :
    Function.Injective (W.subtype.baseChange R) := by
  rw [LinearMap.baseChange_eq_ltensor]
  exact Module.Flat.lTensor_preserves_injective_linearMap _ W.subtype_injective

/-- Injectivity of the comparison and descent of its image. We ask only for
    containment of the solutions in the scalar extension of the constants. -/
def descends (S : Submodule k (R ⊗[K] V)) : Prop :=
  Function.Injective (beta S) ∧
  ∀ s : S, s.val ∈ (constantVectors (LinearMap.range (beta S))).baseChange R

variable {S : Submodule k (R ⊗[K] V)}

theorem descends.equality (H : descends S) :
    LinearMap.range (beta S) =
      LinearMap.range ((constantVectors (LinearMap.range (beta S))).subtype.baseChange R) := by
  rw [baseChangeRange]
  apply le_antisymm
  · have hr : LinearMap.range (beta S) = Submodule.span R (S : Set (R ⊗[K] V)) := by
      rw [beta,LinearMap.range_liftBaseChange,Submodule.range_subtype]
    exact hr.le.trans (Submodule.span_le.mpr (fun s hs ↦ H.2 ⟨s,hs⟩))
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨v,hv,rfl⟩
    exact hv

theorem descends.isomorphism (H : descends S) :
    ∃ (W : Submodule K V) (e : (R ⊗[k] S) ≃ₗ[R] (R ⊗[K] W)),
      ∀ x, (W.subtype.baseChange R) (e x) = beta S x := by
  let W := constantVectors (LinearMap.range (beta S))
  let a := LinearEquiv.ofInjective (beta S) H.1
  let b := LinearEquiv.ofEq _ _ H.equality
  let c := LinearEquiv.ofInjective (W.subtype.baseChange R) (baseChangeInclusion W)
  refine ⟨W,(a.trans b).trans c.symm,fun x ↦ ?_⟩
  exact LinearEquiv.ofInjective_symm_apply (W.subtype.baseChange R)
    (h := baseChangeInclusion W) (b (a x))


/-- Both bases now have the same arbitrary finite index type. In particular
there is a single choice of decidable equality in the two determinants. -/
theorem periodMatrix {W : Submodule K V} {I : Type u} [Fintype I]
    (b : Basis I k S) (c : Basis I K W) (e : (R ⊗[k] S) ≃ₗ[R] (R ⊗[K] W))
    (he : ∀ x, (W.subtype.baseChange R) (e x) = beta S x) : solutionSubobject S := by
  let A := Matrix.transpose (LinearMap.toMatrix (b.baseChange R) (c.baseChange R) e)
  refine ⟨W,I,inferInstance,b,c,A,?_,?_⟩
  · dsimp only [A]
    rw [Matrix.det_transpose]
    apply Matrix.isUnit_det_of_left_inverse (B :=
      LinearMap.toMatrix (c.baseChange R) (b.baseChange R) e.symm)
    simpa using (LinearMap.toMatrix_comp (b.baseChange R) (c.baseChange R)
      (b.baseChange R) e.symm e).symm
  · intro i
    have h := congrArg (W.subtype.baseChange R)
      ((c.baseChange R).sum_repr (e (b.baseChange R i)))
    rw [he] at h
    simpa only [A,Matrix.transpose_apply,LinearMap.toMatrix_apply,
      LinearEquiv.coe_coe,Basis.baseChange_apply,beta,LinearMap.liftBaseChange_tmul,
      one_smul,Submodule.subtype_apply,map_sum,map_smul,LinearMap.baseChange_tmul] using h.symm

/-- Even the index of a basis of solutions can be selected before a proof
    of finite dimensionality. Rank invariance over R then makes it finite. -/
theorem descends.subobject [Nontrivial R] [FiniteDimensional K V]
    (H : descends S) : solutionSubobject S := by
  obtain ⟨W,e,he⟩ := H.isomorphism
  let b := Basis.ofVectorSpace k S
  let c₀ := Basis.ofVectorSpace K W
  let f := ((b.baseChange R).map e).indexEquiv (c₀.baseChange R)
  letI : Fintype (Basis.ofVectorSpaceIndex k S) := Fintype.ofEquiv _ f.symm
  let c := c₀.reindex f.symm
  exact periodMatrix b c e he

/-- An elementary test for containment of the image, using a basis of the source. -/
theorem generatorRange {M : Type u} [AddCommMonoid M] [Module R M] {I : Type u}
    [Fintype I] (b : Basis I R M) (g : M →ₗ[R] (R ⊗[K] V)) (U : Submodule R (R ⊗[K] V))
    (h : ∀ i, g (b i) ∈ U) : LinearMap.range g ≤ U := by
  rintro _ ⟨x,rfl⟩
  rw [← b.sum_repr x,map_sum]
  exact U.sum_mem fun i _ ↦ by rw [map_smul]; exact U.smul_mem _ (h i)

/-- Conversely, the unit determinant gives equality of the two comparison
    images. Surjectivity on that image implies injectivity by the Orzech property. -/
theorem solutionSubobject.descends (H : solutionSubobject S) : descends S := by
  obtain ⟨W,I,fi,b,c,A,hA,ha⟩ := H
  letI : Fintype I := fi
  let g := W.subtype.baseChange R
  let U := LinearMap.range (beta S)
  have hb (i : I) : (beta S) (b.baseChange R i) = (b i).val := by
    rw [Basis.baseChange_apply,beta,LinearMap.liftBaseChange_tmul,one_smul]
    rfl
  have hc (i : I) : g (c.baseChange R i) = (1 : R) ⊗ₜ[K] (c i).val := by
    rw [Basis.baseChange_apply]
    rfl
  have hl : U ≤ LinearMap.range g := by
    refine generatorRange (R := R) (K := K) (V := V) (I := I) (M := R ⊗[k] S) (b.baseChange R) (beta S) (LinearMap.range g) (fun i ↦ ?_)
    rw [hb,ha]
    exact (LinearMap.range g).sum_mem fun j _ ↦
      (LinearMap.range g).smul_mem _ ⟨_,hc j⟩
  have ht (j : I) : (1 : R) ⊗ₜ[K] (c j).val ∈ U := by
    refine solved_coordinates A hA U (fun i ↦ (1 : R) ⊗ₜ[K] (c i).val) ?_ j
    intro i
    rw [← ha]
    exact ⟨_,hb i⟩
  have he : LinearMap.range g = U := by
    refine le_antisymm (generatorRange (R := R) (K := K) (V := V) (I := I) (c.baseChange R) g U ?_) hl
    intro i
    rw [hc]
    exact ht i
  constructor
  · let e := (b.baseChange R).equiv (c.baseChange R) (Equiv.refl I)
    let f := (e.trans (LinearEquiv.ofInjective g (baseChangeInclusion W))).trans
      (LinearEquiv.ofEq _ _ he)
    haveI : Module.Finite R U := Module.Finite.of_basis ((b.baseChange R).map f)
    have hi := OrzechProperty.injective_of_surjective_of_injective f.toLinearMap
      (beta S).rangeRestrict f.injective (beta S).surjective_rangeRestrict
    exact fun x y hxy ↦ hi (Subtype.ext hxy)
  · intro s
    have hz : s.val ∈ U := ⟨(1 : R) ⊗ₜ[k] s,by
      rw [beta,LinearMap.liftBaseChange_tmul,one_smul]; rfl⟩
    refine (show U ≤ (constantVectors U).baseChange R from ?_) hz
    rw [← he]
    exact generatorRange (R := R) (K := K) (V := V) (I := I) (c.baseChange R) g _ (fun i ↦ by
      rw [hc]
      exact Submodule.tmul_mem_baseChange_of_mem _ (show (c i).val ∈
        constantVectors (LinearMap.range g) from ⟨_, hc i⟩))

theorem descends_iff_subobject [Nontrivial R] [FiniteDimensional K V] :
    descends S ↔ solutionSubobject S := ⟨descends.subobject,solutionSubobject.descends⟩

end Operators
end FilteredTest
end BUFM.Periods.Weil.RationalDescent.Trivialization
end

end


-- DescentComparison
section



/-! # The semistable comparison from the descent of the canonical image -/

noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct InvariantBasis Canonical
open Polynomial
universe u v
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 320000
attribute [local instance] Canonical.restricted Canonical.tower
namespace FilteredTest
variable {k : Type v} {K R D L V : Type u}
    [Field k] [Field K] [CommRing R] [Field D] [Field L]
    [Algebra k R] [Algebra K R] [Algebra K D] [Algebra K L]
    [AddCommGroup V] [Module K V]

variable [Algebra k K]
namespace Operators
variable {δ : R →ₗ[k] R} {φ : R →ₐ[k] R} {σ : K ≃ₐ[k] K}

variable (h : Compatible δ φ σ) (ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V) (A : V →ₗ[K] V)

/-- The inequalities imply injectivity and descent of the comparison image.
    This formulation contains neither a dimension bound nor a matrix. -/
def descentTest (p : ℕ) (i : R →ₐ[K] D) (l : L →ₐ[K] D)
    (Λ : ℤ → Set D) (v : K → ℚ) : Prop :=
  ∀ (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V],
    0 < finrank K V →
    ∀ (ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V) (A : V →ₗ[K] V) (f : ℤ → Submodule L (L ⊗[K] V)),
    Function.Bijective ψ → (∀ x, A (ψ x) = (p:K) • ψ (A x)) →
    IsNilpotent (A : Module.End K V) →
    Antitone f → (∃ a, f a = ⊤) → (∃ b, f b = ⊥) →
    let S := space h ψ A i l Λ f
    (FiniteDimensional k S → inequalities v ψ A f) ∧
    (inequalities v ψ A f → descends S) ∧
    (∀ _ : FiniteDimensional k S, ∀ u : preserved ψ (⊤ : Submodule K V),
      hodge f ⊤ = newton v ψ ⊤ u ↔ finrank k S = finrank K V)

theorem descentTest.subobject [Nontrivial R] {p : ℕ} {i : R →ₐ[K] D} {l : L →ₐ[K] D}
    {Λ : ℤ → Set D} {v : K → ℚ} (H : descentTest h p i l Λ v) :
    subobjectTest h p i l Λ v := by
  intro V _ _ _ hd ψ A f hb hN hn hd' ha hz
  obtain ⟨hfin,hsub,hnum⟩ := H V hd ψ A f hb hN hn hd' ha hz
  exact ⟨hfin,fun hi ↦ (hsub hi).subobject,hnum⟩

theorem subobjectTest.descent {p : ℕ} {i : R →ₐ[K] D} {l : L →ₐ[K] D}
    {Λ : ℤ → Set D} {v : K → ℚ} (H : subobjectTest h p i l Λ v) :
    descentTest h p i l Λ v := by
  intro V _ _ _ hd ψ A f hb hN hn hd' ha hz
  obtain ⟨hfin,hsub,hnum⟩ := H V hd ψ A f hb hN hn hd' ha hz
  exact ⟨hfin,fun hi ↦ (hsub hi).descends,hnum⟩

end Operators
end FilteredTest
end BUFM.Periods.Weil.RationalDescent.Trivialization
end

noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open IntermediateField
open scoped Classical
universe u v w
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 460000
variable {p : ℕ} [Fact p.Prime] {B : Model p}
    {D : Logarithm B} {L : IntermediateField ℚ_[p] (A p)}
namespace Logarithm.Change

open SinglePlace.Induction
variable {K : Type u} [Field K] [NumberField K] {v : PointAt K p}
    (d : Position v) (hB : Laws B) (h : FixedLaws D)

open Kummer CharacterPair.IntegralStalk
variable (T : CrystallineRings) (hT : T.BaseLaws) (h₀ : Valid T.cris)

open SinglePlace.OrdinaryGrading AtCoefficient.PrimitiveDescent

open BUFM.Periods.Weil.RationalDescent
open BUFM.Periods.Weil.RationalDescent.Trivialization
open LocalModel LocalModel.PeriodField LocalModel.ScalarPeriods.FieldData
open scoped TensorProduct
namespace Shared
attribute [local instance] PeriodField.fieldBase
variable (P : PeriodField.{u} D) (W : P.Parameter)
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 850000
open FilteredTest Polynomial

open FilteredTest.Operators

def DescentCriterion : Prop :=
  ∀ {M M₀ : Type u} [Field M] [Field M₀] [Algebra ℚ_[p] M] [Algebra ℚ_[p] M₀]
    [FiniteDimensional ℚ_[p] M] [FiniteDimensional ℚ_[p] M₀]
    (b : M →ₐ[ℚ_[p]] A p) (e : M₀ →ₐ[ℚ_[p]] M)
    (j : M₀ →ₐ[ℚ_[p]] ULift.{u} B.R) (σ : M₀ ≃ₐ[ℚ_[p]] M₀),
    (∀ y, b y ∈ maximalUnramified p ↔ ∃ x, e x = y) →
    ∀ hσ : (∀ x, copyOp (frobenius D) (Polynomial.C (j x)) = Polynomial.C (j (σ x))),
    letI := e.toRingHom.toAlgebra
    letI := (Polynomial.C.comp j.toRingHom).toAlgebra
    ∀ [Algebra M₀ P.Y] (i : Polynomial (ULift.{u} B.R) →ₐ[M₀] P.Y)
        (l : M →ₐ[M₀] P.Y), (∀ a, i a = P.j a) → (∀ y, l y = P.ι (b y)) →
      FilteredTest.Operators.descentTest (compatibility j σ hσ) p i l (step P W) (degree p)

theorem DescentCriterion.subobject (H : DescentCriterion P W) : SubobjectCriterion P W := by
  intro M M₀ _ _ _ _ _ _ b e j σ he hσ
  letI := e.toRingHom.toAlgebra
  letI := (Polynomial.C.comp j.toRingHom).toAlgebra
  intro _ i l hi hl
  exact FilteredTest.Operators.descentTest.subobject _ (H b e j σ he hσ i l hi hl)
theorem SubobjectCriterion.descent (H : SubobjectCriterion P W) : DescentCriterion P W := by
  intro M M₀ _ _ _ _ _ _ b e j σ he hσ
  letI := e.toRingHom.toAlgebra
  letI := (Polynomial.C.comp j.toRingHom).toAlgebra
  intro _ i l hi hl
  exact FilteredTest.Operators.subobjectTest.descent _ (H b e j σ he hσ i l hi hl)

end Shared
end Logarithm.Change
end BUFM.PositiveBG.Crystalline.Rational
end

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Module IsLocalRing Reduction PositiveBG
universe u
set_option maxHeartbeats 6900000
set_option synthInstance.maxHeartbeats 700000
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open SinglePlace SinglePlace.Hodge.TateFixed SinglePlace.Hodge.TateFixed.Inertial
open Crystalline Rational.AtLabel Rational.Logarithm Rational.OverUnramified Rational.RationalLT
open Rational.Logarithm.Change LocalModel.ScalarPeriods.FieldData Rational.Logarithm.LocalCrystal
open LocalIndices.Roster.CMFactors
namespace LocalIndices.Roster.CMFactors
namespace SplitComparison
namespace AtPrime
variable {p : ℕ} [Fact p.Prime]
open Ground.Radicals Tilt.InertialTensors

open DirectArtin.FiniteComparison.FiniteExtensions.Independent
open StructuralFactor.Coordinates

structure DescentComparison (F : EveryField.{u}) (hs : senRational)
    (hf : ∀ (p : ℕ) [Fact p.Prime], completedFixed p) (T : Ground.Rings.{u}) : Prop where
  criterion : ∀ (p : ℕ) [Fact p.Prime], Shared.DescentCriterion (T.family.field p) (T.family.order p)
  lubinTate : ∀ (p : ℕ) [Fact p.Prime],
    let Y := (T.family.order p).asPeriods hs (hf p)
    let V₀ := (T.family.order p).asValuation hs (hf p)
    normalizedPeriod F T.family.base.rings.periods Y V₀

theorem DescentComparison.subobject {F : EveryField.{u}} {hs : senRational}
    {hf : ∀ (p : ℕ) [Fact p.Prime], completedFixed p} {T : Ground.Rings.{u}}
    (h : DescentComparison F hs hf T) : SubobjectComparison F hs hf T where
  criterion p _ := Shared.DescentCriterion.subobject _ _ (h.criterion p)
  lubinTate := h.lubinTate

theorem SubobjectComparison.descent {F : EveryField.{u}} {hs : senRational}
    {hf : ∀ (p : ℕ) [Fact p.Prime], completedFixed p} {T : Ground.Rings.{u}}
    (h : SubobjectComparison F hs hf T) : DescentComparison F hs hf T where
  criterion p _ := Shared.SubobjectCriterion.descent _ _ (h.criterion p)
  lubinTate := h.lubinTate

end AtPrime
end SplitComparison
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- TensorComparison
section



/-! # Comparison from a canonical semistable range and one labelled period -/

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Module IsLocalRing Reduction PositiveBG
universe u
set_option maxHeartbeats 6900000
set_option synthInstance.maxHeartbeats 700000
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open SinglePlace SinglePlace.Hodge.TateFixed SinglePlace.Hodge.TateFixed.Inertial
open Crystalline Rational.AtLabel Rational.Logarithm Rational.OverUnramified Rational.RationalLT
open Rational.Logarithm.Change LocalModel.ScalarPeriods.FieldData Rational.Logarithm.LocalCrystal
open LocalIndices.Roster.CMFactors
namespace LocalIndices.Roster.CMFactors
namespace SplitComparison
namespace AtPrime
variable {p : ℕ} [Fact p.Prime]
open Ground.Radicals Tilt.InertialTensors


open DirectArtin.FiniteComparison.FiniteExtensions.Independent
open StructuralFactor.Coordinates

def intrinsicPeriod (F : EveryField.{u}) (Φ : Rational.PeriodRings)
    (P : LocalModel.ScalarPeriods.{u} (Φ.log p)) (W : P.ValuationData) : Prop :=
  ∀ (V : Curves.Valuation.{u} p) [CharZero V.D]
    [TopologicalSpace V.D] [CompactSpace V.D] [T2Space V.D] [IsTopologicalRing V.D]
    (κ : ℤ_[p] →+* V.D),
    letI := (rationalScalar κ).toAlgebra
    ∀ [FiniteDimensional ℚ_[p] (FractionRing V.D)]
    (i : FractionRing V.D →ₐ[ℚ_[p]] Hodge.TateFixed.A p)
    (j : Coefficient.Closure V.D ≃+* Hodge.TateFixed.A p)
    (d : LocalGroup V.D →* Hodge.TateFixed.G p),
    (∀ x, j (algebraMap (FractionRing V.D) (Coefficient.Closure V.D) x) = i x) →
    (∀ g x, d g (j x) = j (g x)) →
    ∀ (a : V.D) (ha : Irreducible a),
      let X := normalizedUnit F V a ha
      let f := Nat.log p (Nat.card (ResidueField V.D))
      tensorPeriod W i d ((unitsInto V.D).comp (X.χ.comp (NormSymbol.projection _))) (parameterUnit a ha) f

theorem intrinsicPeriod.normalized {F : EveryField.{u}} {Φ : Rational.PeriodRings}
    {P : LocalModel.ScalarPeriods.{u} (Φ.log p)} {W : P.ValuationData}
    (ho : admitsOrders W) (h : intrinsicPeriod F Φ P W) : normalizedPeriod F Φ P W := by
  intro V _ _ _ _ _ κ
  letI := (rationalScalar κ).toAlgebra
  intro _ i j d hi hd a ha
  exact tensorPeriod.one_period ho (exists_residueIndex V κ i) (h V κ i j d hi hd a ha)

structure TensorComparison (F : EveryField.{u}) (hs : senRational)
    (hf : ∀ (p : ℕ) [Fact p.Prime], completedFixed p) (T : Ground.Rings.{u}) : Prop where
  criterion : ∀ (p : ℕ) [Fact p.Prime], Shared.DescentCriterion (T.family.field p) (T.family.order p)
  lubinTate : ∀ (p : ℕ) [Fact p.Prime],
    let Y := (T.family.order p).asPeriods hs (hf p)
    let V₀ := (T.family.order p).asValuation hs (hf p)
    intrinsicPeriod F T.family.base.rings.periods Y V₀

theorem TensorComparison.descent {F : EveryField.{u}} {hs : senRational}
    {hf : ∀ (p : ℕ) [Fact p.Prime], completedFixed p} {T : Ground.Rings.{u}}
    (h : TensorComparison F hs hf T) : DescentComparison F hs hf T where
  criterion := h.criterion
  lubinTate p _ := by
    apply intrinsicPeriod.normalized _ (h.lubinTate p)
    intro x hx
    obtain ⟨m,y,hy,he⟩ := (T.family.order p).order x hx
    exact ⟨m,y,hy,he.symm⟩

end AtPrime
end SplitComparison
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end


end


-- RelativeLubinLine
section


/-! # The Lubin–Tate period on the relative crystalline tensor product -/

noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational
open Primes Reduction IsLocalRing Matrix Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u v
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 480000
variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

open IntermediateField
open Periods.LocalComparison Periods.LocalComparison.PeriodEquation
open scoped TensorProduct
open Periods.Weil.Splitting.Spectral.CharacterPeriods


namespace Logarithm
open Polynomial PeriodMinors
attribute [local instance] Algebra.TensorProduct.rightAlgebra
variable {B : Model p} {D : Logarithm B} {M : Type u} [Field M] [Algebra ℚ_[p] M]
    {H : Type u} [Group H] {d : H →* G p} {r : H →* Mˣ}
namespace LocalCrystal

open RationalLT Change Change.LocalModel Change.LocalModel.ScalarPeriods Change.LocalModel.ScalarPeriods.FieldData
variable {P : ScalarPeriods.{u} D} {W : P.ValuationData}
    {i : M →ₐ[ℚ_[p]] Hodge.TateFixed.A p}

open OverUnramified
variable {a : maximalUnramified p} {z : M} {f : ℕ} 

namespace StructuralFactor
open Algebra.TensorProduct

variable {T : Type u} [CommRing T] [Algebra ℚ_[p] T]
    {q : constants B M →ₐ[ℚ_[p]] T}
    {π : Mˣ} {α : T}

namespace Coordinates

open BUFM.Periods.Weil.Splitting.Spectral.Unprojected
open BUFM.PositiveBG.SinglePlace.Hodge


/-- A test only on the simple tensors of the indicated presentation. -/
def pureRule {S : Type*} [CommRing S] (q : constants B M →ₐ[ℚ_[p]] T)
    (F : constants B M →+* S) (L : T →+* S) : Prop :=
  ∀ (x : M) (b : B.R),
    L (q (x ⊗ₜ[ℚ_[p]] (ULift.up b : ULift.{u} B.R))) =
      F (x ⊗ₜ[ℚ_[p]] (ULift.up b : ULift.{u} B.R))

theorem pureRule.all {S : Type*} [CommRing S]
    {F : constants B M →+* S} {L : T →+* S} (h : pureRule q F L)
    (x : constants B M) : L (q x) = F x := by
  obtain ⟨n,y,b,rfl⟩ := exists_pureSum x
  simp only [pureSum,map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ h (y j) (b j)

theorem pureRule.unique {S : Type*} [CommRing S]
    {F : constants B M →+* S} {L L' : T →+* S}
    (hs : Function.Surjective q) (h : pureRule q F L) (h' : pureRule q F L') : L = L' := by
  ext t
  obtain ⟨x,rfl⟩ := hs t
  exact (h.all x).trans (h'.all x).symm

/-- The canonical operators on the relative product. The label at an
embedding uses the unique Frobenius exponent induced on residue fields. -/
structure RelativeMaps (P : ScalarPeriods.{u} D) (i : M →ₐ[ℚ_[p]] A p)
    (d : H →* G p) (f : ℕ) (q : constants B M →ₐ[ℚ_[p]] T) where
  action : H → T →+* T
  frobenius : T →+* T
  atLabel : (M →ₐ[ℚ_[p]] A p) → T →+* P.Y
  onto : Function.Surjective q
  act : ∀ g, pureRule q (q.toRingHom.comp (constantAction M B (d g))) (action g)
  phi : pureRule q (q.toRingHom.comp (power (constantFrobenius D M) f)) frobenius
  read : ∀ (s : M →ₐ[ℚ_[p]] A p) (j : Fin f), residueIndex i s j.val →
    pureRule q ((readAt P s).comp (power (constantFrobenius D M) j.val)) (atLabel s)

namespace RelativeMaps

variable (X : RelativeMaps P i d f q)

theorem act_eq (g : H) (x : constants B M) :
    X.action g (q x) = q (constantAction M B (d g) x) := (X.act g).all x

theorem phi_eq (x : constants B M) :
    X.frobenius (q x) = q (power (constantFrobenius D M) f x) := X.phi.all x

theorem read_eq (s : M →ₐ[ℚ_[p]] A p) (j : Fin f) (hs : residueIndex i s j.val)
    (x : constants B M) :
    X.atLabel s (q x) = readAt P s (power (constantFrobenius D M) j.val x) :=
  (X.read s j hs).all x

theorem unique (h : ∀ s, ∃ j : Fin f, residueIndex i s j.val)
    (Y : RelativeMaps P i d f q) : X = Y := by
  have a : X.action = Y.action :=
    funext fun g ↦ (X.act g).unique X.onto (Y.act g)
  have b : X.frobenius = Y.frobenius := X.phi.unique X.onto Y.phi
  have c : X.atLabel = Y.atLabel := by
    funext s
    obtain ⟨j,hj⟩ := h s
    exact (X.read s j hj).unique X.onto (Y.read s j hj)
  cases X
  cases Y
  cases a
  cases b
  cases c
  rfl

end RelativeMaps

namespace RelativeMaps

theorem available [FiniteDimensional ℚ_[p] M]
    (hq : RelativeTensor.Presents q (ratio B z a - 1))
    (hf : 0 < f) (h : FixedLaws D) (hc : compatibleScalars P)
    (ha : torsionLift a) (hi : a.val = i z) (hz : IsPrimitiveRoot z (p^f-1))
    (hg : ∀ g, d g (i z) = i z)
    (hr : ∀ s, ∃ j : Fin f, residueIndex i s j.val) :
    Nonempty (RelativeMaps P i d f q) := by
  have hd := fun g ↦ (action_over_ground hq h ha hi (hg g)).exists
  choose σ hσ using hd
  obtain ⟨φ,hφ,_⟩ := frobenius_over_ground hq hf h ha hi hz
  have hn := hz.ne_zero (order_prime_to_residue (p:=p) hf).1.ne'
  choose k hk using hr
  have hl := fun s ↦ (label_over_ground hq h hc ha hi hn s (k s).val
    (index_on_root hf hz (hk s))).exists
  choose ι hι using hl
  refine ⟨⟨σ,φ,ι,hq.surjective,fun g x b ↦ hσ g _,fun x b ↦ hφ _,?_⟩⟩
  intro s j hj
  have he : j = k s := index_unique hz j (index_on_root hf hz hj) (hk s)
  subst j
  exact fun x b ↦ hι s _

theorem canonical [FiniteDimensional ℚ_[p] M]
    (h : FixedLaws D) (hc : compatibleScalars P)
    (hf : 0 < f) (hz : IsPrimitiveRoot z (p^f-1))
    (τ : H) (ht : ∀ y : maximalUnramified p, torsionLift y → d τ y.val = y.val ^ (p^f))
    (hg : ∀ g y, d g (i y) = i y)
    (hr : ∀ s, ∃ j : Fin f, residueIndex i s j.val) :
    letI := overField B i
    letI := field_tower B i
    let q := mapOfCompatibleSMul (GroundField i) ℚ_[p] M (ULift.{u} B.R)
    ∃! _X : RelativeMaps P i d f q, True := by
  letI := overField B i
  letI := field_tower B i
  obtain ⟨a,hi,ha⟩ := unramified_root hf hz i
  have hq := field_presentation B hf hz i hi (d τ) ht (hg τ)
  obtain ⟨X⟩ := available hq hf h hc ha hi hz (fun g ↦ hg g z) hr
  exact ⟨X,trivial,fun Y _ ↦ Y.unique hr X⟩

end RelativeMaps


/-- The assumption on the relative tensor only involves one of its units.
Each embedding is read exactly once, using the descended operators. -/
def relativeUnit (W : P.ValuationData) (i : M →ₐ[ℚ_[p]] A p)
    (d : H →* G p) (χ : H →* Mˣ) (π : Mˣ) (f : ℕ) : Prop :=
  letI := overField B i
  letI := field_tower B i
  let q := mapOfCompatibleSMul (GroundField i) ℚ_[p] M (ULift.{u} B.R)
  ∀ X : RelativeMaps P i d f q,
    ∃ α : (M ⊗[GroundField i] ULift.{u} B.R)ˣ,
      (∀ g, X.action g α.val = ((χ g).val ⊗ₜ[GroundField i] (1 : ULift.{u} B.R)) * α.val) ∧
      X.frobenius α.val = (π.val ⊗ₜ[GroundField i] (1 : ULift.{u} B.R)) * α.val ∧
      ∀ s, X.atLabel s α.val ∈ W.filtration (labelOrder i s) ∧
        X.atLabel s α.val ∉ W.filtration (labelOrder i s + 1)

/-- Any rational-field representative gives the same evaluations. -/
theorem RelativeMaps.lift (X : RelativeMaps P i d f q)
    (hα : IsUnit α)
    (hσ : ∀ g, X.action g α = q (algebraMap M (constants B M) (r g).val) * α)
    (hφ : X.frobenius α = q (algebraMap M (constants B M) π.val) * α)
    (ho : ∀ s, X.atLabel s α ∈ W.filtration (labelOrder i s) ∧
      X.atLabel s α ∉ W.filtration (labelOrder i s + 1))
    {y : constants B M} (hy : q y = α) :
    LabelledPeriod W i d r π f q y where
  unit := hy.symm ▸ hα
  galois g := by rw [← X.act_eq,hy,hσ]
  frobenius := by rw [← X.phi_eq,hy,hφ]
  orders s j hj := by
    dsimp only
    rw [← X.read_eq s j hj,hy]
    exact ho s

theorem relativeUnit.representative [FiniteDimensional ℚ_[p] M]
    (h : FixedLaws D) (hc : compatibleScalars P)
    (hf : 0 < f) (hz : IsPrimitiveRoot z (p^f-1))
    (τ : H) (ht : ∀ y : maximalUnramified p, torsionLift y → d τ y.val = y.val ^ (p^f))
    (hg : ∀ g y, d g (i y) = i y)
    (hr : ∀ s, ∃ j : Fin f, residueIndex i s j.val)
    (hU : relativeUnit W i d r π f) : tensorPeriod W i d r π f := by
  letI := overField B i
  letI := field_tower B i
  let q := mapOfCompatibleSMul (GroundField i) ℚ_[p] M (ULift.{u} B.R)
  obtain ⟨X,_,_⟩ := RelativeMaps.canonical h hc hf hz τ ht hg hr
  obtain ⟨α,hσ,hφ,ho⟩ := hU X
  obtain ⟨y,hy⟩ := X.onto α.val
  have e (x : M) : q (algebraMap M (constants B M) x) =
      x ⊗ₜ[GroundField i] (1 : ULift.{u} B.R) :=
    Algebra.TensorProduct.mapOfCompatibleSMul_tmul .. 
  refine ⟨y,X.lift α.isUnit ?_ ?_ ho hy⟩
  · intro g
    rw [hσ,e]
  · rw [hφ,e]

end Coordinates
end StructuralFactor
end LocalCrystal
end Logarithm
end BUFM.PositiveBG.Crystalline.Rational
end


noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Module IsLocalRing Reduction PositiveBG
universe u
set_option maxHeartbeats 6900000
set_option synthInstance.maxHeartbeats 700000
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open SinglePlace SinglePlace.Hodge.TateFixed SinglePlace.Hodge.TateFixed.Inertial
open Crystalline Rational.AtLabel Rational.Logarithm Rational.OverUnramified Rational.RationalLT
open Rational.Logarithm.Change LocalModel.ScalarPeriods.FieldData Rational.Logarithm.LocalCrystal
open LocalIndices.Roster.CMFactors
namespace LocalIndices.Roster.CMFactors
namespace SplitComparison
namespace AtPrime
variable {p : ℕ} [Fact p.Prime]
open Ground.Radicals Tilt.InertialTensors


open DirectArtin.FiniteComparison.FiniteExtensions.Independent
open StructuralFactor.Coordinates

def overLocalScalars (F : EveryField.{u}) (Φ : Rational.PeriodRings)
    (P : LocalModel.ScalarPeriods.{u} (Φ.log p)) (W : P.ValuationData) : Prop :=
  ∀ (V : Curves.Valuation.{u} p) [CharZero V.D]
    [TopologicalSpace V.D] [CompactSpace V.D] [T2Space V.D] [IsTopologicalRing V.D]
    (κ : ℤ_[p] →+* V.D),
    letI := (rationalScalar κ).toAlgebra
    ∀ [FiniteDimensional ℚ_[p] (FractionRing V.D)]
    (i : FractionRing V.D →ₐ[ℚ_[p]] Hodge.TateFixed.A p)
    (j : Coefficient.Closure V.D ≃+* Hodge.TateFixed.A p)
    (d : LocalGroup V.D →* Hodge.TateFixed.G p),
    (∀ x, j (algebraMap (FractionRing V.D) (Coefficient.Closure V.D) x) = i x) →
    (∀ g x, d g (j x) = j (g x)) →
    ∀ (a : V.D) (ha : Irreducible a),
      let X := normalizedUnit F V a ha
      let f := Nat.log p (Nat.card (ResidueField V.D))
      relativeUnit W i d ((unitsInto V.D).comp (X.χ.comp (NormSymbol.projection _))) (parameterUnit a ha) f


theorem overLocalScalars.intrinsic {F : EveryField.{u}} {Φ : Rational.PeriodRings}
    {P : LocalModel.ScalarPeriods.{u} (Φ.log p)} {W : P.ValuationData}
    (hΦ : Rational.StableLaws Φ) (hc : compatibleScalars P)
    (h : overLocalScalars F Φ P W) : intrinsicPeriod F Φ P W := by
  intro V _ _ _ _ _ κ
  letI := (rationalScalar κ).toAlgebra
  intro _ i j d hi hd a ha
  obtain ⟨hf,z,hz⟩ := root_for_the_residue_degree V
  have hg := (full_image_of_conjugation i j d hi hd).2
  obtain ⟨τ,hτ⟩ := frobenius_on_roots_at_local_field j d hd
  exact relativeUnit.representative (hΦ.stable p) hc hf hz τ hτ hg
    (exists_residueIndex V κ i) (h V κ i j d hi hd a ha)

structure RelativeComparison (F : EveryField.{u}) (hs : senRational)
    (hf : ∀ (p : ℕ) [Fact p.Prime], completedFixed p) (T : Ground.Rings.{u}) : Prop where
  criterion : ∀ (p : ℕ) [Fact p.Prime], Shared.DescentCriterion (T.family.field p) (T.family.order p)
  lubinTate : ∀ (p : ℕ) [Fact p.Prime],
    let Y := (T.family.order p).asPeriods hs (hf p)
    let V₀ := (T.family.order p).asValuation hs (hf p)
    overLocalScalars F T.family.base.rings.periods Y V₀


theorem RelativeComparison.tensor {F : EveryField.{u}} {C : Tilt.Package.{u}}
    {hs : RationalSen.tensorCriterion} {hf : ∀ (p : ℕ) [Fact p.Prime], completedFixed p}
    {hx : Tilt.input C}
    (H : RelativeComparison F hs.inertia hf (Tilt.full C hs hf hx))
    (ht : Tilt.Envelope.AtAll C) (ha : injection C) :
    TensorComparison F hs.inertia hf (Tilt.full C hs hf hx) where
  criterion := H.criterion
  lubinTate p _ := by
    let T := Tilt.full C hs hf hx
    have hr : Shared.ResidueTests T.family :=
      ⟨Tilt.prime_residues C hs hf hx,T.same_period,hf⟩
    have hl := Tilt.frobenius_laws C.F (ht.laws ha.fractions_at)
    have hp := (common_crystalline_laws hr hs.inertia hl).base.all
    have hc : compatibleScalars ((T.family.order p).asPeriods hs.inertia (hf p)) :=
      hr.matches.unramified p
    exact overLocalScalars.intrinsic hp hc (H.lubinTate p)

end AtPrime
end SplitComparison
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end


end


-- CanonicalPeriodScalars
section


/-! # The coefficient field and arithmetic Frobenius in the filtered comparison -/

noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open IntermediateField
open scoped Classical
universe u v w
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 460000
variable {p : ℕ} [Fact p.Prime] {B : Model p}
    {D : Logarithm B} {L : IntermediateField ℚ_[p] (A p)}
namespace Logarithm.Change

open SinglePlace.Induction
variable {K : Type u} [Field K] [NumberField K] {v : PointAt K p}
    (d : Position v) (hB : Laws B) (h : FixedLaws D)

open Kummer CharacterPair.IntegralStalk
variable (T : CrystallineRings) (hT : T.BaseLaws) (h₀ : Valid T.cris)

open SinglePlace.OrdinaryGrading AtCoefficient.PrimitiveDescent

open BUFM.Periods.Weil.RationalDescent
open BUFM.Periods.Weil.RationalDescent.Trivialization
open LocalModel LocalModel.PeriodField LocalModel.ScalarPeriods.FieldData
open scoped TensorProduct
namespace Shared
attribute [local instance] PeriodField.fieldBase
variable (P : PeriodField.{u} D) (W : P.Parameter)
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 850000
open FilteredTest Polynomial

open FilteredTest.Operators


namespace LocalScalars
open SinglePlace SinglePlace.Hodge.TateFixed.Inertial
variable {M M₀ : Type u} [Field M] [Field M₀] [Algebra ℚ_[p] M] [Algebra ℚ_[p] M₀]
    {b : M →ₐ[ℚ_[p]] A p} {e : M₀ →ₐ[ℚ_[p]] M}
    {j : M₀ →ₐ[ℚ_[p]] ULift.{u} B.R} {σ : M₀ ≃ₐ[ℚ_[p]] M₀}

def intoUnramifiedField (b : M →ₐ[ℚ_[p]] A p) (e : M₀ →ₐ[ℚ_[p]] M)
    (he : ∀ y, b y ∈ maximalUnramified p ↔ ∃ x, e x = y) :
    M₀ →ₐ[ℚ_[p]] maximalUnramified p :=
  (b.comp e).codRestrict (maximalUnramified p).toSubalgebra
    (fun x ↦ (he (e x)).mpr ⟨x,rfl⟩)

def natural (B : Model p) (b : M →ₐ[ℚ_[p]] A p) (e : M₀ →ₐ[ℚ_[p]] M)
    (he : ∀ y, b y ∈ maximalUnramified p ↔ ∃ x, e x = y) :
    M₀ →ₐ[ℚ_[p]] ULift.{u} B.R :=
  (copy ℚ_[p] B.R).symm.toAlgHom.comp (B.j.comp (intoUnramifiedField b e he))

/-- Two maps into the common de Rham field force the inclusion on constants. -/
theorem forced (ha : agrees P)
    (he : ∀ y, b y ∈ maximalUnramified p ↔ ∃ x, e x = y) :
    letI := e.toRingHom.toAlgebra
    letI := (Polynomial.C.comp j.toRingHom).toAlgebra
    ∀ [Algebra M₀ P.Y] (i : Polynomial (ULift.{u} B.R) →ₐ[M₀] P.Y)
      (l : M →ₐ[M₀] P.Y), (∀ a, i a = P.j a) → (∀ y, l y = P.ι (b y)) →
      j = natural B b e he := by
  letI := e.toRingHom.toAlgebra
  letI := (Polynomial.C.comp j.toRingHom).toAlgebra
  intro _ i l hi hl
  apply AlgHom.ext
  intro x
  apply crystalline_injective P
  change P.j (C (j x)) = P.j (C (ULift.up (B.j (intoUnramifiedField b e he x))))
  rw [ha,← hi]
  change i (algebraMap M₀ _ x) = P.ι (b (e x))
  rw [i.commutes,← hl]
  exact (l.commutes x).symm

/-- Arithmetic Frobenius on the unramified coefficient field. -/
def arithmetic (p : ℕ) [Fact p.Prime] {F : Type u} [Field F] [Algebra ℚ_[p] F] (σ : F ≃ₐ[ℚ_[p]] F) : Prop :=
  ∀ (x : F) (n : ℕ), 0 < n → ¬ p ∣ n → x^n = 1 → σ x = x^p

theorem on_roots (h : FixedLaws D)
    (he : ∀ y, b y ∈ maximalUnramified p ↔ ∃ x, e x = y)
    (hσ : ∀ x, copyOp (frobenius D) (C (natural B b e he x)) =
      C (natural B b e he (σ x))) : arithmetic p σ := by
  intro x n hn hc hx
  let ι := intoUnramifiedField b e he
  let y := ι x
  have hy : y.val ^ n = 1 := by
    change b (e x) ^ n = 1
    rw [← map_pow,← map_pow,hx,map_one,map_one]
  let u : Inertial.O p := ⟨y.val,IsIntegral.of_pow (R:=ℤ_[p]) hn
    (by rw [hy]; exact isIntegral_one)⟩
  have hu : torsionLift y := ⟨u,rfl,n,hn,by
    exact fun h₀ ↦ hc ((CharP.cast_eq_zero_iff (residueClosure p) p n).mp h₀),
    Subtype.ext hy⟩
  have h₁ := congrArg (down B) (hσ x)
  change down B (copyOp (frobenius D) (C (ULift.up (B.j y) : ULift.{u} B.R))) =
    down B (C (ULift.up (B.j (ι (σ x))) : ULift.{u} B.R)) at h₁
  rw [down_copy,down_C,down_C,frobenius_C] at h₁
  have hj : D.φ (B.j y) = B.j (ι (σ x)) := C_injective h₁
  apply (natural B b e he).injective
  rw [map_pow]
  exact congrArg (ULift.up : B.R → ULift.{u} B.R) (hj.symm.trans (h.teich y hu))

end LocalScalars

def UnramifiedCriterion : Prop :=
  ∀ {M M₀ : Type u} [Field M] [Field M₀] [Algebra ℚ_[p] M] [Algebra ℚ_[p] M₀]
    [FiniteDimensional ℚ_[p] M] [FiniteDimensional ℚ_[p] M₀]
    (b : M →ₐ[ℚ_[p]] A p) (e : M₀ →ₐ[ℚ_[p]] M)
    (σ : M₀ ≃ₐ[ℚ_[p]] M₀),
    ∀ he : (∀ y, b y ∈ maximalUnramified p ↔ ∃ x, e x = y),
    LocalScalars.arithmetic p σ →
    let j := LocalScalars.natural B b e he
    ∀ hσ : (∀ x, copyOp (frobenius D) (Polynomial.C (j x)) = Polynomial.C (j (σ x))),
    letI := e.toRingHom.toAlgebra
    letI := (Polynomial.C.comp j.toRingHom).toAlgebra
    ∀ [Algebra M₀ P.Y] (i : Polynomial (ULift.{u} B.R) →ₐ[M₀] P.Y)
        (l : M →ₐ[M₀] P.Y), (∀ a, i a = P.j a) → (∀ y, l y = P.ι (b y)) →
      FilteredTest.Operators.descentTest (compatibility j σ hσ) p i l (step P W) (degree p)

theorem UnramifiedCriterion.descent (H : UnramifiedCriterion P W) (ha : agrees P)
    (h : FixedLaws D) : DescentCriterion P W := by
  intro M M₀ _ _ _ _ _ _ b e j σ he hσ
  letI := e.toRingHom.toAlgebra
  letI := (Polynomial.C.comp j.toRingHom).toAlgebra
  intro _ i l hi hl
  have hj : j = LocalScalars.natural B b e he := LocalScalars.forced P ha he i l hi hl
  subst j
  exact H b e σ he (LocalScalars.on_roots h he hσ) hσ i l hi hl

end Shared
end Logarithm.Change
end BUFM.PositiveBG.Crystalline.Rational
end


noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Module IsLocalRing Reduction PositiveBG
universe u
set_option maxHeartbeats 6900000
set_option synthInstance.maxHeartbeats 700000
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open SinglePlace SinglePlace.Hodge.TateFixed SinglePlace.Hodge.TateFixed.Inertial
open Crystalline Rational.AtLabel Rational.Logarithm Rational.OverUnramified Rational.RationalLT
open Rational.Logarithm.Change LocalModel.ScalarPeriods.FieldData Rational.Logarithm.LocalCrystal
open LocalIndices.Roster.CMFactors
namespace LocalIndices.Roster.CMFactors
namespace SplitComparison
namespace AtPrime
variable {p : ℕ} [Fact p.Prime]
open Ground.Radicals Tilt.InertialTensors


open DirectArtin.FiniteComparison.FiniteExtensions.Independent
open StructuralFactor.Coordinates

structure UnramifiedPeriods (F : EveryField.{u}) (hs : senRational)
    (hf : ∀ (p : ℕ) [Fact p.Prime], completedFixed p) (T : Ground.Rings.{u}) : Prop where
  criterion : ∀ (p : ℕ) [Fact p.Prime], Shared.UnramifiedCriterion (T.family.field p) (T.family.order p)
  lubinTate : ∀ (p : ℕ) [Fact p.Prime],
    let Y := (T.family.order p).asPeriods hs (hf p)
    let V₀ := (T.family.order p).asValuation hs (hf p)
    overLocalScalars F T.family.base.rings.periods Y V₀


theorem UnramifiedPeriods.relative {F : EveryField.{u}} {C : Tilt.Package.{u}}
    {hs : RationalSen.tensorCriterion} {hf : ∀ (p : ℕ) [Fact p.Prime], completedFixed p}
    {hx : Tilt.input C}
    (H : UnramifiedPeriods F hs.inertia hf (Tilt.full C hs hf hx))
    (ht : Tilt.Envelope.AtAll C) (ha : injection C) :
    RelativeComparison F hs.inertia hf (Tilt.full C hs hf hx) where
  criterion p _ := by
    let T := Tilt.full C hs hf hx
    have hr : Shared.ResidueTests T.family :=
      ⟨Tilt.prime_residues C hs hf hx,T.same_period,hf⟩
    have hl := Tilt.frobenius_laws C.F (ht.laws ha.fractions_at)
    have hp := (common_crystalline_laws hr hs.inertia hl).base.all
    intro M M₀ _ _ _ _ _ _ b e j σ he hσ
    exact Shared.UnramifiedCriterion.descent (T.family.field p) (T.family.order p)
      (H.criterion p) (Shared.agrees_of_residue (hr.roots p)) (hp.stable p) b e j σ he hσ
  lubinTate := H.lubinTate

theorem UnramifiedPeriods.tensor {F : EveryField.{u}} {C : Tilt.Package.{u}}
    {hs : RationalSen.tensorCriterion} {hf : ∀ (p : ℕ) [Fact p.Prime], completedFixed p}
    {hx : Tilt.input C}
    (H : UnramifiedPeriods F hs.inertia hf (Tilt.full C hs hf hx))
    (ht : Tilt.Envelope.AtAll C) (ha : injection C) :
    TensorComparison F hs.inertia hf (Tilt.full C hs hf hx) :=
  (H.relative ht ha).tensor ht ha

end AtPrime
end SplitComparison
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end


end


-- CompatLubinPeriods
section



/-! # Period inputs independent of the complete reciprocity map

At each finite extension the crystalline period can be given with the
Lubin–Tate character on the absolute Galois group, tested at finite
precision by arithmetic reciprocity. The resulting package does not
refer to the chosen complete geometric symbol or to its unit projection.
-/
set_option Elab.async false
set_option autoImplicit false

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Module IsLocalRing Reduction PositiveBG
universe u
set_option maxHeartbeats 6900000
set_option synthInstance.maxHeartbeats 700000
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open SinglePlace SinglePlace.Hodge.TateFixed SinglePlace.Hodge.TateFixed.Inertial
open Crystalline Rational.AtLabel Rational.Logarithm Rational.OverUnramified Rational.RationalLT
open Rational.Logarithm.Change LocalModel.ScalarPeriods.FieldData Rational.Logarithm.LocalCrystal
open LocalIndices.Roster.CMFactors
namespace LocalIndices.Roster.CMFactors
namespace SplitComparison
namespace AtPrime
variable {p : ℕ} [Fact p.Prime]
open Ground.Radicals Tilt.InertialTensors


open DirectArtin.FiniteComparison.FiniteExtensions.Independent
open StructuralFactor.Coordinates

/-- The character occurring in the crystalline period formula is specified
by the action on the separate finite torsion layers. -/
def overFiniteSymbols (Φ : Rational.PeriodRings)
    (P : LocalModel.ScalarPeriods.{u} (Φ.log p)) (W : P.ValuationData) : Prop :=
  ∀ (V : Curves.Valuation.{u} p) [CharZero V.D]
    [TopologicalSpace V.D] [CompactSpace V.D] [T2Space V.D] [IsTopologicalRing V.D]
    (κ : ℤ_[p] →+* V.D),
    letI := (rationalScalar κ).toAlgebra
    ∀ [FiniteDimensional ℚ_[p] (FractionRing V.D)]
    (i : FractionRing V.D →ₐ[ℚ_[p]] Hodge.TateFixed.A p)
    (j : Coefficient.Closure V.D ≃+* Hodge.TateFixed.A p)
    (d : LocalGroup V.D →* Hodge.TateFixed.G p),
    (∀ x, j (algebraMap (FractionRing V.D) (Coefficient.Closure V.D) x) = i x) →
    (∀ g x, d g (j x) = j (g x)) →
    ∀ (a : V.D) (ha : Irreducible a),
      ∃ χ : LocalGroup V.D →* V.Dˣ, LubinAtFiniteLevels ha χ ∧
        relativeUnit W i d ((unitsInto V.D).comp χ) (parameterUnit a ha)
          (Nat.log p (Nat.card (ResidueField V.D)))

theorem overFiniteSymbols.iff_normalized (F : EveryField.{u}) {Φ : Rational.PeriodRings}
    {P : LocalModel.ScalarPeriods.{u} (Φ.log p)} {W : P.ValuationData} :
    overFiniteSymbols Φ P W ↔ overLocalScalars F Φ P W := by
  constructor
  · intro H V _ _ _ _ _ κ
    letI := (rationalScalar κ).toAlgebra
    intro _ i j d hi hd a ha
    obtain ⟨χ,hχ,h⟩ := H V κ i j d hi hd a ha
    rw [LubinAtFiniteLevels.normalized (F V.D) (normalizedUnit F V a ha) hχ] at h
    exact h
  · intro H V _ _ _ _ _ κ
    letI := (rationalScalar κ).toAlgebra
    intro _ i j d hi hd a ha
    exact ⟨_,LubinAtFiniteLevels.from_normalized (F V.D) (normalizedUnit F V a ha),
      H V κ i j d hi hd a ha⟩

structure FiniteSymbolPeriods (hs : senRational)
    (hf : ∀ (p : ℕ) [Fact p.Prime], completedFixed p) (T : Ground.Rings.{u}) : Prop where
  criterion : ∀ (p : ℕ) [Fact p.Prime], Shared.UnramifiedCriterion (T.family.field p) (T.family.order p)
  lubinTate : ∀ (p : ℕ) [Fact p.Prime],
    let Y := (T.family.order p).asPeriods hs (hf p)
    let V₀ := (T.family.order p).asValuation hs (hf p)
    overFiniteSymbols T.family.base.rings.periods Y V₀


namespace FiniteSymbolPeriods

variable {hs : senRational} {hf : ∀ (p : ℕ) [Fact p.Prime], completedFixed p}
  {T : Ground.Rings.{u}}

theorem toUnramified (F : EveryField.{u}) (H : FiniteSymbolPeriods hs hf T) :
    UnramifiedPeriods F hs hf T where
  criterion := H.criterion
  lubinTate p _ := (overFiniteSymbols.iff_normalized F).mp (H.lubinTate p)

theorem iff_unramified (F : EveryField.{u}) :
    FiniteSymbolPeriods hs hf T ↔ UnramifiedPeriods F hs hf T := by
  refine ⟨toUnramified F,fun H ↦ ⟨H.criterion,?_⟩⟩
  intro p _
  exact (overFiniteSymbols.iff_normalized F).mpr (H.lubinTate p)

end FiniteSymbolPeriods
end AtPrime
end SplitComparison
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

#print axioms BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.FiniteSymbolPeriods.toUnramified
#print axioms BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.FiniteSymbolPeriods.iff_unramified


end


-- JrGeoSubobject
section


/-! # Scalar extension of the Colmez–Fontaine subobject

Use the dimension equality and the equality of generated submodules in
the last paragraph of the proof of Proposition 4.5.  Injectivity of the
comparison is deduced over a commutative ring. The zero solution space is
handled separately.
-/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct InvariantBasis Canonical
open Polynomial
universe u v
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 320000
attribute [local instance] Canonical.restricted Canonical.tower
namespace FilteredTest
variable {k : Type v} {K R D L V : Type u}
    [Field k] [Field K] [CommRing R] [Field D] [Field L]
    [Algebra k R] [Algebra K R] [Algebra K D] [Algebra K L]
    [AddCommGroup V] [Module K V]

variable [Algebra k K]
namespace Operators
variable {δ : R →ₗ[k] R} {φ : R →ₐ[k] R} {σ : K ≃ₐ[k] K}

variable (h : Compatible δ φ σ) (ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V) (A : V →ₗ[K] V)

/-- The subspace and the solutions span the same module and have the
same rank over their respective fields of definition. -/
def equalSpans (S : Submodule k (R ⊗[K] V)) : Prop :=
  ∃ W : Submodule K V, finrank k S = finrank K W ∧
    Submodule.span R (S : Set (R ⊗[K] V)) = W.baseChange R

omit [Algebra k K] in
theorem equalSpans.zero :
    equalSpans (⊥ : Submodule k (R ⊗[K] V)) := by
  refine ⟨⊥,by simp,?_⟩
  rw [Submodule.baseChange_bot]
  exact eq_bot_iff.mpr (Submodule.span_le.mpr fun _ h ↦ h)

omit [Algebra k K] in
theorem equalSpans.descent [FiniteDimensional K V] {S : Submodule k (R ⊗[K] V)}
    [FiniteDimensional k S] (H : equalSpans S) : descends S := by
  obtain ⟨W,hd,hw⟩ := H
  let g := W.subtype.baseChange R
  let U := LinearMap.range (beta S)
  have he : LinearMap.range g = U := by
    rw [baseChangeRange,← hw]
    unfold U beta
    rw [LinearMap.range_liftBaseChange,Submodule.range_subtype]
  constructor
  · let b := Basis.ofVectorSpace k S
    let c := Basis.ofVectorSpace K W
    rw [finrank_eq_card_basis b,finrank_eq_card_basis c] at hd
    let e := (b.baseChange R).equiv (c.baseChange R) (Fintype.equivOfCardEq hd)
    let f := (e.trans (LinearEquiv.ofInjective g (baseChangeInclusion W))).trans
      (LinearEquiv.ofEq _ _ he)
    haveI : Module.Finite R U := Module.Finite.of_basis ((b.baseChange R).map f)
    have hi := OrzechProperty.injective_of_surjective_of_injective f.toLinearMap
      (beta S).rangeRestrict f.injective (beta S).surjective_rangeRestrict
    exact fun x y hxy ↦ hi (Subtype.ext hxy)
  · intro s
    have hs : s.val ∈ W.baseChange R := hw ▸ Submodule.subset_span s.prop
    have hle : W ≤ constantVectors U := by
      intro x hx
      change (1:R) ⊗ₜ[K] x ∈ U
      rw [← he,baseChangeRange]
      exact Submodule.tmul_mem_baseChange_of_mem 1 hx
    have hbc : W.baseChange R ≤ (constantVectors U).baseChange R := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨x,hx,rfl⟩
      exact Submodule.tmul_mem_baseChange_of_mem 1 (hle hx)
    exact hbc hs

/-- Theorem 4.3(i), (ii)(a,c) and the last paragraph of the proof of
Proposition 4.5, used only when the space of solutions is nonzero. -/
def printedCriterion (p : ℕ) (i : R →ₐ[K] D) (l : L →ₐ[K] D)
    (Λ : ℤ → Set D) (v : K → ℚ) : Prop :=
  ∀ (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V],
    0 < finrank K V →
    ∀ (ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V) (A : V →ₗ[K] V) (f : ℤ → Submodule L (L ⊗[K] V)),
    Function.Bijective ψ → (∀ x, A (ψ x) = (p:K) • ψ (A x)) →
    IsNilpotent (A : Module.End K V) →
    Antitone f → (∃ a, f a = ⊤) → (∃ b, f b = ⊥) →
    let S := space h ψ A i l Λ f
    (FiniteDimensional k S ↔ inequalities v ψ A f) ∧
    (∀ _ : FiniteDimensional k S, ∀ u : preserved ψ (⊤ : Submodule K V),
      hodge f ⊤ = newton v ψ ⊤ u ↔ finrank k S = finrank K V) ∧
    (inequalities v ψ A f → S ≠ ⊥ → equalSpans S)

theorem printedCriterion.descent {p : ℕ} {i : R →ₐ[K] D} {l : L →ₐ[K] D}
    {Λ : ℤ → Set D} {v : K → ℚ} (H : printedCriterion h p i l Λ v) :
    descentTest h p i l Λ v := by
  intro V _ _ _ hd ψ A f hb hN hn hd' ha hz
  obtain ⟨hfin,hnum,hw⟩ := H V hd ψ A f hb hN hn hd' ha hz
  refine ⟨hfin.mp,?_,hnum⟩
  intro hi
  let S := space h ψ A i l Λ f
  letI : FiniteDimensional k S := hfin.mpr hi
  apply equalSpans.descent
  by_cases hs : S = ⊥
  · change equalSpans S
    rw [hs]
    exact equalSpans.zero
  · exact hw hi hs

end Operators
end FilteredTest
end BUFM.Periods.Weil.RationalDescent.Trivialization
end

noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational
open Primes Reduction Module
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open IntermediateField
open scoped Classical
universe u v w
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 460000
variable {p : ℕ} [Fact p.Prime] {B : Model p}
    {D : Logarithm B} {L : IntermediateField ℚ_[p] (A p)}
namespace Logarithm.Change

open SinglePlace.Induction
variable {K : Type u} [Field K] [NumberField K] {v : PointAt K p}
    (d : Position v) (hB : Laws B) (h : FixedLaws D)

open Kummer CharacterPair.IntegralStalk
variable (T : CrystallineRings) (hT : T.BaseLaws) (h₀ : Valid T.cris)

open SinglePlace.OrdinaryGrading AtCoefficient.PrimitiveDescent

open BUFM.Periods.Weil.RationalDescent
open BUFM.Periods.Weil.RationalDescent.Trivialization
open LocalModel LocalModel.PeriodField LocalModel.ScalarPeriods.FieldData
open scoped TensorProduct
namespace Shared
attribute [local instance] PeriodField.fieldBase
variable (P : PeriodField.{u} D) (W : P.Parameter)
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 850000
open FilteredTest Polynomial

open FilteredTest.Operators


def ColmezFontaineCriterion : Prop :=
  ∀ {M M₀ : Type u} [Field M] [Field M₀] [Algebra ℚ_[p] M] [Algebra ℚ_[p] M₀]
    [FiniteDimensional ℚ_[p] M] [FiniteDimensional ℚ_[p] M₀]
    (b : M →ₐ[ℚ_[p]] A p) (e : M₀ →ₐ[ℚ_[p]] M)
    (σ : M₀ ≃ₐ[ℚ_[p]] M₀),
    ∀ he : (∀ y, b y ∈ maximalUnramified p ↔ ∃ x, e x = y),
    LocalScalars.arithmetic p σ →
    let j := LocalScalars.natural B b e he
    ∀ hσ : (∀ x, copyOp (frobenius D) (Polynomial.C (j x)) = Polynomial.C (j (σ x))),
    letI := e.toRingHom.toAlgebra
    letI := (Polynomial.C.comp j.toRingHom).toAlgebra
    ∀ [Algebra M₀ P.Y] (i : Polynomial (ULift.{u} B.R) →ₐ[M₀] P.Y)
        (l : M →ₐ[M₀] P.Y), (∀ a, i a = P.j a) → (∀ y, l y = P.ι (b y)) →
      FilteredTest.Operators.printedCriterion (compatibility j σ hσ) p i l (step P W) (degree p)


theorem ColmezFontaineCriterion.unramified (H : ColmezFontaineCriterion P W) :
    UnramifiedCriterion P W := by
  intro M M₀ _ _ _ _ _ _ b e σ he hσ
  intro j hφ
  letI := e.toRingHom.toAlgebra
  letI := (Polynomial.C.comp j.toRingHom).toAlgebra
  intro _ i l hi hl
  exact printedCriterion.descent _ (H b e σ he hσ hφ i l hi hl)

end Shared
end Logarithm.Change
end BUFM.PositiveBG.Crystalline.Rational
end

end
