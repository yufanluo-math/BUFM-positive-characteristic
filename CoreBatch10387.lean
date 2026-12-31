import CoreBatch10373
import CoreBatch00751
import CoreBatch10316
import CoreBatch10377
import BUFM.QuadraticTower
import CoreBatch10297
import Mathlib.FieldTheory.IntermediateField.Basic
import BUFM.FieldView
import BUFM.DisjointFields
import CoreBatch00741
import CoreBatch10007
import CoreBatch00306
import CoreBatch10341
import CoreBatch00500
import CoreBatch10291
import CoreBatch10375
import CoreBatch10349
import CoreBatch10352
import CoreBatch00456
import CoreBatch00288
import BUFM.DiscriminantChange
import CoreBatch10364
import CoreBatch10340


-- Positive.TwoUsesOfSpectrum
section





/-! # Realization of a source and transfer of a smooth summand -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u v w
set_option maxHeartbeats 1200000

open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
variable {K K' ι Z T R O : Type u} [Field K] [Field K'] [NumberField K] [NumberField K']
    [Algebra K K'] [Fintype ι] [LinearOrder ι] [Group Z] [Field R] [CommRing O]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)} {ν : Z →* Rˣ}
    {ρ : GK K →* Point d ν} {L : Catalogue S T} {J : FieldView K K'}
    {p ℓ b₀ : ℕ} [Fact p.Prime] {X : FullSpace L p b₀ ι O} [Fintype T]
    {C : ClassicalPrimes K p} {hS : S.Finite} {A₀ : Set ℕ} {N : Marking L p ρ C hS A₀}
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 240000
namespace LocalIndices

open CompactPoints UnitScalars UnitScalars.DeepAxes
namespace Roster
variable (D : Roster L ι J) (X : FullSpace L p b₀ ι O)
omit [NumberField K']
set_option maxHeartbeats 7200000

open Jacquet Jacquet.UnitaryForm Isobaric Isobaric.Chamber
variable {F : Type u} [Field F] {j : ℂ ≃+* F} {D' : Definite J (Fintype.card ι)}
    {M : SplitComponents ι D'} {Y : Submodule F (D.A → F)}
    {f : D.model.AutomorphicPart Y} {σ : D'.G} {π : D'.linear}
    (sp : ∀ z : FixedPlace N, Completions.SplitAt J z.z.v)
attribute [local instance] act actOld
open scoped Classical


variable {A' : SplitModels ι D' F}

variable {D} {D₀ : Curves.Valuation.{u} p} (X : FullSpace L p b₀ ι D₀.D)
theorem AutomorphicDecomposition.source (h : D.AutomorphicDecomposition A' M)
    (u : A'.Classification M j) (ht : D.Canonical) (s : ∀ v ∈ S, Completions.SplitAt J v)
    (hx : ExactSupport X) (hn : D'.Normalized) :
    D.SourceConstituents X sp M j := by
  letI := D.t X
  letI := D.tg X
  unfold SourceConstituents
  intro σ hσ hu hw
  obtain ⟨Y,a,hm,hp⟩ := h.realization σ hσ
  refine ⟨Y,a,hp X (fun k ↦ hw _ (hx.1 k)),hm.away u ht s, fun z ↦ ?_⟩
  exact hm.spherical X sp u z (hn.spherical _ _ (hu _ z.hv)) ⟨1,rfl⟩

theorem AutomorphicDecomposition.base_change (h : D.AutomorphicDecomposition A' M)
    [NumberField K'] (E : Arithmetic.{u}) (ha : Admissible J S ℓ) (hc : D'.ClassicalLaws)
    (hn : D'.Normalized) {V : Set (Place K)} (hs : S ⊆ V) (hf : D.D.SphericalAway V f) :
    ∃ σ, D.Models A' σ f ∧ ∃ π, D'.Cohomological V π ∧ D'.Change σ π := by
  obtain ⟨σ,hσ,hm⟩ := h.functions f
  exact ⟨σ,hm,hc.at_unit E ha hn hσ (fun v hv ↦ (hm.fixed v (mt (@hs v) hv)).mpr (hf v hv))⟩

end Roster
end LocalIndices
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.TheCoincidenceLineOfTwoFieldActions
section


/-! # The line on which the two coefficient actions agree -/
noncomputable section
namespace BUFM.Periods.LubinTate
open Module TensorProduct
open scoped TensorProduct Classical
universe u v w
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 500000
variable {k : Type u} {M : Type v} {F : Type w} [Field k] [Field M] [Field F]
    [Algebra k M] [Algebra k F]

variable [FiniteDimensional k M] [Algebra.IsSeparable k M] [IsAlgClosed F]

def axis (s : M →ₐ[k] F) : Submodule F (F ⊗[k] M) where
  carrier := {x | ∀ a : M, (1 ⊗ₜ[k] a) * x = s a • x}
  zero_mem' := fun _ ↦ by rw [mul_zero,smul_zero]
  add_mem' := fun {x y} hx hy a ↦ by rw [mul_add,hx a,hy a,smul_add]
  smul_mem' := fun b x hx a ↦ by rw [mul_smul_comm,hx a,smul_comm]

theorem vector_mem (s : M →ₐ[k] F) : vector s ∈ axis s := by
  intro a
  apply (coordinates k M F).injective
  funext t
  rw [scalar_on,map_smul,Pi.smul_apply,smul_eq_mul,read_vector]
  split
  · next h => rw [h]
  · rw [mul_zero,mul_zero]

theorem outside_axis (s t : M →ₐ[k] F) (h : t ≠ s) {x : F ⊗[k] M} (hx : x ∈ axis s) :
    coordinates k M F x t = 0 := by
  obtain ⟨a,ha⟩ : ∃ a, t a ≠ s a := by
    by_contra! he
    exact h (AlgHom.ext he)
  have he := scalar_on t x a
  rw [hx a,map_smul,Pi.smul_apply,smul_eq_mul] at he
  exact (mul_eq_zero.mp (show (t a - s a) * coordinates k M F x t = 0 by
    rw [sub_mul,he,sub_self])).resolve_left (sub_ne_zero.mpr ha)

theorem axis_generated (s : M →ₐ[k] F) : axis s = Submodule.span F {vector s} := by
  apply le_antisymm _ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (vector_mem s)))
  intro x hx
  refine Submodule.mem_span_singleton.mpr ⟨coordinates k M F x s,?_⟩
  apply (coordinates k M F).injective
  funext t
  rw [map_smul,Pi.smul_apply,smul_eq_mul,read_vector]
  split
  · next h => rw [h,mul_one]
  · next h => rw [mul_zero,outside_axis s t h hx]

theorem dimension (s : M →ₐ[k] F) : finrank F (axis s) = 1 := by
  rw [axis_generated]
  exact finrank_span_singleton (vector_ne s)

end BUFM.Periods.LubinTate

end
end


-- Positive.TheLabelledLubinTateFiltration
section


/-! # The labelled filtration in the Lubin–Tate module of Ancona and Marmora -/
noncomputable section
namespace BUFM.Periods.LubinTate
open Module TensorProduct
open scoped TensorProduct Classical
universe u v w
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 500000
variable {k : Type u} {M : Type v} {F : Type w} [Field k] [Field M] [Field F]
    [Algebra k M] [Algebra k F]

variable [FiniteDimensional k M] [Algebra.IsSeparable k M] [IsAlgClosed F]

omit [FiniteDimensional k M] [Algebra.IsSeparable k M] [IsAlgClosed F] in
theorem disjoint {s t : M →ₐ[k] F} (h : s ≠ t) : Disjoint (axis s) (axis t) := by
  apply Submodule.disjoint_def.mpr
  intro x hx ht
  by_contra hn
  apply h
  apply AlgHom.ext
  intro a
  exact (smul_left_injective F hn) ((hx a).symm.trans (ht a))

/-- Filtration after scalar extension along the base embedding t.
The first step is the common eigenspace for the two field actions. -/
def filtration (t : M →ₐ[k] F) (i : ℤ) : Submodule F (F ⊗[k] M) :=
  if i ≤ 0 then ⊤ else if i = 1 then axis t else ⊥

def weight (s t : M →ₐ[k] F) : ℤ := ↑(finrank F (axis s ⊓ filtration t 1 : Submodule F _))

theorem weight_value (s : M →ₐ[k] F) : weight s = Pi.single s 1 := by
  funext t
  by_cases h : s = t
  · subst t
    rw [weight,filtration,if_neg (by decide),if_pos rfl,inf_idem,dimension,
      Nat.cast_one,Pi.single_eq_same]
  rw [Pi.single_eq_of_ne (Ne.symm h)]
  simp [weight,filtration,(disjoint h).eq_bot]

theorem all_steps (s t : M →ₐ[k] F) (i : ℤ) :
    axis s ⊓ filtration t i = if i ≤ weight s t then axis s else ⊥ := by
  rw [weight_value]
  by_cases h : s = t
  · subst t
    rw [Pi.single_eq_same,filtration]
    split_ifs <;> first | omega | simp
  rw [Pi.single_eq_of_ne (Ne.symm h),filtration]
  split_ifs <;> simp [(disjoint h).eq_bot]

end BUFM.Periods.LubinTate

end
end


-- Positive.ReadingTheLubinTateFilteredModule
section


/-! # Reading the Frobenius power and the filtration on a coefficient summand -/
noncomputable section
namespace BUFM.Periods.LubinTate
open Module TensorProduct
open scoped TensorProduct Classical
universe u v w
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 500000
variable {k : Type u} {M : Type v} {F : Type w} [Field k] [Field M] [Field F]
    [Algebra k M] [Algebra k F]

variable [FiniteDimensional k M] [Algebra.IsSeparable k M] [IsAlgClosed F]

/-- The data of Appendix A in Ancona and Marmora after splitting a
rank-one module over the tensor product. The residue-degree power
of crystalline Frobenius acts through the coefficient uniformizer. -/
structure Read (π : Mˣ) (s : M →ₐ[k] F) (a : (M →ₐ[k] F) → ℤ) (c : Fˣ) : Prop where
  rank : finrank F (axis s) = 1
  filtration_steps : ∀ t i, axis s ⊓ filtration t i = if i ≤ a t then axis s else ⊥
  frobenius : ∀ x ∈ axis s, (1 ⊗ₜ[k] π.val) * x = c.val • x

theorem canonical (π : Mˣ) (s : M →ₐ[k] F) :
    Read π s (Pi.single s 1) (Units.map s.toMonoidHom π) := by
  refine ⟨dimension s,?_,fun _ hx ↦ hx π.val⟩
  intro t i
  rw [all_steps,weight_value]

theorem Read.unique {π : Mˣ} {s : M →ₐ[k] F} {a : (M →ₐ[k] F) → ℤ} {c : Fˣ}
    (h : Read π s a c) : a = Pi.single s 1 ∧ c.val = s π.val := by
  have hn : axis s ≠ ⊥ := by
    intro he
    have hr := h.rank
    rw [he,finrank_bot] at hr
    exact Nat.zero_ne_one hr
  constructor
  · funext t
    have cut (i : ℤ) : i ≤ a t ↔ i ≤ (Pi.single s 1 : (M →ₐ[k] F) → ℤ) t := by
      have he := (h.filtration_steps t i).symm.trans ((canonical π s).filtration_steps t i)
      constructor
      · intro h₁
        by_contra h₂
        rw [if_pos h₁,if_neg h₂] at he
        exact hn he
      · intro h₂
        by_contra h₁
        rw [if_neg h₁,if_pos h₂] at he
        exact hn he.symm
    exact le_antisymm ((cut _).mp le_rfl) ((cut _).mpr le_rfl)
  apply smul_left_injective F (vector_ne s)
  exact (h.frobenius _ (vector_mem s)).symm.trans (vector_mem s π.val)

end BUFM.Periods.LubinTate

end
end


-- Positive.FactorGeometricView
section



/-! # Compatible geometric points by changing the view of the real field -/
noncomputable section
namespace BUFM.Reduction.FieldView
open Matrix Module Primes IntermediateField NumberField.ComplexEmbedding
open Dwork.Hecke PositiveBG.Completions
universe u
open scoped Classical
set_option maxHeartbeats 2550000
set_option synthInstance.maxHeartbeats 355000

variable {H A K L : Type u} [Field H] [NumberField H] [Field A] [NumberField A]
    [Field K] [NumberField K] [Field L] [NumberField L]

omit [NumberField H] [NumberField A] [NumberField L] in
theorem factor_view [Algebra H A] [Algebra H L] [Algebra A L] [IsScalarTower H A L]
    (X : FieldView H L) (R : FieldView A L) :
    ∃ V : FieldView H A, ∀ g, X.emb g = V.emb (R.emb g) := by
  let V : FieldView H A := ⟨X.e.trans (R.e.symm.restrictScalars H)⟩
  have he : (V.tower R).e = X.e :=
    AlgEquiv.ext fun x ↦ R.e.apply_symm_apply (X.e x)
  refine ⟨V,fun g ↦ ?_⟩
  rw [V.tower_emb]
  exact congrArg (fun f : AlgebraicClosure H ≃ₐ[H] AlgebraicClosure L ↦
    f.autCongr.symm ((actOn g).restrictScalars H)) he.symm


end BUFM.Reduction.FieldView

end
end


-- Positive.RealAlgebraInCM
section


/-! # A totally real subfield of a CM field lies in the fixed field -/
noncomputable section
namespace BUFM.Reduction.FieldView
open Matrix Module Primes IntermediateField NumberField.ComplexEmbedding
open Dwork.Hecke PositiveBG.Completions
universe u
open scoped Classical
set_option maxHeartbeats 2550000
set_option synthInstance.maxHeartbeats 355000

variable {H A K L : Type u} [Field H] [NumberField H] [Field A] [NumberField A]
    [Field K] [NumberField K] [Field L] [NumberField L]

variable {J : L ≃ₐ[ℚ] L} [Algebra H L]

omit [NumberField H] in
theorem real_algebra (hH : RealBase H) (hJ : ActsAsConjugation J) (x : H) :
    algebraMap H L x ∈ fixedField (Subgroup.zpowers J) := by
  let y := algebraMap H L x
  let j : L →+* ℂ := (IsAlgClosed.lift : L →ₐ[ℚ] ℂ).toRingHom
  have he : J y = y := j.injective ((hJ j y).trans (hH (j.comp (algebraMap H L)) x))
  have hle : Subgroup.zpowers J ≤ MulAction.stabilizer (L ≃ₐ[ℚ] L) y :=
    Subgroup.zpowers_le.mpr (MulAction.mem_stabilizer_iff.mpr he)
  exact (mem_fixedField_iff _ y).mpr fun _ h ↦ MulAction.mem_stabilizer_iff.mp (hle h)

omit [NumberField H] in
theorem real_tower (hH : RealBase H) (hn : Nonreal L) (hJ : ActsAsConjugation J) :
    ∃ (A : Type u) (_ : Field A) (_ : NumberField A) (_ : Algebra H A)
      (_ : Algebra A L) (_ : IsScalarTower H A L), finrank A L = 2 ∧ RealBase A := by
  let F := fixedField (Subgroup.zpowers J)
  haveI := NumberField.of_module_finite ℚ F
  have hf (x : F) : J (algebraMap F L x) = algebraMap F L x :=
    (mem_fixedField_iff _ x.val).mp x.prop _ (Subgroup.mem_zpowers J)
  letI : Algebra H F := ((algebraMap H L).codRestrict F (real_algebra hH hJ)).toAlgebra
  letI : IsScalarTower H F L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  refine ⟨F,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,?_,?_⟩
  · let j : L →+* ℂ := (IsAlgClosed.lift : L →ₐ[ℚ] ℂ).toRingHom
    have hs : J^2 = 1 := by
      ext x
      apply j.injective
      rw [sq,AlgEquiv.mul_apply,hJ,hJ]
      exact star_star _
    have he : J ≠ 1 := by
      obtain ⟨x,hx⟩ := hn j
      intro he
      exact hx ((hJ j x).symm.trans (congrArg j (DFunLike.congr_fun he x)))
    unfold F
    rw [finrank_fixedField_eq_card,← Nat.card_eq_fintype_card,Nat.card_zpowers]
    exact orderOf_eq_prime hs he
  intro φ x
  have h := hJ (lift L φ) (algebraMap F L x)
  rw [hf,lift_algebraMap_apply] at h
  exact h.symm

end BUFM.Reduction.FieldView

end
end


-- Positive.ViewOfEmbeddedExtension
section





/-! # The natural Galois restriction of an embedded finite extension -/
noncomputable section
namespace BUFM.Reduction.FieldView
open Matrix Module Primes IntermediateField NumberField.ComplexEmbedding
open Avoidance
universe u
open scoped Classical
set_option maxHeartbeats 2550000
set_option synthInstance.maxHeartbeats 355000

variable {H A K L : Type u} [Field H] [NumberField H] [Field A] [NumberField A]
    [Field K] [NumberField K] [Field L] [NumberField L]

variable (N : AlgebraicField K)

def fromSubfield : FieldView K N :=
  haveI : IsAlgClosure N (AlgebraicClosure K) := ⟨inferInstance,inferInstance⟩
  ⟨(IsAlgClosure.equiv N (AlgebraicClosure K) (AlgebraicClosure N)).restrictScalars K⟩

omit [NumberField K] in
theorem natural_map : (fromSubfield N).subfield = N.val := by
  apply AlgHom.ext
  intro a
  apply (fromSubfield N).e.injective
  rw [FieldView.over]
  haveI : IsAlgClosure N (AlgebraicClosure K) := ⟨inferInstance,inferInstance⟩
  exact ((IsAlgClosure.equiv N (AlgebraicClosure K) (AlgebraicClosure N)).commutes a).symm

omit [NumberField K] in
theorem natural_range : (fromSubfield N).subfield.fieldRange = N := by
  rw [natural_map,fieldRange_val]


end BUFM.Reduction.FieldView

end
end


-- Positive.CMGeometricSquare
section



/-! # The square of Galois groups on extending a CM field -/
noncomputable section
namespace BUFM.Reduction.FieldView
open Matrix Module Primes IntermediateField NumberField.ComplexEmbedding
open Dwork.Hecke PositiveBG.Completions
universe u
open scoped Classical
set_option maxHeartbeats 2550000
set_option synthInstance.maxHeartbeats 355000

variable {H A K L : Type u} [Field H] [NumberField H] [Field A] [NumberField A]
    [Field K] [NumberField K] [Field L] [NumberField L]

variable [Algebra H K] [Algebra K L] (Q : FieldView H K) (Z : FieldView K L)

omit [NumberField H] [NumberField K] in
theorem cm_square (hr : RealBase H) (hi : Nonreal K)
    {J : L ≃ₐ[ℚ] L} (hj : ActsAsConjugation J) :
    ∃ (A : Type u) (_ : Field A) (_ : NumberField A) (_ : Algebra H A) (_ : Algebra A L)
      (V : FieldView H A) (P : FieldView A L), RealBase A ∧ finrank A L = 2 ∧
        ∀ g, Q.emb (Z.emb g) = V.emb (P.emb g) := by
  letI : Algebra H L := Algebra.compHom L (algebraMap H K)
  letI : IsScalarTower H K L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨A,_,_,_,_,_,hd,ha⟩ := real_tower hr hi.over hj
  let P := FieldView.choose A L
  obtain ⟨V,hV⟩ := factor_view (Q.tower Z) P
  exact ⟨A,inferInstance,inferInstance,inferInstance,inferInstance,V,P,ha,hd,
    fun g ↦ (Q.tower_emb Z g).trans (hV g)⟩


end BUFM.Reduction.FieldView

end
end


-- Positive.LocalActionsOnChangedProducts
section




/-! # Identifying local inclusions and reference subgroups in the restricted products -/
noncomputable section
namespace BUFM.Control.Adeles.Bundle
open Filter Topology RestrictedProduct
universe u
set_option maxHeartbeats 1400000

variable {I : Type u} {P Q : Bundle I}

namespace Transition
variable (d : Transition P Q)

theorem single_equiv (i : I) (x : P.G i) :
    d.change (P.insertOne i x) = Q.insertOne i (d.e i x) := by
  apply Q.eq
  intro k
  rw [d.at_change]
  by_cases h : k = i
  · subst k
    rw [P.same,Q.same]
  rw [P.diff h,Q.diff h,map_one]

theorem compatible {ι : Type u} [Fintype ι] [LinearOrder ι] {i : I} {L : Panel.Place.{u}}
    (C : P.Chart ι i L) (D : Q.Chart ι i L) (h : ∀ g, D.e (d.e i g) = C.e g)
    (x : GL ι L.F) : d.change (C.incl x) = D.incl x := by
  change d.change (P.insertOne i (C.e.symm x)) = Q.insertOne i (D.e.symm x)
  rw [d.single_equiv]
  exact congrArg (Q.insertOne i) (D.e.injective (by
    rw [h,C.e.apply_symm_apply,D.e.apply_symm_apply]))

def compactEquiv (i : I) (h : ∀ g, d.e i g ∈ Q.K i ↔ g ∈ P.K i) :
    P.K i ≃* Q.K i where
  toFun g := ⟨d.e i g,(h _).mpr g.prop⟩
  invFun g := ⟨(d.e i).symm g,(h _).mp (by rw [ContinuousMulEquiv.apply_symm_apply];exact g.prop)⟩
  left_inv _ := Subtype.ext ((d.e i).symm_apply_apply _)
  right_inv _ := Subtype.ext ((d.e i).apply_symm_apply _)
  map_mul' _ _ := Subtype.ext (map_mul (d.e i) _ _)

end Transition
end BUFM.Control.Adeles.Bundle

end
end


-- Positive.TransportAlongIsomorphismsOfRestrictedFactors
section



/-! # A commutative square for the local inclusions into two restricted products -/
noncomputable section
namespace BUFM.Control.Adeles
open Filter Topology Jacquet RestrictedProduct
universe u v w
set_option maxHeartbeats 1200000

namespace Bundle
variable {I : Type u} {P Q : Bundle I}


open PositiveBG.ChangeBasis
namespace Transition

theorem chart_reindex {ι κ : Type u} [Fintype ι] [Fintype κ] [LinearOrder ι] [LinearOrder κ]
    (d : Transition P Q) (e : ι ≃ κ) {i : I} {L : Panel.Place.{u}}
    (C : P.Chart ι i L) (D : Q.Chart κ i L)
    (h : ∀ g, D.e (d.e i g) = gl e L.F (C.e g))
    (x : GL ι L.F) : d.change (C.incl x) = D.incl (gl e L.F x) := by
  change d.change (P.insertOne i (C.e.symm x)) = Q.insertOne i (D.e.symm (gl e L.F x))
  rw [d.single_equiv]
  exact congrArg (Q.insertOne i) (D.e.injective (by
    rw [h,C.e.apply_symm_apply,D.e.apply_symm_apply]))

end Transition

end Bundle
end BUFM.Control.Adeles

end
end


-- Positive.SteinbergByLabels
section



/-! # Semilinear data at a Steinberg place -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Coefficient
variable {r : GK N →* GL ι V.D} {P : Packet N (Fintype.card ι)}
    {T : Packet K (Fintype.card ι)} {c : Coefficient.Comparison V.D}

open OrderedFlag Avoidance
variable {t : GK N →* GL ι (Coefficient.Closure V.D)}


open Periods Jacquet Periods.Weil.Splitting.Spectral
namespace Steinberg
variable {E : Type u} [Field E] [TopologicalSpace E] {s : GK N →* GL ι E}
    {j : ℤ_[p] →+* E} {v : Place N} {w : RootIdeal N}


/-- The semisimplified Weil parameter gives the scalar inertia
character and the Frobenius eigenvalues. The matrix M is the actual
monodromy of the filtered module. It can have arbitrary rank. -/
structure AtLabels (j : ℤ_[p] →+* E) (s : GK N →* GL ι E) (v : Place N) (w : RootIdeal N) where
  x : Eˣ
  δ : inertia w →* Eˣ
  finite : IsLocallyConstant δ
  ν : Slope E (Primes.norm v)
  Φ : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) E
  comm : Commute Φ (diag (Fintype.card ι) (Weil.progression (Primes.norm v) x.val))
  nil : IsNilpotent (Φ - diag (Fintype.card ι) (Weil.progression (Primes.norm v) x.val))
  object : LabelledComparison j (localMatrix w s) (Subgroup.inclusion (inertia_le w))
    (inertial j w) ν Φ (fun _ t ↦ (δ t).val)

def AtLabels.component (C : AtLabels j s v w) : AtComponent j s v w where
  x := C.x
  δ := C.δ
  finite := C.finite
  ν := C.ν
  Φ := C.Φ
  comm := C.comm
  nil := C.nil
  object := C.object.filtered

end Steinberg
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.SteinbergWithExactPeriods
section



/-! # Exact periods with descent at a Steinberg place -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Coefficient
variable {r : GK N →* GL ι V.D} {P : Packet N (Fintype.card ι)}
    {T : Packet K (Fintype.card ι)} {c : Coefficient.Comparison V.D}

open OrderedFlag Avoidance
variable {t : GK N →* GL ι (Coefficient.Closure V.D)}


open Periods Jacquet Periods.Weil.Splitting.Spectral
namespace Steinberg
variable {E : Type u} [Field E] [TopologicalSpace E] {s : GK N →* GL ι E}
    {j : ℤ_[p] →+* E} {v : Place N} {w : RootIdeal N}


/-- The semisimplified Weil parameter gives the scalar inertia
character and the Frobenius eigenvalues. The matrix M is the actual
monodromy of the filtered module. It can have arbitrary rank. -/
structure AtExact (j : ℤ_[p] →+* E) (s : GK N →* GL ι E) (v : Place N) (w : RootIdeal N) where
  x : Eˣ
  δ : inertia w →* Eˣ
  finite : IsLocallyConstant δ
  ν : Slope E (Primes.norm v)
  Φ : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) E
  comm : Commute Φ (diag (Fintype.card ι) (Weil.progression (Primes.norm v) x.val))
  nil : IsNilpotent (Φ - diag (Fintype.card ι) (Weil.progression (Primes.norm v) x.val))
  object : ExactComparison j (localMatrix w s) (Subgroup.inclusion (inertia_le w))
    (inertial j w) ν Φ (fun _ t ↦ (δ t).val)

def AtExact.labelled (C : AtExact j s v w) : AtLabels j s v w where
  x := C.x
  δ := C.δ
  finite := C.finite
  ν := C.ν
  Φ := C.Φ
  comm := C.comm
  nil := C.nil
  object := C.object.labelled

end Steinberg
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.IdentifyOnCMTower
section


/-! # Identification by Chebotarev and Brauer–Nesbitt without irreducibility on the extension -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes Specialization AuxiliaryPrime Completions OrderedFlag Coefficient
namespace SinglePlace
open Induction Dwork.Hecke
variable {K L E Ω ι : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Fintype ι] [LinearOrder ι] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {i : ℤ_[p] →+* E} {j : E →+* Ω} {b : FractionRing V.D →+* E}
    {T : GK K →* GL ι E}
set_option synthInstance.maxHeartbeats 310000
set_option maxHeartbeats 4200000

open SingleBlock Reduction.Avoidance Dwork.Binary

open AtCoefficient CutAt Crystalline
namespace Potential
variable {B : Form.Catalogue.{u}} {H : Type u} [Field H] [NumberField H] [Algebra H K]
    {Q : FieldView H K} {W : GK K →* GL ι V.D} {d : ℤ}
    {e : Closure V.D ≃+* B.C} {π : ParameterData K ι B.C}
    {a : (K →ₐ[ℚ] B.C) → ι → ℤ} {Φ : Crystalline.Rings.{u}}


omit [Fact p.Prime] in
theorem identify {r : GK K →* GL ι (Closure V.D)} (C : Chebotarev K)
    (hs : Semisimple (scalarExtension (base V) W).range)
    (ht : ∀ m, IsLocallyConstant (modLevel W m))
    (c : Coefficient.Comparison V.D) (h : Seed.MatchesAtGood π e W)
    (hr : letI := Valued.mk' c.A.valuation
          AutomorphicAt π p e.toRingHom r) :
    ∃ P : GL ι (Closure V.D), ∀ g, P * r g * P⁻¹ = scalarExtension (base V) W g := by
  letI := Valued.mk' c.A.valuation
  obtain ⟨D,hD,hd⟩ := AtGood.pair hr.good h
  have hc := (Coefficient.adic (V:=V) c).continuous (r₁:=W) ht
  apply TraceCriterion.conjugate hr.semi hs
  refine dense_equality C hr.cont hc hD ?_
  intro z hz
  obtain ⟨h₁,h₂⟩ := hd z hz
  exact e.injective (h₁.trans h₂.symm)

theorem realize (C : Chebotarev K) (A : Attachment B)
    (hs : Semisimple (scalarExtension (base V) W).range)
    (ht : ∀ m, IsLocallyConstant (modLevel W m))
    (hb : AlgebraicAt (b.comp ((inc V).comp κ))) (h : Traces B W) :
    B.realized (b.comp ((inc V).comp κ)) (scalarExtension b W) := by
  intro H _ _ _ Q hH hK hD
  obtain ⟨e,π,a,hπ,hg⟩ := h Q hH hK hD
  obtain ⟨c⟩ := comparison_exists V.D
  letI := Valued.mk' c.A.valuation
  obtain ⟨r,hr,hw⟩ := A κ e c hH hK hD hπ
  obtain ⟨P,hP⟩ := identify C hs ht c hg hr
  obtain ⟨q,hq⟩ := Seed.compare_closure hb
  let j := q.symm.trans e
  have he (x) : j.toRingHom (q x) = e.toRingHom x := congrArg e (q.symm_apply_apply x)
  have hc := Seed.mapped_conjugacy q hq hP
  refine ⟨j,π,a,hπ,ChangeOfRealization.transfer q _ hc he hr.toCompatibleAt,?_⟩
  exact Hodge.Transport.transfer q (fun x ↦ hq _) hb _ he hc hw

end Potential
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.InertialPolynomialsOnPeriods
section



/-! # From inertia polynomials to a scalar action on a period component -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet Polynomial
universe u v w
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000
open scoped TensorProduct
variable {K V F I : Type u} [Field K] [Field F] [Algebra K F] [AddCommGroup V] [Module K V]
    [Fintype I] {n q k : ℕ} {τ : I → F ≃+* F} {U : Submodule F (Fin n → F)}
    {ν : Slope F q} {Φ : Matrix (Fin n) (Fin n) F} {t : V →ₗ[K] V}
    {x : F} {E : Type v} [Field E] {A : Finset (Fin n)}
attribute [local instance] RingHomInvPair.of_ringEquiv
namespace Spectral

open BUFM.PositiveBG.SinglePlace.Hodge
variable {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F}
    {S : Type u} [Fintype S] {B : S → Filtration F n}

variable {M : Matrix (Fin n) (Fin n) F} {θ : Fin n → I → F}
    {R : Type u} {G ι : Type u} [Group G] [Fintype ι] [DecidableEq ι]
    {r : G →* Matrix ι ι F} {L : Lines G I F}
variable {P : Period B ν} {D : Rational κ P}

open scoped Classical
variable [Algebra ℚ_[p] F] [Normal ℚ_[p] F]

namespace Description
variable (Y : Description κ ν Φ M) {C C' : Submodule Y.X.K Y.X.V}

variable {W : Submodule F (Fin n → F)} {z : F} {w : ℕ} {χ : I → F}
    [Group I] {u : I →* G} {ε : I → F}
omit [Fintype I]

omit [Normal ℚ_[p] F] in
theorem inertia_power (t : Y.X.H) (A : Matrix (Fin n) (Fin n) F)
    (he : ∀ z, Y.X.read (Y.X.op t z) = A *ᵥ Y.X.read z) (z : Y.X.V) :
    (A ^ orderOf t) *ᵥ Y.X.read z = Y.X.read z := by
  have h (d : ℕ) : (A ^ d) *ᵥ Y.X.read z = Y.X.read (Y.X.op (t^d) z) := by
    induction d with
    | zero => rw [pow_zero,pow_zero,Matrix.one_mulVec,Y.X.identity]
    | succ d ih =>
      rw [pow_succ',pow_succ',Y.X.compose,he,← Matrix.mulVec_mulVec,ih]
  rw [h,pow_orderOf_eq_one,Y.X.identity]

namespace ExactWithDescent
variable {Y} (J : Y.ExactWithDescent r u ε) (δ : I →* Fˣ)

/-- Only each inertia characteristic polynomial is compared. The
matrices below need not be specified in a simultaneous eigenbasis. -/
def polynomials :=
  ∀ t : I, ∃ A : Matrix (Fin n) (Fin n) F,
    (∀ z, Y.X.read (Y.X.op (J.restrict t) z) = A *ᵥ Y.X.read z) ∧
    A.charpoly = ((δ t).val • (1 : Matrix (Fin n) (Fin n) F)).charpoly

theorem on_vectors [CharZero F] (h : J.polynomials δ) (t : I) (z : Y.X.V) :
    Y.X.read (Y.X.op (J.restrict t) z) = (δ t).val • Y.X.read z := by
  obtain ⟨A,he,hc⟩ := h t
  rw [he]
  exact FiniteDescent.periodic_scalar (δ t).ne_zero (orderOf_pos (J.restrict t))
    (Y.inertia_power _ _ he z) hc

theorem every_basis [CharZero F] (h : J.polynomials δ) (U : GL (Fin n) F) :
    (J.changeBasis U).inBasis (fun _ t ↦ (δ t).val) := by
  intro t z
  change U.val *ᵥ Y.X.read (Y.X.op (J.restrict t) z) =
    Matrix.diagonal (fun _ ↦ (δ t).val) *ᵥ U.val *ᵥ Y.X.read z
  rw [J.on_vectors δ h,Matrix.mulVec_smul,← Matrix.smul_one_eq_diagonal,
    Matrix.smul_mulVec_assoc,Matrix.one_mulVec]
end ExactWithDescent
end Description
end Spectral
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.PeriodFrameFromPolynomials
section





/-! # A diagonal period frame from the two characteristic polynomial tests -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet Polynomial
universe u v w
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000
open scoped TensorProduct
variable {K V F I : Type u} [Field K] [Field F] [Algebra K F] [AddCommGroup V] [Module K V]
    [Fintype I] {n q k : ℕ} {τ : I → F ≃+* F} {U : Submodule F (Fin n → F)}
    {ν : Slope F q} {Φ : Matrix (Fin n) (Fin n) F} {t : V →ₗ[K] V}
    {x : F} {E : Type v} [Field E] {A : Finset (Fin n)}
attribute [local instance] RingHomInvPair.of_ringEquiv
namespace Spectral

open BUFM.PositiveBG.SinglePlace.Hodge
variable {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F}
    {S : Type u} [Fintype S] {B : S → Filtration F n}

variable {M : Matrix (Fin n) (Fin n) F} {θ : Fin n → I → F}
    {R : Type u} {G ι : Type u} [Group G] [Fintype ι] [DecidableEq ι]
    {r : G →* Matrix ι ι F} {L : Lines G I F}
variable {P : Period B ν} {D : Rational κ P}

open scoped Classical
variable [Algebra ℚ_[p] F] [Normal ℚ_[p] F]

namespace Description
variable (Y : Description κ ν Φ M) {C C' : Submodule Y.X.K Y.X.V}

variable {W : Submodule F (Fin n → F)} {z : F} {w : ℕ} {χ : I → F}
    [Group I] {u : I →* G} {ε : I → F}
omit [Fintype I]

variable {Y} (J : Y.ExactWithDescent r u ε) (δ : I →* Fˣ)
variable {R₁ : Matrix (Fin n) (Fin n) F}

omit [Normal ℚ_[p] F] [Algebra ℚ_[p] F] [Group I] in
theorem string_frame (ν : Slope F q) (z : Fˣ) (U₀ : GL (Fin n) F)
    (hu : U₀.inv * R₁ * U₀.val = Periods.diag n (progression q z.val))
    (hp : Φ.charpoly = R₁.charpoly) :
    ∃ B : GL (Fin n) F, B.val * Φ * B.inv = Periods.diag n (progression q z.val) := by
  let d := fun i : Fin n ↦ progression q z.val i.val
  have hd : Function.Injective d := fun _ _ h ↦ Fin.ext (Weil.distinct ν z.ne_zero h)
  have he : Φ.charpoly = (Matrix.diagonal d).charpoly := by
    rw [hp,← Discriminant.poly_conj U₀⁻¹ R₁]
    exact congrArg Matrix.charpoly hu
  have hr (i : Fin n) : Φ.charpoly.IsRoot (d i) := by
    rw [he,LocalBasis.diagonal_poly,Polynomial.IsRoot.def,Polynomial.eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp
  obtain ⟨B,hB⟩ := BUFM.diagonalize hd hr
  exact ⟨B,hB⟩

theorem ExactWithDescent.by_string [CharZero F] (z : Fˣ) (U₀ : GL (Fin n) F)
    (hu : U₀.inv * R₁ * U₀.val = Periods.diag n (progression q z.val))
    (hp : Φ.charpoly = R₁.charpoly) (hi : J.polynomials δ)
    (hw : Y.period.forget.WeaklyAdmissible ⊤) :
    Nonempty (ExactComparison κ r u ε ν (Periods.diag n (progression q z.val))
      (fun _ t ↦ (δ t).val)) := by
  obtain ⟨B,hB⟩ := string_frame ν z U₀ hu hp
  rw [← hB]
  exact ⟨{
    M := B.val * M * B.inv
    A := Y.changeBasis B
    weak := (Y.weak_basis B ⊤).mpr hw
    comparison := J.changeBasis B
    inertia := J.every_basis δ hi B
  }⟩

end Description
end Spectral
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.RealClassOrdinarity
section




/-! # Ordinarity for a class in the totally real spectrum -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.Intrinsic
open Matrix Module IsLocalRing Reduction Primes Completions CyclicTower
open LocalComparison.Common Form.Normalized Coefficient
open Seed Induction Dwork.Hecke OrdinaryGrading PlaceRing
universe u
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 370000

variable {Y : Intrinsic.{u}} {P : Y.data.WeilTable}
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    {ℓ : ℕ} [Fact ℓ.Prime] {V : Curves.Valuation.{u} ℓ} [CharZero V.D]
    {π : (Y.classes K (Fintype.card ι)).Rep} {Z : ReciprocitySystem.{u}}
    {κ : ℤ_[ℓ] →+* V.D} {c : Coefficient.Comparison V.D}
    {e : Closure V.D ≃+* Y.C} {y : GK K →* GL ι (Closure V.D)}

/-- The ordinary predicate is indexed by the archimedean comparison
and the isomorphism class of the cuspidal representation. -/
structure OrdinaryClasses (Y : Intrinsic.{u}) where
  ordinary : ∀ {ℓ : ℕ} [Fact ℓ.Prime] {K : Type u} [Field K] [NumberField K]
    {n : ℕ} (V : Curves.Valuation.{u} ℓ) [CharZero V.D],
    (Closure V.D ≃+* Y.C) → (Y.classes K n).Rep → Prop

def OrdinaryClasses.spectrum (O : Y.OrdinaryClasses) : OrdinarySpectrum Y.data.forms where
  ord := fun {_} _ {K ι} _ _ _ _ V _ e a ↦
    ∃ π : (Y.classes K (Fintype.card ι)).Rep, (Y.classes K _).weightZero π ∧
      π = (Y.classes K _).dual π ∧ O.ordinary V e π ∧ Y.data.read ι π = a

def atEmbedding (c : Coefficient.Comparison V.D) (e : Closure V.D ≃+* Y.C) :
    Coefficient.Comparison V.D := { c with j := (e.trans Y.complex).symm }

/-- BLGGT, assertion (7) after Theorem 2.1.1, on an attached
representation of a weight-zero class of level prime to the coefficient prime. -/
def OrdinaryClasses.ofGalois (O : Y.OrdinaryClasses) (Z : ReciprocitySystem.{u})
    (P : Y.data.WeilTable) : Prop :=
  ∀ {ℓ : ℕ} [Fact ℓ.Prime] {K ι : Type u} [Field K] [NumberField K]
    [Fintype ι] [LinearOrder ι] {V : Curves.Valuation.{u} ℓ} [CharZero V.D]
    {π : (Y.classes K (Fintype.card ι)).Rep}
    {κ : ℤ_[ℓ] →+* V.D} {e : Closure V.D ≃+* Y.C}
    (c : Coefficient.Comparison V.D) {y : GK K →* GL ι (Closure V.D)},
    RealBase K → (Y.classes K _).weightZero π → π = (Y.classes K _).dual π →
    (Y.classes K _).unramifiedAt ℓ π →
    Realization (P.values π) (atEmbedding (Y:=Y) c e) y →
    OnUnits Z (fieldInc κ) y → O.ordinary V e π

end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.Intrinsic

end
end
