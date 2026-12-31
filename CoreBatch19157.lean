import CoreBatch19129


-- JrAutoQuotientMultiplicity
section


/-! # Reduction to automorphic forms on the split central quotient -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal

namespace SplitCenter

def onQuotient (X : IntegralSpace K n) : Prop :=
  ∃ ω : Idelic K →* ℂˣ, trivial ω ∧ (∀ z, ‖(ω z).val‖ = 1) ∧ UnitaryCusp X ω

def multiplicity.{a} : Prop :=
  ∀ {F : Type a} [Field F] [NumberField F] {r : ℕ}, 1 < r →
    ∀ X Y : IntegralSpace F r, onQuotient X → onQuotient Y →
    ∀ e : X.V ≃ₗ[Coefficient.{a}] Y.V, Commutes X Y e → X.V = Y.V

variable {ω : Idelic K →* ℂˣ} {X : IntegralSpace K n} {Z : UnitaryParameters.{u}}

theorem normalized (U : Z.Laws) (h : Central X.V ω) (hu : ∀ z, ‖(ω z).val‖ = 1)
    (hc : Continuous ω) : onQuotient (twistSpace X (correction n hc)) := by
  have ht : ∀ z, ‖((((correction n hc).full ^ n * ω) z).val)‖ = 1 := by
    intro z
    rw [MonoidHom.mul_apply,MonoidHom.pow_apply,Units.val_mul,norm_mul,Units.val_pow_eq_pow_val,
      norm_pow,correction_unitary n hc hu,one_pow,hu,mul_one]
  refine ⟨_,cancels X.positive hc,ht,unitary_cusp U ?_ ht⟩
  exact twisted_central (X:=X.read) h _

theorem multiplicity.shalika (M : multiplicity.{u}) (U : Z.Laws) : Shalika.{u} := by
  intro F _ _ r hr X Y ω hu hx hy e hf hk hl
  let D := correction r hx.character.continuous
  have hc := commute (X:=X) (Y:=Y) (e:=e) hf hk hl
  exact untwist (X:=X) (Y:=Y) D
    (M hr _ _ (normalized (X:=X) U hx.character hu hx.character.continuous)
      (normalized (X:=Y) U hy.character hu hx.character.continuous)
      _ (twist_intertwines D hc))

end SplitCenter

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- JrAutoAlgebraicProjection
section


/-! # Individual projections on a possibly infinite algebraic direct sum -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal

namespace SplitCenter

namespace Algebraic
variable {I : Type*} {F B : Type*} [Field F] [AddCommGroup B] [Module F B]
  {V : I → Submodule F B}

def rest (V : I → Submodule F B) (i : I) : Submodule F B := ⨆ j, ⨆ _ : j ≠ i, V j

theorem split (V : I → Submodule F B) (i : I) : (⨆ j, V j) ≤ V i ⊔ rest V i := by
  apply iSup_le
  intro j
  by_cases h : j = i
  · rw [h]
    exact le_sup_left
  exact le_sup_of_le_right (le_iSup_of_le j (le_iSup_of_le h le_rfl))

theorem coordinate (V : I → Submodule F B) (i : I) (x : ↥(⨆ j, V j)) :
    ∃ y ∈ V i, x.val - y ∈ rest V i := by
  obtain ⟨y,hy,z,hz,h⟩ := Submodule.mem_sup.mp (split V i x.prop)
  exact ⟨y,hy,by rwa [← h,add_sub_cancel_left]⟩

variable (h : iSupIndep V)
include h

theorem unique (i : I) {x y z : B} (hy : y ∈ V i) (hz : z ∈ V i)
    (h₁ : x-y ∈ rest V i) (h₂ : x-z ∈ rest V i) : y = z := by
  apply sub_eq_zero.mp
  apply Submodule.disjoint_def.mp ((iSupIndep_def.mp h) i) (y-z) ((V i).sub_mem hy hz)
  have hc := (rest V i).sub_mem h₂ h₁
  rwa [show x - z - (x - y) = y-z by abel] at hc

def projection (h : iSupIndep V) (i : I) : ↥(⨆ j, V j) →ₗ[F] B where
  toFun x := (coordinate V i x).choose
  map_add' x y := by
    apply unique h i (coordinate V i (x+y)).choose_spec.1
      ((V i).add_mem (coordinate V i x).choose_spec.1 (coordinate V i y).choose_spec.1)
      (coordinate V i (x+y)).choose_spec.2
    rw [Submodule.coe_add,add_sub_add_comm]
    exact (rest V i).add_mem (coordinate V i x).choose_spec.2 (coordinate V i y).choose_spec.2
  map_smul' a x := by
    apply unique h i (coordinate V i (a • x)).choose_spec.1
      ((V i).smul_mem a (coordinate V i x).choose_spec.1) (coordinate V i (a • x)).choose_spec.2
    rw [Submodule.coe_smul,← smul_sub]
    exact (rest V i).smul_mem a (coordinate V i x).choose_spec.2

theorem specification (i : I) (x : ↥(⨆ j, V j)) :
    projection h i x ∈ V i ∧ x.val - projection h i x ∈ rest V i :=
  (coordinate V i x).choose_spec

theorem eq_of (i : I) (x : ↥(⨆ j, V j)) {y : B}
    (hy : y ∈ V i) (h₁ : x.val - y ∈ rest V i) : projection h i x = y :=
  unique h i (specification h i x).1 hy (specification h i x).2 h₁

end Algebraic

end SplitCenter

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- JrAutoAlgebraicSupport
section


/-! # Finite support of a vector in the cuspidal algebraic sum -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal

namespace SplitCenter

namespace Algebraic
variable {I : Type*} {F B : Type*} [Field F] [AddCommGroup B] [Module F B]
  {V : I → Submodule F B}

variable (h : iSupIndep V)
include h

theorem projection_self {i : I} (x : ↥(⨆ j, V j)) (hx : x.val ∈ V i) :
    projection h i x = x.val :=
  eq_of h _ _ hx (by rw [sub_self]; exact Submodule.zero_mem _)

theorem projection_other {i j : I} (x : ↥(⨆ j, V j)) (hx : x.val ∈ V i) (he : j ≠ i) :
    projection h j x = 0 := by
  apply eq_of h _ _ (Submodule.zero_mem _)
  rw [sub_zero]
  exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem (Ne.symm he) hx)

theorem finite_expansion (x : ↥(⨆ j, V j)) :
    ∃ s : Finset I, ∀ t : Finset I, s ⊆ t → (∑ i ∈ t, projection h i x) = x.val := by
  obtain ⟨x,hx⟩ := x
  apply Submodule.iSup_induction' V (motive:=fun y hy ↦
    ∃ s : Finset I, ∀ t : Finset I, s ⊆ t → (∑ i ∈ t, projection h i ⟨y,hy⟩) = y) _ _ _ hx
  · intro i y hy
    refine ⟨{i},fun t ht ↦ ?_⟩
    rw [Finset.sum_eq_single_of_mem i (ht (Finset.mem_singleton_self i))]
    · exact projection_self h _ hy
    exact fun j _ hj ↦ projection_other h _ hy hj
  · refine ⟨∅,fun t _ ↦ Finset.sum_eq_zero fun i _ ↦ map_zero (projection h i)⟩
  intro y z hy hz ay az
  obtain ⟨s,hs⟩ := ay
  obtain ⟨t,ht⟩ := az
  refine ⟨s ∪ t,fun u hu ↦ ?_⟩
  change (∑ i ∈ u, projection h i (⟨y,hy⟩ + ⟨z,hz⟩)) = _
  simp only [map_add,Finset.sum_add_distrib]
  rw [hs u (Finset.union_subset_iff.mp hu).1,ht u (Finset.union_subset_iff.mp hu).2]

theorem determined (x : ↥(⨆ j, V j)) (h₀ : ∀ i, projection h i x = 0) : x.val = 0 := by
  obtain ⟨s,hs⟩ := finite_expansion h x
  exact (hs s (fun _ h ↦ h)).symm.trans (Finset.sum_eq_zero fun i _ ↦ h₀ i)

theorem support (i : I) (x : ↥(⨆ j, V j)) (h₀ : ∀ j, j ≠ i → projection h j x = 0) :
    x.val ∈ V i := by
  obtain ⟨s,hs⟩ := finite_expansion h x
  rw [← hs (insert i s) (Finset.subset_insert _ _),
    Finset.sum_eq_single_of_mem i (Finset.mem_insert_self _ _) (fun j _ hj ↦ h₀ j hj)]
  exact (specification h _ _).1

end Algebraic

end SplitCenter

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end



end


-- JrAutoAlgebraicInvariant
section


/-! # Invariance of the sum and descent to the real split quotient -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal

namespace SplitCenter

theorem invariant_sum {I : Sort*} (V : I → Piece K n) (h : ∀ i, Invariant (V i)) :
    Invariant (⨆ i, V i) where
  finite g _ hx := by
    refine Submodule.iSup_induction V (motive:=fun x ↦ translate g x ∈ ⨆ i, V i)
      hx (fun i x h₁ ↦ Submodule.mem_iSup_of_mem i ((h i).finite g x h₁))
      (Submodule.zero_mem _) (fun _ _ hy hz ↦ Submodule.add_mem _ hy hz)
  compact k hk _ hx := by
    refine Submodule.iSup_induction V (motive:=fun x ↦ shift k x ∈ ⨆ i, V i)
      hx (fun i x h₁ ↦ Submodule.mem_iSup_of_mem i ((h i).compact k hk x h₁))
      (Submodule.zero_mem _) (fun _ _ hy hz ↦ Submodule.add_mem _ hy hz)
  tangent r _ hx := by
    apply Submodule.iSup_induction V
      (motive:=fun x ↦ ∃ y ∈ ⨆ i, V i, Derivative r x y) hx
    · intro i x h₁
      obtain ⟨y,hy,hd⟩ := (h i).tangent r x h₁
      exact ⟨y,Submodule.mem_iSup_of_mem i hy,hd⟩
    · exact ⟨0,Submodule.zero_mem _,fun _ _ ↦ hasDerivAt_const (0 : ℝ) (0 : ℂ)⟩
    rintro _ _ ⟨a,ha,hd⟩ ⟨b,hb,he⟩
    exact ⟨a+b,Submodule.add_mem _ ha hb,fun d g ↦ (hd d g).add (he d g)⟩

def splitFixed (X : IntegralSpace K n) : Prop :=
  ∀ z : ℂˣ, ∀ (f : X.V) (g : Point K n),
    value f.val (g * (Adelic.scalar n (fromInfinite (diagonal K z)),1)) = value f.val g

theorem fixed {X : IntegralSpace K n} (h : onQuotient X) : splitFixed X := by
  obtain ⟨ω,ht,_,hc⟩ := h
  intro z x g
  have he := hc.character.action (fromInfinite (diagonal K z)) 1 x g
  have hz : ω (1,diagonal K z) = 1 := ht z
  rw [map_one,coordinate_back,hz,Units.val_one,map_one,one_mul] at he
  exact he

end SplitCenter

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end



end


-- JrAutoSplitDecomposition
section


/-! # The algebraic direct sum of cuspidal summands on the split quotient -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal

namespace SplitCenter

/-- Algebraic direct sum on the real split quotient, restricted to
the spaces of compact-finite cuspidal automorphic forms used here. -/
structure Decomposition (K : Type u) [Field K] [NumberField K] (n : ℕ) where
  I : Type u
  X : I → IntegralSpace K n
  independent : iSupIndep (fun i ↦ (X i).V)
  contains : ∀ Y : IntegralSpace K n, splitFixed Y →
    Y.read.Smooth → Y.read.UniformBounds → Y.read.commonIdeal →
      Y.V ≤ ⨆ i, (X i).V

open Algebraic
namespace Decomposition
variable (D : Decomposition K n) {Y : IntegralSpace K n}

abbrev pieces (i : D.I) : Piece K n := (D.X i).V
abbrev sum := ⨆ i, D.pieces i

theorem includes (h : onQuotient Y) : Y.V ≤ D.sum := by
  have hf := fixed h
  obtain ⟨_,_,_,hc⟩ := h
  exact D.contains Y hf hc.smooth hc.bounded (Y.read.infinitesimal_common hc.infinitesimal)

theorem stable (i : D.I) : Invariant (rest D.pieces i) :=
  invariant_sum _ (fun j ↦ invariant_sum _ fun _ ↦ (D.X j).minimal.toInvariant)

abbrev inclusion (h : onQuotient Y) : Y.V →ₗ[Coefficient.{u}] D.sum :=
  Submodule.inclusion (D.includes h)

def pick (h : onQuotient Y) (i : D.I) : Y.V →ₗ[Coefficient.{u}] Form K n :=
  (Algebraic.projection D.independent i).comp (D.inclusion h)

theorem split (h : onQuotient Y) (i : D.I) (x : Y.V) :
    D.pick h i x ∈ (D.X i).V ∧ x.val - D.pick h i x ∈ rest D.pieces i :=
  specification D.independent i (D.inclusion h x)

theorem unique (h : onQuotient Y) (i : D.I) (x : Y.V) {y : Form K n}
    (hy : y ∈ (D.X i).V) (he : x.val - y ∈ rest D.pieces i) : D.pick h i x = y :=
  eq_of D.independent i (D.inclusion h x) hy he

end Decomposition

end SplitCenter

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- JrAutoSummandIsomorphism
section


/-! # Cuspidal intertwiners supplied by the direct sum projections -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal

namespace SplitCenter

def same (X Y : IntegralSpace K n) : Prop :=
  ∃ e : X.V ≃ₗ[Coefficient.{u}] Y.V, Commutes X Y e

theorem ext {X Y : IntegralSpace K n} (h : X.V = Y.V) : X = Y := by
  cases X
  cases Y
  congr

theorem same.symm {X Y : IntegralSpace K n} (h : same X Y) : same Y X := by
  obtain ⟨e,he⟩ := h
  refine ⟨e.symm,?_,?_,?_⟩
  · intro g y
    apply e.injective
    rw [LinearEquiv.apply_symm_apply,he.finite,LinearEquiv.apply_symm_apply]
  · intro k y
    apply e.injective
    rw [LinearEquiv.apply_symm_apply,he.compact,LinearEquiv.apply_symm_apply]
  · intro r y
    apply e.injective
    rw [LinearEquiv.apply_symm_apply,he.derived,LinearEquiv.apply_symm_apply]

theorem same.trans {X Y Z : IntegralSpace K n} (h : same X Y) (k : same Y Z) : same X Z := by
  obtain ⟨e,he⟩ := h
  obtain ⟨f,hf⟩ := k
  exact ⟨e.trans f,fun g x ↦ (congrArg f (he.finite g x)).trans (hf.finite g _),
    fun g x ↦ (congrArg f (he.compact g x)).trans (hf.compact g _),
    fun r x ↦ (congrArg f (he.derived r x)).trans (hf.derived r _)⟩

namespace Decomposition
variable (D : Decomposition K n) {Y : IntegralSpace K n}

theorem intertwines (h : onQuotient Y) (i : D.I) : CuspMap Y (D.pick h i) where
  left x := (D.X i).left _ (D.split h i x).1
  regular x := (D.X i).regular _ (D.split h i x).1
  cusp x := (D.X i).vanishing _ (D.split h i x).1
  finite g x := D.unique h i _ ((D.X i).minimal.finite _ _ (D.split h i x).1)
    ((D.stable i).finite g _ (D.split h i x).2)
  compact k x := D.unique h i _ ((D.X i).minimal.compact _ k.prop _ (D.split h i x).1)
    ((D.stable i).compact _ k.prop _ (D.split h i x).2)
  derived r x := by
    obtain ⟨y,hy,hd⟩ := (D.X i).minimal.tangent r _ (D.split h i x).1
    obtain ⟨z,hz,hz'⟩ := (D.stable i).tangent r _ (D.split h i x).2
    have e : (Y.minimal.direction r x).val - y = z :=
      uniqueDerivative (fun d g ↦ ((Y.minimal.derive r x).choose_spec d g).sub (hd d g)) hz'
    rw [D.unique h i (Y.minimal.direction r x) hy (by rw [e];exact hz)]
    exact hd

theorem isomorphic (h : onQuotient Y) (i : D.I) (hi : D.pick h i ≠ 0) : same Y (D.X i) := by
  let t := D.intertwines h i
  have he : (imageCusp t hi).V ≤ (D.X i).V := by
    rintro _ ⟨x,rfl⟩
    exact (D.split h i x).1
  have hy := ((D.X i).minimal.simple _ he (image_invariant t)).resolve_left
    (imageCusp t hi).minimal.nonzero
  rw [← ext hy]
  exact ⟨_,image_commutes t hi⟩

end Decomposition

end SplitCenter

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- JrAutoAlgebraicMultiplicity
section


/-! # A simple subspace is the unique summand in its isomorphism class -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal

namespace SplitCenter

namespace Decomposition
variable (D : Decomposition K n) {X Y : IntegralSpace K n}

theorem detects (h : onQuotient Y) : ∃ i, D.pick h i ≠ 0 := by
  by_contra! hh
  apply subtype_ne_zero Y
  apply LinearMap.ext
  intro x
  exact Algebraic.determined D.independent (D.inclusion h x)
    (fun i ↦ DFunLike.congr_fun (hh i) x)

def distinct : Prop := ∀ i j : D.I, same (D.X i) (D.X j) → i = j

theorem member (hD : D.distinct) (h : onQuotient Y) : ∃ i : D.I, Y = D.X i := by
  obtain ⟨i,hi⟩ := D.detects h
  have he : Y.V ≤ (D.X i).V := by
    intro x hx
    apply Algebraic.support D.independent i (D.inclusion h ⟨x,hx⟩)
    intro j hj
    have hz : D.pick h j = 0 := by
      by_contra hn
      exact hj (hD j i ((D.isomorphic h j hn).symm.trans (D.isomorphic h i hi)))
    exact DFunLike.congr_fun hz ⟨x,hx⟩
  exact ⟨i,ext (((D.X i).minimal.simple _ he Y.minimal.toInvariant).resolve_left Y.minimal.nonzero)⟩

theorem unique_space (hD : D.distinct) (hX : onQuotient X) (hY : onQuotient Y)
    (e : same X Y) : X = Y := by
  obtain ⟨i,rfl⟩ := D.member hD hX
  obtain ⟨j,rfl⟩ := D.member hD hY
  exact congrArg D.X (hD i j e)

end Decomposition

end SplitCenter

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- JrAutoHilbertRepresentations
section


/-! # Hilbert representations and the multiplicity of a unitary summand -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal

namespace SplitCenter

namespace Hilbert
variable {G : Type u} [Group G] [TopologicalSpace G]

/-- A strongly continuous unitary representation and a closed
invariant subspace test for irreducibility. -/
structure Rep (G : Type u) [Group G] [TopologicalSpace G] where
  H : Type u
  [norm : NormedAddCommGroup H]
  [inner : InnerProductSpace ℂ H]
  [complete : CompleteSpace H]
  action : G →* (H ≃ₗᵢ[ℂ] H)
  continuous : ∀ x : H, Continuous (fun g ↦ action g x)

attribute [instance] Rep.norm Rep.inner Rep.complete

namespace Rep
variable (V W : Rep G)

def irreducible : Prop :=
  Nontrivial V.H ∧ ∀ S : Submodule ℂ V.H, IsClosed (S : Set V.H) →
    (∀ g : G, ∀ x ∈ S, V.action g x ∈ S) → S = ⊥ ∨ S = ⊤

def same : Prop :=
  ∃ e : V.H ≃ₗᵢ[ℂ] W.H, ∀ g x, e (V.action g x) = W.action g (e x)

def maps : Submodule ℂ (V.H →L[ℂ] W.H) where
  carrier := {f | ∀ g x, f (V.action g x) = W.action g (f x)}
  zero_mem' _ _ := (map_zero _).symm
  add_mem' := by
    intro a b ha hb g x
    rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,map_add,ha,hb]
  smul_mem' := by
    intro c a ha g x
    rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,map_smul,ha]

def multiplicityOne (W : Rep G) : Prop :=
  ∀ V : Rep G, V.irreducible → Module.rank ℂ (V.maps W) ≤ 1

end Rep

end Hilbert

end SplitCenter

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- JrAutoOrthogonalMultiplicity
section


/-! # Orthogonal summands and rank one of continuous equivariant maps -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal

namespace SplitCenter

namespace Hilbert
variable {G : Type u} [Group G] [TopologicalSpace G]

namespace Rep
variable {U V W : Rep G}

/-- An orthogonal Hilbert sum. No choice of bases enters the
definition of the embeddings of summands. -/
structure Pieces (G : Type u) [Group G] [TopologicalSpace G] (I : Type u) where
  space : Rep G
  part : I → Rep G
  irreducible : ∀ i, (part i).irreducible
  incl : ∀ i, (part i).H →ₗᵢ[ℂ] space.H
  intertwine : ∀ i g x, incl i ((part i).action g x) = space.action g (incl i x)
  orthogonal : ∀ i j, i ≠ j → ∀ x y, @Inner.inner ℂ _ _ (incl i x) (incl j y) = 0

theorem proportional {A B : Type*} [Field A] [AddCommGroup B] [Module A B]
    {S : Submodule A B} (h : Module.rank A S ≤ 1) {a b : B}
    (ha : a ∈ S) (hb : b ∈ S) (h₀ : a ≠ 0) : ∃ c : A, c • a = b := by
  obtain ⟨v,_,hv⟩ := (rank_submodule_le_one_iff S).mp h
  obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp (hv ha)
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp (hv hb)
  have h₁ : s ≠ 0 := by
    intro h
    rw [h,zero_smul] at hs
    exact h₀ hs.symm
  exact ⟨t/s, by rw [← hs,smul_smul,div_mul_cancel₀ _ h₁,ht]⟩

namespace Pieces
variable {I : Type u} (D : Pieces G I)

def embed (i : I) : (D.part i).H →L[ℂ] D.space.H := (D.incl i).toContinuousLinearMap

theorem nonzero (i : I) : D.embed i ≠ 0 := by
  letI := (D.irreducible i).1
  obtain ⟨x,hx⟩ := exists_ne (0 : (D.part i).H)
  intro h
  apply hx
  apply (D.incl i).injective
  rw [map_zero]
  exact DFunLike.congr_fun h x

theorem unique (i j : I) (m : Module.rank ℂ ((D.part i).maps D.space) ≤ 1)
    (h : (D.part i).same (D.part j)) : i = j := by
  obtain ⟨e,he⟩ := h
  let f := (D.embed j).comp e.toContinuousLinearEquiv.toContinuousLinearMap
  have hf : f ∈ (D.part i).maps D.space := fun g x ↦
    (congrArg (D.incl j) (he g x)).trans (D.intertwine j g _)
  obtain ⟨c,hc⟩ := proportional (a:=D.embed i) m (D.intertwine i) hf (D.nonzero i)
  by_contra hn
  letI := (D.irreducible i).1
  obtain ⟨x,hx⟩ := exists_ne (0 : (D.part i).H)
  have hh := D.orthogonal i j hn x (e x)
  have ha : c • D.incl i x = D.incl j (e x) := DFunLike.congr_fun hc x
  have hb : @Inner.inner ℂ _ _ (D.incl j (e x)) (D.incl j (e x)) = 0 := by
    calc
      _ = @Inner.inner ℂ _ _ (c • D.incl i x) (D.incl j (e x)) := congrArg (fun z ↦ @Inner.inner ℂ _ _ z _) ha.symm
      _ = 0 := by rw [inner_smul_left,hh,mul_zero]
  apply hx
  apply e.injective
  apply (D.incl j).injective
  rw [map_zero,map_zero]
  exact inner_self_eq_zero.mp hb

end Pieces
end Rep

end Hilbert

end SplitCenter

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- JrAutoHilbertCenter
section


/-! # Continuous intertwiners with a fixed unitary central character -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal

namespace SplitCenter

namespace Hilbert
variable {G : Type u} [Group G] [TopologicalSpace G]

variable (V W : Rep (Point K n)) (ω : Idelic K →* ℂˣ)

def actsBy : Prop :=
  ∀ z x, V.action (centreMap K n z) x = (ω z).val • x

/-- Continuous equivariant maps into the fixed-central-character space. -/
def withCenter : Submodule ℂ (V.H →L[ℂ] W.H) where
  carrier := {f | f ∈ V.maps W ∧ ∀ z x, W.action (centreMap K n z) (f x) = (ω z).val • f x}
  zero_mem' := ⟨Submodule.zero_mem _,fun _ _ ↦ by simp⟩
  add_mem' := by
    rintro a b ⟨ha,ha'⟩ ⟨hb,hb'⟩
    refine ⟨Submodule.add_mem _ ha hb,fun z x ↦ ?_⟩
    rw [ContinuousLinearMap.add_apply,map_add,ha',hb',smul_add]
  smul_mem' := by
    rintro c a ⟨ha,ha'⟩
    refine ⟨Submodule.smul_mem _ c ha,fun z x ↦ ?_⟩
    rw [ContinuousLinearMap.smul_apply,map_smul,ha',smul_comm]

theorem fixed_maps (h : actsBy V ω) : withCenter V W ω = V.maps W := by
  ext f
  refine ⟨fun a ↦ a.1,fun a ↦ ⟨a,fun z x ↦ ?_⟩⟩
  have he : f (V.action (centreMap K n z) x) = W.action (centreMap K n z) (f x) :=
    a _ _
  rw [← he,h,map_smul]

/-- The fixed-central-character version of Shalika's theorem in the
unitary Hilbert space of cusp forms modulo the split component. -/
def shalika (W : Rep (Point K n)) : Prop :=
  ∀ ω : Idelic K →* ℂˣ, Continuous ω →
    (∀ u : Kˣ, ω (SinglePlace.Induction.diagonal K u,diagonalPart u) = 1) →
    (∀ z, ‖(ω z).val‖ = 1) → trivial ω → ∀ V : Rep (Point K n),
    V.irreducible → actsBy V ω → Module.rank ℂ (withCenter V W ω) ≤ 1

end Hilbert

end SplitCenter

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- JrAutoSmoothHilbert
section


/-! # Recovery of the same unitary central character on each Hilbert summand -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal

namespace SplitCenter

namespace Hilbert
variable {G : Type u} [Group G] [TopologicalSpace G]

variable {X : IntegralSpace K n} {V : Rep (Point K n)} {ω : Idelic K →* ℂˣ}

/-- Identification with the compact-finite vectors in a cuspidal
Hilbert summand, using their continuous representatives. -/
structure ContinuousRepresentatives (X : IntegralSpace K n) (V : Rep (Point K n)) where
  split : splitFixed X
  toL2 : X.V →ₛₗ[complexLift.symm.toRingHom] V.H
  dense : DenseRange toL2
  right : ∀ (g : Point K n) (x y : X.V),
    (∀ a, value y.val a = value x.val (a*g)) → toL2 y = V.action g (toL2 x)

namespace ContinuousRepresentatives
variable (H : ContinuousRepresentatives X V)

theorem at_center (h : Central X.V ω) (z : Idelic K) (x : X.V) :
    V.action (centreMap K n z) (H.toL2 x) = (ω z).val • H.toL2 x := by
  have he : H.toL2 (complexLift (ω z).val • x) = V.action (centreMap K n z) (H.toL2 x) := by
    apply H.right
    intro g
    obtain ⟨u,t⟩ := z
    have hx := h.action (fromInfinite t) u x g
    rw [coordinate_back] at hx
    exact hx.symm
  rw [← he,map_smulₛₗ]
  rfl

include H

theorem central (h : Central X.V ω) : actsBy V ω := by
  intro z x
  exact congrFun (H.dense.equalizer (V.action (centreMap K n z)).continuous
    (continuous_const.smul continuous_id) (funext (H.at_center h z))) x

theorem trivial_on_split (h : Central X.V ω) : trivial ω := by
  intro z
  obtain ⟨x,g,hg⟩ := nonzero_value X.minimal
  have he := h.action (fromInfinite (diagonal K z)) 1 x g
  rw [map_one,coordinate_back,H.split] at he
  have h' := mul_right_cancel₀ hg (he.symm.trans (one_mul _).symm)
  apply Units.ext
  apply complexLift.{u}.injective
  rw [Units.val_one,map_one]
  exact h'

theorem unitary (hi : V.irreducible) (h : Central X.V ω) (z : Idelic K) :
    ‖(ω z).val‖ = 1 := by
  letI := hi.1
  obtain ⟨x,hx⟩ := exists_ne (0 : V.H)
  have he := (V.action (centreMap K n z)).norm_map x
  rw [H.central h z x,norm_smul] at he
  exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hx) (he.trans (one_mul _).symm)

end ContinuousRepresentatives

end Hilbert

end SplitCenter

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- JrAutoHilbertRank
section


/-! # Passage to the fixed-character multiplicity and full derived action -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal

namespace SplitCenter

namespace Hilbert
variable {G : Type u} [Group G] [TopologicalSpace G]

theorem ContinuousRepresentatives.rank {X : IntegralSpace K n} {V W : Rep (Point K n)}
    (H : ContinuousRepresentatives X V) (hi : V.irreducible) (S : shalika W) :
    Module.rank ℂ (V.maps W) ≤ 1 := by
  obtain ⟨ω,hω⟩ := X.read.central
  have h : Central X.V ω := hω
  rw [← fixed_maps V W ω (H.central h)]
  exact S ω h.continuous (h.trivial X.read.discrete) (H.unitary hi h) (H.trivial_on_split h)
    V hi (H.central h)

theorem full_equivariant {X Y : IntegralSpace K n} {e : X.V ≃ₗ[Coefficient.{u}] Y.V}
    (h : Commutes X Y e) : lieIntertwines X Y e := by
  let T := Y.V.subtype.comp e.toLinearMap
  have ht : CuspMap X T := by
    refine ⟨fun x ↦ Y.left _ (e x).prop,fun x ↦ Y.regular _ (e x).prop,
      fun x ↦ Y.vanishing _ (e x).prop,fun g x ↦ congrArg Subtype.val (h.finite g x),
      fun k x ↦ congrArg Subtype.val (h.compact k x),?_⟩
    intro r x
    change Derivative r (e x).val (e (X.minimal.direction r x)).val
    rw [h.derived]
    exact (Y.minimal.derive r (e x)).choose_spec
  obtain ⟨ω,hx⟩ := X.read.central
  have hy := map_central (X:=X) ht (ω:=ω) hx
  unfold T at hy
  rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,Submodule.range_subtype] at hy
  exact full_lie h hx hy

end Hilbert

end SplitCenter

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end



end


-- JrAutoOneParameter
section


/-! # Determinant roots on one-parameter subgroups of the full group -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal

namespace OneParameter

/-- A continuous one-parameter subgroup in the full archimedean group
with differentiable entries at zero. -/
structure Line (K : Type u) [Field K] [NumberField K] (n : ℕ) where
  path : ℝ → Factor K n
  cont : Continuous path
  start : path 0 = 1
  add : ∀ s t, path (s+t) = path s * path t
  forward : SmoothEntry path

namespace Line
variable (P : Line K n)

theorem negate (t : ℝ) : P.path (-t) = (P.path t)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← P.add,neg_add_cancel,P.start]

theorem multiples (t : ℝ) (k : ℕ) : P.path (k * t) = (P.path t) ^ k := by
  induction k with
  | zero => rw [Nat.cast_zero,zero_mul,P.start,pow_zero]
  | succ k ih => rw [Nat.cast_succ,add_mul,one_mul,P.add,ih,pow_succ]

def root : ScalarLine K where
  path t := GeneralLinearGroup.det (P.path (t / n))
  cont := FormTests.gl_det.comp (P.cont.comp (continuous_id.div_const _))
  start := by rw [zero_div,P.start,map_one]
  add s t := by rw [add_div,P.add,map_mul]

theorem root_power (hn : 0 < n) (t : ℝ) :
    P.root.path t ^ n = GeneralLinearGroup.det (P.path t) := by
  change GeneralLinearGroup.det (P.path (t/n)) ^ n = _
  rw [← map_pow,← P.multiples,mul_div_cancel₀ _ (by exact_mod_cast hn.ne')]

end Line

end OneParameter

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- JrAutoOneParameterEntries
section


/-! # Entrywise derivatives after subtracting the scalar component -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal

namespace OneParameter

theorem scalar_entry (a : ScalarLine K) (s : Emb K) :
    Differentiable ℝ (fun t ↦ (a.path t).val.val s) := by
  apply SmoothTest.character
  · exact (continuous_apply s).comp (continuous_subtype_val.comp
      (Units.continuous_val.comp a.cont))
  · rw [a.start]
    rfl
  intro x y
  rw [a.add]
  rfl

theorem mul_entry (M : Factor K n) (z : (realRing K)ˣ) (s : Emb K) (i j : Ix.{u} n) :
    ((M * Adelic.scalar n z).val i j).val s = (M.val i j).val s * z.val.val s := by
  change ((M.val * Matrix.scalar (Ix.{u} n) z.val) i j).val s = _
  rw [Matrix.scalar_apply,Matrix.mul_diagonal]
  rfl

theorem backwards {f : ℝ → Factor K n} (h : SmoothEntry f)
    (hi : ∀ t, f (-t) = (f t)⁻¹) : SmoothEntry (fun t ↦ (f t)⁻¹) := by
  intro s i j
  simp only [← hi]
  apply DifferentiableAt.comp (g:=fun t ↦ ((f t).val i j).val s) (f:=fun t : ℝ ↦ -t) 0
  · rw [neg_zero]
    exact h s i j
  exact differentiableAt_id.neg

namespace Line
variable (P : Line K n)

def adjusted (t : ℝ) := P.path t * Adelic.scalar n (P.root.path (-t))

theorem adjusted_forward : SmoothEntry P.adjusted := by
  intro s i j
  simp only [adjusted,mul_entry]
  exact (P.forward s i j).mul (((scalar_entry P.root s).comp differentiable_id.neg) 0)

theorem adjusted_backward : SmoothEntry (fun t ↦ (P.adjusted t)⁻¹) := by
  apply backwards P.adjusted_forward
  intro t
  have h : P.root.path t = (P.root.path (-t))⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← P.root.add,add_neg_cancel,P.root.start]
  rw [adjusted,adjusted,_root_.mul_inv_rev,P.negate,neg_neg]
  rw [h,← map_inv,Adelic.scalar_central]

end Line

end OneParameter

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end



end
