import CoreBatch19166


-- JrAutoHilbertDistinct
section


/-! # Multiplicity one on the smaller quotient from the full central quotient -/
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

namespace Quotients
variable {A B : Subgroup (Idelic K)} {ω : Idelic K →* ℂˣ}

theorem Decompositions.distinct (C : Decompositions K n) (M : badulescuRenard K n) :
    C.D.distinct := by
  intro i j hij
  have he := C.equivalent i j hij
  obtain ⟨ω,hω⟩ := (C.D.X i).read.central
  obtain ⟨χ,hχ⟩ := (C.D.X j).read.central
  have heq := same_center (C.H.irreducible i) he ((C.vectors i).central hω)
    ((C.vectors j).central hχ)
  subst χ
  have h := grossencharacter (C.vectors i) (C.H.irreducible i) hω
  obtain ⟨W,F,hF,hm⟩ := M ω h (C.μ.push le_top)
  exact C.H.unique_through (C.P.graph F) i j (C.domain i hω hF h.unitary)
    (C.domain j hχ hF h.unitary) hm he

end Quotients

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


-- JrAutoHilbertInputs
section


/-! # Fixed-central-character multiplicity and the matrix criterion -/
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

open SplitCenter.Hilbert.Quotients

/-- The direct-sum decompositions and fixed-character multiplicity on
their respective homogeneous spaces. All assertions relating them are
derived from projection of the measures. -/
structure HilbertInputs.{a} : Prop where
  decomposition : ∀ {F : Type a} [Field F] [NumberField F] {r : ℕ}, 1 < r →
    Nonempty (Decompositions F r)
  regular : ∀ {F : Type a} [Field F] [NumberField F] {r : ℕ}, 1 < r →
    badulescuRenard F r

theorem HilbertInputs.onQuotient (S : HilbertInputs.{u}) : SplitCenter.multiplicity.{u} := by
  intro F _ _ r hr X Y hx hy e he
  obtain ⟨C⟩ := S.decomposition (F:=F) hr
  have h := C.distinct (S.regular hr)
  exact congrArg IntegralSpace.V (C.D.unique_space h hx hy ⟨e,he⟩)

theorem HilbertInputs.shalika (S : HilbertInputs.{u}) {A : InfinityData.{u}}
    (U : A.characters.SpectrumLaws) : Shalika.{u} :=
  SplitCenter.multiplicity.shalika (HilbertInputs.onQuotient S)
    U.arithmetic.proper.simple.scalar.spectral.laws.full.full.full.full.unitary

theorem HilbertInputs.matrices (S : HilbertInputs.{u}) {A : InfinityData.{u}}
    (U : A.characters.SpectrumLaws) (js : JacquetShalika.{u}) : MatrixIndependence.{u} :=
  Shalika.matrices (HilbertInputs.shalika S U) U js

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end




end


-- JrAutoRealReciprocity
section


/-! # The full real Weil group and the sign of the odd component -/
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

open Duality
namespace FullWeil
variable {r : Bool}
local notation "barC" => LocalType.Logarithm.bar

def parity : RealWeil → Bool
| .even _ => false
| .odd _ => true

theorem parity_mul (x y : RealWeil) : parity (x*y) = xor (parity x) (parity y) := by
  cases x <;> cases y <;> rfl

def negative : torus true := ⟨-1,fun _ ↦ RealWeil.minus⟩

theorem negative_square : negative * negative = 1 :=
  Subtype.ext (show (-1 : ℂˣ) * (-1) = 1 by simp)

theorem reduce_bar (z : ℂˣ) : reduceWeil true (barC z) = reduceWeil true z := by
  apply Subtype.ext
  change barC z * barC (barC z) = z * barC z
  rw [twice_bar,mul_comm]

theorem reduce_minus : reduceWeil true (-1) = 1 := by
  apply Subtype.ext
  change (-1 : ℂˣ) * barC (-1) = 1
  rw [RealWeil.minus]
  exact congrArg Subtype.val negative_square

def abel : RealWeil → torus true
| .even z => reduceWeil true z
| .odd z => reduceWeil true z * negative

def reciprocity : RealWeil →* torus true where
  toFun := abel
  map_one' := map_one (reduceWeil true)
  map_mul' x y := by
    change abel (RealWeil.product x y) = _
    cases x <;> cases y <;>
      simp only [RealWeil.product,abel,map_mul,reduce_bar,reduce_minus,mul_one]
    · exact mul_assoc _ _ _
    · exact mul_right_comm _ _ _
    rw [mul_mul_mul_comm,negative_square,mul_one]

theorem real_sign : reciprocity RealWeil.j = negative := by
  change reduceWeil true 1 * negative = negative
  rw [map_one,one_mul]

theorem real_norm (z : ℂˣ) : (reciprocity (RealWeil.includeComplex z)).val = z * barC z := rfl

end FullWeil

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end



end


-- JrAutoRealSigns
section


/-! # The two real components and surjectivity of real reciprocity -/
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

open Duality
namespace FullWeil
variable {r : Bool}
local notation "barC" => LocalType.Logarithm.bar

theorem positive_image (z : ℂˣ) :
    0 < ((reciprocity (.even z)).val.val).re := by
  change 0 < (z.val * conj z.val).re
  rw [Complex.mul_conj,Complex.ofReal_re]
  exact Complex.normSq_pos.mpr z.ne_zero

theorem negative_image (z : ℂˣ) :
    ((reciprocity (.odd z)).val.val).re < 0 := by
  change ((z.val * conj z.val) * (-1)).re < 0
  rw [mul_neg_one,Complex.neg_re,neg_lt_zero]
  exact positive_image z

theorem square_root (t : ℝ) (h : 0 < t) :
    ∃ z : ℂˣ, (reciprocity (.even z)).val.val = (t : ℂ) := by
  refine ⟨Units.mk0 (Real.sqrt t : ℂ)
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h).ne'),?_⟩
  change (Real.sqrt t : ℂ) * conj (Real.sqrt t : ℂ) = (t : ℂ)
  rw [Complex.conj_ofReal,← Complex.ofReal_mul,Real.mul_self_sqrt h.le]

theorem onto : Function.Surjective reciprocity := by
  intro z
  obtain ⟨t,ht⟩ := Complex.conj_eq_iff_real.mp
    (show conj z.val.val = z.val.val from congrArg Units.val (z.property rfl))
  have h : t ≠ 0 := by
    intro he
    exact z.val.ne_zero (ht.trans (by rw [he,Complex.ofReal_zero]))
  rcases lt_or_gt_of_ne h with h|h
  · obtain ⟨u,hu⟩ := square_root (-t) (neg_pos.mpr h)
    refine ⟨.odd u,Subtype.ext (Units.ext ?_)⟩
    change (reciprocity (.even u)).val.val * (-1) = z.val.val
    rw [hu,ht,Complex.ofReal_neg,neg_mul_neg,mul_one]
  obtain ⟨u,hu⟩ := square_root t h
  exact ⟨.even u,Subtype.ext (Units.ext (hu.trans ht.symm))⟩

end FullWeil

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end




end


-- JrAutoRealAbelianization
section


/-! # Abelianization of the full real Weil group -/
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

open Duality
namespace FullWeil
variable {r : Bool}
local notation "barC" => LocalType.Logarithm.bar

open RealWeil

theorem hilbert90 (z : ℂˣ) (hz : reciprocity (.even z) = 1) :
    ∃ u : ℂˣ, z * barC u = u := by
  by_cases hn : z.val = -1
  · refine ⟨Units.mk0 Complex.I Complex.I_ne_zero,Units.ext ?_⟩
    change z.val * conj Complex.I = Complex.I
    rw [hn,Complex.conj_I,neg_mul_neg,one_mul]
  have hp : z.val + 1 ≠ 0 := fun he ↦ hn (eq_neg_of_add_eq_zero_left he)
  refine ⟨Units.mk0 (z.val + 1) hp,Units.ext ?_⟩
  change z.val * conj (z.val + 1) = z.val + 1
  have hh : z.val * conj z.val = 1 := congrArg (fun t ↦ t.val.val) hz
  rw [map_add,map_one,mul_add,hh,mul_one,add_comm]

theorem commutator_formula (u : ℂˣ) :
    ⁅includeComplex u, j⁆ = includeComplex (u * (barC u)⁻¹) := by
  rw [commutatorElement_def,mul_assoc (includeComplex u) j,← map_inv includeComplex,conjugates,
    map_inv,← mul_assoc (includeComplex u),← map_mul,mul_inv_cancel_right]

theorem kernel : reciprocity.ker = commutator RealWeil := by
  apply le_antisymm _ (Abelianization.commutator_subset_ker reciprocity)
  intro w hw
  have h : reciprocity w = 1 := hw
  cases w with
  | even z =>
    obtain ⟨u,hu⟩ := hilbert90 z h
    have ht := Subgroup.commutator_mem_commutator (Subgroup.mem_top (includeComplex u))
      (Subgroup.mem_top j)
    rw [commutator_formula,mul_inv_eq_iff_eq_mul.mpr hu.symm] at ht
    exact ht
  | odd z =>
    have hp := negative_image z
    rw [h] at hp
    exact (not_lt.mpr (show 0 ≤ (1 : ℂ).re by simp) hp).elim

end FullWeil

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- JrAutoFullParameter
section


/-! # Full archimedean parameters and the odd coset in the chosen basis -/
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

open Duality
namespace FullWeil
variable {r : Bool}
local notation "barC" => LocalType.Logarithm.bar

def diagonalizable (g : GL (Fin n) ℂ) : Prop :=
  ∃ (M : GL (Fin n) ℂ) (d : Fin n → ℂˣ), M * g = FormTests.Pivot.diag d * M

/-- A full GL parameter. At a real place it includes the odd coset.
The common restriction to the complex Weil group is explicit. -/
structure Data (r : Bool) (n : ℕ) where
  base : ArchParameter n
  extension : r = true → RealWeil →* Module.End ℂ (Columns n)
  restrict : ∀ hr : r = true, (extension hr).comp RealWeil.includeComplex = base.act
  semisimple : ∀ z, diagonalizable (matrix base z)

namespace Data
variable (P : Data r n)

def real (hr : r = true) : RealWeil →* GL (Fin n) ℂ where
  toFun w := ⟨LinearMap.toMatrix P.base.b P.base.b (P.extension hr w),
    LinearMap.toMatrix P.base.b P.base.b (P.extension hr w⁻¹),
    by rw [← LinearMap.toMatrix_mul,← map_mul,mul_inv_cancel,map_one,LinearMap.toMatrix_one],
    by rw [← LinearMap.toMatrix_mul,← map_mul,inv_mul_cancel,map_one,LinearMap.toMatrix_one]⟩
  map_one' := by
    apply Units.ext
    change LinearMap.toMatrix P.base.b P.base.b (P.extension hr 1) = 1
    rw [map_one,LinearMap.toMatrix_one]
  map_mul' x y := by
    apply Units.ext
    change LinearMap.toMatrix P.base.b P.base.b (P.extension hr (x*y)) = _ * _
    rw [map_mul,LinearMap.toMatrix_mul]

theorem restrict_real (hr : r = true) (z : ℂˣ) :
    P.real hr (.even z) = matrix P.base z := by
  apply Units.ext
  change LinearMap.toMatrix P.base.b P.base.b
    ((P.extension hr).comp RealWeil.includeComplex z) = P.base.matrix z
  rw [P.restrict]
  rfl

end Data

end FullWeil

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- JrAutoFullContinuity
section


/-! # Continuity on both components of a full archimedean parameter -/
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

open Duality
namespace FullWeil
variable {r : Bool}
local notation "barC" => LocalType.Logarithm.bar

theorem matrix_continuous (P : ArchParameter n) : Continuous (matrix P) := by
  have h : Continuous P.matrix := by
    apply continuous_matrix
    intro i j
    simp only [ArchParameter.matrix,LinearMap.toMatrix_apply]
    exact P.continuous (P.b j) (P.b.coord i)
  exact Units.continuous_iff.mpr ⟨h,h.comp continuous_inv⟩

theorem weil_continuous (r : Bool) : Continuous (reduceWeil r) := by
  apply Continuous.subtype_mk
  cases r
  · exact continuous_id
  exact continuous_id.mul continuous_bar

theorem pair_continuous (P : ArchParameter n)
    {χ : torus r →* ℂˣ} (hχ : Continuous χ) :
    Continuous (localProduct P χ) :=
  (matrix_continuous P).prodMk (hχ.comp (weil_continuous r))

theorem odd_continuous {φ : RealWeil → LPair n}
    (hm : ∀ x y, φ (x*y) = lmul (φ x) (φ y))
    (hp : ∀ w, (φ w).2 = parity w)
    (he : Continuous (fun z ↦ (φ (.even z)).1)) :
    Continuous (fun z ↦ (φ (.odd z)).1) := by
  have ho (z : ℂˣ) : (φ (.odd z)).1 = (φ (.even z)).1 * (φ RealWeil.j).1 := by
    have h : RealWeil.odd z = RealWeil.even z * RealWeil.j :=
      congrArg RealWeil.odd (mul_one z).symm
    rw [h,hm,lmul,hp]
    rfl
  simp only [ho]
  exact he.mul continuous_const

end FullWeil

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end



end


-- JrAutoFullWeilProduct
section


/-! # The full Weil parameter of a general linear factor and a torus -/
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

open Duality
namespace FullWeil
variable {r : Bool}
local notation "barC" => LocalType.Logarithm.bar

/-- For a split real group use the diagonal copy inside the two
factors, with trivial Galois action. For restriction of scalars the
nontrivial coset acts by exchange. -/
def diagonal (φ : RealWeil →* Dual n) (w : RealWeil) : LPair n :=
  ((φ w,φ w),parity w)

theorem diagonal_mul (φ : RealWeil →* Dual n) (x y : RealWeil) :
    diagonal φ (x*y) = lmul (diagonal φ x) (diagonal φ y) := by
  simp only [diagonal,lmul,flipBy,map_mul,parity_mul,Prod.swap_prod_mk,ite_self]
  rfl

namespace Data
variable (P : Data r n) (χ : torus r →* ℂˣ)

def full : {r : Bool} → Data r n → (torus r →* ℂˣ) → RealWeil → LPair n
| true, D, η => diagonal ((D.real rfl).prod (η.comp reciprocity))
| false, D, η => induced (localProduct D.base η)

theorem full_mul (x y : RealWeil) : P.full χ (x*y) = lmul (P.full χ x) (P.full χ y) := by
  cases r
  · exact induced_mul _ x y
  exact diagonal_mul _ x y

theorem full_parity (w : RealWeil) : (P.full χ w).2 = parity w := by
  cases r <;> cases w <;> rfl

theorem full_even (z : ℂˣ) : P.full χ (.even z) =
    ((localProduct P.base χ z,localProduct P.base χ (if r then z else barC z)),false) := by
  cases r
  · rfl
  simp only [full,diagonal,MonoidHom.prod_apply,P.restrict_real]
  rfl

theorem full_odd (hr : r = true) :
    (P.full χ RealWeil.j).1.1.2 = χ ⟨-1,fun _ ↦ RealWeil.minus⟩ := by
  subst r
  change χ (reciprocity RealWeil.j) = χ negative
  rw [real_sign]

end Data

end FullWeil

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end



end


-- JrAutoFullAdmissible
section


/-! # Admissibility for the split group and the restriction of scalars -/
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

open Duality
namespace FullWeil
variable {r : Bool}
local notation "barC" => LocalType.Logarithm.bar

/-- Admissibility in these quasi-split cases, written on the two
components of the real Weil group. -/
structure Admissible (r : Bool) (φ : RealWeil → LPair n) : Prop where
  one : φ 1 = ((1,1),false)
  mul : ∀ x y, φ (x*y) = lmul (φ x) (φ y)
  projection : ∀ w, (φ w).2 = parity w
  split : r = true → ∀ w, (φ w).1.1 = (φ w).1.2
  continuousEven : Continuous (fun z ↦ (φ (.even z)).1)
  continuousOdd : Continuous (fun z ↦ (φ (.odd z)).1)
  semisimple : ∀ z, diagonalizable (φ (.even z)).1.1.1 ∧
    diagonalizable (φ (.even z)).1.2.1

namespace Data
variable (P : Data r n) {χ : torus r →* ℂˣ}

theorem continuous_even (hχ : Continuous χ) :
    Continuous (fun z ↦ (P.full χ (.even z)).1) := by
  simp only [P.full_even]
  apply (pair_continuous _ hχ).prodMk
  cases r
  · exact (pair_continuous _ hχ).comp continuous_bar
  exact pair_continuous _ hχ

theorem admissible (hχ : Continuous χ) : Admissible r (P.full χ) where
  one := by
    change P.full χ (.even 1) = _
    rw [P.full_even,map_one,map_one,ite_self,map_one]
  mul := P.full_mul χ
  projection := P.full_parity χ
  split hr := by subst r; exact fun _ ↦ rfl
  continuousEven := P.continuous_even hχ
  continuousOdd := odd_continuous (P.full_mul χ) (P.full_parity χ) (P.continuous_even hχ)
  semisimple z := by
    rw [P.full_even]
    exact ⟨P.semisimple _,P.semisimple _⟩

end Data

end FullWeil

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- JrAutoFullConjugacy
section


/-! # Conjugacy of full L-parameters descends to the chosen complex factor -/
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

open Duality
namespace FullWeil
variable {r : Bool}
local notation "barC" => LocalType.Logarithm.bar

/-- Conjugacy by the connected dual group. The restriction of scalars
has two independent conjugating factors. -/
def equivalent (r : Bool) (φ ψ : RealWeil → LPair n) : Prop :=
  ∃ M : Dual n × Dual n, (r = true → M.1 = M.2) ∧
    ∀ w, lmul (M,false) (φ w) = lmul (ψ w) (M,false)

theorem equivalent.refl {φ : RealWeil → LPair n} : equivalent r φ φ := by
  refine ⟨(1,1),fun _ ↦ rfl,fun w ↦ ?_⟩
  simp [lmul,flipBy]

theorem transpose_even (P : Data r n) (χ : torus r →* ℂˣ) (d : Operation) (b : Bool)
    (z : ℂˣ) : (actionOnDual d b (P.full χ (.even z))).1.1 =
      dualProjection r d b (localProduct P.base χ) z := by
  rw [P.full_even]
  cases r <;> cases b <;> rfl

theorem equivalent.restrict {P Q : Data r n} {χ η : torus r →* ℂˣ}
    {d : Operation} {b : Bool}
    (h : equivalent r (actionOnDual d b ∘ P.full χ) (Q.full η)) :
    Duality.equivalent (dualProjection r d b (localProduct P.base χ)) (localProduct Q.base η) := by
  obtain ⟨M,_,hM⟩ := h
  refine ⟨M.1,fun z ↦ ?_⟩
  have e := congrArg (fun t : LPair n ↦ t.1.1) (hM (.even z))
  change M.1 * (actionOnDual d b (P.full χ (.even z))).1.1 =
    (Q.full η (.even z)).1.1 * (flipBy (Q.full η (.even z)).2 M).1 at e
  rw [transpose_even,Q.full_even] at e
  exact e

end FullWeil

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- JrAutoFullTable
section


/-! # Restriction of the full GL correspondence -/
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

open Duality
namespace FullWeil
variable {r : Bool}
local notation "barC" => LocalType.Logarithm.bar


open HC

/-- Isomorphism of the GL parameters over the local Weil group. -/
def isomorphic (P Q : Data r n) : Prop :=
  ∃ M : GL (Fin n) ℂ,
    (∀ hr : r = true, ∀ w, M * P.real hr w = Q.real hr w * M) ∧
    (r = false → ∀ z, M * matrix P.base z = matrix Q.base z * M)

theorem isomorphic.restrict {P Q : Data r n} (h : isomorphic P Q) :
    ∃ M : GL (Fin n) ℂ, ∀ z, M * matrix P.base z = matrix Q.base z * M := by
  obtain ⟨M,h,k⟩ := h
  refine ⟨M,?_⟩
  cases r
  · exact k rfl
  intro z
  rw [← P.restrict_real rfl,← Q.restrict_real rfl]
  exact h rfl _

structure Table.{a} (r : Bool) (n : ℕ) where
  gl : ∀ {V : Type a} [AddCommGroup V] [Module Coefficient.{a} V],
    GLAction.{a} r n V → Data r n → Prop
  simple : ∀ {V : Type a} [AddCommGroup V] [Module Coefficient.{a} V]
    (D : GLAction.{a} r n V) (P : Data r n), gl D P → simpleGL D
  unique : ∀ {V W : Type a} [AddCommGroup V] [Module Coefficient.{a} V]
    [AddCommGroup W] [Module Coefficient.{a} W]
    (D : GLAction.{a} r n V) (E : GLAction.{a} r n W) (P Q : Data r n),
    gl D P → gl E Q → relatedGL D E → isomorphic P Q

namespace Table
variable (B : Table.{u} r n)

def restricted : HC.Table.{u} r n where
  gl D P := ∃ Q : Data r n, B.gl D Q ∧ Q.base = P
  simple := by
    rintro _ _ _ D _ ⟨Q,hQ,rfl⟩
    exact B.simple D Q hQ
  real := by
    rintro _ _ _ D _ ⟨Q,_,rfl⟩ e
    exact ⟨Q.extension e,Q.restrict e⟩
  unique := by
    rintro _ _ _ _ _ _ D E _ _ ⟨P,hP,rfl⟩ ⟨Q,hQ,rfl⟩ he
    exact (B.unique D E P Q hP hQ he).restrict

end Table

end FullWeil

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end



end


-- JrAutoFullPackets
section


/-! # The pullback of a full packet and its restriction -/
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

open Duality
namespace FullWeil
variable {r : Bool}
local notation "barC" => LocalType.Logarithm.bar


open HC

namespace Table
variable (B : Table.{u} r n)

/-- A packet for the product, defined using the two factor
correspondences and equivalence of full L-parameters. -/
def packet {V : Type u} [AddCommGroup V] [Module Coefficient.{u} V]
    (D : Operators.{u} r n V) (φ : RealWeil → LPair n) : Prop :=
  ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module Coefficient.{u} W)
    (E : GLAction.{u} r n W) (P : Data r n) (χ : torus r →* ℂˣ),
      B.gl E P ∧ Continuous χ ∧ related D (outer E χ) ∧
        FullWeil.equivalent r φ (P.full χ)

/-- Adams and Vogan, Lemma 6.18, in its forward direction. The input
is an admissible homomorphism on all of the real Weil group. -/
def natural : Prop :=
  ∀ (a : Operation) (b : Bool), (a ≠ .fixed ∨ b = true) → (b = true → r = false) →
    Pinned.{u} n a (Duality.transpose a) b →
      ∀ (φ : RealWeil → LPair n), Admissible r φ →
      ∀ {V : Type u} [AddCommGroup V] [Module Coefficient.{u} V]
        (D : Operators.{u} r n V), B.packet D φ →
          B.packet (D ∘ Test.move a b) (actionOnDual (Duality.transpose a) b ∘ φ)

theorem automorphism (h : B.natural) : B.restricted.automorphism := by
  rintro a b ha hb hp V _ _ D _ ⟨P,hP,rfl⟩ χ hχ
  have hm : B.packet (outer D χ) (P.full χ) :=
    ⟨V,_,_,D,P,χ,hP,hχ,related.refl _,FullWeil.equivalent.refl⟩
  obtain ⟨W,_,_,E,Q,η,hQ,hη,hr,hq⟩ :=
    h a b ha hb hp (P.full χ) (P.admissible hχ) (outer D χ) hm
  exact ⟨W,_,_,E,Q.base,η,⟨Q,hQ,rfl⟩,hη,hr,hq.restrict⟩

end Table

end FullWeil

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- JrAutoFullCorrespondence
section


/-! # Deriving the archimedean spectrum from the full Weil-group correspondence -/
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

open Duality

/-- The actual local table over the real or complex Weil group, the
full packet law under each of the required pinned involutions, and
the infinite factors of the algebraic restricted tensor product. -/
def FullCorrespondence (A : InfinityData.{u}) : Prop :=
  ∀ {r : ℕ} (hn : 1 < r), ∃ B : ∀ t : Bool, FullWeil.Table.{u} t r,
    (∀ t, (B t).natural) ∧
    ∀ {F : Type u} [Field F] [NumberField F] (X : IntegralSpace F r)
      (hx : OnUnitarySpectrum X.read), X.read.Smooth → X.read.UniformBounds →
      X.read.commonIdeal → CompactFamily.finiteAtType X.read → ∀ v : InfinitePlace F,
        ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module Coefficient.{u} V)
          (D : HC.GLAction.{u} (atReal (base v)) r V) (P : FullWeil.Data (atReal (base v)) r),
          HC.split X (base v) D ∧ (B (atReal (base v))).gl D P ∧ P.base = A.component hn X hx v

namespace FullCorrespondence
variable {A : InfinityData.{u}}

theorem restricted (H : FullCorrespondence A) : RealCorrespondence A := by
  intro r hn
  obtain ⟨B,hB,h⟩ := H hn
  refine ⟨fun t ↦ (B t).restricted,fun t ↦ (B t).automorphism (hB t),?_⟩
  intro F _ _ X hx hs hb hi hK v
  obtain ⟨V,_,_,D,P,hd,hp,he⟩ := h X hx hs hb hi hK v
  exact ⟨V,_,_,D,hd,P,hp,he⟩

theorem archimedean (H : FullCorrespondence A) : Archimedean A :=
  RealCorrespondence.archimedean (restricted H)

theorem spectrum (H : FullCorrespondence A) (G : Admissibility.{u}) :
    A.characters.SpectrumLaws := Archimedean.spectrum (archimedean H) G

end FullCorrespondence

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end




end


-- JrAutoLLCAtInfinity
section


/-! # Selecting the infinite parameters from a local classification -/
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

open Duality


/-- Archimedean part of the algebraic restricted tensor decomposition
on compact-finite vectors. No Weil parameter occurs in this assertion. -/
def ArchTensor.{a} : Prop :=
  ∀ {m : ℕ}, 1 < m → ∀ {F : Type a} [Field F] [NumberField F]
    (X : IntegralSpace F m), OnUnitarySpectrum X.read → X.read.Smooth →
    X.read.UniformBounds → X.read.commonIdeal → CompactFamily.finiteAtType X.read →
    ∀ v : InfinitePlace F, ∃ (V : Type a) (_ : AddCommGroup V)
      (_ : Module Coefficient.{a} V) (D : HC.GLAction.{a} (atReal (base v)) m V),
        HC.split X (base v) D ∧ HC.simpleGL D

namespace HC

/-- A local action realized on a Harish-Chandra factor. Occurrence
restricts the domain of the local classification. Arbitrary tuples
of endomorphisms are not representations. -/
def realized {t : Bool} {V : Type u} [AddCommGroup V] [Module Coefficient.{u} V]
    (D : GLAction.{u} t n V) : Prop :=
  ∃ (F : Type u) (_ : Field F) (_ : NumberField F) (X : IntegralSpace F n)
    (_ : OnUnitarySpectrum X.read) (v : InfinitePlace F) (e : atReal (base v) = t),
      split X (base v) (e.symm ▸ D)

end HC

/-- Local Langlands and the action on packets at a given signature.
The table and the existential quantifier for a parameter are local.
There is no simultaneous prescription for automorphic representations. -/
structure ArchClassification.{a} where
  table : ∀ {m : ℕ}, 1 < m → ∀ t : Bool, FullWeil.Table.{a} t m
  classify : ∀ {m : ℕ} (hm : 1 < m) {t : Bool} {V : Type a}
    [AddCommGroup V] [Module Coefficient.{a} V] (D : HC.GLAction.{a} t m V),
      HC.simpleGL D → HC.realized D → ∃ P, (table hm t).gl D P
  natural : ∀ {m : ℕ} (hm : 1 < m) (t : Bool), (table hm t).natural

namespace ArchClassification
variable (C : ArchClassification.{u})

/-- The local parameter may be realized by any copy of the infinite factor. -/
def hasParameter (hn : 1 < n) (X : IntegralSpace K n) (v : InfinitePlace K)
    (P : FullWeil.Data (atReal (base v)) n) : Prop :=
  ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module Coefficient.{u} V)
    (D : HC.GLAction.{u} (atReal (base v)) n V),
      HC.split X (base v) D ∧ (C.table hn (atReal (base v))).gl D P

theorem exists_local (T : ArchTensor.{u}) (G : Admissibility.{u}) (hn : 1 < n)
    (X : IntegralSpace K n) (hx : OnUnitarySpectrum X.read) (v : InfinitePlace K) :
    ∃ P, C.hasParameter hn X v P := by
  obtain ⟨ω,h,hu⟩ := hx
  have hs := X.read.smooth_of_central h
  have hg := X.read.bounded_of_unitary h hu
  have hi := X.read.infinitesimal_common X.read.infinitesimal
  obtain ⟨V,_,_,D,hd,hsimple⟩ :=
    T hn X ⟨ω,h,hu⟩ hs hg hi (GrobnerZunar.types G.grobnerZunar X.read hn hs hg hi) v
  obtain ⟨P,hP⟩ := C.classify hn D hsimple ⟨K,_,_,X,⟨ω,h,hu⟩,v,rfl,hd⟩
  exact ⟨P,V,_,_,D,hd,hP⟩

def localParameter (T : ArchTensor.{u}) (G : Admissibility.{u}) (hn : 1 < n)
    (X : IntegralSpace K n) (hx : OnUnitarySpectrum X.read) (v : InfinitePlace K) :
    FullWeil.Data (atReal (base v)) n :=
  (C.exists_local T G hn X hx v).choose

theorem match_local (T : ArchTensor.{u}) (G : Admissibility.{u}) (hn : 1 < n)
    (X : IntegralSpace K n) (hx : OnUnitarySpectrum X.read) (v : InfinitePlace K) :
    C.hasParameter hn X v (C.localParameter T G hn X hx v) :=
  (C.exists_local T G hn X hx v).choose_spec

def data (T : ArchTensor.{u}) (G : Admissibility.{u}) : InfinityData.{u} where
  component hn X hx v := (C.localParameter T G hn X hx v).base

theorem full (T : ArchTensor.{u}) (G : Admissibility.{u}) :
    FullCorrespondence (C.data T G) := by
  intro r hr
  refine ⟨C.table hr,C.natural hr,?_⟩
  intro F _ _ X hx _ _ _ _ v
  obtain ⟨V,_,_,D,hd,hP⟩ := C.match_local T G hr X hx v
  exact ⟨V,_,_,D,C.localParameter T G hr X hx v,hd,hP,rfl⟩

end ArchClassification

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end




end
