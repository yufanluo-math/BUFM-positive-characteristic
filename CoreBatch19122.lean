import CoreBatch19113


-- JrAutoUnramifiedPowers
section


/-! # Real powers and unramified characters of the local field -/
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
open LocalWD.LinearLabels.Simultaneous Constituents StandardModule LocalWeil
open CuspidalData Jacquet.Parabolic
namespace Length
variable {Y : CuspidalData.{u}}
open StringLabel
open Isobaric

open DefiniteCatalogue.Intrinsic.Spherical.FiniteVector
open BUFM.Control.Adeles.CompactPoints BUFM.DefiniteWeight
open LocalWD.SplitPair Control.Adeles
open DefiniteCatalogue LocalIndices LocalIndices.Roster LocalIndices.Roster.CMFactors
open PlaceRing Completions

open LocalLanglands.SmoothDual

variable {v : Place K}

namespace Normalized
open scoped Multiplicative

/-- Unramified character with prescribed value on a uniformizer. -/
def unramified (v : Place K) (z : ℂˣ) : (panel v).Fˣ →* (ULift.{u} ℂ)ˣ where
  toFun x := Units.map (ULift.ringEquiv.symm.toMonoidHom) (z ^ (panelVal v).order x)
  map_one' := by rw [(panelVal v).one,zpow_zero,map_one]
  map_mul' x y := by rw [(panelVal v).mul,_root_.zpow_add,map_mul]

theorem unramified_one (v : Place K) (x : (panel v).Fˣ) : unramified v 1 x = 1 := by
  simp [unramified]

theorem unramified_mul (v : Place K) (z w : ℂˣ) (x : (panel v).Fˣ) :
    unramified v (z*w) x = unramified v z x * unramified v w x := by
  simp [unramified,mul_zpow]

theorem power_half (v : Place K) (k : ℤ) :
    unramified v (normPower v ((k : ℝ) / 2)) = halfPower v (-k) := by
  rw [normPower_half]
  apply MonoidHom.ext
  intro x
  apply Units.ext
  change complexLift.{u} (((sqrtNorm v ^ (-k)) ^ (panelVal v).order x).val) =
    complexLift.{u} ((sqrtNorm v ^ (-k * (panelVal v).order x)).val)
  rw [_root_.zpow_mul]

theorem power_add (v : Place K) (r s : ℝ) :
    normPower v (r+s) = normPower v r * normPower v s := by
  have hv : 0 < (Primes.norm v : ℝ) :=
    by exact_mod_cast (Nat.zero_lt_of_lt (positive_norm v))
  apply Units.ext
  change (((Primes.norm v : ℝ) ^ (-(r+s)) : ℝ) : ℂ) =
    (((Primes.norm v : ℝ) ^ (-r) : ℝ) : ℂ) * (((Primes.norm v : ℝ) ^ (-s) : ℝ) : ℂ)
  rw [neg_add,Real.rpow_add hv,Complex.ofReal_mul]

def normCharacter (v : Place K) : Multiplicative ℝ →* ℂˣ where
  toFun r := normPower v r.toAdd
  map_one' := by simpa using normPower_half v 0
  map_mul' r s := power_add v r.toAdd s.toAdd

end Normalized

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end



end


-- JrAutoUnramifiedTwist
section


/-! # The unramified determinant twist of a smooth irreducible -/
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
open LocalWD.LinearLabels.Simultaneous Constituents StandardModule LocalWeil
open CuspidalData Jacquet.Parabolic
namespace Length
variable {Y : CuspidalData.{u}}
open StringLabel
open Isobaric

open DefiniteCatalogue.Intrinsic.Spherical.FiniteVector
open BUFM.Control.Adeles.CompactPoints BUFM.DefiniteWeight
open LocalWD.SplitPair Control.Adeles
open DefiniteCatalogue LocalIndices LocalIndices.Roster LocalIndices.Roster.CMFactors
open PlaceRing Completions

open LocalLanglands.SmoothDual

variable {v : Place K}

namespace Normalized
open scoped Multiplicative

variable (V : LocalSpace (panel v) (Ix.{u} n)) (z : ℂˣ)
def det (v : Place K) (n : ℕ) (z : ℂˣ) :
    GL (Ix.{u} n) (panel v).F →* (ULift.{u} ℂ)ˣ :=
  (unramified v z).comp GeneralLinearGroup.det

theorem open_kernel (n : ℕ) :
    letI := (placeTopology v).top
    letI := (placeTopology v).ring
    IsOpen ((det v n z).ker : Set (GL (Ix.{u} n) (panel v).F)) := by
  letI := (placeTopology v).top
  letI := (placeTopology v).ring
  have hc : Continuous (GeneralLinearGroup.det :
      GL (Ix.{u} n) (panel v).F → (panel v).Fˣ) := by
    apply Units.continuous_iff.mpr
    have hd : Continuous (fun g : GL (Ix.{u} n) (panel v).F ↦ g.val.det) :=
      Units.continuous_val.matrix_det
    refine ⟨hd,?_⟩
    simp only [← map_inv]
    exact hd.comp continuous_inv
  apply Subgroup.isOpen_of_mem_nhds
  have h₀ := ((placeTopology v).unit_open (panelVal v)).preimage hc
  have h₁ := h₀.mem_nhds (x:=(1 : GL (Ix.{u} n) (panel v).F)) (by
    change (panelVal v).order (GeneralLinearGroup.det 1) = 0
    rw [map_one,(panelVal v).toDiscrete.one])
  apply Filter.mem_of_superset h₁
  intro g hg
  change (panelVal v).order (GeneralLinearGroup.det g) = 0 at hg
  change unramified v z (GeneralLinearGroup.det g) = 1
  simp [unramified,hg]

def action : GL (Ix.{u} n) (panel v).F →* Module.End (ULift.{u} ℂ) V.space where
  toFun g := (det v n z g).val • V.r g
  map_one' := by rw [map_one,Units.val_one,one_smul,map_one]
  map_mul' g h := by
    rw [map_mul,map_mul,Units.val_mul,smul_mul_assoc,mul_smul_comm,smul_smul]

def twist : LocalSpace (panel v) (Ix.{u} n) := ⟨V.space,action V z⟩

theorem simple (h : V.simple) : (twist V z).simple := by
  letI := (placeTopology v).top
  letI := (placeTopology v).ring
  refine ⟨h.nonzero,?_,?_⟩
  · intro x
    obtain ⟨U,hU⟩ := h.smooth x
    let N : OpenSubgroup (GL (Ix.{u} n) (panel v).F) :=
      ⟨(det v n z).ker,open_kernel z n⟩
    refine ⟨U ⊓ N,?_⟩
    intro g hg
    change (det v n z g).val • V.r g x = x
    rw [show det v n z g = 1 from hg.2,Units.val_one,one_smul,hU g hg.1]
  · intro A hA
    apply h.simple
    intro g y hy
    have he := A.smul_mem ((det v n z g)⁻¹).val (hA g y hy)
    change ((det v n z g)⁻¹).val • (det v n z g).val • V.r g y ∈ A at he
    rwa [smul_smul,← Units.val_mul,inv_mul_cancel,Units.val_one,one_smul] at he

end Normalized

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- JrAutoSmoothQuotient
section


/-! # Actual isomorphism classes and determinant twists -/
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
open LocalWD.LinearLabels.Simultaneous Constituents StandardModule LocalWeil
open CuspidalData Jacquet.Parabolic
namespace Length
variable {Y : CuspidalData.{u}}
open StringLabel
open Isobaric

open DefiniteCatalogue.Intrinsic.Spherical.FiniteVector
open BUFM.Control.Adeles.CompactPoints BUFM.DefiniteWeight
open LocalWD.SplitPair Control.Adeles
open DefiniteCatalogue LocalIndices LocalIndices.Roster LocalIndices.Roster.CMFactors
open PlaceRing Completions

open LocalLanglands.SmoothDual

variable {v : Place K}

namespace Normalized
open scoped Multiplicative

abbrev SimpleMod (v : Place K) (n : ℕ) :=
  {V : LocalSpace (panel v) (Ix.{u} n) // V.simple}

def IsomorphismClass (v : Place K) (n : ℕ) :=
  Quot (fun U V : SimpleMod v n ↦ linkedSpaces (v:=v) U.val V.val)

def iso (V : LocalSpace (panel v) (Ix.{u} n)) (h : V.simple) : IsomorphismClass v n :=
  Quot.mk _ (⟨V,h⟩ : SimpleMod v n)

variable (V : LocalSpace (panel v) (Ix.{u} n)) (h : V.simple)

theorem iso_linked {W : LocalSpace (panel v) (Ix.{u} n)} (hw : W.simple)
    (e : linkedSpaces (v:=v) V W) : iso V h = iso W hw :=
  Quot.sound (r:=fun U V : SimpleMod v n ↦ linkedSpaces (v:=v) U.val V.val)
    (a:=⟨V,h⟩) (b:=⟨W,hw⟩) e

theorem unit : iso (twist V 1) (simple V 1 h) = iso V h := by
  apply iso_linked
  refine ⟨LinearEquiv.refl _ _,fun g x ↦ ?_⟩
  change (unramified v 1 (GeneralLinearGroup.det g)).val • V.r g x = V.r g x
  rw [unramified_one,Units.val_one,one_smul]

theorem product (z w : ℂˣ) :
    iso (twist V (z*w)) (simple V (z*w) h) =
      iso (twist (twist V w) z) (simple _ z (simple V w h)) := by
  apply iso_linked
  refine ⟨LinearEquiv.refl _ _,fun g x ↦ ?_⟩
  change (unramified v (z*w) (GeneralLinearGroup.det g)).val • V.r g x =
    (unramified v z (GeneralLinearGroup.det g)).val •
    (unramified v w (GeneralLinearGroup.det g)).val • V.r g x
  rw [unramified_mul,Units.val_mul,smul_smul]

theorem half (k : ℤ) :
    iso (twist V (normPower v ((k : ℝ) / 2))) (simple V _ h) =
      iso (V.shifted (-k)) (shift_simple h (-k)) := by
  apply iso_linked
  refine ⟨LinearEquiv.refl _ _,fun g x ↦ ?_⟩
  change (unramified v (normPower v ((k : ℝ) / 2)) (GeneralLinearGroup.det g)).val • V.r g x =
    (halfPower v (-k) (GeneralLinearGroup.det g)).val • V.r g x
  rw [power_half]

end Normalized

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end



end


-- JrAutoInductionPower
section


/-! # Unramified actions on products generated by smooth irreducibles -/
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
open LocalWD.LinearLabels.Simultaneous Constituents StandardModule LocalWeil
open CuspidalData Jacquet.Parabolic
namespace Length
variable {Y : CuspidalData.{u}}
open StringLabel
open Isobaric

open DefiniteCatalogue.Intrinsic.Spherical.FiniteVector
open BUFM.Control.Adeles.CompactPoints BUFM.DefiniteWeight
open LocalWD.SplitPair Control.Adeles
open DefiniteCatalogue LocalIndices LocalIndices.Roster LocalIndices.Roster.CMFactors
open PlaceRing Completions

open LocalLanglands.SmoothDual

variable {v : Place K}

namespace Normalized
open scoped Multiplicative

/-- Isomorphism classes of nonzero products under normalized
parabolic induction. There is one monoid endomorphism for twisting
an induced representation by each unramified determinant character. -/
structure Products (v : Place K) where
  Rep : Type u
  [monoid : Monoid Rep]
  includeSimple : ∀ {n : ℕ}, 0 < n → IsomorphismClass v n → Rep
  generated : ∀ p : Rep, ∃ s : List Rep, s.prod = p ∧
    ∀ q ∈ s, ∃ n : ℕ, ∃ hn : 0 < n,
      ∃ (V : LocalSpace (panel v) (Ix.{u} n)) (h : V.simple), q = includeSimple hn (iso V h)
  byDet : ℂˣ → (Rep →* Rep)
  onSimple : ∀ (z : ℂˣ) {n : ℕ} (hn : 0 < n)
    (V : LocalSpace (panel v) (Ix.{u} n)) (h : V.simple),
    byDet z (includeSimple hn (iso V h)) = includeSimple hn (iso (twist V z) (simple V z h))

attribute [instance] Products.monoid

namespace Products
variable (P : Products v)

theorem compare (f g : P.Rep →* P.Rep)
    (h : ∀ {r : ℕ} (hr : 0 < r) (V : LocalSpace (panel v) (Ix.{u} r)) (hV : V.simple),
      f (P.includeSimple hr (iso V hV)) = g (P.includeSimple hr (iso V hV))) (p : P.Rep) :
    f p = g p := by
  obtain ⟨s,rfl,hs⟩ := P.generated p
  rw [map_list_prod,map_list_prod]
  apply congrArg List.prod
  apply List.map_congr_left
  intro q hq
  obtain ⟨r,hr,V,hV,rfl⟩ := hs q hq
  exact h hr V hV

theorem byDet_one (p : P.Rep) : P.byDet 1 p = p := by
  apply P.compare (P.byDet 1) (MonoidHom.id _)
  intro r hr V hV
  rw [P.onSimple,unit]
  rfl

theorem byDet_mul (z w : ℂˣ) (p : P.Rep) : P.byDet (z*w) p = P.byDet z (P.byDet w p) := by
  apply P.compare (P.byDet (z*w)) ((P.byDet z).comp (P.byDet w))
  intro r hr V hV
  rw [MonoidHom.comp_apply,P.onSimple,P.onSimple,P.onSimple,product V hV z w]

def action : ℂˣ →* MulAut P.Rep where
  toFun z := {
    toFun := P.byDet z
    invFun := P.byDet z⁻¹
    left_inv p := by rw [← P.byDet_mul,inv_mul_cancel,P.byDet_one]
    right_inv p := by rw [← P.byDet_mul,mul_inv_cancel,P.byDet_one]
    map_mul' := map_mul _ }
  map_one' := by ext p; exact P.byDet_one p
  map_mul' z w := by ext p; exact P.byDet_mul z w p

def power : Multiplicative ℝ →* MulAut P.Rep := P.action.comp (normCharacter v)

theorem half_acts (hn : 0 < n) (V : LocalSpace (panel v) (Ix.{u} n)) (h : V.simple) (k : ℤ) :
    P.power (Multiplicative.ofAdd ((k : ℝ) / 2)) (P.includeSimple hn (iso V h)) =
      P.includeSimple hn (iso (V.shifted (-k)) (shift_simple h (-k))) := by
  change P.byDet (normPower v ((k : ℝ) / 2)) _ = _
  rw [P.onSimple,half V h k]

end Products

end Normalized

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end



end


-- JrAutoLabeledSmooth
section


/-! # Smooth isomorphism classes indexed by their actual Langlands parameters -/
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
open LocalWD.LinearLabels.Simultaneous Constituents StandardModule LocalWeil
open CuspidalData Jacquet.Parabolic
namespace Length
variable {Y : CuspidalData.{u}}
open StringLabel
open Isobaric

open DefiniteCatalogue.Intrinsic.Spherical.FiniteVector
open BUFM.Control.Adeles.CompactPoints BUFM.DefiniteWeight
open LocalWD.SplitPair Control.Adeles
open DefiniteCatalogue LocalIndices LocalIndices.Roster LocalIndices.Roster.CMFactors
open PlaceRing Completions

open LocalLanglands.SmoothDual

variable {v : Place K}

namespace Normalized
open scoped Multiplicative

namespace Products
variable (P : Products v)

def represents (Y : CuspidalData.{u}) (x : IrrepLabel v) (p : P.Rep) : Prop :=
  ∃ n : ℕ, ∃ hn : 0 < n, ∃ V : LocalSpace (panel v) (Ix.{u} n), ∃ h : V.simple,
    letI : Nonempty (Ix.{u} n) := ⟨⟨⟨0,hn⟩⟩⟩
    x = smoothCode Y V h ∧ p = P.includeSimple hn (iso V h)

variable {P}
theorem represents.unique {x : IrrepLabel v} {p q : P.Rep} (h : P.represents Y x p)
    (g : P.represents Y x q) : p = q := by
  obtain ⟨n,hn,V,hV,hx,rfl⟩ := h
  obtain ⟨m,hm,W,hW,hy,rfl⟩ := g
  have he : n = m := by
    obtain ⟨e,_⟩ := equal.mp (hx.symm.trans hy)
    have hq := e.finrank_eq
    simpa [VectorAt,Ix] using hq.symm
  subst m
  letI : Nonempty (Ix.{u} n) := ⟨⟨⟨0,hn⟩⟩⟩
  apply congrArg (P.includeSimple hn)
  apply iso_linked
  exact (Y.correspondence.atPlace v).injective _ _ hV hW
    (LocalSupport.label_of_parameterCode (hx.symm.trans hy))

variable (P)

theorem has_class (Y : CuspidalData.{u}) {x : IrrepLabel v} (h : genuine v x) :
    ∃ p, P.represents Y x p := by
  obtain ⟨n,hn,D,hd,rfl⟩ := h
  letI : Nonempty (Ix.{u} n) := ⟨⟨⟨0,hn⟩⟩⟩
  exact ⟨_,n,hn,_,onFin_simple Y D,(onFin_code Y hd).symm,rfl⟩

def atLabel (Y : CuspidalData.{u}) (x : IrrepLabel v) : P.Rep :=
  if h : genuine v x then (P.has_class Y h).choose else 1

theorem represents_label (Y : CuspidalData.{u}) {x : IrrepLabel v} (h : genuine v x) :
    P.represents Y x (P.atLabel Y x) := by
  rw [atLabel,dif_pos h]
  exact (P.has_class Y h).choose_spec

theorem at_smooth (Y : CuspidalData.{u}) [Nonempty (Ix.{u} n)]
    (V : LocalSpace (panel v) (Ix.{u} n)) (h : V.simple) (hn : 0 < n) :
    P.atLabel Y (smoothCode Y V h) = P.includeSimple hn (iso V h) :=
  (P.represents_label Y (ClassesAt.actual_genuine Y V h)).unique ⟨n,hn,V,h,rfl,rfl⟩

end Products

end Normalized

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- JrAutoInducedProducts
section


/-! # Every positive-degree class has one standard parabolic presentation -/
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
open LocalWD.LinearLabels.Simultaneous Constituents StandardModule LocalWeil
open CuspidalData Jacquet.Parabolic
namespace Length
variable {Y : CuspidalData.{u}}
open StringLabel
open Isobaric

open DefiniteCatalogue.Intrinsic.Spherical.FiniteVector
open BUFM.Control.Adeles.CompactPoints BUFM.DefiniteWeight
open LocalWD.SplitPair Control.Adeles
open DefiniteCatalogue LocalIndices LocalIndices.Roster LocalIndices.Roster.CMFactors
open PlaceRing Completions

open LocalLanglands.SmoothDual

variable {v : Place K}

namespace Normalized
open scoped Multiplicative

structure Ordered (v : Place K) where
  m : ℕ
  n : ℕ
  length : 0 < m
  rank : 0 < n
  d : Ix.{u} m → ℕ
  positive : ∀ i, 0 < d i
  D : Blocks (Ix.{u} n) (blockAt d)
  V : ∀ i, LocalSpace (panel v) (Ix.{u} (d i))
  irreducible : ∀ i, (V i).simple

namespace Ordered
variable (W : Ordered v)

def factors (P : Products v) : List P.Rep :=
  List.ofFn fun j : Fin W.m ↦ P.includeSimple (W.positive ⟨j⟩)
    (iso (W.V ⟨j⟩) (W.irreducible ⟨j⟩))

def module : LocalSpace (panel v) (Ix.{u} W.n) :=
  letI := (placeTopology v).top
  letI := (placeTopology v).ring
  ⟨smoothVectors (LocalSpace.induced W.D 0 W.V),
    Jacquet.Parabolic.translate (LocalSpace.induced W.D 0 W.V)⟩

def family {m : ℕ} (hm : 0 < m) (d : Ix.{u} m → ℕ) (hd : ∀ i, 0 < d i)
    (V : ∀ i, LocalSpace (panel v) (Ix.{u} (d i))) (hV : ∀ i, (V i).simple) : Ordered v where
  m := m
  n := ∑ i, d i
  length := hm
  rank := by
    letI : Nonempty (Ix.{u} m) := ⟨⟨⟨0,hm⟩⟩⟩
    exact Finset.sum_pos (fun i _ ↦ hd i) Finset.univ_nonempty
  d := d
  positive := hd
  D := standardBlocks d (by simp [Ix])
  V := V
  irreducible := hV

theorem presentation (P : Products v) {p : P.Rep} (hp : p ≠ 1) :
    ∃ W : Ordered v, (W.factors P).prod = p := by
  obtain ⟨s,rfl,hs⟩ := P.generated p
  have hm : 0 < s.length := List.length_pos_iff.mpr fun he ↦ hp (by rw [he];rfl)
  choose d hd V hV he using fun i : Ix.{u} s.length ↦ hs _ (s.get_mem i.down)
  refine ⟨family hm d hd V hV,?_⟩
  apply congrArg List.prod
  change (List.ofFn (fun j : Fin s.length ↦ P.includeSimple (hd ⟨j⟩)
    (iso (V ⟨j⟩) (hV ⟨j⟩)))) = s
  exact (congrArg List.ofFn (funext fun j ↦ (he ⟨j⟩).symm)).trans (List.ofFn_get s)

end Ordered

end Normalized

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- JrAutoNonzeroProducts
section


/-! # Nonzero finite-length products from the binary multiplicity theorem -/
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
open LocalWD.LinearLabels.Simultaneous Constituents StandardModule LocalWeil
open CuspidalData Jacquet.Parabolic
namespace Length
variable {Y : CuspidalData.{u}}
open StringLabel
open Isobaric

open DefiniteCatalogue.Intrinsic.Spherical.FiniteVector
open BUFM.Control.Adeles.CompactPoints BUFM.DefiniteWeight
open LocalWD.SplitPair Control.Adeles
open DefiniteCatalogue LocalIndices LocalIndices.Roster LocalIndices.Roster.CMFactors
open PlaceRing Completions

open LocalLanglands.SmoothDual

variable {v : Place K}

namespace Normalized
open scoped Multiplicative
/-- Finite length of a normalized induction. The product is the
product of the classes of the actual inducing representations. -/
def finiteLength (Y : CuspidalData.{u}) (G : Grothendieck (genuine v)) : Prop :=
  ∀ {ι A : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι] [Fintype A] [LinearOrder A]
    (d : A → ℕ) [∀ i, Nonempty (blockAt d i)] (D : Blocks ι (blockAt d))
    (V : ∀ i, LocalSpace (panel v) (blockAt d i)) (hV : ∀ i, (V i).simple),
    letI := (placeTopology v).top
    letI := (placeTopology v).ring
    ∃ (k : ℕ) (Z : StableSeries (Jacquet.Parabolic.translate (LocalSpace.induced D 0 V)) k)
      (W : Fin k → LocalSpace (panel v) ι) (hW : ∀ i, (W i).simple),
      (∀ i, Z.layer i (W i).r) ∧
      G.total (Finset.univ.val.map (fun i ↦
        parameterCode ((Y.correspondence.atPlace v).param (W i) (hW i)))) =
        G.product (Finset.univ.val.map fun i ↦ smoothCode Y (V i) (hV i))

theorem finiteLength.layers {G : Grothendieck (genuine v)} (h : finiteLength Y G) :
    productSeries (smoothModels Y) v G := by
  intro ι A _ _ _ _ d hd he
  letI := LinearOrder.lift' (Fintype.equivFin A) (Fintype.equivFin A).injective
  let D := standardBlocks (ι:=ι) d he
  refine ⟨inferInstance,D,?_⟩
  intro C hC
  letI : ∀ i, Nonempty (blockAt d i) := fun i ↦ ⟨⟨⟨0,hd i⟩⟩⟩
  letI := (placeTopology v).top
  letI := (placeTopology v).ring
  obtain ⟨k,Z,W,hW,hL,hEq⟩ := h d D (fun i ↦ onFin (smoothModels Y) (C i))
    (fun i ↦ onFin_simple Y (C i))
  let U := fun i ↦ (Y.correspondence.atPlace v).param (W i) (hW i)
  refine ⟨Finset.univ.val.map (fun i ↦ parameterCode (U i)),⟨k,U,Z,
    fun i ↦ (Y.correspondence.atPlace v).normal _ (hW i),
    fun i ↦ ClassesAt.graded_space Y _ _ (hL i),rfl⟩,hEq.trans ?_⟩
  simp only [Grothendieck.product,Multiset.map_map]
  exact Finset.prod_congr rfl (fun i _ ↦ congrArg G.simple (onFin_code Y (hC i)))

open ClassesAt

/-- Exhaustion by Langlands quotients and the occurrence of their
multiset union, before any property of normalized products is inferred. -/
structure UnionRule (G : Grothendieck (genuine v)) where
  L : Multiset (IrrepLabel v) → IrrepLabel v
  exhaust : ∀ x, genuine v x → ∃ s : Multiset (IrrepLabel v), multisegment (v:=v) s ∧ L s = x
  rodier : ∀ s t : Multiset (IrrepLabel v), multisegment (v:=v) s → multisegment (v:=v) t →
    G.coefficient (L (s+t)) (G.simple (L s) * G.simple (L t)) = 1

namespace UnionRule
variable {G : Grothendieck (genuine v)} (U : UnionRule G)
include U

theorem pair (h : G.two) {x y : IrrepLabel v} (hx : genuine v x) (hy : genuine v y) :
    ∃ z, z ∈ G.expand {x,y} := by
  obtain ⟨s,hs,rfl⟩ := U.exhaust x hx
  obtain ⟨t,ht,rfl⟩ := U.exhaust y hy
  refine ⟨U.L (s+t),?_⟩
  have hp : Grothendieck.positive (genuine v) ({U.L s,U.L t} : Multiset _) := by
    simp [Grothendieck.positive,hx,hy]
  apply (G.occurs h (by simp) hp).mp
  simpa [Grothendieck.product] using (U.rodier s t hs ht).symm ▸ (zero_lt_one : (0 : ℤ) < 1)

theorem nonempty (h : G.two) {s : Multiset (IrrepLabel v)} (hn : s ≠ 0)
    (hs : Grothendieck.positive (genuine v) s) : ∃ x, x ∈ G.expand s := by
  induction s using Multiset.induction_on with
  | empty => exact (hn rfl).elim
  | @cons x s ih =>
    have hx := hs x (Multiset.mem_cons_self _ _)
    have ht : Grothendieck.positive (genuine v) s :=
      fun y hy ↦ hs y (Multiset.mem_cons_of_mem hy)
    by_cases he : s = 0
    · subst s
      have eq : G.expand {x} = {x} := G.single hx (by simp [Grothendieck.product])
      exact ⟨x,by simpa using (show x ∈ G.expand {x} by rw [eq];simp)⟩
    obtain ⟨y,hy⟩ := ih he ht
    obtain ⟨z,hz⟩ := U.pair h hx (G.expand_positive _ _ hy)
    rw [G.addBlock h hx he ht]
    exact ⟨z,Multiset.mem_bind.mpr ⟨y,hy,hz⟩⟩

end UnionRule

end Normalized

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end



end


-- JrAutoActualInduction
section


/-! # Representations as actual smooth modules modulo isomorphism -/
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
open LocalWD.LinearLabels.Simultaneous Constituents StandardModule LocalWeil
open CuspidalData Jacquet.Parabolic
namespace Length
variable {Y : CuspidalData.{u}}
open StringLabel
open Isobaric

open DefiniteCatalogue.Intrinsic.Spherical.FiniteVector
open BUFM.Control.Adeles.CompactPoints BUFM.DefiniteWeight
open LocalWD.SplitPair Control.Adeles
open DefiniteCatalogue LocalIndices LocalIndices.Roster LocalIndices.Roster.CMFactors
open PlaceRing Completions

open LocalLanglands.SmoothDual

variable {v : Place K}

namespace Normalized
open scoped Multiplicative

def equivalent (v : Place K) (n : ℕ) : Setoid (LocalSpace (panel v) (Ix.{u} n)) where
  r := linkedSpaces (v:=v)
  iseqv := by
    constructor
    · exact fun _ ↦ ⟨LinearEquiv.refl _ _,fun _ _ ↦ rfl⟩
    · rintro U V ⟨f,hf⟩
      refine ⟨f.symm,fun g x ↦ ?_⟩
      apply f.injective
      rw [LinearEquiv.apply_symm_apply,hf,LinearEquiv.apply_symm_apply]
    · rintro U V W ⟨f,hf⟩ ⟨g,hg⟩
      exact ⟨f.trans g,fun a x ↦ (congrArg g (hf a x)).trans (hg a (f x))⟩

abbrev ModuleClass (v : Place K) := Σ n : ℕ, Quotient (equivalent v n)

def value (V : LocalSpace (panel v) (Ix.{u} n)) : ModuleClass v :=
  ⟨n,Quotient.mk _ V⟩

theorem value_eq {V W : LocalSpace (panel v) (Ix.{u} n)} :
    value V = value W ↔ linkedSpaces (v:=v) V W := by
  constructor
  · intro h
    have he : Quotient.mk (equivalent v n) V = Quotient.mk (equivalent v n) W :=
      eq_of_heq (Sigma.mk.inj h).2
    exact Quotient.exact he
  intro h
  exact congrArg (Sigma.mk n) (Quotient.sound (s:=equivalent v n) h)

/-- The interpretation of a product as an isomorphism class of
actual smooth representations with its degree. -/
structure Realization (P : Products v) where
  module : P.Rep ↪ ModuleClass v
  simple : ∀ {r : ℕ} (hr : 0 < r) (V : LocalSpace (panel v) (Ix.{u} r)) (h : V.simple),
    module (P.includeSimple hr (iso V h)) = value V
  induction : ∀ W : Ordered v, module (W.factors P).prod = value W.module

namespace Realization
variable {P : Products v} (T : Realization P)
include T

theorem product_simple (W : Ordered v) (V : LocalSpace (panel v) (Ix.{u} W.n)) (h : V.simple) :
    (W.factors P).prod = P.includeSimple W.rank (iso V h) ↔
    linkedSpaces (v:=v) W.module V := by
  rw [← T.module.injective.eq_iff,T.induction,T.simple,value_eq]

theorem rank {m : ℕ} {V : LocalSpace (panel v) (Ix.{u} n)}
    {W : LocalSpace (panel v) (Ix.{u} m)} {p : P.Rep}
    (hv : T.module p = value V) (hw : T.module p = value W) : n = m :=
  congrArg Sigma.fst (hv.symm.trans hw)

end Realization

end Normalized

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- JrAutoBasis
section


/-! # Grothendieck coordinates of ordered products -/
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
open LocalWD.LinearLabels.Simultaneous Constituents StandardModule LocalWeil
open CuspidalData Jacquet.Parabolic
namespace Length
variable {Y : CuspidalData.{u}}
open StringLabel
open Isobaric

open DefiniteCatalogue.Intrinsic.Spherical.FiniteVector
open BUFM.Control.Adeles.CompactPoints BUFM.DefiniteWeight
open LocalWD.SplitPair Control.Adeles
open DefiniteCatalogue LocalIndices LocalIndices.Roster LocalIndices.Roster.CMFactors
open PlaceRing Completions

open LocalLanglands.SmoothDual

variable {v : Place K}

namespace Normalized
open scoped Multiplicative

/-- The graded representation ring. Its basis in positive degrees
consists of the classes of the actual irreducible representations. -/
structure Basis (Y : CuspidalData.{u}) (P : Products v) where
  G : Grothendieck (genuine v)
  degreeZero : G.coordinates 1 = Finsupp.single none 1
  symbol : P.Rep →* G.R
  irreducible : ∀ {r : ℕ} [Nonempty (Ix.{u} r)] (hr : 0 < r)
    (V : LocalSpace (panel v) (Ix.{u} r)) (h : V.simple),
    symbol (P.includeSimple hr (iso V h)) = G.simple (smoothCode Y V h)

namespace Ordered

variable (W : Ordered v)

def term (Y : CuspidalData.{u}) (i : Ix.{u} W.m) : IrrepLabel v :=
  letI : Nonempty (Ix.{u} (W.d i)) := ⟨⟨⟨0,W.positive i⟩⟩⟩
  smoothCode Y (W.V i) (W.irreducible i)

def labels (Y : CuspidalData.{u}) : Multiset (IrrepLabel v) := Finset.univ.val.map (W.term Y)

theorem labels_positive (Y : CuspidalData.{u}) :
    Grothendieck.positive (genuine v) (W.labels Y) := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hx
  letI : Nonempty (Ix.{u} (W.d i)) := ⟨⟨⟨0,W.positive i⟩⟩⟩
  exact ClassesAt.actual_genuine Y (W.V i) (W.irreducible i)

theorem labels_nonzero (Y : CuspidalData.{u}) : W.labels Y ≠ 0 := by
  intro h
  have he : W.m = 0 := by simpa [labels,Ix] using congrArg Multiset.card h
  exact W.length.ne' he

theorem symbol {P : Products v} (B : Basis Y P) :
    B.symbol (W.factors P).prod = B.G.product (W.labels Y) := by
  rw [factors,map_list_prod,List.map_ofFn,Fin.prod_ofFn]
  have hp : B.G.product (W.labels Y) = ∏ i, B.G.simple (W.term Y i) := by
    rw [Grothendieck.product,labels,Multiset.map_map]
    rfl
  rw [hp,← (Equiv.ulift.symm : Fin W.m ≃ Ix.{u} W.m).prod_comp (fun i ↦ B.G.simple (W.term Y i))]
  refine Finset.prod_congr rfl ?_
  intro i _
  letI : Nonempty (Ix.{u} (W.d ⟨i⟩)) := ⟨⟨⟨0,W.positive ⟨i⟩⟩⟩⟩
  exact B.irreducible (W.positive ⟨i⟩) _ (W.irreducible ⟨i⟩)

end Ordered

namespace Basis
variable {P : Products v} (B : Basis Y P)

theorem atom_symbol (x : IrrepLabel v) (hx : genuine v x) :
    B.symbol (P.atLabel Y x) = B.G.simple x := by
  obtain ⟨m,hm,V,hV,hx',he⟩ := P.represents_label Y hx
  letI : Nonempty (Ix.{u} m) := ⟨⟨⟨0,hm⟩⟩⟩
  rw [he,hx']
  exact B.irreducible hm V hV

end Basis

end Normalized

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end



end


-- JrAutoProductSeries
section


/-! # Finite length and recognition of a one-factor product -/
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
open LocalWD.LinearLabels.Simultaneous Constituents StandardModule LocalWeil
open CuspidalData Jacquet.Parabolic
namespace Length
variable {Y : CuspidalData.{u}}
open StringLabel
open Isobaric

open DefiniteCatalogue.Intrinsic.Spherical.FiniteVector
open BUFM.Control.Adeles.CompactPoints BUFM.DefiniteWeight
open LocalWD.SplitPair Control.Adeles
open DefiniteCatalogue LocalIndices LocalIndices.Roster LocalIndices.Roster.CMFactors
open PlaceRing Completions

open LocalLanglands.SmoothDual

variable {v : Place K}

namespace Normalized
open scoped Multiplicative

namespace Ordered
variable {P : Products v} (W : Ordered v) (T : Realization P) (B : Basis Y P)

theorem single {x : IrrepLabel v} (_hx : genuine v x) (H : finiteLength Y B.G)
    (he : B.G.expand (W.labels Y) = {x}) :
    letI : Nonempty (Ix.{u} W.n) := ⟨⟨⟨0,W.rank⟩⟩⟩
    ∃ (V : LocalSpace (panel v) (Ix.{u} W.n)) (hV : V.simple),
      linkedSpaces (v:=v) W.module V ∧ smoothCode Y V hV = x := by
  letI : Nonempty (Ix.{u} W.n) := ⟨⟨⟨0,W.rank⟩⟩⟩
  letI : ∀ i, Nonempty (blockAt W.d i) := fun i ↦ ⟨⟨⟨0,W.positive i⟩⟩⟩
  letI := (placeTopology v).top
  letI := (placeTopology v).ring
  obtain ⟨k,Z,V,hV,hL,hEq⟩ := H W.d W.D W.V W.irreducible
  let a := fun i ↦ smoothCode Y (V i) (hV i)
  have hp : Grothendieck.positive (genuine v) (Finset.univ.val.map a) := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hy
    exact ClassesAt.actual_genuine Y _ (hV i)
  have h : Finset.univ.val.map a = {x} :=
    (B.G.expand_eq hp (s:=W.labels Y) hEq).symm.trans he
  have hk : k = 1 := by simpa using congrArg Multiset.card h
  subst k
  refine ⟨V 0,hV 0,Z.only_layer (hL 0),?_⟩
  have hy : a 0 ∈ Finset.univ.val.map a := Multiset.mem_map.mpr ⟨0,Finset.mem_univ _,rfl⟩
  rw [h] at hy
  exact Multiset.mem_singleton.mp hy

end Ordered

namespace Basis
variable {P : Products v} (B : Basis Y P)

theorem series (T : Realization P) (U : UnionRule B.G) (H : finiteLength Y B.G)
    (p : P.Rep) (hp : p ≠ 1) :
    ∃ s : Multiset (IrrepLabel v), s ≠ 0 ∧ Grothendieck.positive (genuine v) s ∧
      B.symbol p = B.G.total s ∧ ∀ x, s = {x} → p = P.atLabel Y x := by
  obtain ⟨W,rfl⟩ := Ordered.presentation P hp
  have h₂ := productSeries.two H.layers
  have hpos := W.labels_positive Y
  have hn := W.labels_nonzero Y
  obtain ⟨x,hx⟩ := U.nonempty h₂ hn hpos
  refine ⟨B.G.expand (W.labels Y),fun he ↦ (by rw [he] at hx;simp at hx),B.G.expand_positive _,
    (W.symbol B).trans (B.G.total_expand h₂ hn hpos).symm,?_⟩
  intro y he
  have hy := B.G.expand_positive (W.labels Y) y (by rw [he];simp)
  obtain ⟨V,hV,hl,hc⟩ := W.single B hy H he
  letI : Nonempty (Ix.{u} W.n) := ⟨⟨⟨0,W.rank⟩⟩⟩
  rw [← hc,P.at_smooth Y V hV W.rank]
  exact (T.product_simple W V hV).mpr hl

end Basis

end Normalized

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- JrAutoClassConstruction
section


/-! # The smooth product monoid and the given square root of the norm -/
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
open LocalWD.LinearLabels.Simultaneous Constituents StandardModule LocalWeil
open CuspidalData Jacquet.Parabolic
namespace Length
variable {Y : CuspidalData.{u}}
open StringLabel
open Isobaric

open DefiniteCatalogue.Intrinsic.Spherical.FiniteVector
open BUFM.Control.Adeles.CompactPoints BUFM.DefiniteWeight
open LocalWD.SplitPair Control.Adeles
open DefiniteCatalogue LocalIndices LocalIndices.Roster LocalIndices.Roster.CMFactors
open PlaceRing Completions

open LocalLanglands.SmoothDual

variable {v : Place K}

namespace Normalized
open scoped Multiplicative

/-- Representation-theoretic data independent of the cuspidal
representations used in a global transfer. -/
structure RingData (Y : CuspidalData.{u}) (v : Place K) where
  P : Products v
  T : Realization P
  B : Basis Y P
  U : UnionRule B.G
  length : finiteLength Y B.G

namespace RingData
variable (R : RingData Y v)

theorem shift {r : ℕ} [Nonempty (Ix.{u} r)] (V : LocalSpace (panel v) (Ix.{u} r))
    (hV : V.simple) (k : ℤ) :
    R.P.power (Multiplicative.ofAdd ((k : ℝ) / 2)) (R.P.atLabel Y (smoothCode Y V hV)) =
    R.P.atLabel Y (smoothCode Y (V.shifted (-k)) (shift_simple hV (-k))) := by
  have hr : 0 < r := by simpa [Ix] using Fintype.card_pos (α:=Ix.{u} r)
  rw [R.P.at_smooth Y _ hV hr,R.P.at_smooth Y _ (shift_simple hV (-k)) hr]
  exact R.P.half_acts hr V hV k

def classes : ClassesAt Y v where
  G := R.B.G
  degreeZero := R.B.degreeZero
  Rep := R.P.Rep
  atom := R.P.atLabel Y
  symbol := R.B.symbol
  atom_symbol := R.B.atom_symbol
  series := R.B.series R.T R.U R.length
  scale := R.P.power
  shift := R.shift

theorem jordan : R.classes.jordan := R.length

end RingData

end Normalized

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end



end


-- JrAutoActualQuotient
section


/-! # Quotients after moving all half-powers into the inducing factors -/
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
open LocalWD.LinearLabels.Simultaneous Constituents StandardModule LocalWeil
open CuspidalData Jacquet.Parabolic
namespace Length
variable {Y : CuspidalData.{u}}
open StringLabel
open Isobaric

open DefiniteCatalogue.Intrinsic.Spherical.FiniteVector
open BUFM.Control.Adeles.CompactPoints BUFM.DefiniteWeight
open LocalWD.SplitPair Control.Adeles
open DefiniteCatalogue LocalIndices LocalIndices.Roster LocalIndices.Roster.CMFactors
open PlaceRing Completions

open LocalLanglands.SmoothDual

variable {v : Place K}

namespace Normalized
open scoped Multiplicative

def epi (V W : LocalSpace (panel v) (Ix.{u} n)) : Prop :=
  ∃ f : V.space →ₗ[ULift.{u} ℂ] W.space, Function.Surjective f ∧
    ∀ g x, f (V.r g x) = W.r g (f x)

theorem epi.precompose {U V W : LocalSpace (panel v) (Ix.{u} n)}
    (h : epi V W) (e : linkedSpaces (v:=v) U V) : epi U W := by
  obtain ⟨f,hf,hg⟩ := h
  obtain ⟨a,ha⟩ := e
  exact ⟨f.comp a.toLinearMap,hf.comp a.surjective,fun g x ↦
    (congrArg f (ha g x)).trans (hg g (a x))⟩

def smoothRepresentation {A : Type u} [AddCommGroup A] [Module (ULift.{u} ℂ) A]
    {H : Subgroup (GL (Ix.{u} n) (panel v).F)} (ρ : H →* Module.End (ULift.{u} ℂ) A) :
    LocalSpace (panel v) (Ix.{u} n) :=
  letI := (placeTopology v).top
  letI := (placeTopology v).ring
  ⟨smoothVectors ρ, Jacquet.Parabolic.translate ρ⟩

namespace Ordered
variable (W : Ordered v)

def shifted (s : Ix.{u} W.m → ℤ) : Ordered v where
  m := W.m
  n := W.n
  length := W.length
  rank := W.rank
  d := W.d
  positive := W.positive
  D := W.D
  V i := (W.V i).shifted (s i)
  irreducible i := shift_simple (W.irreducible i) (s i)

theorem move_shifts (s : Ix.{u} W.m → ℤ) :
    (W.shifted s).module =
    smoothRepresentation (v:=v) (n:=W.n) (LocalSpace.induced W.D s W.V) := by
  change smoothRepresentation (v:=v) (n:=W.n)
    (LocalSpace.induced W.D 0 (fun i ↦ (W.V i).shifted (s i))) = _
  apply congrArg smoothRepresentation
  apply MonoidHom.ext
  intro g
  apply LinearMap.ext
  exact LocalSpace.separate_shifts W.D W.V s g

theorem shifted_quotient {s : Ix.{u} W.m → ℤ}
    {U : LocalSpace (panel v) (Ix.{u} W.n)} (h : actualQuotient W.d W.D s W.V U) :
    epi (W.shifted s).module U := by
  rw [W.move_shifts]
  exact h

end Ordered

end Normalized

end Length

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end
