import CoreBatch10784
import Packed743.B0010
import Packed743.B0051
import CoreBatch10775
import CoreBatch10772
import Packed743.B0045


-- Extended755.E049
section




/-! # One simultaneous basis change for a character twist -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u v w
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 400000
open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
open LocalWeil Periods Periods.LocalComparison AtCoefficient Jacquet
open Dwork.Hecke SinglePlace.Induction SinglePlace.Induction.CMOrientation
open scoped SinglePlace.Induction.QuadraticData
open Patch.Monodromy Patch.Monodromy.Expansion
open SinglePlace.BaseChange SinglePlace.BaseChange.Satake.Cuspidal
namespace LocalIndices.Roster.CMFactors
open CuspidalList Isobaric SinglePlace.BaseChange.LocalComparison.Common
variable {K K' F ι T : Type u} [Field K] [NumberField K] [Field K'] [NumberField K']
    [Algebra K K'] [Field F] [Fintype ι] {J : FieldView K K'}
    {S : Set (Place K)} {L : Catalogue S T} {p n q : ℕ} [Fact p.Prime]
    {C₀ : CMOrientation.Coordinates K K'} {H : Slots J C₀}
    {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {Y : Classes.{u}} {W₀ : Y.WeilTable}
    {A : Comparison K' F L p} {j : ℂ ≃+* F}
    {V₀ : Set (Place K)} {v : Place K} {w : RootIdeal K}
    {i₀ : (Y.classes K' n).Rep} {b : (K' →ₐ[ℚ] ℂ) → ℤ} {χ : Ideles K' →* ℂˣ}



open CMNorm
variable [LinearOrder ι] {D' : Definite J (Fintype.card ι)}
    {M : SplitComponents ι D'} {A' : SplitModels ι D' F}
    {τ : D'.linear} {D : Angular.ComplexAction W₀ K'}

open CuspidalBlocks

open Jacquet.Parabolic

variable {M₁ : HypModels (ι:=ι) Y D'} {B : CuspidalBlocks ι K' Y}

namespace FullComponents
open Jacquet.FieldChange Jacquet.UnitaryForm CuspidalBlocks
attribute [local instance] RingHomInvPair.of_ringEquiv

open LocalWD
variable {X₀ : LocalWD.Catalogue.{u}} {E₀ : ArtinInputs.{u}}
    {E : Arithmetic.{u}} {B₀ : SplitPair.Source J (Fintype.card ι)}


open Jacquet.Support
open Parameter.LocalClass
set_option maxHeartbeats 8700000
set_option synthInstance.maxHeartbeats 600000

namespace LocalFactors
variable {y : Place K'} {A₁ : Parameter (reference y) n}


open LocalWeil
variable {p₁ p₂ : ClassAt y ι} {Z : LocalSpace (panel y) ι}


namespace LocalSupport
variable {N : Type u} [Field N] [NumberField N] {z : Frobenius N}
    {l : ℕ} {ρ : group z →* GL (Fin n) ℂ}

variable {y₀ : Place N} {p₀ : Parameter.LocalClass (reference y₀) n}
    {U₀ : Listing (panel y₀).Fˣ n}



open LocalSpace

variable {b : Place N} (R : LocalWeil.Reciprocity R₁) (α : ℂˣ)
    (D : Parameter (reference b) n)

variable (T' : UnramifiedModels R₂) (B' : LocalTheorems.{u}) (r : ℤ)

open LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
open Constituents
variable {M₀ : Models.{u}}

open SinglePlace.Induction SinglePlace.Induction.FiniteUnits

def operatorCharacter (R : LocalWeil.Reciprocity R₁) (χ : Ideles N →* ℂˣ) (b : Place N) :
    Option (group (reference b)) → ℂˣ
  | none => 1
  | some g => LocalWD.pull R χ (reference b) g

theorem twist_of_all_operators (R : LocalWeil.Reciprocity R₁) (χ : Ideles N →* ℂˣ)
    {A B : Parameter (reference b) n}
    (h : parameterCode B = Scaling.automorphism (operatorCharacter R χ b) (parameterCode A)) :
    Twisted R A B χ := by
  let q := operatorCharacter R χ b
  change code (testOperators false id B) =
    code (Scaling.rescale q (testOperators false id A)) at h
  obtain ⟨e,he⟩ := equal.mp h
  let M := Anti.matrix e
  have conjugate {C D : Square n} (h : ∀ x, C *ᵥ e x = e (D *ᵥ x)) :
      C = M.val * D * M.inv := by
    rw [← matrix_intertwines e C D h,Matrix.mul_assoc,M.val_inv,Matrix.mul_one]
  refine ⟨M,conjugate ?_,fun g ↦ conjugate ?_⟩
  · have ht := he none
    change ∀ x, B.N *ᵥ e x = e (((1 : ℂ) • A.N) *ᵥ x) at ht
    rwa [one_smul] at ht
  · exact he (some g)
end LocalSupport
end LocalFactors
end FullComponents
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u v w
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 400000
open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
open LocalWeil Periods Periods.LocalComparison AtCoefficient Jacquet
open Dwork.Hecke SinglePlace.Induction SinglePlace.Induction.CMOrientation
open scoped SinglePlace.Induction.QuadraticData
open Patch.Monodromy Patch.Monodromy.Expansion
open SinglePlace.BaseChange SinglePlace.BaseChange.Satake.Cuspidal
namespace LocalIndices.Roster.CMFactors
open CuspidalList Isobaric SinglePlace.BaseChange.LocalComparison.Common
variable {K K' F ι T : Type u} [Field K] [NumberField K] [Field K'] [NumberField K']
    [Algebra K K'] [Field F] [Fintype ι] {J : FieldView K K'}
    {S : Set (Place K)} {L : Catalogue S T} {p n q : ℕ} [Fact p.Prime]
    {C₀ : CMOrientation.Coordinates K K'} {H : Slots J C₀}
    {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {Y : Classes.{u}} {W₀ : Y.WeilTable}
    {A : Comparison K' F L p} {j : ℂ ≃+* F}
    {V₀ : Set (Place K)} {v : Place K} {w : RootIdeal K}
    {i₀ : (Y.classes K' n).Rep} {b : (K' →ₐ[ℚ] ℂ) → ℤ} {χ : Ideles K' →* ℂˣ}



open CMNorm
variable [LinearOrder ι] {D' : Definite J (Fintype.card ι)}
    {M : SplitComponents ι D'} {A' : SplitModels ι D' F}
    {τ : D'.linear} {D : Angular.ComplexAction W₀ K'}

open CuspidalBlocks

open Jacquet.Parabolic

variable {M₁ : HypModels (ι:=ι) Y D'} {B : CuspidalBlocks ι K' Y}

namespace FullComponents
open Jacquet.FieldChange Jacquet.UnitaryForm CuspidalBlocks
attribute [local instance] RingHomInvPair.of_ringEquiv

open LocalWD
variable {X₀ : LocalWD.Catalogue.{u}} {E₀ : ArtinInputs.{u}}
    {E : Arithmetic.{u}} {B₀ : SplitPair.Source J (Fintype.card ι)}


open Jacquet.Support
open Parameter.LocalClass
set_option maxHeartbeats 8700000
set_option synthInstance.maxHeartbeats 600000

namespace LocalFactors
variable {y : Place K'} {A₁ : Parameter (reference y) n}


open LocalWeil
variable {p₁ p₂ : ClassAt y ι} {Z : LocalSpace (panel y) ι}


namespace LocalSupport
variable {N : Type u} [Field N] [NumberField N] {z : Frobenius N}
    {l : ℕ} {ρ : group z →* GL (Fin n) ℂ}

variable {y₀ : Place N} {p₀ : Parameter.LocalClass (reference y₀) n}
    {U₀ : Listing (panel y₀).Fˣ n}



open LocalSpace

variable {b : Place N} (R : LocalWeil.Reciprocity R₁) (α : ℂˣ)
    (D : Parameter (reference b) n)

variable (T' : UnramifiedModels R₂) (B' : LocalTheorems.{u}) (r : ℤ)

open LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
open Constituents
variable {M₀ : Models.{u}}

open SinglePlace.Induction SinglePlace.Induction.FiniteUnits

def smoothTwist (χ : Ideles N →* ℂˣ)
    (X Y : LocalSpace (panel b) ι) : Prop :=
  ∃ f : X.space ≃ₗ[ULift.{u} ℂ] Y.space, ∀ g x,
    Y.r g (f x) = (ULift.up (χ (slot b (Matrix.GeneralLinearGroup.det g))).val : ULift.{u} ℂ) •
      f (X.r g x)

structure DiscreteTwists (T : Bijections R₂) (O : OrderedClassification M₀ b)
    (χ : Ideles N →* ℂˣ) where
  twist : PairMap O.H
  discrete : ∀ x, genuine b x → indecomposable x →
    twist.act x = Scaling.automorphism (operatorCharacter R₂ χ b) x
  action : ∀ {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (X Y : LocalSpace (panel b) ι) (hx : X.simple) (hy : Y.simple),
    smoothTwist (b:=b) χ X Y →
    twist.act (parameterCode ((T.atPlace b).param X hx)) =
      parameterCode ((T.atPlace b).param Y hy)

theorem DiscreteTwists.parameter {T : Bijections R₂} {O : OrderedClassification M₀ b}
    {χ : Ideles N →* ℂˣ} (D : DiscreteTwists T O χ)
    (hn : 0 < n) (A B : Parameter (reference b) n)
    (ha : A.FrobeniusSemisimple) (hw : hasWhittaker (b:=b) (onFin M₀ A))
    (h : D.twist.act (parameterCode A) = parameterCode B) :
    Twisted R₂ A B χ := by
  apply twist_of_all_operators
  exact h.symm.trans (O.on_generic D.twist _ D.discrete hn A ha hw)
end LocalSupport
end LocalFactors
end FullComponents
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end
end


-- Extended755.E260
section





/-! # Removing the character and recovering all operators in one basis -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.ScalarInertia
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open LocalSegments LocalComparison.Common LinearLabels LinearLabels.Simultaneous
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport
open Infinity SinglePlace.Induction
open scoped Classical
universe u
set_option maxHeartbeats 7500000
set_option synthInstance.maxHeartbeats 850000
variable {K : Type u} [Field K] [NumberField K] {b : Place K} {n : ℕ} {z : Frobenius K}

theorem full_indecomposable (D : Parameter (reference b) n)
    (hn : 0 < n) (hm : D.N ^ (n-1) ≠ 0) :
    indecomposable (parameterCode D) :=
  one_block (testOperators false id D) none hn (D.nil hn) hm

def scalarOn (D : Parameter z n) (χ : group z →* ℂˣ) : Prop :=
  ∀ i, (D.r (LocalWeil.incl z i)).val =
    (χ (LocalWeil.incl z i)).val • (1 : Matrix (Fin n) (Fin n) ℂ)

omit [NumberField K] in
theorem trivial_after_twist (D : Parameter z n) (χ : group z →* ℂˣ)
    (h : scalarOn D χ) :
    (Dwork.Correction.twist D.r χ⁻¹).comp (LocalWeil.incl z) = 1 := by
  apply MonoidHom.ext
  intro i
  apply Units.ext
  let a := χ (LocalWeil.incl z i)
  change a.inv • (D.r (LocalWeil.incl z i)).val = 1
  rw [h,smul_smul,a.inv_val,one_smul]

def strip (D : Parameter z n) (χ : group z →* ℂˣ) (h : scalarOn D χ) :
    Parameter z n where
  r := Dwork.Correction.twist D.r χ⁻¹
  lc := by
    rw [trivial_after_twist D χ h]
    exact IsLocallyConstant.const _
  N := D.N
  onInertia i := by
    rw [show Dwork.Correction.twist D.r χ⁻¹ (LocalWeil.incl z i) = 1 from
      DFunLike.congr_fun (trivial_after_twist D χ h) i,Units.val_one]
    exact Commute.one_left _
  covariance := by
    let a := χ⁻¹ (frob z)
    let X := D.r (frob z)
    change a.val • X.val * D.N * (a.inv • X.inv) = _
    rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,a.inv_val,one_smul]
    exact D.covariance

end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.ScalarInertia
end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.ScalarInertia
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil AtCoefficient.Demushkin.Primary
open LocalSegments LocalComparison.Common LinearLabels LinearLabels.Simultaneous
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport
open Infinity SinglePlace.Induction
open scoped Classical
universe u
set_option maxHeartbeats 7500000
set_option synthInstance.maxHeartbeats 850000
variable {K : Type u} [Field K] [NumberField K] {b : Place K} {n : ℕ} {z : Frobenius K}

omit [NumberField K] in
theorem strip_normal (D : Parameter z n) (χ : group z →* ℂˣ) (h : scalarOn D χ)
    (hd : D.FrobeniusSemisimple) : (strip D χ h).FrobeniusSemisimple := by
  change Module.End.IsSemisimple
    (toLin' ((χ⁻¹ (frob z)⁻¹).val • (D.r (frob z)⁻¹).val))
  rw [map_smul]
  exact Module.End.IsSemisimple_smul _ hd

theorem strip_special (D : Parameter z n) (χ : group z →* ℂˣ) (h : scalarOn D χ)
    (hn : 0 < n) (hm : D.N ^ (n-1) ≠ 0) :
    (strip D χ h).label.special := by
  refine ⟨trivial_after_twist D χ h,D.nil hn,fun d hd he ↦ ?_⟩
  exact hm (pow_eq_zero_of_le (show d ≤ n-1 by omega) (show D.N ^ d = 0 from he))

theorem recover_code (P : DirectArtin.Family.{u}) (D : Parameter (reference b) n)
    (C : ClassChar K) (h : scalarOn D (pull P.weilSystem C.fin (reference b))) :
    parameterCode D =
      Scaling.automorphism (operatorCharacter P.weilSystem C.fin b)
        (parameterCode (strip D (pull P.weilSystem C.fin (reference b)) h)) := by
  let χ := pull P.weilSystem C.fin (reference b)
  change code (testOperators false id D) =
    code (Scaling.rescale (operatorCharacter P.weilSystem C.fin b)
      (testOperators false id (strip D χ h)))
  apply congrArg code
  funext i
  cases i with
  | none =>
    change D.N = (1 : ℂ) • D.N
    rw [one_smul]
  | some g =>
    change (D.r g).val = (χ g).val • ((χ g).inv • (D.r g).val)
    rw [smul_smul,(χ g).val_inv,one_smul]

end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.ScalarInertia
end
end
