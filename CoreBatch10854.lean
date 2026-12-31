import CoreBatch10847
import Packed743.B0045
import Packed743.B0055
import CoreBatch10750


-- Extended755.E149
section



/-! # Global comparisons from scalar transfer and weak descent. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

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
open LocalWD.Infinity.LocalType.Logarithm
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ} (W : CuspidalData.{u})

namespace CuspidalData
def withScalarTransfer (W : CuspidalData.{u}) : Prop :=
  W.symbols.FiniteNorm ∧ W.factors.Equivariant W.correspondence ∧
    ∃ b : UnshiftedInduction.{u},
      (∀ {N : Type u} [Field N] [NumberField N] (v : Place N),
        ∃ _O : LocalSupport.FixedParabolicClassification
          (W.correspondence.inverse.all (inductionFromParameters W b)).models v,
          ∀ χ : ClassChar N, discreteCharacter
            (W.correspondence.inverse.all (inductionFromParameters W b)).models
            W.symbols.family.weilSystem v χ.fin) ∧
      ∀ (E : Arithmetic.{u}) (H : Definite.BorelTheorem E),
        baseChangeOnScalars W.system H W.correspondence


/-- The set of source representations can be chosen to consist of
the scalar copies themselves. -/
theorem withScalarTransfer.inert {W : CuspidalData.{u}}
    (h : W.withScalarTransfer) (m : SatakeChoice.Independence W.system) :
    W.withInertPrincipalSeries := by
  obtain ⟨ha,hb,b,hj,hc⟩ := h
  exact ⟨ha,hb,b,hj,fun E H ↦
    baseChangeOnScalars.full (H:=H) (inductionFromParameters W b) m.products (hc E H)⟩

end CuspidalData
end Published
end BUFM.PositiveBG

end
end


-- Extended755.E150
section


/-! # The splitting parameter and Langlands rows through a local change of basis. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical PositiveBG
open DescentPrime Reduction SinglePlace PlaceRing Dwork.Hecke
universe u
set_option maxHeartbeats 7600000
set_option synthInstance.maxHeartbeats 510000

namespace DefiniteCatalogue


open SinglePlace.BaseChange.Satake.Cuspidal
variable {Y₁ : Classes.{u}} {W₁ : Y₁.WeilTable}

open LocalIndices LocalIndices.Roster

open CMFactors.CuspidalBlocks Completions

variable {X : LocalWD.Catalogue.{u}} {E₀ : ArtinInputs.{u}}

open LocalWD.LinearLabels

open CMFactors.FullComponents.LocalFactors

open CMFactors.FullComponents LocalWD.SplitPair
variable {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    {J : FieldView K K'} {n : ℕ}


variable {ι κ : Type u} [Fintype ι] [Fintype κ]

open LocalWD CMFactors Adeles
open Jacquet Jacquet.Parabolic PositiveBG.ChangeBasis
open scoped Classical
variable [IsGalois K K'] {A : ArtinInputs.{u}} {E : Arithmetic.{u}} {M : LocalFactors.Models.{u}}
namespace Intrinsic

variable {C : Primes.Catalogue (∅ : Set (Place K)) ↥(∅ : Set (Place K))}
    {Q : Roster C (ULift.{u} (Fin n)) J}
open CompactPoints.Periods

open Dwork.Correction
open Filter CyclicTower SinglePlace.Induction SinglePlace.Induction.CMNorm
open scoped SinglePlace.Induction.QuadraticData
variable {I : Type u}

open PlaceRing.LocalWeil Parameter.LocalClass
namespace Spherical


open CMFactors.FullComponents
open Jacquet.FieldChange Jacquet.UnitaryForm
attribute [local instance] RingHomInvPair.of_ringEquiv
set_option maxHeartbeats 11800000

variable {v : Place K} {y : Place K'}

variable [LinearOrder ι] {T : LocalSupport.Bijections R₂} {B : LocalTheorems.{u}}

variable {V : Copy Q}

variable {S : Set (Place K)} {π : (X.cusps K' n).Rep} {c : K' ≃ₐ[ℚ] K'}

variable {ℓ : ℕ} {U : Subgroup (∀ v, Q.B.K v)}

open StringLabel


variable {Z : DiscreteFamily X K'} {D : LocalWD.Parameter (reference y) n}

variable [Nonempty (ULift.{u} (Fin n))] {hQ : usualCharts Q}

variable {P : SphericalTorus Q} {d : localSource Q}

variable {I₀ : InertTransforms Q}

omit [NumberField K'] [IsGalois K K'] in
/-- Local naturality includes the identity field map and thus controls
isomorphic local factors even when they are ramified. -/
theorem sourceParameter.of_equivalent (hi : respectsIsomorphisms T)
    (hQ : usualCharts Q) (hs : Completions.SplitAt J v)
    {D₁ D₂ : localIrrep Q v} (he : D₁.Equivalent D₂) :
    (sourceParameter T hQ hs D₁).label = (sourceParameter T hQ hs D₂).label := by
  obtain ⟨e,he⟩ := he
  apply label_resize
  exact hi (inChart_simple hQ hs D₁) (inChart_simple hQ hs D₂)
    ⟨e,fun g ↦ he ((Q.away (reference v) (by simp) hs).e.symm g)⟩

/-- Conjugate an entire Langlands row comparison by one change of
coordinates, preserving both the nilpotent and the Weil action. -/
def langlandsRows.transport {D₁ D₂ : LocalWD.Parameter (reference y) n}
    (h : langlandsRows y Z D₁) (he : D₁.label = D₂.label) :
    langlandsRows y Z D₂ := by
  let m := (LocalWD.Parameter.same_label.mp he).choose
  obtain ⟨hr,hn⟩ := (LocalWD.Parameter.same_label.mp he).choose_spec
  let F := (Matrix.GeneralLinearGroup.toLin m).toLinearEquiv
  refine ⟨h.row,h.twist,F.trans h.iso,?_,?_⟩
  · intro x b
    have e : F (D₂.N *ᵥ x) = D₁.N *ᵥ F x := by
      change m.val *ᵥ (D₂.N *ᵥ x) = D₁.N *ᵥ (m.val *ᵥ x)
      rw [mulVec_mulVec,mulVec_mulVec,← show D₁.N * m.val = m.val * D₂.N from hn]
    exact (congrArg (fun z ↦ h.iso z b) e).trans (h.nil _ _)
  intro g x b
  have e : F ((D₂.r g).val *ᵥ x) = (D₁.r g).val *ᵥ F x := by
    change m.val *ᵥ ((D₂.r g).val *ᵥ x) = (D₁.r g).val *ᵥ (m.val *ᵥ x)
    have hm : (D₁.r g).val * m.val = m.val * (D₂.r g).val := congrArg Units.val (hr g)
    rw [mulVec_mulVec,mulVec_mulVec,hm]
  exact (congrArg (fun z ↦ h.iso z b) e).trans (h.weil _ _ _)
end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Extended755.E151
section


/-! # A change of model preserves the inducing character at an inert place. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical PositiveBG
open DescentPrime Reduction SinglePlace PlaceRing Dwork.Hecke
universe u
set_option maxHeartbeats 7600000
set_option synthInstance.maxHeartbeats 510000

namespace DefiniteCatalogue


open SinglePlace.BaseChange.Satake.Cuspidal
variable {Y₁ : Classes.{u}} {W₁ : Y₁.WeilTable}

open LocalIndices LocalIndices.Roster

open CMFactors.CuspidalBlocks Completions

variable {X : LocalWD.Catalogue.{u}} {E₀ : ArtinInputs.{u}}

open LocalWD.LinearLabels

open CMFactors.FullComponents.LocalFactors

open CMFactors.FullComponents LocalWD.SplitPair
variable {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    {J : FieldView K K'} {n : ℕ}


variable {ι κ : Type u} [Fintype ι] [Fintype κ]

open LocalWD CMFactors Adeles
open Jacquet Jacquet.Parabolic PositiveBG.ChangeBasis
open scoped Classical
variable [IsGalois K K'] {A : ArtinInputs.{u}} {E : Arithmetic.{u}} {M : LocalFactors.Models.{u}}
namespace Intrinsic

variable {C : Primes.Catalogue (∅ : Set (Place K)) ↥(∅ : Set (Place K))}
    {Q : Roster C (ULift.{u} (Fin n)) J}
open CompactPoints.Periods

open Dwork.Correction
open Filter CyclicTower SinglePlace.Induction SinglePlace.Induction.CMNorm
open scoped SinglePlace.Induction.QuadraticData
variable {I : Type u}

open PlaceRing.LocalWeil Parameter.LocalClass
namespace Spherical


open CMFactors.FullComponents
open Jacquet.FieldChange Jacquet.UnitaryForm
attribute [local instance] RingHomInvPair.of_ringEquiv
set_option maxHeartbeats 11800000

variable {v : Place K} {y : Place K'}

variable [LinearOrder ι] {T : LocalSupport.Bijections R₂} {B : LocalTheorems.{u}}

variable {V : Copy Q}

variable {S : Set (Place K)} {π : (X.cusps K' n).Rep} {c : K' ≃ₐ[ℚ] K'}

variable {ℓ : ℕ} {U : Subgroup (∀ v, Q.B.K v)}

open StringLabel


variable {Z : DiscreteFamily X K'} {D : LocalWD.Parameter (reference y) n}

variable [Nonempty (ULift.{u} (Fin n))] {hQ : usualCharts Q}

variable {P : SphericalTorus Q} {d : localSource Q}

variable {I₀ : InertTransforms Q}

omit [NumberField K'] [IsGalois K K'] [Nonempty (ULift.{u} (Fin n))] in
/-- Transfer a quotient of a subrepresentation through an isomorphism
of the target. The inducing character is unchanged. -/
theorem InertTransforms.spherical.change {D₁ D₂ : localIrrep Q v} {a : Coordinate n}
    (ha : I₀.spherical v D₁ a) (he : D₁.Equivalent D₂) :
    I₀.spherical v D₂ a := by
  obtain ⟨hf,hs,Y,_,_,r,hr,hc,q,hq,hg⟩ := ha
  refine ⟨fixed_of_equivalent he hf,hs,Y,_,_,r,hr,hc,?_⟩
  obtain ⟨f,hf'⟩ := he
  exact ⟨f.toLinearMap.comp q,f.surjective.comp hq,
    fun g x ↦ (congrArg f (hg g x)).trans (hf' g (q x))⟩

omit [IsGalois K K'] [Nonempty (ULift.{u} (Fin n))] in
theorem InertTransforms.move_standard {D₁ D₂ : localIrrep Q (Reduction.below K y)}
    (h : I₀.torus.standard y D₁ D) (he : D₁.Equivalent D₂) :
    I₀.torus.standard y D₂ D := by
  obtain ⟨hu,hf,a,ha,e⟩ := h
  exact ⟨hu,hf,a,InertTransforms.spherical.change ha he,e⟩
end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Extended755.E152
section


/-! # A new set of local models has the same discrete family. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical PositiveBG
open DescentPrime Reduction SinglePlace PlaceRing Dwork.Hecke
universe u
set_option maxHeartbeats 7600000
set_option synthInstance.maxHeartbeats 510000

namespace DefiniteCatalogue


open SinglePlace.BaseChange.Satake.Cuspidal
variable {Y₁ : Classes.{u}} {W₁ : Y₁.WeilTable}

open LocalIndices LocalIndices.Roster

open CMFactors.CuspidalBlocks Completions

variable {X : LocalWD.Catalogue.{u}} {E₀ : ArtinInputs.{u}}

open LocalWD.LinearLabels

open CMFactors.FullComponents.LocalFactors

open CMFactors.FullComponents LocalWD.SplitPair
variable {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    {J : FieldView K K'} {n : ℕ}


variable {ι κ : Type u} [Fintype ι] [Fintype κ]

open LocalWD CMFactors Adeles
open Jacquet Jacquet.Parabolic PositiveBG.ChangeBasis
open scoped Classical
variable [IsGalois K K'] {A : ArtinInputs.{u}} {E : Arithmetic.{u}} {M : LocalFactors.Models.{u}}
namespace Intrinsic

variable {C : Primes.Catalogue (∅ : Set (Place K)) ↥(∅ : Set (Place K))}
    {Q : Roster C (ULift.{u} (Fin n)) J}
open CompactPoints.Periods

open Dwork.Correction
open Filter CyclicTower SinglePlace.Induction SinglePlace.Induction.CMNorm
open scoped SinglePlace.Induction.QuadraticData
variable {I : Type u}

open PlaceRing.LocalWeil Parameter.LocalClass
namespace Spherical


open CMFactors.FullComponents
open Jacquet.FieldChange Jacquet.UnitaryForm
attribute [local instance] RingHomInvPair.of_ringEquiv
set_option maxHeartbeats 11800000

variable {v : Place K} {y : Place K'}

variable [LinearOrder ι] {T : LocalSupport.Bijections R₂} {B : LocalTheorems.{u}}

variable {V : Copy Q}

variable {S : Set (Place K)} {π : (X.cusps K' n).Rep} {c : K' ≃ₐ[ℚ] K'}

variable {ℓ : ℕ} {U : Subgroup (∀ v, Q.B.K v)}

open StringLabel


variable {Z : DiscreteFamily X K'} {D : LocalWD.Parameter (reference y) n}

variable [Nonempty (ULift.{u} (Fin n))] {hQ : usualCharts Q}

variable {P : SphericalTorus Q} {d : localSource Q}

variable {I₀ : InertTransforms Q}

/-- The entire family of discrete transfers, keeping the same isobaric
data, passes to any equivalent system of local models. -/
def baseChangeRows.change {d' : localSource Q}
    (h : baseChangeRows I₀.torus X E T hQ d)
    (hi : respectsIsomorphisms T) (hw : d.a = d'.a)
    (he : ∀ v, (d.parts v).Equivalent (d'.parts v)) :
    baseChangeRows I₀.torus X E T hQ d' where
  family := h.family
  infinity := hw ▸ h.infinity
  split v hs :=
    let e := (pull_reflects E hs (above_selected J v) _ _).mpr
      (sourceParameter.of_equivalent hi hQ hs (he v))
    ⟨(h.split v hs).some.transport e⟩
  inert y hs hf := by
    obtain ⟨W,hW,hl⟩ := h.inert y hs (fixed_of_equivalent (he _).symm hf)
    exact ⟨W,I₀.move_standard hW (he _),hl⟩
end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Extended755.E153
section



/-! # One set of local models per scalar class suffices. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical PositiveBG
open DescentPrime Reduction SinglePlace PlaceRing Dwork.Hecke
universe u
set_option maxHeartbeats 7600000
set_option synthInstance.maxHeartbeats 510000

namespace DefiniteCatalogue


open SinglePlace.BaseChange.Satake.Cuspidal
variable {Y₁ : Classes.{u}} {W₁ : Y₁.WeilTable}

open LocalIndices LocalIndices.Roster

open CMFactors.CuspidalBlocks Completions

variable {X : LocalWD.Catalogue.{u}} {E₀ : ArtinInputs.{u}}

open LocalWD.LinearLabels

open CMFactors.FullComponents.LocalFactors

open CMFactors.FullComponents LocalWD.SplitPair
variable {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    {J : FieldView K K'} {n : ℕ}


variable {ι κ : Type u} [Fintype ι] [Fintype κ]

open LocalWD CMFactors Adeles
open Jacquet Jacquet.Parabolic PositiveBG.ChangeBasis
open scoped Classical
variable [IsGalois K K'] {A : ArtinInputs.{u}} {E : Arithmetic.{u}} {M : LocalFactors.Models.{u}}
namespace Intrinsic

variable {C : Primes.Catalogue (∅ : Set (Place K)) ↥(∅ : Set (Place K))}
    {Q : Roster C (ULift.{u} (Fin n)) J}
open CompactPoints.Periods

open Dwork.Correction
open Filter CyclicTower SinglePlace.Induction SinglePlace.Induction.CMNorm
open scoped SinglePlace.Induction.QuadraticData
variable {I : Type u}

open PlaceRing.LocalWeil Parameter.LocalClass
namespace Spherical


open CMFactors.FullComponents
open Jacquet.FieldChange Jacquet.UnitaryForm
attribute [local instance] RingHomInvPair.of_ringEquiv
set_option maxHeartbeats 11800000

variable {v : Place K} {y : Place K'}

variable [LinearOrder ι] {T : LocalSupport.Bijections R₂} {B : LocalTheorems.{u}}

variable {V : Copy Q}

variable {S : Set (Place K)} {π : (X.cusps K' n).Rep} {c : K' ≃ₐ[ℚ] K'}

variable {ℓ : ℕ} {U : Subgroup (∀ v, Q.B.K v)}

open StringLabel


variable {Z : DiscreteFamily X K'} {D : LocalWD.Parameter (reference y) n}

variable [Nonempty (ULift.{u} (Fin n))] {hQ : usualCharts Q}

variable {P : SphericalTorus Q} {d : localSource Q}

variable {I₀ : InertTransforms Q}

omit [NumberField K'] [IsGalois K K'] [Nonempty (ULift.{u} (Fin n))] in
theorem equivalent_on_class {V₁ V₂ : Copy Q}
    {D₁ D₂ : localIrrep Q v} (he : V₁.index = V₂.index)
    (h₁ : occursLocally D₁ V₁) (h₂ : occursLocally D₂ V₂) : D₁.Equivalent D₂ := by
  have h := h₁.atRepresentative
  rw [he] at h
  exact h.trans h₂.atRepresentative.symm

def scalarModel (V : Copy Q) (parts : ∀ v, localIrrep Q v)
    (h : ∀ v, occursLocally (parts v) V) : localSource Q where
  a := 0
  dominant := fun _ _ _ _ ↦ le_rfl
  parts := parts
  scalar := fun _ ↦ V
  occurs := fun _ ↦ h

/-- One set of occurring local models for one copy of a scalar class.
The chosen models need not have the bases used by the scalar complex. -/
def atOneCopy (X : LocalWD.Catalogue.{u}) (E : Arithmetic.{u})
    (T : LocalSupport.Bijections R₂) (hQ : usualCharts Q) (I₀ : InertTransforms Q)
    (i : Copy.Spectrum Q) : Prop :=
  ∃ V : Copy Q, V.index = i ∧
    ∃ (parts : ∀ v, localIrrep Q v) (h : ∀ v, occursLocally (parts v) V),
      Nonempty (baseChangeRows I₀.torus X E T hQ (scalarModel V parts h))

theorem atOneCopy.pass (hi : respectsIsomorphisms T)
    (h : atOneCopy X E T hQ I₀ V.index) :
    Nonempty (baseChangeRows I₀.torus X E T hQ (localSource.ofCopy V)) := by
  obtain ⟨W,hW,d,hd,⟨t⟩⟩ := h
  exact ⟨t.change (d':=localSource.ofCopy V) hi rfl (fun v ↦ equivalent_on_class hW (hd v) (chosen_occurs V v))⟩
end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection

end

set_option autoImplicit false
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical PositiveBG
open DescentPrime Reduction SinglePlace PlaceRing Dwork.Hecke
universe u
set_option maxHeartbeats 7600000
set_option synthInstance.maxHeartbeats 510000

namespace DefiniteCatalogue


open SinglePlace.BaseChange.Satake.Cuspidal
variable {Y₁ : Classes.{u}} {W₁ : Y₁.WeilTable}

open LocalIndices LocalIndices.Roster

open CMFactors.CuspidalBlocks Completions

variable {X : LocalWD.Catalogue.{u}} {E₀ : ArtinInputs.{u}}

open LocalWD.LinearLabels

open CMFactors.FullComponents.LocalFactors

open CMFactors.FullComponents LocalWD.SplitPair
variable {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    {J : FieldView K K'} {n : ℕ}


variable {ι κ : Type u} [Fintype ι] [Fintype κ]

open LocalWD CMFactors Adeles
open Jacquet Jacquet.Parabolic PositiveBG.ChangeBasis
open scoped Classical
variable [IsGalois K K'] {A : ArtinInputs.{u}} {E : Arithmetic.{u}} {M : LocalFactors.Models.{u}}
namespace Intrinsic

variable {C : Primes.Catalogue (∅ : Set (Place K)) ↥(∅ : Set (Place K))}
    {Q : Roster C (ULift.{u} (Fin n)) J}
open CompactPoints.Periods

open Dwork.Correction
open Filter CyclicTower SinglePlace.Induction SinglePlace.Induction.CMNorm
open scoped SinglePlace.Induction.QuadraticData
variable {I : Type u}

open PlaceRing.LocalWeil Parameter.LocalClass
namespace Spherical


open CMFactors.FullComponents
open Jacquet.FieldChange Jacquet.UnitaryForm
attribute [local instance] RingHomInvPair.of_ringEquiv
set_option maxHeartbeats 11800000

variable {v : Place K} {y : Place K'}

variable [LinearOrder ι] {T : LocalSupport.Bijections R₂} {B : LocalTheorems.{u}}

variable {V : Copy Q}

variable {S : Set (Place K)} {π : (X.cusps K' n).Rep} {c : K' ≃ₐ[ℚ] K'}

variable {ℓ : ℕ} {U : Subgroup (∀ v, Q.B.K v)}

open StringLabel


variable {Z : DiscreteFamily X K'} {D : LocalWD.Parameter (reference y) n}

variable [Nonempty (ULift.{u} (Fin n))] {hQ : usualCharts Q}

variable {P : SphericalTorus Q} {d : localSource Q}

variable {I₀ : InertTransforms Q}

def classRows (X : LocalWD.Catalogue.{u}) (E : Arithmetic.{u})
    (T : LocalSupport.Bijections R₂) (hQ : usualCharts Q) : Prop :=
  ∃ I₀ : InertTransforms Q,
    (∀ i : Copy.Spectrum Q, atOneCopy X E T hQ I₀ i) ∧
      weakAtLevel I₀.torus X E T hQ

theorem classRows.scalars (hi : respectsIsomorphisms T)
    (h : classRows X E T hQ) : scalarRows X E T hQ := by
  obtain ⟨A,hA,hd⟩ := h
  exact ⟨A,fun V ↦ (hA V.index).pass hi,hd⟩
end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Extended755.E154
section


/-! # One occurrence of each scalar class on every definite group. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical PositiveBG
open DescentPrime Reduction SinglePlace PlaceRing Dwork.Hecke
universe u
set_option maxHeartbeats 7600000
set_option synthInstance.maxHeartbeats 510000

namespace DefiniteCatalogue


open SinglePlace.BaseChange.Satake.Cuspidal
variable {Y₁ : Classes.{u}} {W₁ : Y₁.WeilTable}

open LocalIndices LocalIndices.Roster

open CMFactors.CuspidalBlocks Completions

variable {X : LocalWD.Catalogue.{u}} {E₀ : ArtinInputs.{u}}

open LocalWD.LinearLabels

open CMFactors.FullComponents.LocalFactors

open CMFactors.FullComponents LocalWD.SplitPair
variable {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    {J : FieldView K K'} {n : ℕ}


variable {ι κ : Type u} [Fintype ι] [Fintype κ]

open LocalWD CMFactors Adeles
open Jacquet Jacquet.Parabolic PositiveBG.ChangeBasis
open scoped Classical
variable {A : ArtinInputs.{u}} {E : Arithmetic.{u}} {M : LocalFactors.Models.{u}}
namespace Intrinsic
namespace Spherical


variable {T : LocalSupport.Bijections R₂} {B₀ : LocalTheorems.{u}}


def ClassAtRank (X : LocalWD.Catalogue.{u}) {E : Arithmetic.{u}}
    (B : Definite.BorelTheorem E) (T : LocalSupport.Bijections R₂)
    (f : Eligible J) (hn : 0 < n) : Prop :=
  letI : Algebra.IsQuadraticExtension K K' := ⟨f.quadratic⟩
  letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,hn⟩⟩⟩
  ∀ b : Nonempty (Definite.Setup J), classRows X E T
    (standard_charts (n:=n) (C:=Definite.plain b.some.real) B b.some.valid)

theorem ClassAtRank.scalars {B : Definite.BorelTheorem E} {f : Eligible J}
    {hn : 0 < n} (hi : respectsIsomorphisms T)
    (h : ClassAtRank X B T f hn) :
    ScalarAtRank X B T f hn := by
  letI : Algebra.IsQuadraticExtension K K' := ⟨f.quadratic⟩
  letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,hn⟩⟩⟩
  exact fun b ↦ (h b).scalars hi

end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection

end

set_option autoImplicit false
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical PositiveBG
open DescentPrime Reduction SinglePlace PlaceRing Dwork.Hecke
universe u
set_option maxHeartbeats 7600000
set_option synthInstance.maxHeartbeats 510000

namespace DefiniteCatalogue


open SinglePlace.BaseChange.Satake.Cuspidal
variable {Y₁ : Classes.{u}} {W₁ : Y₁.WeilTable}

open LocalIndices LocalIndices.Roster

open CMFactors.CuspidalBlocks Completions

variable {X : LocalWD.Catalogue.{u}} {E₀ : ArtinInputs.{u}}

open LocalWD.LinearLabels

open CMFactors.FullComponents.LocalFactors

open CMFactors.FullComponents LocalWD.SplitPair
variable {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    {J : FieldView K K'} {n : ℕ}


variable {ι κ : Type u} [Fintype ι] [Fintype κ]

open LocalWD CMFactors Adeles
open Jacquet Jacquet.Parabolic PositiveBG.ChangeBasis
open scoped Classical
variable {A : ArtinInputs.{u}} {E : Arithmetic.{u}} {M : LocalFactors.Models.{u}}
namespace Intrinsic
namespace Spherical


variable {T : LocalSupport.Bijections R₂} {B₀ : LocalTheorems.{u}}


open SatakeChoice
variable {W : LocalWD.SatakeChoice.System.{u}}

def baseChangePerClass (W : SatakeChoice.System.{u}) {E : Arithmetic.{u}}
    (B : Definite.BorelTheorem E) (T : LocalSupport.Bijections R₂) : Prop :=
  ∀ {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    (J : FieldView K K') (f : Eligible J),
    letI : Algebra.IsQuadraticExtension K K' := ⟨f.quadratic⟩
    ∀ n : ℕ, ∀ hn : 0 < n, ClassAtRank W.packets.spectrum.catalogue B T f hn

theorem baseChangePerClass.scalars {H : Definite.BorelTheorem E}
    (hi : respectsIsomorphisms T)
    (h : baseChangePerClass W H T) : baseChangeOnScalars W H T := by
  intro F L _ _ _ _ _ J f
  letI : Algebra.IsQuadraticExtension F L := ⟨f.quadratic⟩
  exact fun n hn ↦ (h J f n hn).scalars hi
end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Extended755.E155
section


/-! # From the comparison once per scalar class to the common spectrum. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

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
open LocalWD.Infinity.LocalType.Logarithm
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ} (W : CuspidalData.{u})

namespace CuspidalData
def withClassTransfer (W : CuspidalData.{u}) : Prop :=
  W.symbols.FiniteNorm ∧ W.factors.Equivariant W.correspondence ∧
    ∃ b : UnshiftedInduction.{u},
      (∀ {N : Type u} [Field N] [NumberField N] (v : Place N),
        ∃ _O : LocalSupport.FixedParabolicClassification
          (W.correspondence.inverse.all (inductionFromParameters W b)).models v,
          ∀ χ : ClassChar N, discreteCharacter
            (W.correspondence.inverse.all (inductionFromParameters W b)).models
            W.symbols.family.weilSystem v χ.fin) ∧
      ∀ (E : Arithmetic.{u}) (H : Definite.BorelTheorem E),
        baseChangePerClass W.system H W.correspondence



theorem withClassTransfer.scalars {W : CuspidalData.{u}}
    (h : W.withClassTransfer) : W.withScalarTransfer := by
  obtain ⟨ha,hb,b,hj,hc⟩ := h
  exact ⟨ha,hb,b,hj,fun E H ↦
    baseChangePerClass.scalars (H:=H) (degreeOneLaw.isomorphic hb.naturality) (hc E H)⟩

theorem withClassTransfer.inert {W : CuspidalData.{u}}
    (h : W.withClassTransfer) (m : SatakeChoice.Independence W.system) :
    W.withInertPrincipalSeries := h.scalars.inert m

end CuspidalData
end Published
end BUFM.PositiveBG

end
end


-- Extended755.E304
section



/-! # The local classification and global transfer with separate tests over the base fields -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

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
open LocalWD.Infinity.LocalType.Logarithm
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ} (W : CuspidalData.{u})

namespace CuspidalData
open PlaceRing.DirectArtin

/-- Local transfers only require a test of the symbol at its own field. -/
def withPrimeTests (W : CuspidalData.{u}) : Prop :=
  W.symbols.SingleField ∧ W.factors.Equivariant W.correspondence ∧
    ∃ b : UnshiftedInduction.{u},
      (∀ {N : Type u} [Field N] [NumberField N] (v : Place N),
        ∃ _O : LocalSupport.FixedParabolicClassification
          (W.correspondence.inverse.all (inductionFromParameters W b)).models v,
          ∀ χ : ClassChar N, discreteCharacter
            (W.correspondence.inverse.all (inductionFromParameters W b)).models
            W.symbols.family.weilSystem v χ.fin) ∧
      ∀ (E : Arithmetic.{u}) (H : Definite.BorelTheorem E),
        baseChangePerClass W.system H W.correspondence

theorem withPrimeTests.fixed {W : CuspidalData.{u}} (h : W.withPrimeTests) :
    W.withClassTransfer := ⟨h.1.norm,h.2⟩

theorem withPrimeTests.iff {W : CuspidalData.{u}} :
    W.withPrimeTests ↔ W.withClassTransfer :=
  ⟨withPrimeTests.fixed,fun h ↦ ⟨LocalSymbols.singleField_iff.mpr h.1,h.2⟩⟩
end CuspidalData
end Published
end BUFM.PositiveBG
end
end
