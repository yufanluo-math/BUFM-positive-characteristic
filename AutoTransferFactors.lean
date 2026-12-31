import CoreBatch16175



/-! # The actual upper split factor and the spherical inert transfer -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical PositiveBG
open DescentPrime Reduction SinglePlace PlaceRing Dwork.Hecke
universe u
set_option maxHeartbeats 6300000
set_option synthInstance.maxHeartbeats 4200000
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
variable [IsGalois K K'] {A₀ : ArtinInputs.{u}} {E : Arithmetic.{u}} {M : LocalFactors.Models.{u}}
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
set_option maxHeartbeats 4200000
variable {v : Place K} {y : Place K'}
variable [LinearOrder ι] {T : LocalSupport.Bijections R₂} {B : LocalTheorems.{u}}
variable {V : Copy Q}
variable {S : Set (Place K)} {π : (X.cusps K' n).Rep} {c : K' ≃ₐ[ℚ] K'}
open StringLabel SinglePlace.BaseChange
variable {Z : DiscreteFamily X K'} {D : LocalWD.Parameter (reference y) n}

open LocalSupport LocalWD.LinearLabels.Simultaneous
open Published Published.CuspidalModel

/-- One local classification per place for all uses in the transfer. -/
abbrev LocalProducts (Y : CuspidalData.{u}) :=
  ∀ {N : Type u} [Field N] [NumberField N] (y : Place N),
    SpehClassification
      (Y.correspondence.inverse.all (CuspidalData.inductionFromParameters Y Published.CuspidalModel.actualInduction)).models
      Y.symbols.family.weilSystem y

variable {Y : Published.CuspidalData.{u}} {A : Published.CuspidalModel.Family Y.factors}
variable [Nonempty (ULift.{u} (Fin n))] {hQ : usualCharts Q} {d : localSource Q}

omit [Nonempty (ULift.{u} (Fin n))] in
private theorem pull_resized {m : ℕ} (h : m = n) (hs : Completions.SplitAt J v)
    (Q₀ : Parameter (reference v) m) (y : Place K') (e : Reduction.below K y = v) :
    parameterCode (SplitPair.pull E hs (resized h Q₀) y e) =
      parameterCode (SplitPair.pull E hs Q₀ y e) := by
  subst n
  rfl

/-- Transfer on the selected projection. The source is the actual space
in the split chart pulled through the isomorphism of completed fields.
The hypothesis makes no comparison between Galois representations. -/
def selectedLabel (T : LocalSupport.Bijections R₂) (E : Arithmetic.{u}) (hQ : usualCharts Q)
    (hs : Completions.SplitAt J v) (U : localIrrep Q v) :
    IrrepLabel (selectedPrime J v) :=
  parameterCode ((T.atPlace (selectedPrime J v)).param
    (overUpper E hs (above_selected J v) (inChart hs U))
    (overUpper_simple E hs (above_selected J v) (inChart_simple hQ hs U)))

theorem selectedLabel.pull (hf : fieldCompatibility T E J) (hs : Completions.SplitAt J v)
    (U : localIrrep Q v) :
    selectedLabel T E hQ hs U = parameterCode (SplitPair.pull E hs
      (sourceParameter T hQ hs U) _ (above_selected J v)) := by
  unfold sourceParameter
  rw [pull_resized]
  exact code_of_label (hf hs (above_selected J v) (inChart hs U) (inChart_simple hQ hs U))

open BUFM.DefiniteWeight
namespace FiniteVector
variable {H : LocalProducts Y} {L : DiscreteFamily Y.packets.spectrum.catalogue K'}
variable {Ξ : InertDecompositions Q}

/-- At each split place, including ramified representations, use equality
of the normalized product with the upper representation in the chart. -/
def splitInduction (H : LocalProducts Y) (L : DiscreteFamily Y.packets.spectrum.catalogue K')
    (E : Arithmetic.{u}) (hQ : usualCharts Q) (d : localSource Q) : Prop :=
  ∀ (v : Place K) (hs : Completions.SplitAt J v),
    discreteProduct (H (selectedPrime J v)) L (selectedLabel Y.correspondence E hQ hs (d.parts v))

theorem splitInduction.read (hf : fieldCompatibility Y.correspondence E J)
    (h : splitInduction (Y:=Y) H L E hQ d) : oneSplitList (Y:=Y) L E hQ d := by
  intro v hs
  have he := h v hs
  rw [selectedLabel.pull hf] at he
  exact he.blocks

/-- At an inert spherical place only the total parameter is required to
be unramified. The polynomial comparison concerns this same representation. -/
def inertInduction (H : LocalProducts Y) (L : DiscreteFamily Y.packets.spectrum.catalogue K')
    (Ξ : InertDecompositions Q) (d : localSource Q) : Prop :=
  ∀ (y : Place K') (hs : ¬ Completions.SplitAt J (Reduction.below K y)),
    let v := Reduction.below K y
    HasFixed ((d.parts v).r.comp (Q.B.K v).subtype) →
    ∃ t : Twisted.Diag n, ∃ D : LocalWD.Parameter (reference y) n,
      ((Ξ.chart v hs).A.principal (Twisted.component t)).Constituent (d.parts v).r ∧
      D.unramified ∧ (D.r (frob (reference y))⁻¹).val.charpoly = (Twisted.square t).charpoly ∧
      discreteProduct (H y) L (parameterCode D)

omit [IsGalois K K'] [Nonempty (ULift.{u} (Fin n))] in
theorem inertInduction.read (h : inertInduction (Y:=Y) H L Ξ d) : inertBlocks L Ξ d := by
  intro y hs _ hf
  obtain ⟨t,D,ht,hu,he,hi⟩ := h y hs hf
  obtain ⟨q⟩ := hi.blocks
  exact ⟨t,ht,q.unramified hu,q.polynomial.trans he⟩

#print axioms splitInduction.read
#print axioms inertInduction.read

end FiniteVector
end Spherical
end Intrinsic
end DefiniteCatalogue
end BUFM.Primes.Marking.Ambient.Projection
end
