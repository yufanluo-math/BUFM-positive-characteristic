import CoreBatch10579
import CoreBatch10577




/-! # The integral diamond transfer on the two auxiliary towers -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 54000000
set_option synthInstance.maxHeartbeats 2400000
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical Isobaric Dwork.Hecke
open PositiveBG PositiveBG.AtCoefficient Adeles Isobaric.Chamber
open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.Coefficients
open BUFM.Diagonal Jacquet CompactPoints Common Control.Cover PositiveBG.PlaceRing
open Iwahori.Alcove BUFM.PositiveBG.OrdinaryGroup
universe u
variable {K : Type u} [Field K] [NumberField K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [LinearOrder ι]
    {ρ : GK K →* Point d ν} {p : ℕ} [Fact p.Prime]
    {F : Type u} [Field F] {V₀ : Set (Place K)}
    {T : Type u} {L : Catalogue S T} {b₀ : ℕ}
    {D₀ : Curves.Valuation.{u} p}
    [Algebra D₀.D F] {z₀ : ℂ ≃+* F}
    {X : FullSpace L p b₀ ι D₀.D}
    [DecidableEq X.WeightIndex] {S₀ : X.Directions} {τ₀ : X.WeightIndex → D₀.Dˣ}
namespace UnitScalars.DeepAxes
variable {D₁ : ∀ k, UnitScalars S₀ τ₀ k} {j : ℕ} {r : LocalUnits X}
    {W : X.s → Panel.Place.{u}} {hj : OldDepth X j}
    {A : Type u}
    {Y₀ J : Type u}
    {T₀ : CompactPoints A} {U₀ : Subgroup T₀.H} {P₀ : Adeles.Level A Y₀}
    {R₀ : Representatives A (GoodIndex ρ V₀)}
    {W₁ : J → Panel.Place.{u}}
    [MulAction (primary X).GroupAt A] [MulAction (Panel.ProductGroup W ι) A]
    [MulAction (Panel.ProductGroup W₁ ι) A]
    {q : T₀.Part (Panel.ProductGroup W₁ ι)}
    {c₀ : T₀.Part (primary X).GroupAt} {o : T₀.Part (Panel.ProductGroup W ι)}
    {w₀ : (primary X).Shape} {v₀ : X.t}
    [CharZero F] {W' : T₀.SmoothPieces F}
open scoped Classical
open BUFM.Control.FixedDepth BUFM.Control.FixedDepth.AnyAux
variable {s₁ : X.t → ℕ} {hs₁ : ∀ v, 0 < s₁ v}


open BUFM.PositiveBG.PlaceRing.UnitLevel
variable (B : ThreeParts q c₀ o (lower X hs₁) (Panel.hyperspecial W₁ ι)
      (Panel.iw W ι) U₀ R₀ P₀)
    (C : Panel.Characters hj.params W)
    {Δ : Type u} [CommGroup Δ] [Finite Δ] (δ : Panel.iw W₁ ι →* Δ)
    (D₁ : ∀ k, UnitScalars S₀ τ₀ k) (r : LocalUnits X)
    (L₀ : GoodLabels (GoodIndex ρ V₀) D₀.D)


/-- Integral transfer from the retained Taylor–Wiles quotient to the
Iwahori site on the same ray, both before and after specialization. -/
def DiamondAt {i : ℕ} {t : X.t → ℕ} (h : DeepAxes D₁ i r t) (ht : ∀ v, 0 < t v) : Prop :=
  ∀ {M N : Type u} [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N]
    [MulAction (GroupOf X.WeightIndex (p^i) × oldGroup X j) M]
    [MulAction (GroupOf X.WeightIndex (p^i) × oldGroup X j × Δ) N]
    {S' : Site R₀ D₀.D (GroupOf X.WeightIndex (p^i) × oldGroup X j) M}
    {S'' : Site R₀ D₀.D (GroupOf X.WeightIndex (p^i) × oldGroup X j × Δ) N}
    {J' : Ray T₀ c₀ S'} {J'' : Ray T₀ c₀ S''},
    CartanAt (oldIwahori B C) h ht J' → CartanAt (awayWith B C δ) h ht J'' →
      S'.AuxTransfer S''

theorem diamond_at {i : ℕ} {t : X.t → ℕ} (h : DeepAxes D₁ i r t) (ht : ∀ v, 0 < t v)
    (reps : Lists (allFactors (primary X).N) (primary X).s R₀.positive) :
    DiamondAt B C δ D₁ r h ht := by
  intro M N _ _ _ _ _ _ S' S'' J' J'' dx dy
  exact dx.aux_transfer dy reps (fun _ ↦ rfl)

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.diamond_at
