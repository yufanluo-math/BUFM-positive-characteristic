import CoreBatch10519
import CoreBatch10527
import CoreBatch10355





/-! # The three towers on a disjoint auxiliary family with independent exponents -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 45000000
set_option synthInstance.maxHeartbeats 1700000
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
open CompactPoints UnitScalars UnitScalars.DeepAxes Jacquet Isobaric Isobaric.Chamber
open BUFM.Control.FixedDepth.AnyAux
universe u
namespace LocalIndices.Roster
variable {K K' ι Z T R : Type u} [Field K] [Field K'] [NumberField K]
    [Algebra K K'] [Fintype ι] [LinearOrder ι] [Group Z] [Field R]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)} {ν : Z →* Rˣ}
    {ρ : GK K →* Point d ν} {L : Catalogue S T} {J : FieldView K K'}
    {p b₀ : ℕ} [Fact p.Prime] [Fintype T]
    {C : ClassicalPrimes K p} {hS : S.Finite} {A₀ : Set ℕ} {N : Marking L p ρ C hS A₀}
    (D : Roster L ι J) {D₀ : Curves.Valuation.{u} p} {X : FullSpace L p b₀ ι D₀.D}
    (sp : ∀ z : FixedPlace N, Completions.SplitAt J z.z.v)
    {F : Type u} [Field F] {j : ℂ ≃+* F} {D' : Definite J (Fintype.card ι)}
    {M : SplitComponents ι D'} {A' : SplitModels ι D' F}
    [Algebra D₀.D F] [CharZero F]
    [DecidableEq X.WeightIndex] {S₀ : X.Directions} {τ₀ : X.WeightIndex → D₀.Dˣ}
    {D₁ : ∀ k, UnitScalars S₀ τ₀ k} {κ : ℤ_[p] →+* D₀.D} {θ : GK K →* D₀.Dˣ}
    {V₀ : Set (Place K)} {h : S ⊆ V₀} {Q : Type u} [Fintype Q]
    {W₁ : Q → Panel.Place.{u}} {l : ℕ}
open DefiniteCatalogue
attribute [local instance] act actOld
open scoped Classical

omit [DecidableEq X.WeightIndex] in
theorem primary_from_ready (hx : ExactSupport X) (hr : Ready S₀ τ₀ D₁ κ θ) (v₀ : X.t) :
    PrimaryBase X (D.c X) (D.o X) v₀ :=
  ⟨hx.1,hr.bound,D.faithful X v₀,D.near X,D.near_old X⟩

variable {D sp}

theorem FamilyInputs.towers [MulAction (Panel.ProductGroup W₁ ι) D.A]
    {q : D.model.Part (Panel.ProductGroup W₁ ι)}
    (P : D.FamilyInputs X sp h F q) (j₀ : ℂ ≃+* F)
    (hι : Function.Injective (algebraMap D₀.D F))
    (R₁ : ReciprocitySystem.{u}) (hj : OldDepth X l) (v₀ : X.t)
    (hx : ExactSupport X) (hr : Ready S₀ τ₀ D₁ κ θ)
    (a : Q → ℕ) (hd : ∀ k, p^(a k+b₀) ∣ Nat.card (W₁ k).K - 1)
    (δ : ∀ k, (W₁ k).Kˣ →* Multiplicative (ZMod (p ^ a k)))
    (hδ : ∀ k, Function.Surjective (δ k))
    (L₀ : GoodLabels (GoodIndex ρ V₀) D₀.D) :
    AuxiliaryTowers P.parts (oldUnits R₁ hj).chars
      (Panel.variableRetained (L:=W₁) (a:=a) δ ι) D₁ (primaryUnits R₁ X) L₀ := by
  obtain ⟨W,hw⟩ := P.pieces
  exact variable_three_levels P.parts (oldUnits R₁ hj).chars a δ D₁ (primaryUnits R₁ X) L₀
    hd hδ P.near (D.primary_from_ready hx hr v₀) P.positive j₀ hι hw
    (fun H ↦ P.models H _ _)

end LocalIndices.Roster
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.FamilyInputs.towers
