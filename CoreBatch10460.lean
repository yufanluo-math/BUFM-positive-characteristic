import CoreBatch10450
import CoreBatch10456
import CoreBatch10443


-- Positive.OneRationalComparisonForTheFullCohomologyOfTheLift
section



/-! # One rational comparison for the full cohomology of a moving lift -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

set_option maxHeartbeats 1200000


open Dwork.Fermat Dwork.Matching Dwork.Hecke Periods Jacquet Primes
namespace AtCoefficient
variable {p m q : ℕ} [Fact p.Prime] [NeZero m]
    {E L S : Type u} [Field E] [Field L]
    {ι : Type u} [Fintype ι] {s : ι → ZMod m}
    {ν : Slope E q} {α : ι → E}
    {G : Type u} [Group G] {a : ℕ → E}
    {D : Dwork.Numbers} {e : ι ≃ Dwork.Index D.r}
set_option maxHeartbeats 2500000


open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
variable [DecidableEq ι] {T : G →* GL ι E}
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 420000
open Bundle Weil
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 560000


open Origin.PrimeFiltration


namespace PrimeFieldFermat
variable (Y : PrimeFieldFermat p e E)


open CommonFibre Weil.Splitting.CrystalInput Projected
variable [Algebra ℚ_[p] E] {W : Type u} [Fintype W] [DecidableEq W]
open IntermediateField

namespace LocalExtension
variable {Y} (U : Y.LocalExtension) [IsAlgClosed E] [IsAlgClosure ℚ_[p] E]
    {A : Matrix Y.full.W Y.full.W E} {C : IntermediateField ℚ_[p] E}
    [FiniteDimensional ℚ_[p] C] [IsGalois ℚ_[p] C]

omit [DecidableEq ι] in
theorem labels_at (he : U.normal ≤ C) (i : Y.S × (U.firstFields he).J) (x : Y.L) :
    (U.firstFields he).τ i (Y.f i.1 x) = U.d Y.base x := by
  letI := U.scalars
  rw [← U.identify]
  exact ((U.firstFields he).extend i (LocalEmbeddings.localMap U.d he i.1 x)).symm.trans
    (LocalEmbeddings.evaluate U.d Y.base he i x)

def groundFibre (Z : Crystalline.RationalPeriods ℚ_[p] G)
    (u : symmetry (labels D e) E →* Matrix W W E)
    (V : G →* Matrix W W ℚ_[p]) (χ : G →* ℚ_[p]ˣ)
    (_hv : ∀ g z, Commute ((algebraMap ℚ_[p] E).mapMatrix (V g)) (u z)) : Prop :=
  ∃ ι₀ : Y.origin.K ≃ₐ[ℚ_[p]] Z.F, ∃ P : U.canonicalPeriods Z ι₀,
  Nonempty (U.localTate Z ι₀ χ P) ∧
  letI := U.scalars
  letI := U.t.toRingHom.toAlgebra
  letI := (Z.j.comp ι₀.toAlgHom).toRingHom.toAlgebra
  CoefficientFields.primeData Z (U.fullComparison Z ι₀ (U.wholeFromNatural Z ι₀ P))
    Y.rationalStep V Y.f (fun s ↦ (Y.deRham s).fil) Y.filtered.action u

theorem groundFibre.unprojected (Z : Crystalline.RationalPeriods ℚ_[p] G)
    (u : symmetry (labels D e) E →* Matrix W W E)
    (V : G →* Matrix W W ℚ_[p]) (χ : G →* ℚ_[p]ˣ)
    (hv : ∀ g z, Commute ((algebraMap ℚ_[p] E).mapMatrix (V g)) (u z))
    (H : U.groundFibre Z u V χ hv) : U.unprojected Z u V χ hv := by
  obtain ⟨ι₀,P,hT,h⟩ := H
  refine ⟨ι₀,P,hT,?_⟩
  intro C hc hg he _ _
  exact CoefficientFields.primeData.onAll (U.firstFields he) Z ι₀ V _ Y.f
    (U.labels_at he) h

end LocalExtension


end PrimeFieldFermat

end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.TheComparisonAtASectionWithOnlyTheReferenceLabels
section



/-! # Natural comparison using only the splitting at the Fermat point -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {A : Generators pr} {hz : IsPrimitiveRoot ζ D.m}

open Coefficient Crystalline
variable {B : Rings.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

namespace IntegralStalk
variable {X : Betti A e hz}

open Integral Integral.Diagonal Hypersurface
open RealCohomology.IntegralPencil.PrimeAction
open scoped Classical
variable (T : IntegralStalk X δ p) (C : ScalarChoice hz k p)

open GoodPencil
variable {β t : K} {v : Place K} (J : Path δ pr Q')
attribute [local instance] Middle.fibreResidue'
open Bundle Hodge
variable {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
    {ξ : V.Dˣ} (hx : IsPrimitiveRoot ξ D.m)
    (Φ : RationalTheory.{u})

structure ReferenceComparison (T : IntegralStalk X δ p) (J : Path δ pr Q') (β : K)
    (κ : ℤ_[p] ≃+* V.D) (hx : IsPrimitiveRoot ξ D.m)
    (Z : CompletionData ((localMap V).comp κ.toRingHom)) (τ : AlgebraicClosure K →+* Closure V.D) where
  variation : Diagonal.Reference (labels D e) (localMap V)
    (Hodge.label (RingHom.id (Closure V.D)) τ β) (localMap V ξ.val)
  overK : ∀ z i j, ∃ x : K, variation.point (variation.B.a z i j) = τ (algebraMap K _ x)
  degrees : ∀ m i j, ∃ x : K, variation.point (variation.B.d m i j) = τ (algebraMap K _ x)
  period : (variation.V → Z.C) ≃ₗ[Z.C] (X.W → Z.C)
  natural : ∀ (z : symmetry (labels D e) N) v,
    (Int.castRingHom Z.C).mapMatrix (X.a z.val) *ᵥ period v =
      period (((Z.i.comp variation.point).mapMatrix
        (variation.B.a (matchGroup (labels D e) hz hx z))) *ᵥ v)
  comparison : ∀ (α : Z.C ≃+* Z.C), Continuous α →
    (∀ z : ℤ_[p], α (Z.i (localMap V (κ z))) = Z.i (localMap V (κ z))) →
    ∀ g : GK K, (∀ x, α (Z.i (τ x)) = Z.i (τ (actOn g x))) →
    ∀ (j : ℤ) (v : variation.V → Z.C),
      (Z.i.comp variation.point).mapMatrix (variation.B.d j) *ᵥ v = v →
      (Z.i.comp (intoClosure (V:=V) κ.toRingHom)).mapMatrix (T.matrixAt (J.inside g)) *ᵥ
        (α ∘ period v) = Z.i (localMap V (κ (((epsilon K p g)^(-j)).val))) • period (α ∘ v)

namespace ReferenceComparison
variable {T J κ hx}
    {Z : CompletionData ((localMap V).comp κ.toRingHom)}
    {τ : AlgebraicClosure K →+* Closure V.D}
    (Y : T.ReferenceComparison J β κ hx Z τ)

def graded (hd : D.m ∣ p-1) : T.GradedComparison J β κ hx Z τ where
  variation := Y.variation.variation (inject_local V) (by
    have hu := group_unit (e:=e) κ hx hd
    rw [← Nat.card_eq_fintype_card] at hu
    exact hu)
  overK := Y.overK
  degrees := Y.degrees
  period := Y.period
  natural := Y.natural
  comparison := Y.comparison

end ReferenceComparison

def fromZero (β : K) (κ : ℤ_[p] ≃+* V.D) (hx : IsPrimitiveRoot ξ D.m) : Prop :=
  ∃ Z : CompletionData ((localMap V).comp κ.toRingHom),
    ∀ τ : AlgebraicClosure K →+* Closure V.D, Nonempty (T.ReferenceComparison J β κ hx Z τ)

omit [NumberField L] [NumberField N] [NumberField H] [Algebra L N] [Algebra L H] [Algebra N K] in
theorem fromZero.graded (hd : D.m ∣ p-1) (h : T.fromZero J β κ hx) :
    T.gradedHodge J β κ hx := by
  obtain ⟨Z,hZ⟩ := h
  refine ⟨Z,fun τ ↦ ?_⟩
  obtain ⟨Y⟩ := hZ τ
  exact ⟨Y.graded hd⟩

end IntegralStalk
end CharacterPair
end BUFM.PositiveBG

end
end
