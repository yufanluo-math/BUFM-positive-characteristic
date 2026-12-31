import CoreBatch10448
import CoreBatch10449
import CoreBatch10424
import CoreBatch10445


-- Positive.OnlyTheNaturalAdmissibilityMapsAtTheLocalPrime
section



/-! # The two directions for the natural maps at the local base -/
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

def canonicalPeriods (Z : Crystalline.RationalPeriods ℚ_[p] G) (ι₀ : Y.origin.K ≃ₐ[ℚ_[p]] Z.F) :=
  letI := U.scalars
  letI := U.t.toRingHom.toAlgebra
  letI := (Z.j.comp ι₀.toAlgHom).toRingHom.toAlgebra
  RationalDescent.Trivialization.FontaineData Y.L (RationalDescent.Integral.overFixed Z ι₀)
    Y.origin.σ U.localValue

def wholeFromNatural (Z : Crystalline.RationalPeriods ℚ_[p] G) (ι₀ : Y.origin.K ≃ₐ[ℚ_[p]] Z.F)
    (P : U.canonicalPeriods Z ι₀) : U.wholePeriods Z ι₀ := by
  letI := U.scalars
  letI := U.t.toRingHom.toAlgebra
  letI := (Z.j.comp ι₀.toAlgHom).toRingHom.toAlgebra
  exact P.wholeTest

def byNatural (Z : Crystalline.RationalPeriods ℚ_[p] G)
    (u : symmetry (labels D e) E →* Matrix W W E)
    (V : G →* Matrix W W ℚ_[p]) (χ : G →* ℚ_[p]ˣ)
    (hv : ∀ g z, Commute ((algebraMap ℚ_[p] E).mapMatrix (V g)) (u z)) : Prop :=
  ∃ ι₀ : Y.origin.K ≃ₐ[ℚ_[p]] Z.F, ∃ P : U.canonicalPeriods Z ι₀,
  ∀ (c : E) (l : symmetry (labels D e) E → E),
    IsIdempotentElem (combination u c l) →
    ∀ ha : IsIdempotentElem (combination Y.filtered.action c l),
    let A := combination Y.filtered.action c l
    let D₀ := Y.filtered.piece A
    ∀ k : ℤ,
    ∀ (C : IntermediateField ℚ_[p] E) [FiniteDimensional ℚ_[p] C] [IsGalois ℚ_[p] C],
      ∀ he : U.normal ≤ C, DefinedOver.data D₀ ⊆ C →
      ∀ (hc : c ∈ C) (hl : ∀ z, l z ∈ C),
      (∀ z, Coefficients.entries (u z) ⊆ C) →
      ∀ hu : ∀ z, Coefficients.entries (Y.filtered.action z) ⊆ C,
      (U.fields he (combination_entries _ hc hl hu)).measured
        ha (Y.rational_combo U.based c l) D₀ k Z ι₀ (combination u c l) V χ
          (commute_combination hv c l) (U.fullComparison Z ι₀ (U.wholeFromNatural Z ι₀ P))

theorem byNatural.byWhole (Z : Crystalline.RationalPeriods ℚ_[p] G)
    (u : symmetry (labels D e) E →* Matrix W W E)
    (V : G →* Matrix W W ℚ_[p]) (χ : G →* ℚ_[p]ˣ)
    (hv : ∀ g z, Commute ((algebraMap ℚ_[p] E).mapMatrix (V g)) (u z))
    (H : U.byNatural Z u V χ hv) : U.byWhole Z u V χ hv := by
  obtain ⟨ι₀,P,h⟩ := H
  exact ⟨ι₀,U.wholeFromNatural Z ι₀ P,h⟩

end LocalExtension


end PrimeFieldFermat

end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.TheUntwistedStalkAndOnePeriodBeforeEveryProjector
section



/-! # One Tate period for all projectors and all coefficient extensions -/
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

def localTate (Z : Crystalline.RationalPeriods ℚ_[p] G) (ι₀ : Y.origin.K ≃ₐ[ℚ_[p]] Z.F)
    (χ : G →* ℚ_[p]ˣ) (P : U.canonicalPeriods Z ι₀) :=
  letI := U.scalars
  letI := U.t.toRingHom.toAlgebra
  letI := (Z.j.comp ι₀.toAlgHom).toRingHom.toAlgebra
  RationalDescent.Trivialization.Twisting.Tate Z χ P.φ P.B.j.toRingHom P.Λ

def untwisted (Z : Crystalline.RationalPeriods ℚ_[p] G)
    (u : symmetry (labels D e) E →* Matrix W W E)
    (V : G →* Matrix W W ℚ_[p]) (χ : G →* ℚ_[p]ˣ)
    (hv : ∀ g z, Commute ((algebraMap ℚ_[p] E).mapMatrix (V g)) (u z)) : Prop :=
  ∃ ι₀ : Y.origin.K ≃ₐ[ℚ_[p]] Z.F, ∃ P : U.canonicalPeriods Z ι₀,
  Nonempty (U.localTate Z ι₀ χ P) ∧
  ∀ (c : E) (l : symmetry (labels D e) E → E),
    IsIdempotentElem (combination u c l) →
    ∀ ha : IsIdempotentElem (combination Y.filtered.action c l),
    let A := combination Y.filtered.action c l
    let D₀ := Y.filtered.piece A
    ∀ (C : IntermediateField ℚ_[p] E) [FiniteDimensional ℚ_[p] C] [IsGalois ℚ_[p] C],
      ∀ he : U.normal ≤ C, DefinedOver.data D₀ ⊆ C →
      ∀ (hc : c ∈ C) (hl : ∀ z, l z ∈ C),
      (∀ z, Coefficients.entries (u z) ⊆ C) →
      ∀ hu : ∀ z, Coefficients.entries (Y.filtered.action z) ⊆ C,
      (U.fields he (combination_entries _ hc hl hu)).measured
        ha (Y.rational_combo U.based c l) D₀ 0 Z ι₀ (combination u c l) V χ
          (commute_combination hv c l) (U.fullComparison Z ι₀ (U.wholeFromNatural Z ι₀ P))

theorem untwisted.byNatural (Z : Crystalline.RationalPeriods ℚ_[p] G)
    (u : symmetry (labels D e) E →* Matrix W W E)
    (V : G →* Matrix W W ℚ_[p]) (χ : G →* ℚ_[p]ˣ)
    (hv : ∀ g z, Commute ((algebraMap ℚ_[p] E).mapMatrix (V g)) (u z))
    (H : U.untwisted Z u V χ hv) : U.byNatural Z u V χ hv := by
  obtain ⟨ι₀,P,⟨H₀⟩,h⟩ := H
  refine ⟨ι₀,P,?_⟩
  intro c l hp ha
  dsimp only
  intro k C hc hg he hd hx hl hu hy
  let M := U.fields he (combination_entries Y.filtered.action hx hl hy)
  exact M.all_twists ha (Y.rational_combo U.based c l) _ k Z ι₀ (combination u c l)
    V χ (commute_combination hv c l) (U.fullComparison Z ι₀ (U.wholeFromNatural Z ι₀ P))
    H₀ (h c l hp ha C he hd hx hl hu hy)

end LocalExtension


end PrimeFieldFermat

end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.OneFullComparisonBeforeTakingAnyCommonIdempotent
section



/-! # One comparison for all symmetry summands at a fixed coefficient field -/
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

def firstFields (h : U.normal ≤ C) := U.fields (A:=0) h (fun _ _ ↦ C.zero_mem)

def unprojected (Z : Crystalline.RationalPeriods ℚ_[p] G)
    (u : symmetry (labels D e) E →* Matrix W W E)
    (V : G →* Matrix W W ℚ_[p]) (χ : G →* ℚ_[p]ˣ)
    (_hv : ∀ g z, Commute ((algebraMap ℚ_[p] E).mapMatrix (V g)) (u z)) : Prop :=
  ∃ ι₀ : Y.origin.K ≃ₐ[ℚ_[p]] Z.F, ∃ P : U.canonicalPeriods Z ι₀,
  Nonempty (U.localTate Z ι₀ χ P) ∧
  ∀ (C : IntermediateField ℚ_[p] E) [FiniteDimensional ℚ_[p] C] [IsGalois ℚ_[p] C],
    ∀ he : U.normal ≤ C,
    (∀ z, Coefficients.entries (u z) ⊆ C) →
    (∀ z, Coefficients.entries (Y.filtered.action z) ⊆ C) →
    (U.firstFields he).onAll Z ι₀ V (fun s ↦ (Y.deRham s).fil) Y.rationalStep
      (U.fullComparison Z ι₀ (U.wholeFromNatural Z ι₀ P)) Y.filtered.action u

theorem unprojected.untwisted (Z : Crystalline.RationalPeriods ℚ_[p] G)
    (u : symmetry (labels D e) E →* Matrix W W E)
    (V : G →* Matrix W W ℚ_[p]) (χ : G →* ℚ_[p]ˣ)
    (hv : ∀ g z, Commute ((algebraMap ℚ_[p] E).mapMatrix (V g)) (u z))
    (H : U.unprojected Z u V χ hv) : U.untwisted Z u V χ hv := by
  obtain ⟨ι₀,P,hT,h⟩ := H
  refine ⟨ι₀,P,hT,?_⟩
  intro c l hp ha
  dsimp only
  intro C hc hg he _ hx hl hu hy
  let M := U.fields he (combination_entries Y.filtered.action hx hl hy)
  exact CoefficientFields.onAll.summand (M:=U.firstFields he) (Z:=Z)
    (D:=fun s ↦ (Y.deRham s).fil) ι₀ χ c l ha (Y.rational_combo U.based c l)
    (commute_combination hv c l) M.P M.lift hp
    ⟨(⟨c,hx⟩ : C),rfl⟩ (fun z ↦ ⟨(⟨l z,hl z⟩ : C),rfl⟩) (h C he hu hy)

end LocalExtension


end PrimeFieldFermat

end AtCoefficient
end BUFM.PositiveBG

end
end
