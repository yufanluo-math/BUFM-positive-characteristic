import Packed743.B0050
import CoreBatch00610
import CoreBatch10020
import CoreBatch10459


-- MergedSeries
section



/-! # Concatenating the cuspidal factors in lexicographic order -/

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u v w
set_option maxHeartbeats 8900000
set_option synthInstance.maxHeartbeats 860000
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

open Jacquet.Support Jacquet.Parabolic.DiagonalLevi
open scoped Classical TensorProduct
open FullComponents
namespace LocalSpace


variable {I : Type u} [LinearOrder I] [Fintype I] {D₁ : I → Type u}
    [∀ i, LinearOrder (D₁ i)] [∀ i, Fintype (D₁ i)]
    {V : LocalSpace (panel v) ι} {U : Listing (panel v).Fˣ (Fintype.card ι)}

open Jacquet.Parabolic.Blocks
open scoped Multiplicative


open Jacquet.Parabolic.Blocks.Nested
variable [Nonempty ι] [∀ i, Nonempty (D₁ i)] (d : Jacquet.Parabolic.Blocks ι D₁)
    (S : ∀ i, CuspidalSeries v (D₁ i))

def merged : CuspidalSeries v ι where
  indices := (Σₗ i, (S i).indices)
  dims t := (S t.1).dims t.2
  blocks := refineBlocks d (fun i ↦ (S i).blocks)
  reps t := (S t.1).reps t.2
  cusps t := (S t.1).cusps t.2
  chars t := (S t.1).chars t.2
  central t := (S t.1).central t.2

def numbering : (Σ i, (S i).indices) ≃ (merged d S).indices := toLex

theorem merged_size (i : I) (j : (S i).indices) :
    (S i).size j = (merged d S).size (numbering d S ⟨i,j⟩) := rfl

theorem merged_center (i : I) (j : (S i).indices) :
    (S i).chars j = (merged d S).chars (numbering d S ⟨i,j⟩) := rfl

end LocalSpace
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- SmoothTransitivity
section



/-! # Induction in stages for the actual cuspidal series at each finite place -/

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u v w
set_option maxHeartbeats 8900000
set_option synthInstance.maxHeartbeats 860000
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

open Jacquet.Support Jacquet.Parabolic.DiagonalLevi
open scoped Classical TensorProduct
open FullComponents
namespace LocalSpace


variable {I : Type u} [LinearOrder I] [Fintype I] {D₁ : I → Type u}
    [∀ i, LinearOrder (D₁ i)] [∀ i, Fintype (D₁ i)]
    {V : LocalSpace (panel v) ι} {U : Listing (panel v).Fˣ (Fintype.card ι)}

open Jacquet.Parabolic.Blocks
open scoped Multiplicative


open Jacquet.Parabolic.Blocks.Nested

theorem smooth_transitivity (w : Place K) : stages w := by
  intro I ι _ _ _ _ _ D _ _ _ d S
  letI := (placeTopology w).top
  letI := (placeTopology w).ring
  let D₀ := tower d (fun i ↦ (S i).blocks) (panel w) (panelVal w) (normScale w)
    (fun i j ↦ ((S i).reps j).compact) (fun i j ↦ ((S i).reps j).r) (placeTopology w)
  refine ⟨merged d S, numbering d S, D₀.equivalence,merged_size d S,merged_center d S,?_⟩
  exact D₀.intertwines

end LocalSpace
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- MaximalCuspidal
section



/-! # The cuspidal embedding at an arbitrary finite place -/

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u v w
set_option maxHeartbeats 8900000
set_option synthInstance.maxHeartbeats 860000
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

open Jacquet.Support Jacquet.Parabolic.DiagonalLevi
open scoped Classical TensorProduct
open FullComponents
namespace LocalSpace


variable {I : Type u} [LinearOrder I] [Fintype I] {D₁ : I → Type u}
    [∀ i, LinearOrder (D₁ i)] [∀ i, Fintype (D₁ i)]
    {V : LocalSpace (panel v) ι} {U : Listing (panel v).Fˣ (Fintype.card ι)}

open Jacquet.Parabolic.Blocks
open scoped Multiplicative


theorem maximal_cuspidal (v : Place K) : cuspidalEmbedding v := by
  letI := (placeTopology v).top
  letI := (placeTopology v).ring
  letI : IsAlgClosed (ULift.{u} ℂ) := LocalWD.copyClosed
  letI : CharZero (ULift.{u} ℂ) := (complexLift.{u}).symm.toRingHom.charZero
  haveI : Uncountable ℂ := Complex.ofReal_injective.uncountable
  haveI : Uncountable (ULift.{u} ℂ) := complexLift.injective.uncountable
  intro ι _ _ _ V h
  obtain ⟨C,⟨D⟩⟩ := Jacquet.Parabolic.Cut.exists_inducing (r:=V.r)
    (placeTopology v) (panelVal v) (normScale v) h
  let t (i : C.I) : LocalSpace (panel v) (C.D i) :=
    ⟨(D.W i).space,D.s i⟩
  choose a ha using D.central
  let b (i : C.I) : (panel v).Fˣ →* ℂ :=
    complexLift.symm.toMonoidHom.comp (a i)
  have hb (i) : (t i).centralAction (b i) := by
    intro z x
    change D.s i _ x = complexLift (complexLift.symm (a i z)) • x
    rw [RingEquiv.apply_symm_apply]
    exact ha i z x
  have hc (i) : (t i).isCuspidal := by
    refine ⟨D.smooth i,?_⟩
    intro J _ _ ht E _ _ _ d
    exact D.cusp i ⟨J,E,d⟩ ht
  let S : CuspidalSeries v ι :=
    ⟨C.I,C.D,C.d,t,hc,b,hb⟩
  obtain ⟨f,hi,he⟩ := D.embed h
  exact ⟨S,f,hi,he⟩

end LocalSpace
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

end
