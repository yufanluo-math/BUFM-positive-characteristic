import CoreBatch10272
import CoreBatch10277
import CoreBatch00314
import CoreBatch00735
import CoreBatch00322


-- Positive.TransferBefore
section




/-! # Local data with the same twist at the auxiliary levels -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [DecidableEq ι]
    {ρ : GK K →* Point d ν} {O : Type u} [CommRing O] [IsLocalRing O]
    [IsDomain O] [IsDiscreteValuationRing O] {Q : ι → ι → Prop} {e : Symmetry Q Z}
    {χ : Z →* Oˣ} {s : GK K →* Point e χ} {f₀ : R →+* ResidueField O}

variable {p : ℕ} [Fact p.Prime]
    {F : Type u} [Field F] [Algebra O F] {r : cmGroup ρ →* Matrix ι ι F}
    {M I Y : Type u} [AddCommGroup M] [Module O M] [Fintype I]
    {b : Basis I O M} {c : Module.End O M}

open Isobaric
variable {T : Type u} {L : Catalogue S T}
    {ε ξ : GK K →* Fˣ} {b' b₀ : ℕ}

variable [TopologicalSpace F] [IsTopologicalRing F] {V₀ : Set (Place K)}
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 3100000


open Dwork.Hecke
variable {q : ℕ} {D : AngularData K}

omit [IsLocalRing O] [IsDomain O] [IsDiscreteValuationRing O]

open PositiveBG PositiveBG.AtCoefficient
variable [NumberField K] {D₀ : Curves.Valuation.{u} p} {κ : ℤ_[p] →+* D₀.D}
    {ψ : Z →* D₀.Dˣ} {θ : GK K →* D₀.Dˣ}

open Adeles Isobaric.Chamber
variable [Algebra D₀.D F] {j : ℂ ≃+* F}
open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.IntegralModel Patch.Coefficients
open Patch.IntegralHecke Patch.RawRing
variable {X : FullSpace L p b₀ ι D₀.D} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {τ₀ : X.WeightIndex → D₀.Dˣ} {η : Ω₀ →* D₀.Dˣ}
    {w : Full X.WeightIndex Ω₀ D₀.D p b' →+* F}


open BUFM.PositiveBG.AtCoefficient BUFM.Diagonal
variable {k : X.t}

variable {D₂ : UnitScalars S₀ τ₀ k} {q : L.oldGroup k →* Matrix ι ι F}

omit [Fintype Ω₀]


open Control.Adeles Periods Jacquet
variable {z : Factors X.WeightIndex Ω₀ p b' →* F}
    {u : X.t × Fin (Fintype.card ι) → F}
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 270000

open Control.Rectangle
variable {A : Type u} {P₀ : Adeles.Level A Y}
    {U₀ : X.t × Fin (Fintype.card ι) → Translates A}
    [MulAction (Factors X.WeightIndex Ω₀ p b') Y] {y : Y → F}

open Control.Cover
def TransferBefore (A : Type u) (b' : ℕ) (B : Primes.Ground L p ρ) (κ : ℤ_[p] →+* D₀.D) (θ : GK K →* D₀.Dˣ) (j : ℂ ≃+* F)
    (S₀ : X.Directions) (τ₀ : X.WeightIndex → D₀.Dˣ) (D₁ : ∀ k, UnitScalars S₀ τ₀ k)
    (η : Ω₀ →* D₀.Dˣ) {V₀ : Set (Place K)} (hv : ContainsP V₀ p)
    (R₀ : Representatives A (GoodIndex ρ V₀))
    (α : GoodIndex ρ V₀ → ℕ → F) :
    OnSpaces (Factors X.WeightIndex Ω₀ p b') A (X.t × Fin (Fintype.card ι)) F
      (cmGroup ρ →* Matrix ι ι F) :=
  fun {_} [_] P₀ U₀ s r ↦
    (∃ W : Transfer L ρ κ hv j, r = W.rep θ ∧ ∀ i : GoodIndex ρ V₀,
      W.LocalModel i.z P₀ (R₀.good i) s ∧ α i = W.complex.values j i.z) ∧
    (∀ k : X.t, ∃ c : OrdinaryPart (D₁ k) (r.comp (cmOld B k)) P₀ U₀ Ω₀ b',
      ∀ y ∈ s, c.Contains y) ∧
    OldSpace (Δ := Factors X.WeightIndex Ω₀ p b') X η r (fun k ↦ cmOld B k (X.away k).τ) P₀ s (MonoidHom.inr _ Ω₀)

variable {D₁ : ∀ k, UnitScalars S₀ τ₀ k} {R₀ : Representatives A (GoodIndex ρ V₀)}


variable [TopologicalSpace D₀.D] [CompactSpace D₀.D] [T2Space D₀.D] [IsTopologicalRing D₀.D]

omit [IsTopologicalRing F] in
theorem TransferBefore.implies {D : GoodLabels (GoodIndex ρ V₀) D₀.D}
    (hi : Continuous (algebraMap D₀.D F)) (h : Tate.Normalization κ ρ ψ θ)
    (hu : ∀ i, D.u i = θ i.z.φ⁻¹) (hv : ContainsP V₀ p) :
    ImpliesLocal (TransferBefore A b' B₀ κ θ j S₀ τ₀ D₁ η hv R₀)
      (DiscreteBefore (F := F) A b' B₀ ψ S₀ τ₀ D₁ η V₀ D R₀) := by
  intro Y _ P U s r α hr
  obtain ⟨⟨W,rfl,hw⟩,hr⟩ := hr
  refine ⟨⟨W.source hi h,fun i ↦ ?_⟩,hr⟩
  rw [hu]
  exact ⟨W.split hi h i.lift (hw i).1,(hw i).2⟩

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.TransferOnSubspaces
section




/-! # Restricting all unramified, ordinary and old input models to a subspace -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [DecidableEq ι]
    {ρ : GK K →* Point d ν} {O : Type u} [CommRing O] [IsLocalRing O]
    [IsDomain O] [IsDiscreteValuationRing O] {Q : ι → ι → Prop} {e : Symmetry Q Z}
    {χ : Z →* Oˣ} {s : GK K →* Point e χ} {f₀ : R →+* ResidueField O}

variable {p : ℕ} [Fact p.Prime]
    {F : Type u} [Field F] [Algebra O F] {r : cmGroup ρ →* Matrix ι ι F}
    {M I Y : Type u} [AddCommGroup M] [Module O M] [Fintype I]
    {b : Basis I O M} {c : Module.End O M}

open Isobaric
variable {T : Type u} {L : Catalogue S T}
    {ε ξ : GK K →* Fˣ} {b' b₀ : ℕ}

variable [TopologicalSpace F] [IsTopologicalRing F] {V₀ : Set (Place K)}
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 3100000


open Dwork.Hecke
variable {q : ℕ} {D : AngularData K}

omit [IsLocalRing O] [IsDomain O] [IsDiscreteValuationRing O]

open PositiveBG PositiveBG.AtCoefficient
variable [NumberField K] {D₀ : Curves.Valuation.{u} p} {κ : ℤ_[p] →+* D₀.D}
    {ψ : Z →* D₀.Dˣ} {θ : GK K →* D₀.Dˣ}

open Adeles Isobaric.Chamber
variable [Algebra D₀.D F] {j : ℂ ≃+* F}
open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.IntegralModel Patch.Coefficients
open Patch.IntegralHecke Patch.RawRing
variable {X : FullSpace L p b₀ ι D₀.D} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {τ₀ : X.WeightIndex → D₀.Dˣ} {η : Ω₀ →* D₀.Dˣ}
    {w : Full X.WeightIndex Ω₀ D₀.D p b' →+* F}


open BUFM.PositiveBG.AtCoefficient BUFM.Diagonal
variable {k : X.t}

variable {D₂ : UnitScalars S₀ τ₀ k} {q : L.oldGroup k →* Matrix ι ι F}

omit [Fintype Ω₀]


open Control.Adeles Periods Jacquet
variable {z : Factors X.WeightIndex Ω₀ p b' →* F}
    {u : X.t × Fin (Fintype.card ι) → F}
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 270000

open Control.Rectangle
variable {A : Type u} {P₀ : Adeles.Level A Y}
    {U₀ : X.t × Fin (Fintype.card ι) → Translates A}
    [MulAction (Factors X.WeightIndex Ω₀ p b') Y] {y : Y → F}

open Control.Cover
variable {D₁ : ∀ k, UnitScalars S₀ τ₀ k}
    {R₀ : Representatives A (GoodIndex ρ V₀)} {hv : ContainsP V₀ p}

omit [IsTopologicalRing F] in
theorem TransferBefore.restricts :
    PanelQuotient.Restricts (TransferBefore A b' B₀ κ θ j S₀ τ₀ D₁ η hv R₀) := by
  rintro Y _ P U s t r α ht ⟨⟨W,he,hs⟩,ho,ha⟩
  refine ⟨⟨W,he,fun i ↦ ⟨?_,(hs i).2⟩⟩,fun k ↦ ?_,ha.restrict ht⟩
  · obtain ⟨v⟩ := (hs i).1
    exact ⟨{ v with contains := fun y h ↦ v.contains y (ht h) }⟩
  · obtain ⟨c,hc⟩ := ho k
    exact ⟨c,fun y h ↦ hc y (ht h)⟩

end BUFM.Primes.Marking.Ambient.Projection

end
end
