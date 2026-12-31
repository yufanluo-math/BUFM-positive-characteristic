import CoreBatch10287
import CoreBatch10299
import CoreBatch10316
import CoreBatch10298
import CoreBatch00322
import CoreBatch00303
import CoreBatch10283
import CoreBatch00295
import CoreBatch00195
import CoreBatch00732
import CoreBatch10290


-- Positive.SmoothTransfers
section





/-! # One global decomposition, used for both the level with no marks and the improved levels -/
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
open Patch.IntegralHecke Patch.RawRing Control.Cover
variable {X : FullSpace L p b₀ ι D₀.D} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {τ₀ : X.WeightIndex → D₀.Dˣ} {η : Ω₀ →* D₀.Dˣ}
    {s₀ : GK K →* Point e ψ} {D₁ : ∀ k, UnitScalars S₀ τ₀ k}
    {A₁ X₁ : Type u} {A : Set ℕ} [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {N : Marking L p ρ C hS A} [DecidableEq N.J]
    {R₀ : Representatives A₁ (FixedPlace N)} {P₁ : Adeles.Level A₁ X₁}
    {T₀ : CompactPoints A₁} {C₀ : Grid.{u}} [MulAction C₀.GroupAt A₁] {u₀ : ℕ}
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 300000

def SmoothTransfers (T₀ : CompactPoints A₁) (C₀ : Grid.{u}) [MulAction C₀.GroupAt A₁]
    (R₀ : Representatives A₁ (FixedPlace N)) (P₁ : Adeles.Level A₁ X₁)
    (κ : ℤ_[p] →+* D₀.D) (θ : GK K →* D₀.Dˣ) (j : ℂ ≃+* F) (hs : ContainsP S p)
    (s₀ : GK K →* Point e ψ)
    (B₀ : Primes.Ground L p ρ) (S₀ : X.Directions) (τ₀ : X.WeightIndex → D₀.Dˣ)
    (D₁ : ∀ k, UnitScalars S₀ τ₀ k) (η : Ω₀ →* D₀.Dˣ) (u₀ : ℕ) : Prop :=
  ∀ a b' : ℕ, 0 < a → 0 < b' → ∀ m, ∀ hd : AtDepth N m a u₀,
    let h : S ⊆ expand S (N.run.y m) := Set.subset_union_left
    SmoothTower T₀ C₀ p a b' X.WeightIndex Ω₀ (inertiaMarks N m)
      (markedWeights (factorAt N θ) hd) u₀ hd (R₀.reindex (toFixed N h)) P₁
      (coset_labels h (factorAt N θ) s₀) GoodIndex.g
      (TransferOnComponents T₀ b' B₀ κ θ j S₀ τ₀ D₁ η (expand_p hs h) (R₀.reindex (toFixed N h)))
      (markSites N m)

variable {W : T₀.SmoothPieces F} {hs : ContainsP S p}

def BaseModels (L : Catalogue S T) {N : Marking L p ρ C hS A}
    (T₀ : CompactPoints A₁)
    (R₀ : Representatives A₁ (FixedPlace N)) (U : Subgroup T₀.H)
    (κ : ℤ_[p] →+* D₀.D) (hs : ContainsP S p) (j : ℂ ≃+* F) : Prop :=
  ∀ D : Submodule F (A₁ → F), ∀ a : T₀.AutomorphicPart D,
    Jacquet.FixSpace (F:=F) (V:=↥D) (a.whole.comp U.subtype) ≠ ⊥ → ∃ V : Transfer L ρ κ hs j,
    ∀ z : FixedPlace N, V.Unramified z.z U (R₀.good z) a

omit [IsTopologicalRing F] [DecidableEq N.J] in
theorem BaseModels.decomposition [CharZero F] {U : Subgroup T₀.H}
    (h : BaseModels L T₀ R₀ U κ hs j) (hw : ∀ i, T₀.AutomorphicPart (W.space i))
    (hl : T₀.At P₁ U) :
    DiscreteDecomposition L R₀ P₁ κ hs j := by
  letI := T₀.act
  refine ⟨W.index,Adeles.Pieces.restricted P₁ W.space,(W.at_level hl).independent,W.complete hl,?_⟩
  intro i hi
  obtain ⟨V,hV⟩ := h _ (hw i) ((hw i).contributes hl hi)
  exact ⟨V,fun z ↦ (hV z).model hl hi⟩

omit [IsTopologicalRing F] in
theorem SmoothTransfers.spaces [CharZero F] [IsAlgClosed F]
    (hw : ∀ i, T₀.AutomorphicPart (W.space i))
    (h : SmoothTransfers T₀ C₀ R₀ P₁ κ θ j hs s₀ B₀ S₀ τ₀ D₁ η u₀) :
    SpaceTransfers T₀ C₀ R₀ P₁ κ θ j hs s₀ B₀ S₀ τ₀ D₁ η u₀ :=
  fun a b ha hb m hd ↦ (h a b ha hb m hd).spaces j TransferOnComponents.to_level TransferBefore.restricts hw

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.ProductTransfers
section



/-! # Level transfer from raw product subgroups and individual automorphic parts -/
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
open Patch.IntegralHecke Patch.RawRing Control.Cover
variable {X : FullSpace L p b₀ ι D₀.D} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {τ₀ : X.WeightIndex → D₀.Dˣ} {η : Ω₀ →* D₀.Dˣ}
    {s₀ : GK K →* Point e ψ} {D₁ : ∀ k, UnitScalars S₀ τ₀ k}
    {A₁ X₁ : Type u} {A : Set ℕ} [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {N : Marking L p ρ C hS A} [DecidableEq N.J]
    {R₀ : Representatives A₁ (FixedPlace N)} {P₁ : Adeles.Level A₁ X₁}
    {T₀ : CompactPoints A₁} {C₀ : Grid.{u}} [MulAction C₀.GroupAt A₁] {u₀ : ℕ}
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 300000

def ProductTransfers (T₀ : CompactPoints A₁) (C₀ : Grid.{u}) [MulAction C₀.GroupAt A₁]
    (R₀ : Representatives A₁ (FixedPlace N)) (P₁ : Adeles.Level A₁ X₁)
    (κ : ℤ_[p] →+* D₀.D) (θ : GK K →* D₀.Dˣ) (j : ℂ ≃+* F) (hs : ContainsP S p)
    (B₀ : Primes.Ground L p ρ) (S₀ : X.Directions) (τ₀ : X.WeightIndex → D₀.Dˣ)
    (D₁ : ∀ k, UnitScalars S₀ τ₀ k) (η : Ω₀ →* D₀.Dˣ) (u₀ : ℕ) : Prop :=
  ∀ a b' : ℕ, 0 < a → 0 < b' → ∀ m, ∀ hd : AtDepth N m a u₀,
    let h : S ⊆ expand S (N.run.y m) := Set.subset_union_left
    ProductTower T₀ C₀ p a b' X.WeightIndex Ω₀ (inertiaMarks N m)
      (markedWeights (factorAt N θ) hd) u₀ hd (R₀.reindex (toFixed N h)) P₁
      (TransferOnComponents T₀ b' B₀ κ θ j S₀ τ₀ D₁ η (expand_p hs h) (R₀.reindex (toFixed N h)))
      (markSites N m)

variable {hs : ContainsP S p}

omit [IsTopologicalRing F] in
theorem ProductTransfers.smooth
    (h : ProductTransfers T₀ C₀ R₀ P₁ κ θ j hs B₀ S₀ τ₀ D₁ η u₀) :
    SmoothTransfers T₀ C₀ R₀ P₁ κ θ j hs s₀ B₀ S₀ τ₀ D₁ η u₀ :=
  fun a b ha hb m hd ↦ (h a b ha hb m hd).smooth

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.LocalDefiniteLevels
section




/-! # Matrix levels from individual local constituents on the definite group -/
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
open Patch.IntegralHecke Patch.RawRing Control.Cover
variable {X : FullSpace L p b₀ ι D₀.D} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {τ₀ : X.WeightIndex → D₀.Dˣ} {η : Ω₀ →* D₀.Dˣ}
    {s₀ : GK K →* Point e ψ} {D₁ : ∀ k, UnitScalars S₀ τ₀ k}
    {A₁ X₁ : Type u} {A : Set ℕ} [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {N : Marking L p ρ C hS A} [DecidableEq N.J]
    {R₀ : Representatives A₁ (FixedPlace N)} {P₁ : Adeles.Level A₁ X₁}
    {T₀ : CompactPoints A₁} {C₀ : Grid.{u}} [MulAction C₀.GroupAt A₁] {u₀ : ℕ}
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 300000

open DescentPrime Reduction
variable {K' : Type u} [Field K'] [NumberField K'] [Algebra K K'] {J : FieldView K K'}
    {u : Auxiliary ρ S p} {D' : Definite J (Fintype.card ι)}
    {B : cmGroup ρ → Matrix ι ι D₀.D}
    {W₀ : C₀.Shape} {U₀ V : Subgroup T₀.H} {c₀ : T₀.Part C₀.GroupAt}

variable [TopologicalSpace D₀.D] [CompactSpace D₀.D] [T2Space D₀.D] [IsTopologicalRing D₀.D] 
    [Nonempty ι] [CharZero F] [IsAlgClosed F] [Algebra.IsAlgebraic D₀.D F] [T2Space F]
    {M : SplitComponents ι D'} {hs : ContainsP S p}
inductive LocalDefiniteLevels (N : Marking L p ρ C hS A) [DecidableEq N.J]
    (B₀ : Primes.Ground L p ρ)
    (S₀ : X.Directions) (τ₀ : X.WeightIndex → D₀.Dˣ) (D₁ : ∀ k, UnitScalars S₀ τ₀ k)
    (κ : ℤ_[p] →+* D₀.D) (θ : GK K →* D₀.Dˣ)
    (M : SplitComponents ι D') (j : ℂ ≃+* F) (hs : ContainsP S p) : Prop
  | forms {A₁ X₁ Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀]
    (R₀ : Representatives A₁ (FixedPlace N)) (P₁ : Adeles.Level A₁ X₁)
    (η : Ω₀ →* D₀.Dˣ)
    (hΩ : IsPGroup p Ω₀)
    (T₀ : CompactPoints A₁) [NonarchimedeanGroup T₀.H] (C₀ : Grid.{u}) [MulAction C₀.GroupAt A₁]
    [Fintype C₀.V] [Nonempty C₀.ι] {W₀ : C₀.Shape}
    [TopologicalSpace C₀.GroupAt] [IsTopologicalGroup C₀.GroupAt]
    (hp : Lists (allFactors C₀.N) C₀.s R₀.positive)
    {U₀ V : Subgroup T₀.H} {c₀ : T₀.Part C₀.GroupAt}
    (he : CompactPoints.OrdinaryLevel c₀ W₀ R₀ P₁ U₀)
    (hb : CompactPoints.Box c₀ U₀ (allFactors W₀.K) V)
    (hi₀ : Continuous c₀.incl)
    (hf : M.LocalComponents S p c₀ U₀ V j R₀)
    (hd : BaseModels L T₀ R₀ U₀ κ hs j)
    {u₀ : ℕ} (ht : ProductTransfers T₀ C₀ R₀ P₁ κ θ j hs B₀ S₀ τ₀ D₁ η u₀)

omit [NumberField K'] in
theorem LocalDefiniteLevels.matrices (hi : Function.Injective (algebraMap D₀.D F))
    (hu : Continuous (algebraMap D₀.D F)) {π : D'.linear} (hg : M.Initial S B j π)
    (ha : Admissible J S u.ℓ) (a : D'.Inputs u) (hc : SplitComponents.Compatible θ B s₀)
    (h : Tate.Normalization κ ρ ψ θ)
    (hl : LocalDefiniteLevels N B₀ S₀ τ₀ D₁ κ θ M j hs) :
    MatrixLevels N B₀ s₀ S₀ τ₀ D₁ := by
  cases hl with
  | forms R₀ P₁ η hΩ T₀ C₀ hp he hb hi₀ hf hd ht =>
    obtain ⟨W,hw⟩ := he.level.decomposition j
    haveI := he.level.finite
    obtain ⟨I,f,d,T',V₁,r,hr⟩ := (hd.decomposition hw he.level).source hu h
    exact .spaces R₀ P₁ (factorAt N θ) η V₁ r hi hu hΩ T₀ C₀ hp he
      (hg.local_descent ha a hc he.level hb hi₀ hf) hr
      (((ht.smooth (s₀:=s₀)).spaces hw).spectral.matrices hu h)

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.DefiniteCatalogue
section




/-! # The definite spectrum and its linear-group comparison, independent of level data -/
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
open Patch.IntegralHecke Patch.RawRing Control.Cover
variable {X : FullSpace L p b₀ ι D₀.D} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {τ₀ : X.WeightIndex → D₀.Dˣ} {η : Ω₀ →* D₀.Dˣ}
    {s₀ : GK K →* Point e ψ} {D₁ : ∀ k, UnitScalars S₀ τ₀ k}
    {A₁ X₁ : Type u} {A : Set ℕ} [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {N : Marking L p ρ C hS A} [DecidableEq N.J]
    {R₀ : Representatives A₁ (FixedPlace N)} {P₁ : Adeles.Level A₁ X₁}
    {T₀ : CompactPoints A₁} {C₀ : Grid.{u}} [MulAction C₀.GroupAt A₁] {u₀ : ℕ}
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 300000

open DescentPrime Reduction
variable {K' : Type u} [Field K'] [NumberField K'] [Algebra K K'] {J : FieldView K K'}
    {u : Auxiliary ρ S p} {D' : Definite J (Fintype.card ι)}
    {B : cmGroup ρ → Matrix ι ι D₀.D}
    {W₀ : C₀.Shape} {U₀ V : Subgroup T₀.H} {c₀ : T₀.Part C₀.GroupAt}

open SinglePlace
variable {A₀ : Spectra.{u}} {Φ : WeilSpectrum A₀}

structure DefiniteCatalogue.{a} where
  group : ∀ {K K' : Type a} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    (J : FieldView K K') (n : ℕ), Definite J n
  components : ∀ {K K' : Type a} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    (J : FieldView K K') (ι : Type a) [Fintype ι], SplitComponents ι (group J (Fintype.card ι))

namespace DefiniteCatalogue

variable (D : DefiniteCatalogue.{u})

def descends : Prop :=
  ∀ {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    {ι Z R : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Group Z] [Field R]
    {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Rˣ} {ρ : GK K →* Point d ν}
    {S : Set (Place K)} {p : ℕ} [Fact p.Prime]
    (J : FieldView K K') (u : Auxiliary ρ S p), Admissible J S u.ℓ →
    Nonempty ((D.group J (Fintype.card ι)).Inputs u)

def realizes (Φ : WeilSpectrum A₀) : Prop :=
  ∀ {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    (J : FieldView K K') {S : Set (Place K)} {ℓ : ℕ}, Admissible J S ℓ →
    ∀ (κ : ℤ_[p] →+* V.D) (r : GK K' →* GL ι V.D)
    (T' : WeilInertia K' (Fintype.card ι)), Φ.occurs J κ r T' →
    ∃ (c : Coefficient.Comparison V.D) (π : (D.group J (Fintype.card ι)).linear),
      (D.components J ι).Attached c.j (fun x ↦ (r x).val) T' π

end DefiniteCatalogue

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.PacketAtEachPlace
section




/-! # Local comparison on the linear group at the primes of the CM field -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Coefficient
variable {r : GK N →* GL ι V.D} {P : Packet N (Fintype.card ι)}
    {T : Packet K (Fintype.card ι)} {c : Coefficient.Comparison V.D}

open OrderedFlag Avoidance
variable {t : GK N →* GL ι (Coefficient.Closure V.D)}

open DescentPrime Primes.Marking.Ambient.Projection
variable {D : Definite Q (Fintype.card ι)} {M : SplitComponents ι D} {π : D.linear}

def TrivialOver (_Q : FieldView L N) (T : WeilInertia N n) (v : Place L) : Prop :=
  ∀ y : Place N, Reduction.below L y = v → ∀ w hw, T.act y w hw = 1

omit [LinearOrder ι] in
theorem trivial_over {v : Place L} (h : WeilSpectrum.TrivialAt (ι := ι) P.finitePart Q v) :
    TrivialOver Q P.finitePart v := by
  intro y hy w hw
  apply MonoidHom.ext
  intro g
  have he := Q.above_below hw
  rw [hy] at he
  exact h _ he g.val (Q.inert_down g.prop) y w hw g.prop

/-- Local-global compatibility for an attached semisimple representation.
The last equality concerns Frobenius elements of the CM field, with the
split places indexed by compatible prolongations. -/
structure LocalData (M : SplitComponents ι D) (π : D.linear) (c : Coefficient.Comparison V.D)
    (P : Packet N (Fintype.card ι)) (t : GK N →* GL ι (Coefficient.Closure V.D)) :
    Prop extends Attached c P t where
  cusp : D.RACSDC π
  weight : D.weightAt π = D.unit
  good : ∀ v, Primes.below v ≠ p →
    (∀ y : Place N, Reduction.below L y = v → Primes.Unramified t y) →
    D.unramified v (D.atPlace π v)
  special : ∀ v, Primes.below v = p → TrivialOver Q P.finitePart v →
    M.steinberg v (D.atPlace π v)
  types : ∀ v, Primes.below v ≠ p → TrivialOver Q P.finitePart v →
    M.iwahori v (D.atPlace π v)
  frob : ∀ (z : Frobenius L) (f : Frobenius N), Primes.below z.v ≠ p →
    D.unramified z.v (D.atPlace π z.v) → f.w = Q.transfer z.w →
    Reduction.below L f.v = z.v → Primes.norm f.v = Primes.norm z.v →
    (t f.φ⁻¹).val.charpoly =
      ((ComplexRoots.root c.j.toRingHom z.v).val ^ (Fintype.card ι - 1) •
        diagonal (M.parameters c.j z (D.atPlace π z.v))).charpoly

end BaseChange

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.PacketAtTheLattice
section


/-! # Passing local comparison to any integral realization with the same good traces -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Coefficient
variable {r : GK N →* GL ι V.D} {P : Packet N (Fintype.card ι)}
    {T : Packet K (Fintype.card ι)} {c : Coefficient.Comparison V.D}

open OrderedFlag Avoidance
variable {t : GK N →* GL ι (Coefficient.Closure V.D)}

open DescentPrime Primes.Marking.Ambient.Projection
variable {D : Definite Q (Fintype.card ι)} {M : SplitComponents ι D} {π : D.linear}

omit [Fact p.Prime] in
theorem LocalData.lattice [Nonempty ι] (a : LocalData M π c P t) (h : Matches c P r)
    (C : Chebotarev N) : M.Attached c.j (fun g ↦ (r g).val) P.finitePart π := by
  refine ⟨a.cusp,a.weight,?_,?_,?_,?_⟩
  · intro v hv hu
    apply a.good v hv
    intro y hy w hw g hg
    have he := Q.above_below hw
    rw [hy] at he
    exact MonoidHom.mem_ker.mp
      (h.kernel a.toAttached C (show g ∈ r.ker from Units.ext (hu _ he g (Q.inert_down hg))))
  · exact fun v hv ht ↦ a.special v hv (trivial_over ht)
  · exact fun v hv ht ↦ a.types v hv (trivial_over ht)
  intro z hz hu g hg
  obtain ⟨f,hf,hv,hn,he⟩ := RelativeFrobenius.lift Q z hg
  change ((algebraMap V.D (Coefficient.Closure V.D)).mapMatrix (r g).val).charpoly = _
  rw [h.polynomial a.toAttached C,← he]
  exact a.frob z f hz hu hf hv hn

def Packets.compatibility (D : Packets.{u}) (U : DefiniteCatalogue.{u}) : Prop :=
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    (Q : FieldView L N) {S : Set (Place L)} {d : ℕ}, Admissible Q S d →
    ∀ (c : Coefficient.Comparison V.D) (P : Packet N (Fintype.card ι)), D.cusp Q p P →
    ∃ π t, LocalData (U.components Q ι) π c P t

theorem Packets.realizes {D : Packets.{u}} {U : DefiniteCatalogue.{u}}
    (h : D.compatibility U) (E : Arithmetic.{u}) (A₀ : Spectra.{u}) :
    U.realizes (D.spectrum A₀) := by
  intro L N _ _ _ _ _ ι _ _ _ p _ V _ Q S d ha κ r H ht
  obtain ⟨c,P,hP,hr,rfl⟩ := ht
  obtain ⟨π,t,hπ⟩ := h Q ha c P hP
  exact ⟨c,π,hπ.lattice hr (E.fields.split N)⟩

end BaseChange

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.MonodromySeries
section



/-! # Detecting the monodromy operator from the truncated exponential -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Coefficient
variable {r : GK N →* GL ι V.D} {P : Packet N (Fintype.card ι)}
    {T : Packet K (Fintype.card ι)} {c : Coefficient.Comparison V.D}

open OrderedFlag Avoidance
variable {t : GK N →* GL ι (Coefficient.Closure V.D)}

open DescentPrime Primes.Marking.Ambient.Projection
variable {D : Definite Q (Fintype.card ι)} {M : SplitComponents ι D} {π : D.linear}

namespace LocalComparison
variable {y : Place N} {w : RootIdeal N}

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def tail (X : Square n) : Square n :=
  ∑ i ∈ Finset.range n, ((Nat.factorial (i + 2) : ℂ)⁻¹) • X^i

/-- Truncated after degree n+1, with two redundant degrees for n by n
nilpotent matrices. This factorization works in dimension one as well. -/
def series (X : Square n) := 1 + X * (1 + X * tail X)

theorem commutes (X : Square n) : Commute X (tail X) :=
  Commute.sum_right _ _ _ fun i _ ↦ ((Commute.refl X).pow_right i).smul_right _

theorem series_zero (n : ℕ) : series (0 : Square n) = 1 := by
  rw [series,zero_mul,add_zero]

theorem detects {X : Square n} {a : ℂ} (hn : IsNilpotent X)
    (ha : a ≠ 0) (he : series (a • X) = 1) : X = 0 := by
  have hu := ((commutes (a • X)).isNilpotent_mul_left (hn.smul a)).isUnit_one_add
  have h : a • X = 0 := by
    apply hu.mul_right_cancel
    rw [zero_mul]
    unfold series at he
    exact add_left_cancel (he.trans (add_zero _).symm)
  exact (smul_eq_zero.mp h).resolve_left ha

end LocalComparison

end BaseChange

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.FinitePartTest
section


/-! # Separating tame monodromy from the finite inertia representation -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Coefficient
variable {r : GK N →* GL ι V.D} {P : Packet N (Fintype.card ι)}
    {T : Packet K (Fintype.card ι)} {c : Coefficient.Comparison V.D}

open OrderedFlag Avoidance
variable {t : GK N →* GL ι (Coefficient.Closure V.D)}

open DescentPrime Primes.Marking.Ambient.Projection
variable {D : Definite Q (Fintype.card ι)} {M : SplitComponents ι D} {π : D.linear}

namespace LocalComparison
variable {y : Place N} {w : RootIdeal N}

variable {I : Type u} [Group I] [TopologicalSpace I] [CompactSpace I]
    {α : I →* GL (Fin n) ℂ} {τ : I →* Multiplicative ℂ} {X : Square n}

theorem finite_kernel (h : IsLocallyConstant α) (ht : τ ≠ 1) :
    ∃ g, α g = 1 ∧ (τ g).toAdd ≠ 0 := by
  haveI : Finite α.range := h.range_finite.to_subtype
  have hex : ∃ x, (τ x).toAdd ≠ 0 := by
    by_contra! he
    exact ht (MonoidHom.ext fun x ↦ Multiplicative.toAdd.injective (he x))
  obtain ⟨x,hx⟩ := hex
  obtain ⟨k,hk,he⟩ := (isOfFinOrder_of_finite (α.rangeRestrict x)).exists_pow_eq_one
  refine ⟨x^k,?_,?_⟩
  · rw [map_pow]
    exact congrArg α.range.subtype he
  rw [map_pow,toAdd_pow,nsmul_eq_mul]
  exact mul_ne_zero (by exact_mod_cast hk.ne') hx

theorem inertial_trivial (hl : IsLocallyConstant α) (ht : τ ≠ 1) (hn : IsNilpotent X)
    (h : ∀ g, (α g).val * series ((τ g).toAdd • X) = 1) :
    X = 0 ∧ α = 1 := by
  obtain ⟨g,hg,hg'⟩ := finite_kernel hl ht
  have he := h g
  rw [hg,Units.val_one,one_mul] at he
  have hz := detects hn hg' he
  refine ⟨hz,MonoidHom.ext fun x ↦ Units.ext ?_⟩
  specialize h x
  rw [hz,smul_zero,series_zero,mul_one] at h
  exact h

end LocalComparison

end BaseChange

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.InertiaAndMonodromy
section


/-! # The unramified criterion from the inertia formula for Weil--Deligne representations -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Coefficient
variable {r : GK N →* GL ι V.D} {P : Packet N (Fintype.card ι)}
    {T : Packet K (Fintype.card ι)} {c : Coefficient.Comparison V.D}

open OrderedFlag Avoidance
variable {t : GK N →* GL ι (Coefficient.Closure V.D)}

open DescentPrime Primes.Marking.Ambient.Projection
variable {D : Definite Q (Fintype.card ι)} {M : SplitComponents ι D} {π : D.linear}

namespace LocalComparison
variable {y : Place N} {w : RootIdeal N}

/-- Matrix of a Galois operator in complex coefficients. -/
def transported (c : Coefficient.Comparison V.D) (A : GL ι (Coefficient.Closure V.D)) :
    Square (Fintype.card ι) :=
  let e := Fintype.equivFin ι
  Matrix.reindex e e (c.j.symm.toRingHom.mapMatrix A.val)

omit [Fact p.Prime] [CharZero V.D] in
theorem transported_one : transported (ι := ι) c 1 = 1 := by
  simp [transported]

/-- The equality on inertia in the definition of the Weil--Deligne
representation. The additive tame character is written multiplicatively. -/
structure InertiaFormula (c : Coefficient.Comparison V.D)
    (t : GK N →* GL ι (Coefficient.Closure V.D))
    (α : inertia w →* GL (Fin (Fintype.card ι)) ℂ) (X : Square (Fintype.card ι)) where
  basis : GL (Fin (Fintype.card ι)) ℂ
  tame : inertia w →* Multiplicative ℂ
  nontrivial : tame ≠ 1
  comparison : ∀ g : inertia w,
    basis.val * transported c (t g.val) * basis.inv =
      (α g).val * series ((tame g).toAdd • X)

omit [Fact p.Prime] [CharZero V.D] in
theorem InertiaFormula.trivial (hw : Above w y)
    {α : inertia w →* GL (Fin (Fintype.card ι)) ℂ} {X : Square (Fintype.card ι)}
    (h : InertiaFormula c t α X) (hl : IsLocallyConstant α)
    (hn : IsNilpotent X) (hu : Primes.Unramified t y) : X = 0 ∧ α = 1 := by
  haveI := compact_inertia w
  apply inertial_trivial hl h.nontrivial hn
  intro g
  rw [← h.comparison,hu _ hw _ g.prop,transported_one,mul_one,h.basis.val_inv]

end LocalComparison

end BaseChange

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.ComplexMatrixTransport
section



/-! # Matrix coordinates for a Weil parameter after scalar comparison -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
namespace SinglePlace
open BaseChange.LocalComparison
namespace ScalarTransport
variable {k Ω : Type u} [Field k] [Field Ω] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {n : ℕ} (e : k ≃+* ℂ) (B : GL (Fin (Fintype.card ι)) ℂ)

def conjugation (b : GL (Fin n) ℂ) : Square n ≃+* Square n where
  toFun A := b.val * A * b⁻¹.val
  invFun A := b⁻¹.val * A * b.val
  left_inv A := by
    dsimp only
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Units.inv_mul,one_mul,Units.inv_mul_cancel_right]
  right_inv A := by
    dsimp only
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Units.mul_inv,one_mul,Units.mul_inv_cancel_right]
  map_add' A C := by rw [Matrix.mul_add,Matrix.add_mul]
  map_mul' A C := by
    simp only [Matrix.mul_assoc,Units.inv_mul_cancel_left]

def raw : Matrix ι ι k ≃+* Square (Fintype.card ι) :=
  e.mapMatrix.trans (reindexAlgEquiv ℂ ℂ (Fintype.equivFin ι)).toRingEquiv

def coordinates : Module.End k (ι → k) ≃+* Square (Fintype.card ι) :=
  (Matrix.toLinAlgEquiv'.symm.toRingEquiv.trans (raw e)).trans (conjugation B)

theorem on_vector (M : Module.End k (ι → k)) (a : k) :
    coordinates e B (a • M) = e a • coordinates e B M := by
  have hr : ∀ X : Matrix ι ι k, raw e (a • X) = e a • raw e X := by
    intro X
    ext i j
    change e (a * X _ _) = e a * e (X _ _)
    rw [map_mul]
  change B.val * raw e (Matrix.toLinAlgEquiv'.symm (a • M)) * B⁻¹.val = _
  rw [map_smul,hr,Matrix.mul_smul,Matrix.smul_mul]
  rfl

theorem on_action (A : GL ι k) :
    coordinates e B (action A) = B.val * raw e A.val * B⁻¹.val := by
  change B.val * raw e (Matrix.toLinAlgEquiv'.symm (Matrix.toLinAlgEquiv' A.val)) * B⁻¹.val = _
  rw [AlgEquiv.symm_apply_apply]

end ScalarTransport
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.ExponentialExpansion
section


/-! # Pullback of the tame exponential and its linear term -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
namespace SinglePlace
open BaseChange.LocalComparison
namespace ScalarTransport
variable {k Ω : Type u} [Field k] [Field Ω] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {n : ℕ} (e : k ≃+* ℂ) (B : GL (Fin (Fintype.card ι)) ℂ)

def coefficient (t : ℂ) (i : ℕ) : ℂ :=
  ((Nat.factorial (i + 2) : ℂ)⁻¹) * t ^ (i + 2)

theorem linear_term (X : Square n) (t : ℂ) :
    series (t • X) - 1 = t • X +
      ∑ i ∈ Finset.range n, coefficient t i • X ^ (i + 2) := by
  rw [series,add_sub_cancel_left,mul_add,mul_one,tail,Finset.mul_sum,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_smul,Matrix.mul_smul,← pow_succ',← pow_succ',smul_pow,smul_smul]
  rfl

def operator (X : Square (Fintype.card ι)) : Module.End k (ι → k) :=
  (coordinates e B).symm X

theorem pull (X : Square (Fintype.card ι)) (A : GL ι k) (t : ℂ)
    (h : B.val * raw e A.val * B⁻¹.val = series (t • X)) :
    action A - 1 = e.symm t • operator e B X +
      ∑ i ∈ Finset.range (Fintype.card ι),
        e.symm (coefficient t i) • operator e B X ^ (i + 2) := by
  apply (coordinates e B).injective
  simp only [map_sub,map_one,map_add,map_sum,on_vector,map_pow,on_action,operator,
    RingEquiv.apply_symm_apply,h]
  exact linear_term X t

theorem nil (X : Square (Fintype.card ι)) (h : X ^ Fintype.card ι = 0) :
    operator e B X ^ Fintype.card ι = 0 := by
  unfold operator
  rw [← map_pow,h,map_zero]

end ScalarTransport
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.IntertwineOverComplex
section



/-! # Comparing the same monodromy operator in two complex bases -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
namespace SinglePlace
open BaseChange.LocalComparison
namespace ScalarTransport
variable {k Ω : Type u} [Field k] [Field Ω] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {n : ℕ} (e : k ≃+* ℂ) (B : GL (Fin (Fintype.card ι)) ℂ)

open BaseChange.Satake

theorem semiconjugate (M N X : Square n) (b : GL (Fin n) ℂ)
    (h : b.val * M * b⁻¹.val = X) (hr : Transport N X) :
    ∃ (a : ℂˣ) (P : GL (Fin n) ℂ), P.val * M = (a.val • N) * P.val := by
  obtain ⟨a,c,hc⟩ := hr
  refine ⟨a,c⁻¹ * b,?_⟩
  have ht := congrArg (fun Z ↦ c⁻¹.val * (Z * b.val)) (h.trans hc)
  dsimp only at ht
  rw [Units.inv_mul_cancel_right,Matrix.smul_mul,Matrix.mul_smul,
    ← Matrix.mul_assoc c⁻¹.val,← Matrix.mul_assoc c⁻¹.val,← Matrix.mul_assoc c⁻¹.val,
    Units.inv_mul_cancel_left] at ht
  rw [Units.val_mul,Matrix.smul_mul]
  simpa only [Matrix.mul_assoc] using ht

theorem raw_smul (a : k) (X : Matrix ι ι k) :
    raw e (a • X) = e a • raw e X := by
  ext i j
  change e (a * X _ _) = e a * e (X _ _)
  rw [map_mul]

theorem scalar_agreement (f : Ω ≃+* ℂ) (i : k ≃+* Ω) (X : Matrix ι ι k)
    (he : ∀ x, f (i x) = e x) :
    raw f (i.toRingHom.mapMatrix X) = raw e X := by
  ext a b
  exact he _

end ScalarTransport
end SinglePlace
end BUFM.PositiveBG

end
end
