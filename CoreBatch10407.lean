import CoreBatch10392
import CoreBatch10388
import CoreBatch10372
import CoreBatch10349
import CoreBatch00357
import CoreBatch10374
import CoreBatch10373


-- Positive.CuspidalAway
section





/-! # From comparison for each cuspidal block to the two kinds of local tests -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [LinearOrder ι]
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

open scoped Classical
open BUFM.PositiveBG.PlaceRing UnitScalars UnitScalars.DeepAxes
variable {M : SplitComponents ι D'} {hs : ContainsP S p}
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 522000

open LocalIndices CompactPoints DefiniteCatalogue
namespace LocalIndices.Roster
variable (D : Roster L ι J) 
    (sp : ∀ z : FixedPlace N, Completions.SplitAt J z.z.v)
attribute [local instance] act actOld
omit [IsTopologicalRing F] [NumberField K']


open Control.Cover Jacquet Common Diagonal
variable {l m a : ℕ} {hj : OldDepth X a} (R₁ : ReciprocitySystem.{u})
    (u : ∀ k : N.J, (panel (marked N m k)).Oˣ)
    {V₁ : Set (Place K)}

open LocalWeil Jacquet.UnitaryForm
variable {hv : ContainsP V₁ p} (V : Transfer L ρ κ hv j)
    (hZ : BZ.{u}) (R₂ : LocalWeil.Reciprocity R₁)
    {Y : Submodule F (D.A → F)} {f : D.model.AutomorphicPart Y}

open Periods Rectangle

def oldCuspidal (f : D.model.AutomorphicPart Y) (B₀ : Ground L p ρ) (hj : OldDepth X a) : Prop :=
  ∀ k : X.s, ∀ M : Submodule F Y, ∀ h : SimplePart
    (f.atPlace ((D.o X).factorMap.inl.comp (Panel.enter (oldFamily X) ι k))) M,
      V.oldFactors (W:=↥M) R₁ hZ R₂ B₀ hj k h.2.1.subaction

def newCuspidal (f : D.model.AutomorphicPart Y) (B₀ : Ground L p ρ)
    (θ : GK K →* D₀.Dˣ) (hd : AtDepth N m l b₀) : Prop :=
  ∀ k : N.J, ∀ M : Submodule F Y, ∀ h : SimplePart
    (f.atPlace ((D.fresh sp (newUnits R₁ R₂ N m)).sel.inl.comp
      (Panel.enter (markedFamily (newUnits R₁ R₂ N m)) ι k))) M,
    V.newFactors (W:=↥M) R₁ hZ R₂ B₀ θ hd k h.2.1.subaction

variable {D sp R₁ R₂ hZ V}

omit [DecidableEq X.WeightIndex] in
theorem oldCuspidal.toLocal [Nonempty ι] (h : D.oldCuspidal R₁ V hZ R₂ f B₀ hj)
    (hx : ExactSupport X) : D.oldLocal R₁ V hZ R₂ f B₀ hj := by
  intro k M a
  exact Transfer.oldFactors.comparison (W:=↥M) (h k M a) hx

theorem newCuspidal.toLocal [Nonempty ι] {hd : AtDepth N m l b₀}
    (h : D.newCuspidal sp R₁ V hZ R₂ f B₀ θ hd) :
    D.newLocal sp R₁ V hZ R₂ f B₀ θ hd := by
  intro k M a
  exact Transfer.newFactors.comparison (W:=↥M) (h k M a)

end LocalIndices.Roster

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.SingleFactorsAway
section




/-! # Single local components at old and auxiliary places -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [LinearOrder ι]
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

open scoped Classical
open BUFM.PositiveBG.PlaceRing UnitScalars UnitScalars.DeepAxes
variable {M : SplitComponents ι D'} {hs : ContainsP S p}
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 522000

open LocalIndices CompactPoints DefiniteCatalogue
namespace LocalIndices.Roster
variable (D : Roster L ι J) 
    (sp : ∀ z : FixedPlace N, Completions.SplitAt J z.z.v)
attribute [local instance] act actOld
omit [IsTopologicalRing F] [NumberField K']


open Control.Cover Jacquet Common Diagonal
variable {l m a : ℕ} {hj : OldDepth X a} (R₁ : ReciprocitySystem.{u})
    (u : ∀ k : N.J, (panel (marked N m k)).Oˣ)
    {V₁ : Set (Place K)}

open LocalWeil Jacquet.UnitaryForm
variable {hv : ContainsP V₁ p} (V : Transfer L ρ κ hv j)
    (hZ : BZ.{u}) (R₂ : LocalWeil.Reciprocity R₁)
    {Y : Submodule F (D.A → F)} {f : D.model.AutomorphicPart Y}

open Periods Rectangle

def oldComponent (f : D.model.AutomorphicPart Y) (B₀ : Ground L p ρ) (hj : OldDepth X a) : Prop :=
  ∀ k : X.s, ∃ M : Submodule F Y, ∃ h : SimplePart
    (f.atPlace ((D.o X).factorMap.inl.comp (Panel.enter (oldFamily X) ι k))) M,
      V.oldFactors (W:=↥M) R₁ hZ R₂ B₀ hj k h.2.1.subaction

def newComponent (f : D.model.AutomorphicPart Y) (B₀ : Ground L p ρ)
    (θ : GK K →* D₀.Dˣ) (hd : AtDepth N m l b₀) : Prop :=
  ∀ k : N.J, ∃ M : Submodule F Y, ∃ h : SimplePart
    (f.atPlace ((D.fresh sp (newUnits R₁ R₂ N m)).sel.inl.comp
      (Panel.enter (markedFamily (newUnits R₁ R₂ N m)) ι k))) M,
    V.newFactors (W:=↥M) R₁ hZ R₂ B₀ θ hd k h.2.1.subaction

variable {D sp R₁ R₂ hZ V}

omit [DecidableEq X.WeightIndex] in
theorem oldComponent.all (h : D.oldComponent R₁ V hZ R₂ f B₀ hj) :
    D.oldCuspidal R₁ V hZ R₂ f B₀ hj := by
  intro k M a
  obtain ⟨W,b,hw⟩ := h k
  let e := (D.o X).factorMap.comp (Panel.single (oldFamily X) ι k)
  obtain ⟨l,hl,he⟩ := e.between (R:=f.whole) f.irreducible b a
  unfold Transfer.oldFactors at hw ⊢
  exact hw.transport (W₁:=↥M) (a₁:=a.2.1.subaction) l hl.1 he

theorem newComponent.all {hd : AtDepth N m l b₀}
    (h : D.newComponent sp R₁ V hZ R₂ f B₀ θ hd) :
    D.newCuspidal sp R₁ V hZ R₂ f B₀ θ hd := by
  intro k M a
  obtain ⟨W,b,hw⟩ := h k
  let u := newUnits R₁ R₂ N m
  let e := (D.fresh sp u).sel.comp (Panel.single (markedFamily u) ι k)
  obtain ⟨l,hl,he⟩ := e.between (R:=f.whole) f.irreducible b a
  unfold Transfer.newFactors at hw ⊢
  exact hw.transport (W₁:=↥M) (a₁:=a.2.1.subaction) l hl.1 he

end LocalIndices.Roster

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.CuspidalComparisonAtLevel
section




/-! # Cuspidal local comparisons for a single level -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [LinearOrder ι]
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

open scoped Classical
open BUFM.PositiveBG.PlaceRing UnitScalars UnitScalars.DeepAxes
variable {M : SplitComponents ι D'} {hs : ContainsP S p}
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 522000

open LocalIndices CompactPoints DefiniteCatalogue
namespace LocalIndices.Roster
variable (D : Roster L ι J) 
    (sp : ∀ z : FixedPlace N, Completions.SplitAt J z.z.v)
attribute [local instance] act actOld
omit [IsTopologicalRing F] [NumberField K']


open Control.Cover Jacquet Common Diagonal
variable {l m a : ℕ} {hj : OldDepth X a} (R₁ : ReciprocitySystem.{u})
    (u : ∀ k : N.J, (panel (marked N m k)).Oˣ)
    {V₁ : Set (Place K)}

open LocalWeil Jacquet.UnitaryForm
variable {hv : ContainsP V₁ p} (V : Transfer L ρ κ hv j)
    (hZ : BZ.{u}) (R₂ : LocalWeil.Reciprocity R₁)
    {Y : Submodule F (D.A → F)} {f : D.model.AutomorphicPart Y}

open Periods Rectangle

def CuspidalAtLevel (ν₁ : Measurement X F) (hj : OldDepth X a)
    (κ : ℤ_[p] →+* D₀.D) (θ : GK K →* D₀.Dˣ)
    (B₀ : Primes.Ground L p ρ) (hs : ContainsP S p) (j : ℂ ≃+* F)
    (hd : AtDepth N m l b₀) :=
  let u := newUnits R₁ R₂ N m
  letI := D.actNew sp u
  ∀ H ≤ allFactors (initial X).K, (D.c X).OpenAt H →
    ∀ Y : Submodule F (D.A → F), ∀ f : D.model.AutomorphicPart Y,
      FixSpace (F:=F) (V:=↥Y) (f.whole.comp (D.markedLevel sp R₁ u hj θ hd H).subtype) ≠ ⊥ →
      ∃ V : Transfer L ρ κ (awaySupport N hs m) j,
        (∀ z : GoodIndex ρ (expand S (N.run.y m)),
          (D.site X sp (promoted (N:=N) m z)).realizes f
            (ComplexRoots.root j.toRingHom z.z.v) (V.complex.strings j z.z)) ∧
        D.primaryCuspidal R₁ V ν₁ f B₀ ∧
        D.oldCuspidal R₁ V hZ R₂ f B₀ hj ∧
        D.newCuspidal sp R₁ V hZ R₂ f B₀ θ hd

variable {D sp R₁ R₂ hZ} {ν₁ : Measurement X F}

omit [DecidableEq X.WeightIndex] in
theorem CuspidalAtLevel.comparisons [Nonempty ι] {hd : AtDepth N m l b₀}
    (h : D.CuspidalAtLevel sp R₁ hZ R₂ ν₁ hj κ θ B₀ hs j hd)
    (hx : ExactSupport X) :
    D.LocalComparisons sp R₁ hZ R₂ ν₁ hj κ θ B₀ hs j hd := by
  intro H hH ho Y f hf
  obtain ⟨V,hg,hp,hi,hn⟩ := h H hH ho Y f hf
  exact ⟨V,hg,hp.toLocal,hi.toLocal hx,hn.toLocal⟩

end LocalIndices.Roster

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.CuspidalAtAllDepths
section



/-! # Cuspidal local comparisons at every level -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [LinearOrder ι]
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

open scoped Classical
open BUFM.PositiveBG.PlaceRing UnitScalars UnitScalars.DeepAxes
variable {M : SplitComponents ι D'} {hs : ContainsP S p}
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 522000

open LocalIndices CompactPoints DefiniteCatalogue
namespace LocalIndices.Roster
variable (D : Roster L ι J) 
    (sp : ∀ z : FixedPlace N, Completions.SplitAt J z.z.v)
attribute [local instance] act actOld
omit [IsTopologicalRing F] [NumberField K']


open Control.Cover Jacquet Common Diagonal
variable {l m a : ℕ} {hj : OldDepth X a} (R₁ : ReciprocitySystem.{u})
    (u : ∀ k : N.J, (panel (marked N m k)).Oˣ)
    {V₁ : Set (Place K)}

open LocalWeil Jacquet.UnitaryForm
variable {hv : ContainsP V₁ p} (V : Transfer L ρ κ hv j)
    (hZ : BZ.{u}) (R₂ : LocalWeil.Reciprocity R₁)
    {Y : Submodule F (D.A → F)} {f : D.model.AutomorphicPart Y}

open Periods Rectangle

structure CuspidalAtRoster (ν₁ : Measurement X F) (hj : OldDepth X a)
    (κ : ℤ_[p] →+* D₀.D) (θ : GK K →* D₀.Dˣ) (B₀ : Primes.Ground L p ρ)
    (hs : ContainsP S p) (hx : ExactSupport X) (j : ℂ ≃+* F)
    (M : SplitComponents ι D') : Prop where
  source : D.Source X sp M hs hx j
  unmarked : D.Shapes X sp κ hs j
  marked : ∀ l, 0 < l → ∀ m, ∀ hd : AtDepth N m l b₀,
    D.CuspidalAtLevel sp R₁ hZ R₂ ν₁ hj κ θ B₀ hs j hd

variable {D sp R₁ R₂ hZ} {ν₁ : Measurement X F} {hx : ExactSupport X}

omit [DecidableEq X.WeightIndex] in
theorem CuspidalAtRoster.places [Nonempty ι]
    (h : D.CuspidalAtRoster sp R₁ hZ R₂ ν₁ hj κ θ B₀ hs hx j M) :
    D.AtPlaces sp R₁ hZ R₂ ν₁ hj κ θ B₀ hs hx j M :=
  ⟨h.source,h.unmarked,fun l hl m hd ↦ (h.marked l hl m hd).comparisons hx⟩

end LocalIndices.Roster

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.OneComponentAtLevel
section




/-! # One component of the local representation at each place of a raised level -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [LinearOrder ι]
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

open scoped Classical
open BUFM.PositiveBG.PlaceRing UnitScalars UnitScalars.DeepAxes
variable {M : SplitComponents ι D'} {hs : ContainsP S p}
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 522000

open LocalIndices CompactPoints DefiniteCatalogue
namespace LocalIndices.Roster
variable (D : Roster L ι J) 
    (sp : ∀ z : FixedPlace N, Completions.SplitAt J z.z.v)
attribute [local instance] act actOld
omit [IsTopologicalRing F] [NumberField K']


open Control.Cover Jacquet Common Diagonal
variable {l m a : ℕ} {hj : OldDepth X a} (R₁ : ReciprocitySystem.{u})
    (u : ∀ k : N.J, (panel (marked N m k)).Oˣ)
    {V₁ : Set (Place K)}

open LocalWeil Jacquet.UnitaryForm
variable {hv : ContainsP V₁ p} (V : Transfer L ρ κ hv j)
    (hZ : BZ.{u}) (R₂ : LocalWeil.Reciprocity R₁)
    {Y : Submodule F (D.A → F)} {f : D.model.AutomorphicPart Y}

open Periods Rectangle

def OneAtLevel (ν₁ : Measurement X F) (hj : OldDepth X a)
    (κ : ℤ_[p] →+* D₀.D) (θ : GK K →* D₀.Dˣ)
    (B₀ : Primes.Ground L p ρ) (hs : ContainsP S p) (j : ℂ ≃+* F)
    (hd : AtDepth N m l b₀) :=
  let u := newUnits R₁ R₂ N m
  letI := D.actNew sp u
  ∀ H ≤ allFactors (initial X).K, (D.c X).OpenAt H →
    ∀ Y : Submodule F (D.A → F), ∀ f : D.model.AutomorphicPart Y,
      FixSpace (F:=F) (V:=↥Y) (f.whole.comp (D.markedLevel sp R₁ u hj θ hd H).subtype) ≠ ⊥ →
      ∃ V : Transfer L ρ κ (awaySupport N hs m) j,
        (∀ z : GoodIndex ρ (expand S (N.run.y m)),
          (D.site X sp (promoted (N:=N) m z)).component f
            (ComplexRoots.root j.toRingHom z.z.v) (V.complex.strings j z.z)) ∧
        D.primaryComponent R₁ V ν₁ f B₀ ∧
        D.oldComponent R₁ V hZ R₂ f B₀ hj ∧
        D.newComponent sp R₁ V hZ R₂ f B₀ θ hd

variable {D sp R₁ R₂ hZ} {ν₁ : Measurement X F}

omit [DecidableEq X.WeightIndex] in
theorem OneAtLevel.cuspidal {hd : AtDepth N m l b₀}
    (h : D.OneAtLevel sp R₁ hZ R₂ ν₁ hj κ θ B₀ hs j hd) :
    D.CuspidalAtLevel sp R₁ hZ R₂ ν₁ hj κ θ B₀ hs j hd := by
  intro H hH ho Y f hf
  obtain ⟨V,hg,hp,hi,hn⟩ := h H hH ho Y f hf
  exact ⟨V,fun z ↦ (hg z).realizes,hp.all,hi.all,hn.all⟩

end LocalIndices.Roster

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.OneComponentEverywhere
section





/-! # Single components at the source, base and raised levels -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [LinearOrder ι]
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

open scoped Classical
open BUFM.PositiveBG.PlaceRing UnitScalars UnitScalars.DeepAxes
variable {M : SplitComponents ι D'} {hs : ContainsP S p}
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 522000

open LocalIndices CompactPoints DefiniteCatalogue
namespace LocalIndices.Roster
variable (D : Roster L ι J) 
    (sp : ∀ z : FixedPlace N, Completions.SplitAt J z.z.v)
attribute [local instance] act actOld
omit [IsTopologicalRing F] [NumberField K']


open Control.Cover Jacquet Common Diagonal
variable {l m a : ℕ} {hj : OldDepth X a} (R₁ : ReciprocitySystem.{u})
    (u : ∀ k : N.J, (panel (marked N m k)).Oˣ)
    {V₁ : Set (Place K)}

open LocalWeil Jacquet.UnitaryForm
variable {hv : ContainsP V₁ p} (V : Transfer L ρ κ hv j)
    (hZ : BZ.{u}) (R₂ : LocalWeil.Reciprocity R₁)
    {Y : Submodule F (D.A → F)} {f : D.model.AutomorphicPart Y}

open Periods Rectangle

structure SingleConstituents (ν₁ : Measurement X F) (hj : OldDepth X a)
    (κ : ℤ_[p] →+* D₀.D) (θ : GK K →* D₀.Dˣ) (B₀ : Primes.Ground L p ρ)
    (hs : ContainsP S p) (j : ℂ ≃+* F)
    (M : SplitComponents ι D') : Prop where
  source : D.SourceConstituents X sp M j
  unmarked : D.ComponentsAtBase X sp κ hs j
  marked : ∀ l, 0 < l → ∀ m, ∀ hd : AtDepth N m l b₀,
    D.OneAtLevel sp R₁ hZ R₂ ν₁ hj κ θ B₀ hs j hd

variable {D sp R₁ R₂ hZ} {ν₁ : Measurement X F} {hx : ExactSupport X}

omit [DecidableEq X.WeightIndex] in
theorem SingleConstituents.cuspidal
    (h : D.SingleConstituents sp R₁ hZ R₂ ν₁ hj κ θ B₀ hs j M) (hx : ExactSupport X) :
    D.CuspidalAtRoster sp R₁ hZ R₂ ν₁ hj κ θ B₀ hs hx j M :=
  ⟨h.source.source hs hx,h.unmarked.shapes,fun l hl m hd ↦ (h.marked l hl m hd).cuspidal⟩

end LocalIndices.Roster

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.PeriodsForTheList
section



/-! # Filtered comparisons for the cuspidal constituents at the coefficient prime -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u v w
set_option maxHeartbeats 1200000

open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
variable {K K' ι Z T R O : Type u} [Field K] [Field K'] [NumberField K] [NumberField K']
    [Algebra K K'] [Fintype ι] [LinearOrder ι] [Group Z] [Field R] [CommRing O]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)} {ν : Z →* Rˣ}
    {ρ : GK K →* Point d ν} {L : Catalogue S T} {J : FieldView K K'}
    {p ℓ b₀ : ℕ} [Fact p.Prime] {X : FullSpace L p b₀ ι O} [Fintype T]
    {C : ClassicalPrimes K p} {hS : S.Finite} {A₀ : Set ℕ} {N : Marking L p ρ C hS A₀}
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 240000
namespace LocalIndices

open CompactPoints UnitScalars UnitScalars.DeepAxes
namespace Roster
variable (D : Roster L ι J) (X : FullSpace L p b₀ ι O)
omit [NumberField K']
set_option maxHeartbeats 7200000

open Jacquet Jacquet.UnitaryForm Isobaric Isobaric.Chamber
variable {F : Type u} [Field F] {j : ℂ ≃+* F} {D' : Definite J (Fintype.card ι)}
    {M : SplitComponents ι D'} {Y : Submodule F (D.A → F)}
    {f : D.model.AutomorphicPart Y} {σ : D'.G} {π : D'.linear}
    (sp : ∀ z : FixedPlace N, Completions.SplitAt J z.z.v)
attribute [local instance] act actOld
open scoped Classical


variable {A' : SplitModels ι D' F}

open Patch.Monodromy Patch.Monodromy.Expansion
variable {V₀ : Set (Place K)} {v : Place K} {w : RootIdeal K}

open LocalWeil Periods Periods.LocalComparison AtCoefficient Jacquet
open DefiniteCatalogue
variable [TopologicalSpace F] {D₀ : Curves.Valuation.{u} p} [Algebra D₀.D F]
    {κ : ℤ_[p] →+* D₀.D} {hv : ContainsP V₀ p} {B₀ : Primes.Ground L p ρ}
    {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {ν₀ : ∀ v : Place K, Primes.below v = p → Slope F (Primes.norm v)}
    {B : CuspidalList ι K F}
set_option maxHeartbeats 6300000
set_option synthInstance.maxHeartbeats 320000

namespace CuspidalList

def inertiaMap (R₁ : ReciprocitySystem.{u}) (v : Place K) (w : RootIdeal K) (h : Above w v) :
    inertia w →* (panel v).Fˣ :=
  (panel v).unitEmbed.comp ((unitsCopy v).toMonoidHom.comp (R₁.units K v w h).δ)

/-- The comparison at a prime over p, before any level, weight or
ordinary eigenspace has been chosen. -/
def AtPrime (R₁ : ReciprocitySystem.{u}) (B₀ : Primes.Ground L p ρ)
    (j : ℂ ≃+* F) (ν₀ : ∀ v : Place K, Primes.below v = p → Slope F (Primes.norm v))
    (P₀ : B.Realizations L ρ κ) : Prop :=
  ∀ t : T, ∀ h : Primes.below (L.primes t).val = p, ∀ x,
    B.characters (L.primes t).val (L.w t) x →
    ∃ (S₁ : Type u) (_ : Fintype S₁) (_ : Nonempty S₁)
      (T₁ : Theory (decomp (L.w t)) (inertia (L.w t)) S₁ F)
      (Y : B.C.ranks.InfinityType S₁) (η : B.C.ranks.A → (panel (L.primes t).val).Fˣ → Fˣ),
      Inputs T₁ Y P₀ (cmOld B₀ t) x η (panel (L.primes t).val).uniformizer
        (inertiaMap R₁ _ _ (L.above t)) (ComplexRoots.root j.toRingHom (L.primes t).val) ∧
      T₁.comparison (AtCoefficient.incl (L.w t))
        (fun g ↦ algebraMap D₀.D F (inverseWeight κ (L.w t) g).val) (ν₀ _ h)

end CuspidalList

end Roster
end LocalIndices
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.OneCuspidalSystem
section


/-! # One system of representations used for all local comparisons -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u v w
set_option maxHeartbeats 1200000

open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
variable {K K' ι Z T R O : Type u} [Field K] [Field K'] [NumberField K] [NumberField K']
    [Algebra K K'] [Fintype ι] [LinearOrder ι] [Group Z] [Field R] [CommRing O]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)} {ν : Z →* Rˣ}
    {ρ : GK K →* Point d ν} {L : Catalogue S T} {J : FieldView K K'}
    {p ℓ b₀ : ℕ} [Fact p.Prime] {X : FullSpace L p b₀ ι O} [Fintype T]
    {C : ClassicalPrimes K p} {hS : S.Finite} {A₀ : Set ℕ} {N : Marking L p ρ C hS A₀}
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 240000
namespace LocalIndices

open CompactPoints UnitScalars UnitScalars.DeepAxes
namespace Roster
variable (D : Roster L ι J) (X : FullSpace L p b₀ ι O)
omit [NumberField K']
set_option maxHeartbeats 7200000

open Jacquet Jacquet.UnitaryForm Isobaric Isobaric.Chamber
variable {F : Type u} [Field F] {j : ℂ ≃+* F} {D' : Definite J (Fintype.card ι)}
    {M : SplitComponents ι D'} {Y : Submodule F (D.A → F)}
    {f : D.model.AutomorphicPart Y} {σ : D'.G} {π : D'.linear}
    (sp : ∀ z : FixedPlace N, Completions.SplitAt J z.z.v)
attribute [local instance] act actOld
open scoped Classical


variable {A' : SplitModels ι D' F}

open Patch.Monodromy Patch.Monodromy.Expansion
variable {V₀ : Set (Place K)} {v : Place K} {w : RootIdeal K}

open LocalWeil Periods Periods.LocalComparison AtCoefficient Jacquet
open DefiniteCatalogue
variable [TopologicalSpace F] {D₀ : Curves.Valuation.{u} p} [Algebra D₀.D F]
    {κ : ℤ_[p] →+* D₀.D} {hv : ContainsP V₀ p} {B₀ : Primes.Ground L p ρ}
    {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {ν₀ : ∀ v : Place K, Primes.below v = p → Slope F (Primes.norm v)}
    {B : CuspidalList ι K F}
set_option maxHeartbeats 6300000
set_option synthInstance.maxHeartbeats 320000

namespace CuspidalList

/-- A choice made for the entire list, with no reference to an
automorphic vector, an open subgroup or a space of ordinary forms. -/
structure Compatible (B : CuspidalList ι K F)
    (R₂ : LocalWeil.Reciprocity R₁) (B₀ : Primes.Ground L p ρ) (κ : ℤ_[p] →+* D₀.D)
    (hv : ContainsP V₀ p) (j : ℂ ≃+* F)
    (ν₀ : ∀ v : Place K, Primes.below v = p → Slope F (Primes.norm v)) where
  inputs : (B.C.places ρ j κ hv).CuspidalInputs L
  system : (B.C.places ρ j κ hv).System L
  away : Away R₂ V₀ j (κ:=κ) (B:=B) (L:=L) (ρ:=ρ) system.piece
  primary : AtPrime R₁ B₀ j ν₀ (κ:=κ) (B:=B) system.piece

namespace Compatible
variable (U : B.Compatible R₂ B₀ κ hv j ν₀)

def transfer : Transfer L ρ κ hv j := ⟨B.C,U.inputs,U.system⟩

end Compatible
end CuspidalList

end Roster
end LocalIndices
end BUFM.Primes.Marking.Ambient.Projection

end
end
