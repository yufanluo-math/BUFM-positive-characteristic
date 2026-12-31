import CoreBatch10341
import CoreBatch10355
import CoreBatch10021
import CoreBatch00369
import CoreBatch10007
import CoreBatch00744
import CoreBatch10272
import CoreBatch10332
import CoreBatch10356
import CoreBatch00388
import CoreBatch10006


-- Positive.StandardOutsideTypes
section



/-! # From unramified cuspidal support to the fixed vectors away from p -/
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
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 522000

open LocalIndices CompactPoints DefiniteCatalogue
namespace LocalIndices.Roster
variable (D : Roster L ι J) (X : FullSpace L p b₀ ι D₀.D)
    (sp : ∀ z : FixedPlace N, Completions.SplitAt J z.z.v)
attribute [local instance] act actOld
omit [IsTopologicalRing F] [NumberField K'] [DecidableEq N.J]


open Jacquet Jacquet.UnitaryForm
variable {Y : Submodule F (D.A → F)} {f : D.model.AutomorphicPart Y} {σ : D'.G}
    {hx : ExactSupport X}

def OutsideTypes (M : SplitComponents ι D') (σ : D'.G) (f : D.model.AutomorphicPart Y)
    (j : ℂ ≃+* F) : Prop :=
  (∀ v : Place K, v ∉ S → D'.spherical σ v →
    ∀ W : Submodule F Y, ∀ b : SimplePart (f.atPlace (D.B.single v).inl) W,
      FixSpace (F:=F) (V:=↥W) (b.2.1.subaction.comp (D.B.K v).subtype) ≠ ⊥) ∧
  ∀ (v : Place K) (hv : v ∈ S), Primes.below v ≠ p →
    M.iwahori v (D'.localChange σ v) →
    ∀ W : Submodule F Y, ∀ b : SimplePart (f.atPlace (D.B.single v).inl) W,
      (D.chartAt v hv).val.Unramified (V:=↥W) (panel_factors v)
        (panelVal v) (ComplexRoots.root j.toRingHom v) b.2.1.subaction

variable {D X}
omit [TopologicalSpace F] [Algebra D₀.D F] in
theorem OutsideTypes.away (h : D.OutsideTypes (p:=p) M σ f j) (hs : ContainsP S p)
    (hx : ExactSupport X) :
    M.AwayTypes S (D.awayProduct X hs hx) σ f := by
  refine ⟨fun i ↦ h.1 i.val,?_⟩
  intro i hi he W b
  let C := D.chartAt i.val hi
  exact ⟨C.val.principal (F:=F) (W:=W) (a:=f) C.prop b (h.2 _ hi i.prop he W b)⟩

end LocalIndices.Roster

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.OutsideConstituents
section



/-! # Spherical vectors and the single unramified constituent at each split place -/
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
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 522000

open LocalIndices CompactPoints DefiniteCatalogue
namespace LocalIndices.Roster
variable (D : Roster L ι J) (X : FullSpace L p b₀ ι D₀.D)
    (sp : ∀ z : FixedPlace N, Completions.SplitAt J z.z.v)
attribute [local instance] act actOld
omit [IsTopologicalRing F] [NumberField K'] [DecidableEq N.J]


open Jacquet Jacquet.UnitaryForm
variable {Y : Submodule F (D.A → F)} {f : D.model.AutomorphicPart Y} {σ : D'.G}
    {hx : ExactSupport X}

def AwayConstituents (M : SplitComponents ι D') (σ : D'.G) (f : D.model.AutomorphicPart Y)
    (j : ℂ ≃+* F) : Prop :=
  (∀ v : Place K, v ∉ S → D'.spherical σ v →
    FixSpace (F:=F) (V:=↥Y) ((f.atPlace (D.B.single v).inl).comp (D.B.K v).subtype) ≠ ⊥) ∧
  ∀ (v : Place K) (hv : v ∈ S), Primes.below v ≠ p →
    M.iwahori v (D'.localChange σ v) →
      (D.chartAt v hv).val.unramifiedPart (D:=D.D) (panel_factors v)
        (panelVal v) (ComplexRoots.root j.toRingHom v) f

variable {D}
omit [TopologicalSpace F] [Algebra D₀.D F] [Fintype T] [Fact p.Prime] in
theorem AwayConstituents.outside (h : D.AwayConstituents (p:=p) M σ f j) :
    D.OutsideTypes (p:=p) M σ f j := by
  refine ⟨fun v hv hs W b ↦ ?_,fun v hv hx hi W b ↦ (h.2 v hv hx hi).every b⟩
  exact (D.B.single v).fixed_by_projection (R:=f.whole) (K:=D.B.K v)
    f.irreducible (h.1 v hv hs) b

end LocalIndices.Roster

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.InitialLocalConstituents
section




/-! # Occurrence at the source in terms of single constituents -/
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
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 522000

open LocalIndices CompactPoints DefiniteCatalogue
namespace LocalIndices.Roster
variable (D : Roster L ι J) (X : FullSpace L p b₀ ι D₀.D)
    (sp : ∀ z : FixedPlace N, Completions.SplitAt J z.z.v)
attribute [local instance] act actOld
omit [IsTopologicalRing F] [NumberField K'] [DecidableEq N.J]


open Jacquet Jacquet.UnitaryForm
variable {Y : Submodule F (D.A → F)} {f : D.model.AutomorphicPart Y} {σ : D'.G}
    {hx : ExactSupport X}

def SourceConstituents (M : SplitComponents ι D')
    (j : ℂ ≃+* F) :=
  letI := D.t X
  letI := D.tg X
  ∀ σ, D'.trivialInfinity σ → (∀ v ∉ S, D'.spherical σ v) →
    (∀ v, Primes.below v = p → M.steinberg v (D'.localChange σ v)) →
    ∃ Y : Submodule F (D.A → F), ∃ a : D.model.AutomorphicPart Y,
      SpecialConstituent (D.c X) a ∧ D.AwayConstituents (p:=p) M σ a j ∧
      ∀ z : FixedPlace N, (D.site X sp z).component a
        (ComplexRoots.root j.toRingHom z.z.v) (M.parameters j z.z (D'.localChange σ z.z.v))

variable {D X sp}
omit [TopologicalSpace F] [Algebra D₀.D F] in
theorem SourceConstituents.source (h : D.SourceConstituents X sp M j)
    (hs : ContainsP S p) (hx : ExactSupport X) :
    D.Source X sp M hs hx j := by
  letI := D.t X
  letI := D.tg X
  unfold Source
  intro σ ht hu hw
  obtain ⟨Y,a,hh,ha,hz⟩ := h σ ht hu hw
  exact ⟨Y,a,hh.special,ha.outside.away hs hx,fun z ↦ (hz z).realizes⟩

end LocalIndices.Roster

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.LocalConstituentTests
section




/-! # Local realizations of the split pair and its cuspidal support -/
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
set_option maxHeartbeats 8200000
set_option synthInstance.maxHeartbeats 522000

open LocalIndices CompactPoints DefiniteCatalogue
namespace LocalIndices.Roster
variable (D : Roster L ι J) (X : FullSpace L p b₀ ι D₀.D)
    (sp : ∀ z : FixedPlace N, Completions.SplitAt J z.z.v)
attribute [local instance] act actOld
omit [IsTopologicalRing F] [NumberField K'] [DecidableEq N.J]


open Jacquet Jacquet.UnitaryForm
variable {Y : Submodule F (D.A → F)} {f : D.model.AutomorphicPart Y} {σ : D'.G}
    {hx : ExactSupport X}

omit [TopologicalSpace F] [Algebra D₀.D F] [Fintype T]
open Adeles.Bundle Chart
variable {v : Place K} {w : RootIdeal K} {π : D'.linear}

/-- At a split place, w specifies the member of the pair over the
base place. Both predicates refer only to local representations. -/
structure SplitModels (ι : Type u) [Fintype ι] [LinearOrder ι]
    (D' : Definite J (Fintype.card ι)) (F : Type u) [Field F] where
  occurs : ∀ {v : Place K}, RootIdeal K → D'.component v →
    ∀ {W : Type u} [AddCommGroup W] [Module F W], (GL ι (panel v).F →* Module.End F W) → Prop
  support : ∀ {v : Place K}, RootIdeal K → D'.component v → (ι → (panel v).Fˣ →* F) → Prop

namespace SplitModels
variable (A : SplitModels ι D' F)

/-- Local normalized induction. For spherical constituents any ordering
of the Satake parameters may be used. For nonspherical constituents we
only record the multiset of the inducing characters. -/
structure Classification (M : SplitComponents ι D') (j : ℂ ≃+* F) : Prop where
  iwahori : ∀ {v : Place K} {w : RootIdeal K} {φ : D'.component v}
    {W : Type u} [AddCommGroup W] [Module F W] {r : GL ι (panel v).F →* Module.End F W},
    Completions.SplitAt J v → Above w v → A.occurs w φ r → M.iwahori v φ →
      letI := (placeTopology v).top
      letI := (placeTopology v).ring
      (UpperPoints.atPrime v ι 1).UnramifiedSupport (panelVal v)
        (ComplexRoots.root j.toRingHom v).ne_zero r
  spherical : ∀ {z : Frobenius K} {φ : D'.component z.v}
    {W : Type u} [AddCommGroup W] [Module F W] {r : GL ι (panel z.v).F →* Module.End F W},
    Completions.SplitAt J z.v → A.occurs z.w φ r → D'.unramified z.v φ →
    Jacquet.FixSpace (r.comp ((panel z.v).hyp ι).subtype) ≠ ⊥ →
    ∀ τ : Equiv.Perm ι,
      Nonempty (PrincipalOccurrence (W:=W) (panelVal z.v) (ComplexRoots.root j.toRingHom z.v)
        (M.parameters j z φ ∘ τ) r)
  cuspidal : ∀ {v : Place K} {w : RootIdeal K} {φ : D'.component v}
    {W : Type u} [AddCommGroup W] [Module F W] {r : GL ι (panel v).F →* Module.End F W},
    Completions.SplitAt J v → Above w v → A.occurs w φ r →
    letI := (placeTopology v).top
    letI := (placeTopology v).ring
    ∀ ψ, (UpperPoints.atPrime v ι 1).PrincipalEmbedding (panelVal v)
      (ComplexRoots.root j.toRingHom v).ne_zero r ψ → A.support w φ ψ

end SplitModels

end LocalIndices.Roster

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.DiscreteSumAtSplit
section




/-! # Normalized inducing data of a discrete sum at split places -/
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
omit [Fintype T]

variable {A' : SplitModels ι D' F}

open Patch.Monodromy Patch.Monodromy.Expansion
variable {V₀ : Set (Place K)} {v : Place K} {w : RootIdeal K}

/-- The complex cuspidal constituents of one discrete sum with their
normalized supercuspidal supports at split places, transported by j. -/
structure CuspidalList (ι K F : Type u) [Field K] [NumberField K] [Field F] where
  C : CuspidalParameters ι K
  characters : ∀ v : Place K, RootIdeal K →
    (∀ i, Fin (C.ranks.a i) → (panel v).Fˣ →* F) → Prop

namespace CuspidalList
variable (B : CuspidalList ι K F)

def assembles (j : ℂ ≃+* F) (ψ : ι → (panel v).Fˣ →* F)
    (x : ∀ i, Fin (B.C.ranks.a i) → (panel v).Fˣ →* F) :=
  ∃ τ : Equiv.Perm ι, ∀ i t, ψ i t =
    terms B.C.ranks (fun k l ↦ ⇑(x k l))
      (LocalWeil.half (panelVal v) (ComplexRoots.root j.toRingHom v)) t (τ i)

/-- The two uses of local compatibility of the isobaric sum with
normalized parabolic induction, including the full discrete strings. -/
structure Decomposes (A' : SplitModels ι D' F) (M : SplitComponents ι D')
    (j : ℂ ≃+* F) (π : D'.linear) : Prop where
  good : ∀ z : Frobenius K, Completions.SplitAt J z.v → D'.unramified z.v (D'.atPlace π z.v) →
    ∃ τ : Equiv.Perm ι, B.C.strings j z = M.parameters j z (D'.atPlace π z.v) ∘ τ
  split : ∀ (v : Place K) (w : RootIdeal K), Completions.SplitAt J v → Above w v →
    ∀ ψ, A'.support w (D'.atPlace π v) ψ →
      ∃ x, B.characters v w x ∧ B.assembles (v:=v) j ψ x

end CuspidalList

end Roster
end LocalIndices
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.DefiniteAutomorphicSpectrum
section



/-! # The smooth spectrum at trivial infinity type -/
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
set_option maxHeartbeats 8200000
set_option synthInstance.maxHeartbeats 522000

open LocalIndices CompactPoints DefiniteCatalogue
namespace LocalIndices.Roster
variable (D : Roster L ι J) (X : FullSpace L p b₀ ι D₀.D)
    (sp : ∀ z : FixedPlace N, Completions.SplitAt J z.z.v)
attribute [local instance] act actOld
omit [IsTopologicalRing F] [NumberField K'] [DecidableEq N.J]


open Jacquet Jacquet.UnitaryForm
variable {Y : Submodule F (D.A → F)} {f : D.model.AutomorphicPart Y} {σ : D'.G}
    {hx : ExactSupport X}

omit [TopologicalSpace F] [Algebra D₀.D F] [Fintype T]
open Adeles.Bundle Chart
variable {v : Place K} {w : RootIdeal K} {π : D'.linear}

/-- The occurrence of a definite automorphic representation in the
space of smooth functions, described on each direct factor. -/
structure Models (A' : SplitModels ι D' F) (σ : D'.G)
    (a : D.model.AutomorphicPart Y) : Prop where
  fixed : ∀ v ∉ S, D'.spherical σ v ↔
    FixSpace (F:=F) (V:=↥Y) ((a.atPlace (D.B.single v).inl).comp (D.B.K v).subtype) ≠ ⊥
  original : ∀ t, ∀ W : Submodule F Y, ∀ h : SimplePart (a.atPlace (D.chosen t).incl) W,
    A'.occurs (L.w t) (D'.localChange σ (L.primes t).val) (W:=↥W) h.2.1.subaction
  outside : ∀ (z : Frobenius K) (hv : z.v ∉ S) (h : Completions.SplitAt J z.v),
    ∀ W : Submodule F Y, ∀ b : SimplePart (a.atPlace (D.away z hv h).incl) W,
      A'.occurs z.w (D'.localChange σ z.v) (W:=↥W) b.2.1.subaction

/-- The two directions of the automorphic decomposition in weight zero. -/
structure AutomorphicDecomposition (A' : SplitModels ι D' F)
    (M : SplitComponents ι D') : Prop where
  functions : ∀ {Y : Submodule F (D.A → F)} (a : D.model.AutomorphicPart Y),
    ∃ σ, D'.trivialInfinity σ ∧ D.Models A' σ a
  realization : ∀ σ, D'.trivialInfinity σ →
    ∃ Y : Submodule F (D.A → F), ∃ a : D.model.AutomorphicPart Y, D.Models A' σ a ∧
      ∀ {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] {b₀ : ℕ}
      (X : FullSpace L p b₀ ι O),
        letI := D.t X
        letI := D.tg X
        (∀ i, M.steinberg (above X i) (D'.localChange σ (above X i))) →
          SpecialConstituent (D.c X) a

end LocalIndices.Roster

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.IwahoriFromModels
section


/-! # Recovering the Iwahori type at places in the original support -/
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
omit [Fintype T]

variable {A' : SplitModels ι D' F}

variable {D}
namespace Models

theorem at_old (h : D.Models A' σ f) (u : A'.Classification M j) (ht : D.Canonical)
    (t : T) (s : Completions.SplitAt J (L.primes t).val)
    (hi : M.iwahori (L.primes t).val (D'.localChange σ (L.primes t).val)) :
    (D.chosen t).unramifiedPart (D:=D.D) (panel_factors (L.primes t).val)
      (panelVal (L.primes t).val) (ComplexRoots.root j.toRingHom (L.primes t).val) f := by
  obtain ⟨W,b⟩ := Bundle.Chart.has_simple (i:=(L.primes t).val) (D:=D.D) f j
  have hc : SimplePart (f.atPlace (D.chosen t).incl) W := (D.chosen t).simple b
  refine ⟨W,b,?_⟩
  let U : PanelTopology (panel (L.primes t).val) → Prop := fun P ↦
    letI := P.top
    letI := P.ring
    (UpperPoints.atPrime (L.primes t).val ι 1).UnramifiedSupport (panelVal (L.primes t).val)
      (ComplexRoots.root j.toRingHom (L.primes t).val).ne_zero
      ((D.chosen t).pull (V:=↥W) b.2.1.subaction)
  change U (D.chosen t).t
  rw [ht.original]
  exact u.iwahori s (L.above t) (h.original t W hc) hi

omit [Fact p.Prime] in
theorem away (h : D.Models A' σ f) (u : A'.Classification M j) (ht : D.Canonical)
    (s : ∀ v ∈ S, Completions.SplitAt J v) : D.AwayConstituents (p:=p) M σ f j := by
  refine ⟨fun v hv ↦ (h.fixed v hv).mp,?_⟩
  intro v hv _ hi
  obtain ⟨t,ht'⟩ := L.primes.surjective ⟨v,hv⟩
  have e : (L.primes t).val = v := congrArg Subtype.val ht'
  subst v
  rw [D.chartAt_eq]
  exact h.at_old u ht t (s _ hv) hi

end Models

end Roster
end LocalIndices
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.TransferredSatake
section


/-! # Satake data at any split unramified place in any order -/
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

variable {D}

theorem Models.spherical (h : D.Models A' σ f) (u : A'.Classification M j)
    (z : FixedPlace N) (hu : D'.unramified z.z.v (D'.localChange σ z.z.v))
    {c : ι → F} (he : ∃ τ : Equiv.Perm ι, c = M.parameters j z.z (D'.localChange σ z.z.v) ∘ τ) :
    (D.site X sp z).component f (ComplexRoots.root j.toRingHom z.z.v) c := by
  obtain ⟨W,b⟩ := (D.away z.z z.hv (sp z)).has_chart_simple (D:=D.D) f j
  obtain ⟨τ,rfl⟩ := he
  exact ⟨W,b,fun hK ↦ u.spherical (sp z) (h.outside z.z z.hv (sp z) W b) hu hK τ⟩

theorem Models.from_transfer (h : D.Models A' σ f) (u : A'.Classification M j)
    (z : FixedPlace N) (ht : D'.Change σ π) (hu : D'.unramified z.z.v (D'.atPlace π z.z.v))
    {c : ι → F} (he : ∃ τ : Equiv.Perm ι, c = M.parameters j z.z (D'.atPlace π z.z.v) ∘ τ) :
    (D.site X sp z).component f (ComplexRoots.root j.toRingHom z.z.v) c := by
  rw [← ht.2 _ (.inl (sp z))] at hu he
  exact h.spherical X sp u z hu he

end Roster
end LocalIndices
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.SteinbergAtSplitPlace
section





/-! # A local match on the specified split factor -/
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

variable {D}

/-- Compatibility at just one split place, with the normalization
of the unramified character left unspecified. -/
def LocalSteinberg (A' : SplitModels ι D' F) (M : SplitComponents ι D') : Prop :=
  ∀ {v : Place K} {w : RootIdeal K} {φ : D'.component v}
    {W : Type u} [AddCommGroup W] [Module F W] {r : GL ι (panel v).F →* Module.End F W},
    Completions.SplitAt J v → Above w v → A'.occurs w φ r → M.steinberg v φ →
      letI := (placeTopology v).top
      letI := (placeTopology v).ring
      Rect.IsSteinberg (F := F) (V := W) (ι := ι) (panel v).O r

omit [Fintype T] in
theorem Models.steinberg_local [CharZero F] (j : ℂ ≃+* F)
    (h : D.Models A' σ f) (u : LocalSteinberg A' M) (ht : D.Canonical)
    (t : T) (s : Completions.SplitAt J (L.primes t).val)
    (hi : M.steinberg (L.primes t).val (D'.localChange σ (L.primes t).val)) :
    letI := (D.chosen t).t.top
    letI := (D.chosen t).t.ring
    Rect.ContainsSteinberg (F := F) (V := ↥Y) (ι := ι) (panel (L.primes t).val).O
      (f.atPlace (D.chosen t).incl) := by
  haveI : Nontrivial Y := Submodule.nontrivial_iff_ne_bot.mpr f.simple.1
  obtain ⟨x,hx⟩ := exists_ne (0 : Y)
  obtain ⟨W,b,hb⟩ := f.absolute_at j (D.B.atOne (D.chosen t).e)
    (D.B.atOne_applied _) hx
  let U : PanelTopology (panel (L.primes t).val) → Prop := fun P ↦
    letI := P.top
    letI := P.ring
    Rect.ContainsSteinberg (F := F) (V := ↥Y) (ι := ι) (panel (L.primes t).val).O
      (f.atPlace (D.chosen t).incl)
  change U (D.chosen t).t
  rw [ht.original]
  letI := (placeTopology (L.primes t).val).top
  letI := (placeTopology (L.primes t).val).ring
  exact Rect.IsSteinberg.occurs b.2.1 (u s (L.above t) (h.original t W b) hi) hb

end Roster
end LocalIndices
end BUFM.Primes.Marking.Ambient.Projection

end
end
