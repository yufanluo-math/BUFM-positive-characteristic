import CoreBatch10372
import CoreBatch10356
import CoreBatch00330
import CoreBatch10355
import CoreBatch10317
import CoreBatch00369


-- Positive.OldInertialCondition
section



/-! # The comparison on each simple constituent at an original prime away from p -/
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

def oldLocal (f : D.model.AutomorphicPart Y) (B₀ : Ground L p ρ) (hj : OldDepth X a) : Prop :=
  ∀ k : X.s, ∀ M : Submodule F Y, ∀ h : SimplePart
    (f.atPlace ((D.o X).factorMap.inl.comp (Panel.enter (oldFamily X) ι k))) M,
      V.oldComparison (W:=↥M) R₁ hZ R₂ B₀ hj k h.2.1.subaction

variable {D R₁ R₂ hZ V}

omit [DecidableEq X.WeightIndex] in
theorem oldLocal.apply [CharZero F] [Nonempty ι]
    (h : D.oldLocal R₁ V hZ R₂ f B₀ hj) (ht : Tate.Normalization κ ρ ψ θ)
    (hx : ExactSupport X) (t : D.Canonical) (k : X.s) :
    Panel.InertiaOnSimple (oldUnits R₁ hj) k f (D.o X).factorMap
      (V.rep θ) (cmOld B₀ k (X.away k).τ) := by
  intro M hf
  exact Transfer.oldComparison.weil (W:=↥M) (h k M hf) (ht.outside (hx.2 k)).2 (t.old X k)

end LocalIndices.Roster

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.CoefficientSlopes
section





/-! # Place-wise normalization from a single coefficient embedding -/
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

structure Measurement (X : FullSpace L p b₀ ι D₀.D) (F : Type u) [Field F] [Algebra D₀.D F] where
  slope : ∀ k : X.t, Slope F (Primes.norm (L.primes k).val)
  integral : ∀ k, (slope k).AboveRing D₀.D

def atCoefficients [CharZero D₀.D] (c : Coefficient.Comparison D₀.D)
    (hx : ExactSupport X) : Measurement X (Coefficient.Closure D₀.D) where
  slope k := c.atPrime (show Primes.below (L.primes k).val = p from hx.1 k)
  integral k := c.above_atPrime (hx.1 k)

end LocalIndices.Roster

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.PrimaryWeilCondition
section


/-! # Weil comparison at the primes above p before the final twist -/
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

variable (ν₁ : Measurement X F)

def primaryLocal (f : D.model.AutomorphicPart Y) (B₀ : Ground L p ρ) : Prop :=
  ∀ k : X.t,
    letI : TopologicalSpace (panels X k).F := (placeTopology (L.primes k).val).top
    letI : IsTopologicalRing (panels X k).F := (placeTopology (L.primes k).val).ring
    let sq := ComplexRoots.root j.toRingHom (L.primes k).val
    ∀ M : Submodule F Y, ∀ h : SimplePart (f.atPlace (localFactor (D.c X) k).inl) M,
      ∀ ψ, (frames X k).PrincipalEmbedding (V:=↥M) (panelVal (L.primes k).val)
        sq.ne_zero h.2.1.subaction ψ →
      SmoothPrincipal.FromWeil ((frames X k).supportOf sq.val
        (fieldUnits (primaryUnits R₁ X) k) ψ) (V.untwisted.comp (cmOld B₀ k))
        (AtCoefficient.incl (L.w k))
        (fun g ↦ algebraMap D₀.D F (inverseWeight κ (L.w k) g).val) (ν₁.slope k)

end LocalIndices.Roster

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.OrdinaryFromWeil
section


/-! # Transport to the shifted ordinary comparison at the marked p-adic places -/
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

variable {D R₁ V} {ν₁ : Measurement X F}

include hZ in
omit [DecidableEq X.WeightIndex] in
theorem primaryLocal.apply [Nonempty ι]
    (h : D.primaryLocal R₁ V ν₁ f B₀) (t : D.Canonical)
    (hr : Ready S₀ τ₀ D₁ κ θ) (k : X.t) :
    Nonempty (UnitScalars.DeepAxes.Comparison (primaryUnits R₁ X) (D.c X) (D₁ k) f
      ((V.rep θ).comp (cmOld B₀ k))) := by
  letI : TopologicalSpace (panels X k).F := (placeTopology (L.primes k).val).top
  letI : IsTopologicalRing (panels X k).F := (placeTopology (L.primes k).val).ring
  have hz := (hZ j (L.primes k).val).1 ι (frames X k)
  have hc : (D₁ k).cyclotomic F =
      fun g ↦ algebraMap D₀.D F (inverseWeight κ (L.w k) g).val := by
    funext g
    rw [UnitScalars.cyclotomic,hr.inverse k]
  exact ⟨{
    natural := V.untwisted.comp (cmOld B₀ k)
    twisted := V.shift_at hr B₀ k
    ν := ν₁.slope k
    integral := ν₁.integral k
    sq := (ComplexRoots.root j.toRingHom (L.primes k).val).val
    scale := ComplexRoots.square _ _
    ne := (ComplexRoots.root j.toRingHom (L.primes k).val).ne_zero
    compact := (placeTopology _).upper_compact ι
    continuous := t.primary X k
    criterion := hz.1
    geometric := hz.2
    comparison := fun M a ψ he ↦ by rw [hc]; exact h k M a ψ he }⟩

end LocalIndices.Roster

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.PrimaryFromCuspidal
section



/-! # Local compatibility at p from the individual cuspidal factors -/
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

variable (ν₁ : Measurement X F)

def primaryCuspidal (f : D.model.AutomorphicPart Y) (B₀ : Ground L p ρ) : Prop :=
  ∀ k : X.t,
    letI : TopologicalSpace (panels X k).F := (placeTopology (L.primes k).val).top
    letI : IsTopologicalRing (panels X k).F := (placeTopology (L.primes k).val).ring
    let sq := ComplexRoots.root j.toRingHom (L.primes k).val
    ∀ M : Submodule F Y, ∀ h : SimplePart (f.atPlace (localFactor (D.c X) k).inl) M,
      (frames X k).CuspidalPeriods (panelVal (L.primes k).val) sq
        (W:=↥M) h.2.1.subaction V.system.piece (cmOld B₀ k) (AtCoefficient.incl (L.w k))
        (fieldUnits (primaryUnits R₁ X) k)
        (fun g ↦ algebraMap D₀.D F (inverseWeight κ (L.w k) g).val) (ν₁.slope k)

variable {D R₁ V ν₁}

omit [DecidableEq X.WeightIndex] in
theorem primaryCuspidal.toLocal [Nonempty ι] (h : D.primaryCuspidal R₁ V ν₁ f B₀) :
    D.primaryLocal R₁ V ν₁ f B₀ := by
  intro k
  dsimp only
  letI : TopologicalSpace (panels X k).F := (placeTopology (L.primes k).val).top
  letI : IsTopologicalRing (panels X k).F := (placeTopology (L.primes k).val).ring
  intro M a ψ hψ
  exact Panel.Frame.CuspidalPeriods.apply (W:=↥M) (D:=frames X k) (B:=V.system.piece)
    (π:=cmOld B₀ k) (h k M a) (order_zero (primaryUnits R₁ X) k) ψ hψ

end LocalIndices.Roster

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.ComparisonByPlaces
section


/-! # A common parameter and the three types of local comparisons at raised level -/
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

def LocalComparisons (ν₁ : Measurement X F) (hj : OldDepth X a)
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
        D.primaryLocal R₁ V ν₁ f B₀ ∧
        D.oldLocal R₁ V hZ R₂ f B₀ hj ∧
        D.newLocal sp R₁ V hZ R₂ f B₀ θ hd

variable {D sp R₁ R₂ hZ} {ν₁ : Measurement X F}

omit [DecidableEq X.WeightIndex] in
theorem LocalComparisons.sites [CharZero F] [Nonempty ι] {hd : AtDepth N m l b₀}
    (h : D.LocalComparisons sp R₁ hZ R₂ ν₁ hj κ θ B₀ hs j hd)
    (t : D.Canonical) (hl : 0 < l) (ht : Tate.Normalization κ ρ ψ θ) (hx : ExactSupport X)
    (hr : Ready S₀ τ₀ D₁ κ θ) :
    D.Sites sp R₁ (newUnits R₁ R₂ N m) D₁ hj κ θ B₀ hs j hd := by
  intro H hH ho Y f hf
  obtain ⟨V,hg,hp,hi,hn⟩ := h H hH ho Y f hf
  exact ⟨V,hg,primaryLocal.apply hZ hp t hr,hi.apply ht hx t,hn.apply ht hl t⟩

end LocalIndices.Roster

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.RepresentationsByPlaces
section



/-! # One comparison for all old and added places of a fixed-level constituent -/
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

structure AtPlaces (ν₁ : Measurement X F) (hj : OldDepth X a)
    (κ : ℤ_[p] →+* D₀.D) (θ : GK K →* D₀.Dˣ) (B₀ : Primes.Ground L p ρ)
    (hs : ContainsP S p) (hx : ExactSupport X) (j : ℂ ≃+* F)
    (M : SplitComponents ι D') : Prop where
  source : D.Source X sp M hs hx j
  unmarked : D.Shapes X sp κ hs j
  marked : ∀ l, 0 < l → ∀ m, ∀ hd : AtDepth N m l b₀,
    D.LocalComparisons sp R₁ hZ R₂ ν₁ hj κ θ B₀ hs j hd

variable {D sp R₁ R₂ hZ} {ν₁ : Measurement X F} {hx : ExactSupport X}

omit [DecidableEq X.WeightIndex] in
theorem AtPlaces.roster [CharZero F] [Nonempty ι]
    (h : D.AtPlaces sp R₁ hZ R₂ ν₁ hj κ θ B₀ hs hx j M)
    (t : D.Canonical) (ht : Tate.Normalization κ ρ ψ θ) (hr : Ready S₀ τ₀ D₁ κ θ) :
    D.AtRoster sp R₁ D₁ hj κ θ B₀ hs hx j M := by
  refine ⟨h.source,h.unmarked,fun l hl m hd ↦ ?_⟩
  exact ⟨newUnits R₁ R₂ N m,(h.marked l hl m hd).sites t hl ht hx hr⟩

end LocalIndices.Roster

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.SinglePrimaryComponent
section



/-! # A single local representation at each place above p -/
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

variable (ν₁ : Measurement X F)

def primaryComponent (f : D.model.AutomorphicPart Y) (B₀ : Ground L p ρ) : Prop :=
  ∀ k : X.t,
    letI : TopologicalSpace (panels X k).F := (placeTopology (L.primes k).val).top
    letI : IsTopologicalRing (panels X k).F := (placeTopology (L.primes k).val).ring
    let sq := ComplexRoots.root j.toRingHom (L.primes k).val
    ∃ M : Submodule F Y, ∃ h : SimplePart (f.atPlace (localFactor (D.c X) k).inl) M,
      (frames X k).CuspidalPeriods (panelVal (L.primes k).val) sq
        (W:=↥M) h.2.1.subaction V.system.piece (cmOld B₀ k) (AtCoefficient.incl (L.w k))
        (fieldUnits (primaryUnits R₁ X) k)
        (fun g ↦ algebraMap D₀.D F (inverseWeight κ (L.w k) g).val) (ν₁.slope k)

variable {D R₁ V ν₁}

omit [DecidableEq X.WeightIndex] in
theorem primaryComponent.all (h : D.primaryComponent R₁ V ν₁ f B₀) :
    D.primaryCuspidal R₁ V ν₁ f B₀ := by
  intro k
  dsimp only
  letI : TopologicalSpace (panels X k).F := (placeTopology (L.primes k).val).top
  letI : IsTopologicalRing (panels X k).F := (placeTopology (L.primes k).val).ring
  intro M a ψ hψ
  obtain ⟨W,b,hw⟩ := h k
  obtain ⟨l,hl,he⟩ := (localFactor (D.c X) k).between (R:=f.whole) f.irreducible b a
  exact hw ψ (restrictPrincipal (W:=↥W) (Z:=↥M) hψ l hl.1 he)

end LocalIndices.Roster

end BUFM.Primes.Marking.Ambient.Projection

end
end
