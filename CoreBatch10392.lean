import CoreBatch10332
import CoreBatch10372
import CoreBatch10373
import CoreBatch10317
import CoreBatch10341
import CoreBatch10386
import CoreBatch10366
import CoreBatch10352
import CoreBatch10309


-- Positive.OldFromCuspidal
section



/-! # Cuspidal comparisons at split places in the original set -/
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
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 522000


open LocalIndices LocalIndices.Roster DefiniteCatalogue Jacquet

open Control.Cover Jacquet Common Diagonal
variable {l m a : ℕ} {hj : OldDepth X a} (R₁ : ReciprocitySystem.{u})
    (u : ∀ k : N.J, (panel (marked N m k)).Oˣ)
    {V₁ : Set (Place K)}

namespace Transfer
variable {hv : ContainsP V₁ p} (V : Transfer L ρ κ hv j)
    (hZ : BZ.{u}) (R₂ : LocalWeil.Reciprocity R₁)
    {W : Type u} [AddCommGroup W] [Module F W]
    {H : Type u} [Group H] [TopologicalSpace H] [Nonempty ι]
open LocalWeil
set_option maxHeartbeats 5000000

def oldFactors (B₀ : Ground L p ρ) (hj : OldDepth X a) (k : X.s)
    (r : Panel.localGL (oldFamily X) ι k →* Module.End F W) :=
  let z : Frobenius K := (OldDepth.sites X).z k
  (oldData hZ R₁ hj j k).FromFactors r V.system.piece (oldRestriction B₀ k)
    (R₂.atFrob z).toUnits


variable {V R₁ R₂ hZ}
omit [DecidableEq X.WeightIndex] [IsTopologicalRing F] [Fintype T] in
theorem oldFactors.comparison {k : X.s}
    {r : Panel.localGL (oldFamily X) ι k →* Module.End F W}
    (h : V.oldFactors R₁ hZ R₂ B₀ hj k r)
    (hx : ExactSupport X) :
    V.oldComparison R₁ hZ R₂ B₀ hj k r := by
  let z : Frobenius K := (OldDepth.sites X).z k
  have he := LocalWeil.cyclotomic (R₂.atFrob z) κ
    (show Primes.below z.v ≠ p from hx.2 k) (ComplexRoots.square j.toRingHom z.v)
  exact Panel.AtResidue.FromFactors.galois (L:=oldFamily X) (k:=k) (a:=r)
    (D:=oldData hZ R₁ hj j k)
    (B:=V.system.piece) (π:=oldRestriction B₀ k) (recip:=(R₂.atFrob z).toUnits) h he

end Transfer

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.WeilForTheList
section




/-! # Local comparisons for the cuspidal constituents away from the coefficient prime -/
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

abbrev Realizations (B : CuspidalList ι K F) (L : Catalogue S T) (ρ : GK K →* Point d ν)
    (κ : ℤ_[p] →+* D₀.D) :=
  B.C.ranks.Choices (cmConj L ρ) (CMChar ρ (Tate.pass F (Tate.cyc K κ)))

variable (P₀ : B.Realizations L ρ κ)

/-- Compatibility away from p, on the Weil group at a split place
where the cuspidal supports consist of characters. -/
def Away (R₂ : LocalWeil.Reciprocity R₁) (V₀ : Set (Place K)) (j : ℂ ≃+* F)
    (P₀ : B.Realizations L ρ κ) : Prop :=
  ∀ z : Frobenius K, z.v ∈ V₀ → Primes.below z.v ≠ p →
    ∀ h : group z ≤ cmGroup ρ, ∀ x, B.characters z.v z.w x →
      Nonempty (Components P₀ (Subgroup.inclusion h)
        ((LocalWeil.half (panelVal z.v) (ComplexRoots.root j.toRingHom z.v)).comp
          (R₂.atFrob z).toUnits) (fun i k g ↦ x i k ((R₂.atFrob z).toUnits g)))

end CuspidalList

end Roster
end LocalIndices
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.MarkedFromCuspidal
section



/-! # Cuspidal comparisons at the split auxiliary places -/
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
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 522000


open LocalIndices LocalIndices.Roster DefiniteCatalogue Jacquet

open Control.Cover Jacquet Common Diagonal
variable {l m a : ℕ} {hj : OldDepth X a} (R₁ : ReciprocitySystem.{u})
    (u : ∀ k : N.J, (panel (marked N m k)).Oˣ)
    {V₁ : Set (Place K)}

namespace Transfer
variable {hv : ContainsP V₁ p} (V : Transfer L ρ κ hv j)
    (hZ : BZ.{u}) (R₂ : LocalWeil.Reciprocity R₁)
    {W : Type u} [AddCommGroup W] [Module F W]
    {H : Type u} [Group H] [TopologicalSpace H] [Nonempty ι]
open LocalWeil
set_option maxHeartbeats 5000000

def newFactors (B₀ : Ground L p ρ) (θ : GK K →* D₀.Dˣ) (hd : AtDepth N m l b₀) (k : N.J)
    (r : Panel.localGL (markedFamily (newUnits R₁ R₂ N m)) ι k →* Module.End F W) :=
  (newData hZ R₁ R₂ j θ hd k).FromFactors r V.system.piece (markedRestriction B₀ N m k)
    (R₂.atFrob (N.run.y m k)).toUnits


variable {V R₁ R₂ hZ}
omit [IsTopologicalRing F] [DecidableEq N.J] in
theorem newFactors.comparison {k : N.J} {hd : AtDepth N m l b₀}
    {r : Panel.localGL (markedFamily (newUnits R₁ R₂ N m)) ι k →* Module.End F W}
    (h : V.newFactors R₁ hZ R₂ B₀ θ hd k r) :
    V.newComparison R₁ hZ R₂ B₀ θ hd k r := by
  let z := N.run.y m k
  have hn : Primes.below z.v ≠ p := (N.run.good m).away k
  have he := LocalWeil.cyclotomic (R₂.atFrob z) κ hn (ComplexRoots.square j.toRingHom z.v)
  exact Panel.AtResidue.FromFactors.galois (L:=markedFamily (newUnits R₁ R₂ N m)) (k:=k)
    (a:=r) (D:=newData hZ R₁ R₂ j θ hd k)
    (B:=V.system.piece) (π:=markedRestriction B₀ N m k) (recip:=(R₂.atFrob z).toUnits) h he

end Transfer

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.DefiniteSpectrum
section



/-! # Fixing the quotient, coordinates and level subgroups in the local spectral comparison -/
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
set_option maxHeartbeats 19500000
set_option synthInstance.maxHeartbeats 522000
namespace DefiniteCatalogue
variable (D : DefiniteCatalogue.{u})

def definite (R₁ : ReciprocitySystem.{u}) {E : Arithmetic.{u}} (B : Definite.BorelTheorem E) : Prop :=
  ∀ {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    {ι Z R T : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι] [Group Z] [Field R] [Fintype T]
    {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Rˣ} {ρ : GK K →* Point d ν}
    {S : Set (Place K)} {L : Catalogue S T} {p : ℕ} [Fact p.Prime]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {ψ : Z →* V.Dˣ}
    (J : FieldView K K') {ℓ : ℕ}, ∀ (hp : PositiveField J ρ) (ha : Admissible J S ℓ),
    let W := Definite.standard B L ha ι
    ∀ (hs : ContainsP S p) (B₀ : Primes.Ground L p ρ)
    {κ : ℤ_[p] →+* V.D} {θ : GK K →* V.Dˣ}, Tate.Normalization κ ρ ψ θ →
    ∀ {b l : ℕ} (a : PositiveBG.LocalParameters L p b l ι V.D)
    [DecidableEq (a.space E).WeightIndex] {S₀ : (a.space E).Directions}
    {τ₀ : (a.space E).WeightIndex → V.Dˣ} {D₁ : ∀ k, UnitScalars S₀ τ₀ k},
    Ready S₀ τ₀ D₁ κ θ → ∀ (c : Coefficient.Comparison V.D) {j : ℕ} (hj : OldDepth (a.space E) j),
      letI := Valued.mk' c.A.valuation
      ∀ N : Marking L p ρ (E.primes K p) (FieldLevel.finite L) ∅,
        ∃ _ : DecidableEq N.J, W.AtRoster (N:=N) (LocalIndices.split hp ha hs) R₁
          D₁ hj κ θ B₀ hs (LocalIndices.Roster.exact_support a E) c.j (D.components J ι)

variable {D} {E : Arithmetic.{u}} {R₁ : ReciprocitySystem.{u}} {B : Definite.BorelTheorem E}

theorem definite.restricted (h : D.definite R₁ B) : D.restricted R₁ E := by
  intro K K' _ _ _ _ _ ι Z R T _ _ _ _ _ _ P d ν ρ S L p _ V _ ψ J ℓ hp ha
  exact ⟨Definite.standard B L ha ι,h J hp ha⟩

end DefiniteCatalogue

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.WeightZeroDecomposition
section


/-! # Weight-zero spectra specified one place at a time -/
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

/-- Decomposition into weight-zero automorphic representations.
Only single places enter the specification of the local factors. -/
structure WeightZero (D : Roster L ι J) (A' : SplitModels ι D' F) : Prop where
  functions : ∀ {Y : Submodule F (D.A → F)} (a : D.model.AutomorphicPart Y),
    ∃ σ, D'.trivialInfinity σ ∧ D.Models A' σ a
  realization : ∀ σ, D'.trivialInfinity σ →
    ∃ Y : Submodule F (D.A → F), ∃ a : D.model.AutomorphicPart Y, D.Models A' σ a

theorem WeightZero.decomposition [CharZero F] (j : ℂ ≃+* F) (h : D.WeightZero A')
    (u : LocalSteinberg A' M) (ht : D.Canonical) (s : ∀ v ∈ S, Completions.SplitAt J v) :
    D.AutomorphicDecomposition A' M := by
  refine ⟨h.functions,fun σ hσ ↦ ?_⟩
  obtain ⟨Y,a,ha⟩ := h.realization σ hσ
  refine ⟨Y,a,ha,?_⟩
  intro p hp O hO b₀ X
  exact ha.steinberg_simultaneous X j u ht s

end Roster
end LocalIndices
end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.JointRestricted
section



/-! # Finite image from a restricted product and the indicated local comparisons -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime


set_option synthInstance.maxHeartbeats 800000

variable (E : Arithmetic.{u}) (L : AtCoefficient.DemushkinTheorem.{u}) (T : Completions.SolubleLaws.{u})
    (Y : BaseChange.OtherSpectra.{u}) (Ψ : BaseChange.Packets.{u})
    (hi : Y.includes Ψ) (hq : Y.quadratic Ψ) (ht : Y.twists) (hu : Y.uniqueness Ψ)
    (hk : Ψ.filtered) (h₂ : Ψ.strongChange)
    (D : Marking.Ambient.Projection.DefiniteCatalogue.{u})
    (R₁ : PlaceRing.ReciprocitySystem.{u}) (hL : D.restricted R₁ E) (hd : D.classical) (hr : Ψ.langlands D)

variable (Λ : CoefficientTheory.{u}) (A : PotentialTheorem Λ)
    (S : Dwork.Binary.Elliptic.BoundedIndex.{u}) (T₀ : Dwork.Transvections.Classification.{u})
    (B : Parameters.{u}) (h : ParameterLaws (Hodge.parameters B) Λ (Ψ.projections (Y.spectra Ψ)))
    (hc : (Hodge.parameters B).characters) (g : CharacterPair.Families Λ (Hodge.parameters B))
    (R : RealParameters.{u}) (Δ₀ : Induction.InductionSpectrum.{u})
    (c : Δ₀.CyclicLaws) (r : (Δ₀.ordinary R).lifting)
    (r' : R.galois (Hodge.parameters B) (Ψ.projections (Y.spectra Ψ)))
    (I : Induction.ReciprocityLaws.{u}) (e : RealCohomology.Families (Δ₀.real R) (Hodge.parameters B))
    (M : Specialization.Approximation.{u})

include L T hi hq ht hu hk h₂ A S T₀ h hc g c r r' I e M hL hd hr

theorem torsion_from_restricted_product : Torsion.{u,u} :=
  torsion_from_hyperspecial E L T Y Ψ hi hq ht hu hk h₂ D (Marking.Ambient.Projection.DefiniteCatalogue.adeles.levels hL.adeles) hd hr
    Λ A S T₀ B h hc g R Δ₀ c r r' I e M

theorem away_from_restricted_product : Unramified.{u,u} :=
  away (torsion_from_restricted_product E L T Y Ψ hi hq ht hu hk h₂ D R₁ hL hd hr
    Λ A S T₀ B h hc g R Δ₀ c r r' I e M)

theorem statements_from_restricted_product : Deformation.Statements.{u} :=
  Deformation.all_statements (torsion_from_restricted_product E L T Y Ψ hi hq ht hu hk h₂ D R₁ hL hd hr
    Λ A S T₀ B h hc g R Δ₀ c r r' I e M)

end BUFM.PositiveBG

end
end


-- Positive.JointDefinite
section



/-! # Finite image from the spectral comparisons on the standard definite unitary group -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime


set_option synthInstance.maxHeartbeats 800000

variable (E : Arithmetic.{u}) (L : AtCoefficient.DemushkinTheorem.{u}) (T : Completions.SolubleLaws.{u})
    (Y : BaseChange.OtherSpectra.{u}) (Ψ : BaseChange.Packets.{u})
    (hi : Y.includes Ψ) (hq : Y.quadratic Ψ) (ht : Y.twists) (hu : Y.uniqueness Ψ)
    (hk : Ψ.filtered) (h₂ : Ψ.strongChange)
    (D : Marking.Ambient.Projection.DefiniteCatalogue.{u})
    (R₁ : PlaceRing.ReciprocitySystem.{u})
    (B₁ : PlaceRing.Definite.BorelTheorem E) (hL : D.definite R₁ B₁) (hd : D.classical) (hr : Ψ.langlands D)

variable (Λ : CoefficientTheory.{u}) (A : PotentialTheorem Λ)
    (S : Dwork.Binary.Elliptic.BoundedIndex.{u}) (T₀ : Dwork.Transvections.Classification.{u})
    (B : Parameters.{u}) (h : ParameterLaws (Hodge.parameters B) Λ (Ψ.projections (Y.spectra Ψ)))
    (hc : (Hodge.parameters B).characters) (g : CharacterPair.Families Λ (Hodge.parameters B))
    (R : RealParameters.{u}) (Δ₀ : Induction.InductionSpectrum.{u})
    (c : Δ₀.CyclicLaws) (r : (Δ₀.ordinary R).lifting)
    (r' : R.galois (Hodge.parameters B) (Ψ.projections (Y.spectra Ψ)))
    (I : Induction.ReciprocityLaws.{u}) (e : RealCohomology.Families (Δ₀.real R) (Hodge.parameters B))
    (M : Specialization.Approximation.{u})

include L T hi hq ht hu hk h₂ A S T₀ h hc g c r r' I e M hL hd hr

theorem torsion_from_definite : Torsion.{u,u} :=
  torsion_from_restricted_product E L T Y Ψ hi hq ht hu hk h₂ D R₁ hL.restricted hd hr
    Λ A S T₀ B h hc g R Δ₀ c r r' I e M

theorem away_from_definite : Unramified.{u,u} :=
  away (torsion_from_definite E L T Y Ψ hi hq ht hu hk h₂ D R₁ B₁ hL hd hr
    Λ A S T₀ B h hc g R Δ₀ c r r' I e M)

theorem statements_from_definite : Deformation.Statements.{u} :=
  Deformation.all_statements (torsion_from_definite E L T Y Ψ hi hq ht hu hk h₂ D R₁ B₁ hL hd hr
    Λ A S T₀ B h hc g R Δ₀ c r r' I e M)

end BUFM.PositiveBG

end
end


-- Positive.SuccessiveLines
section


/-! # From a stable flag to one-dimensional successive quotients at every coefficient place -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes Specialization AuxiliaryPrime Completions OrderedFlag Coefficient
namespace SinglePlace
open Induction Dwork.Hecke
variable {K L E Ω ι : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Fintype ι] [LinearOrder ι] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {κ : ℤ_[p] →+* V.D}
    {i : ℤ_[p] →+* E} {j : E →+* Ω} {b : FractionRing V.D →+* E}
    {T : GK K →* GL ι E}
set_option synthInstance.maxHeartbeats 310000
set_option maxHeartbeats 4200000

open SingleBlock Reduction.Avoidance Dwork.Binary

open AtCoefficient CutAt Crystalline
namespace Potential
variable {B : Form.Catalogue.{u}} {H : Type u} [Field H] [NumberField H] [Algebra H K]
    {Q : FieldView H K} {W : GK K →* GL ι V.D} {d : ℤ}
    {e : Closure V.D ≃+* B.C} {π : ParameterData K ι B.C}
    {a : (K →ₐ[ℚ] B.C) → ι → ℤ} {Φ : Crystalline.Rings.{u}}


variable {G : Type u} [Group G]

def ByLines (T : G →* GL ι E) : Prop :=
  ∃ U : ℕ → Submodule E (ι → E), U 0 = ⊥ ∧ U (Fintype.card ι) = ⊤ ∧
    (∀ j ≤ Fintype.card ι, ∀ g x, x ∈ U j → (T g).val *ᵥ x ∈ U j) ∧
    ∀ j, j < Fintype.card ι → U j ≤ U (j+1) ∧
      finrank E (U (j+1) ⧸ (U j).submoduleOf (U (j+1))) = 1

omit [CharZero E] [IsAlgClosed E] in
theorem lines {T : G →* GL ι E} (h : FullFlag T) : ByLines T := by
  refine ⟨h.V,Submodule.finrank_eq_zero.mp (h.rank 0 (Nat.zero_le _)),
    Submodule.eq_top_of_finrank_eq ?_,h.stable,?_⟩
  · rw [h.rank _ le_rfl,Module.finrank_pi]
  · intro j hj
    have hm := h.mono j (j+1) (Nat.le_succ _) hj
    refine ⟨hm,?_⟩
    have he := ((h.V j).submoduleOf (h.V (j+1))).finrank_quotient_add_finrank
    rw [(Submodule.submoduleOfEquivOfLe hm).finrank_eq,h.rank _ hj.le,h.rank _ hj] at he
    omega

def LocalLines (b : FractionRing V.D →+* E) (W : GK K →* GL ι V.D) :=
  ∀ v : atPrime K p, ∀ w, Above w v.val →
    ByLines ((scalarExtension b W).comp (decomp w).subtype)

omit [CharZero E] [IsAlgClosed E] [CharZero V.D] [NumberField K] [Fact p.Prime] in
theorem local_lines (h : LocalFlag b W) : LocalLines b W :=
  fun v w hw ↦ lines (h v w hw).some

end Potential
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.ChangeOrdinaryFiltration
section


/-! # Conjugation of ordinary filtrations and their graded characters -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.OrdinaryGrading
open Matrix Module AtCoefficient.Origin Periods Periods.Weil Finset
universe u
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 290000

open Primes Induction Reduction PlaceRing Crystalline
variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
    {v : PointAt K p}

variable {ι E : Type u} [Fintype ι] [LinearOrder ι] [Field E] [CharZero E] [IsAlgClosed E]
    {i : ℤ_[p] →+* E} {R : GK K →* GL ι E} {A : ReciprocitySystem.{u}}

variable {S : GK K →* GL ι E} {X : GL ι E}

omit [NumberField K] [Fact p.Prime] [CharZero E] [IsAlgClosed E] in
theorem Filtered.steps (F : Filtered R v) (j : Fin (Fintype.card ι)) :
    1 + finrank E (F.Fil (j.val+1)) = finrank E (F.Fil j.val) := by
  have h := ((F.Fil (j.val+1)).submoduleOf (F.Fil j.val)).finrank_quotient_add_finrank
  rw [(Submodule.submoduleOfEquivOfLe (F.decreasing (Nat.le_succ j.val))).finrank_eq,
    F.dim j] at h
  exact h

omit [NumberField K] [Fact p.Prime] [CharZero E] [IsAlgClosed E] in
def Filtered.move (F : Filtered R v) (h : ∀ g, X * R g * X⁻¹ = S g) :
    Filtered S v := by
  let e := LinearMap.GeneralLinearGroup.toLinearEquiv (Matrix.GeneralLinearGroup.toLin X)
  have hX (g : GK K) (x : ι → E) : e ((R g).val *ᵥ x) = (S g).val *ᵥ (e x) := by
    change X.val *ᵥ ((R g).val *ᵥ x) = (S g).val *ᵥ (X.val *ᵥ x)
    rw [mulVec_mulVec,mulVec_mulVec]
    have ht : X * R g = S g * X := by rw [← h,mul_assoc (X * R g),inv_mul_cancel,mul_one]
    exact congrArg (fun t : GL ι E ↦ t.val *ᵥ x) ht
  refine ⟨fun j ↦ (F.Fil j).map e.toLinearMap,?_,?_,?_,?_,?_,F.χ,?_,F.exponent,
    F.ordered,F.weights⟩
  · simp only [F.start,Submodule.map_top]
    exact LinearMap.range_eq_top.mpr e.surjective
  · simp only [F.stop,Submodule.map_bot]
  · exact fun _ _ h' ↦ Submodule.map_mono (F.decreasing h')
  · rintro j g _ ⟨x,hx,rfl⟩
    exact ⟨_,F.stable j g x hx,hX _ _⟩
  · intro j
    let P := fun j ↦ (F.Fil j).map e.toLinearMap
    have hm : P (j.val+1) ≤ P j.val := Submodule.map_mono (F.decreasing (Nat.le_succ _))
    have hd := ((P (j.val+1)).submoduleOf (P j.val)).finrank_quotient_add_finrank
    rw [(Submodule.submoduleOfEquivOfLe hm).finrank_eq] at hd
    refine Nat.add_right_cancel (hd.trans ?_)
    exact (e.finrank_map_eq _).trans ((F.steps j).symm.trans
      (congrArg (1 + ·) (e.finrank_map_eq _).symm))
  · rintro j g _ ⟨x,hx,rfl⟩
    refine ⟨_,F.graded j g x hx,?_⟩
    rw [map_sub,map_smul]
    exact congrArg (· - (F.χ j g).val • e x) (hX _ _)

omit [IsAlgClosed E] in
theorem OnUnits.move (hr : OnUnits A i R) (h : ∀ g, X * R g * X⁻¹ = S g) :
    OnUnits A i S := by
  intro v
  obtain ⟨F,hF⟩ := hr v
  exact ⟨F.move h,hF⟩

end BUFM.PositiveBG.SinglePlace.OrdinaryGrading

end
end


-- Positive.DimensionsOfSemilinearImagesOfOrdinarySteps
section


/-! # Semilinear change of coefficients on the steps of a filtration -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.OrdinaryGrading
open Matrix Module AtCoefficient.Origin Periods Periods.Weil Finset
open Primes Induction Reduction PlaceRing Crystalline
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 400000
variable {ι E F : Type u} [Fintype ι] [LinearOrder ι] [Field E] [Field F]
variable {K : Type u} [Field K] {p : ℕ} [Fact p.Prime]
    {R : GK K →* GL ι E} {v : PointAt K p}

attribute [local instance] RingHomInvPair.of_ringEquiv
section
variable {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    [Module E M] [Module F N] [FiniteDimensional E M] [FiniteDimensional F N]
    (σ : E ≃+* F)

theorem across_le (e : M ≃ₛₗ[(σ : E →+* F)] N) : finrank E M ≤ finrank F N := by
  have h := (Module.finBasis E M).linearIndependent.map_of_surjective_injectiveₛ
    σ e.toLinearMap.toAddMonoidHom σ.surjective e.injective (fun a x ↦ e.map_smulₛₗ a x)
  simpa only [Fintype.card_fin] using h.fintype_card_le_finrank

theorem across_eq (e : M ≃ₛₗ[(σ : E →+* F)] N) : finrank E M = finrank F N :=
  le_antisymm (across_le σ e) (across_le σ.symm e.symm)

theorem across_subspace (e : M ≃ₛₗ[(σ : E →+* F)] N) (P : Submodule E M) :
    finrank F (P.map e.toLinearMap) = finrank E P :=
  (across_eq σ (e.submoduleMap P)).symm

end

def vectorTransport (σ : E ≃+* F) (ι : Type u) :
    (ι → E) ≃ₛₗ[(σ : E →+* F)] (ι → F) where
  toFun x := σ ∘ x
  invFun y := σ.symm ∘ y
  left_inv x := funext (fun i ↦ σ.symm_apply_apply (x i))
  right_inv y := funext (fun i ↦ σ.apply_symm_apply (y i))
  map_add' x y := funext (fun i ↦ map_add σ (x i) (y i))
  map_smul' a x := funext (fun i ↦ map_mul σ a (x i))

end BUFM.PositiveBG.SinglePlace.OrdinaryGrading

end
end


-- Positive.TheSameOrdinaryFiltrationUnderACoefficientIsomorphism
section


/-! # Ordinary filtrations over isomorphic coefficient fields -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.OrdinaryGrading
open Matrix Module AtCoefficient.Origin Periods Periods.Weil Finset
open Primes Induction Reduction PlaceRing Crystalline
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 400000
variable {ι E F : Type u} [Fintype ι] [LinearOrder ι] [Field E] [Field F]
variable {K : Type u} [Field K] {p : ℕ} [Fact p.Prime]
    {R : GK K →* GL ι E} {v : PointAt K p}

attribute [local instance] RingHomInvPair.of_ringEquiv

def Filtered.relabel (W : Filtered R v) (σ : E ≃+* F) :
    Filtered ((GeneralLinearGroup.map σ.toRingHom).comp R) v := by
  let e := vectorTransport σ ι
  have hX (g : GK K) (x : ι → E) :
      e ((R g).val *ᵥ x) = (GeneralLinearGroup.map σ.toRingHom (R g)).val *ᵥ (e x) :=
    funext fun i ↦ RingHom.map_mulVec σ.toRingHom (R g).val x i
  let χ := fun j ↦ (Units.map σ.toRingHom.toMonoidHom).comp (W.χ j)
  refine ⟨fun j ↦ (W.Fil j).map e.toLinearMap,?_,?_,?_,?_,?_,χ,?_,W.exponent,
    W.ordered,W.weights⟩
  · simp only [W.start,Submodule.map_top]
    exact LinearMap.range_eq_top.mpr e.surjective
  · simp only [W.stop,Submodule.map_bot]
  · exact fun _ _ h' ↦ Submodule.map_mono (W.decreasing h')
  · rintro j g _ ⟨x,hx,rfl⟩
    exact ⟨_,W.stable j g x hx,hX _ _⟩
  · intro j
    let P := fun j ↦ (W.Fil j).map e.toLinearMap
    have hm : P (j.val+1) ≤ P j.val := Submodule.map_mono (W.decreasing (Nat.le_succ _))
    have hd := ((P (j.val+1)).submoduleOf (P j.val)).finrank_quotient_add_finrank
    rw [(Submodule.submoduleOfEquivOfLe hm).finrank_eq] at hd
    refine Nat.add_right_cancel (hd.trans ?_)
    exact (across_subspace σ e _).trans ((W.steps j).symm.trans
      (congrArg (1 + ·) (across_subspace σ e _).symm))
  · rintro j g _ ⟨x,hx,rfl⟩
    refine ⟨_,W.graded j g x hx,?_⟩
    rw [map_sub,map_smulₛₗ]
    exact congrArg (· - (χ j g).val • e x) (hX _ _)

end BUFM.PositiveBG.SinglePlace.OrdinaryGrading

end
end


-- Positive.LabeledOrdinaryCharactersAcrossAlgebraicClosures
section



/-! # The local product over all embeddings under a change of algebraic closure -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.OrdinaryGrading
open Matrix Module AtCoefficient.Origin Periods Periods.Weil Finset
open Primes Induction Reduction PlaceRing Crystalline
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 400000
variable {ι E F : Type u} [Fintype ι] [LinearOrder ι] [Field E] [Field F]
variable {K : Type u} [Field K] {p : ℕ} [Fact p.Prime]
    {R : GK K →* GL ι E} {v : PointAt K p}

variable [NumberField K] [CharZero E] [CharZero F] [IsAlgClosed E] [IsAlgClosed F]
    (σ : E ≃+* F) {i : ℤ_[p] →+* E} {i' : ℤ_[p] →+* F}

theorem labels_transport (hi : ∀ z, σ (i z) = i' z) (x : (O v.v)ˣ) (b : ℤ) :
    σ (labels v i x b) = labels v i' x b := by
  have hh : σ.toRingHom.comp (coeff i) = coeff i' := by
    apply IsFractionRing.ringHom_ext (A:=ℤ_[p])
    intro z
    rw [RingHom.comp_apply,coeff,coeff,IsFractionRing.lift_algebraMap,
      IsFractionRing.lift_algebraMap]
    exact hi z
  rw [product_formula,product_formula,map_zpow₀]
  exact congrArg (· ^ b) (DFunLike.congr_fun hh (normOfUnit v x))

def onSomeUnits (A : ReciprocitySystem.{u}) (i : ℤ_[p] →+* E)
    (R : GK K →* GL ι E) (v : PointAt K p) : Prop :=
  ∃ W : Filtered R v, ∃ U : OpenSubgroup (O v.v)ˣ,
    ∀ j, ∀ x ∈ U, ∀ g : inertia v.w, (reciprocity v A).δ g = x →
      (W.χ j (AtCoefficient.incl v.w g)).val = labels v i x (W.exponent j)

theorem onSomeUnits.transport {S : GK K →* GL ι F} {A : ReciprocitySystem.{u}}
    (h : onSomeUnits A i R v) (hi : ∀ z, σ (i z) = i' z)
    (X : GL ι F) (hX : ∀ g, X * GeneralLinearGroup.map σ.toRingHom (R g) * X⁻¹ = S g) :
    onSomeUnits A i' S v := by
  obtain ⟨W,U,hW⟩ := h
  refine ⟨(W.relabel σ).move hX,U,?_⟩
  intro j x hx g hg
  exact (congrArg σ (hW j x hx g hg)).trans (labels_transport σ hi x _)

end BUFM.PositiveBG.SinglePlace.OrdinaryGrading

end
end
