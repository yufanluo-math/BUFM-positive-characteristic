import CoreBatch10329
import CoreBatch00726
import CoreBatch00202
import CoreBatch10323
import CoreBatch10250
import CoreBatch10331
import CoreBatch00739
import CoreBatch10332
import CoreBatch10013


-- Positive.SitesForForms
section





/-! # Local conditions for using an ordinary level on a definite unitary group -/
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

namespace DefiniteCatalogue

structure Ready (S₀ : X.Directions) (τ₀ : X.WeightIndex → D₀.Dˣ)
    (D₁ : ∀ k, UnitScalars S₀ τ₀ k) (κ : ℤ_[p] →+* D₀.D) (θ : GK K →* D₀.Dˣ) : Prop where
  degree : ∀ i : X.t, (X.ord i).D = Sites.degree (L.primes i).val
  bound : ∃ j, (∀ i : X.t, Sites.degree (L.primes i).val ≤ j) ∧
    Control.sizeBound p j (Fintype.card ι) ≤ b₀
  roots : ∀ i : X.t, ∀ g ∈ decomp (L.w i),
    PadicInt.toZModPow 2 (Primes.cyclotomic K p g) = 1
  depth : ∀ i : X.s, 2 * (X.V i).h ≤ b₀
  shifted : ∀ i : X.t, ∀ x : L.oldGroup i, (D₁ i).ξ x = θ x.val
  inverse : ∀ i : X.t, ∀ z : inertia (L.w i), (D₁ i).ε z = inverseWeight κ (L.w i) z

end DefiniteCatalogue

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.UniformLevels
section




/-! # Ordinary levels independent of a Galois lift or a distinguished cuspidal constituent -/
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

namespace DefiniteCatalogue
variable (D : DefiniteCatalogue.{u})

def provides (C : ClassicalPrimes K p) (B₀ : Primes.Ground L p ρ) (S₀ : X.Directions)
    (τ₀ : X.WeightIndex → D₀.Dˣ) (D₁ : ∀ k, UnitScalars S₀ τ₀ k)
    (κ : ℤ_[p] →+* D₀.D) (θ : GK K →* D₀.Dˣ) (hs : ContainsP S p)
    (J : FieldView K K') (c : Coefficient.Comparison D₀.D) : Prop :=
  letI := Valued.mk' c.A.valuation
  ∃ A : Set ℕ, A.Finite ∧ ∀ N : Marking L p ρ C (FieldLevel.finite L) A,
    ∃ _ : DecidableEq N.J,
      LocalDefiniteLevels N B₀ S₀ τ₀ D₁ κ θ (D.components J ι) c.j hs

/-- Geometry of the levels and comparison for individual irreducible representations.
This property is required only at the fields and local data specified here. -/
def levels (E : Arithmetic.{u}) : Prop :=
  ∀ {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    {ι Z R T : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Group Z] [Field R] [Fintype T]
    {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Rˣ} {ρ : GK K →* Point d ν}
    {S : Set (Place K)} {L : Catalogue S T} {p : ℕ} [Fact p.Prime]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {ψ : Z →* V.Dˣ}
    (J : FieldView K K') {ℓ : ℕ}, PositiveField J ρ → Admissible J S ℓ →
    ∀ (hs : ContainsP S p) (B₀ : Primes.Ground L p ρ)
    {κ : ℤ_[p] →+* V.D} {θ : GK K →* V.Dˣ}, Tate.Normalization κ ρ ψ θ →
    ∀ {b l : ℕ} (a : PositiveBG.LocalParameters L p b l ι V.D)
    [DecidableEq (a.space E).WeightIndex] {S₀ : (a.space E).Directions}
    {τ₀ : (a.space E).WeightIndex → V.Dˣ} {D₁ : ∀ k, UnitScalars S₀ τ₀ k},
    Ready S₀ τ₀ D₁ κ θ → ∀ c, D.provides (E.primes K p) B₀ S₀ τ₀ D₁ κ θ hs J c

end DefiniteCatalogue

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.DefiniteApplication
section



/-! # From level comparison for all constituents to a specified integral matrix system -/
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

namespace DefiniteCatalogue
variable (D : DefiniteCatalogue.{u}) (E : Arithmetic.{u})
    [Nonempty ι] [CharZero D₀.D]

theorem matrices (hL : D.levels E) (hd : D.descends) (hr : D.realizes Φ)
    (h : PositiveField J ρ) (ha : Admissible J S u.ℓ) (hs : ContainsP S p)
    (B₀ : Primes.Ground L p ρ) (hn : Tate.Normalization κ ρ ψ θ)
    {l : ℕ} (a : PositiveBG.LocalParameters L p b₀ l ι D₀.D)
    [DecidableEq (a.space E).WeightIndex] {S₀ : (a.space E).Directions}
    {τ₀ : (a.space E).WeightIndex → D₀.Dˣ} {D₁ : ∀ k, UnitScalars S₀ τ₀ k}
    (he : Ready S₀ τ₀ D₁ κ θ)
    {r : GK K' →* GL ι D₀.D} {T' : WeilInertia K' (Fintype.card ι)}
    (hπ : letI := matrixOrder ι
          Φ.occurs J κ r T')
    (hg : ∀ v ∉ S, SplitComponents.InertiaTrivial J (fun x ↦ (r x).val) v)
    (ht : ∀ v ∈ S, WeilSpectrum.TrivialAt (ι := ι) T' J v)
    (hc : SplitComponents.Compatible θ (SplitComponents.atSubgroup h (fun x ↦ (r x).val)) s₀) :
    ∃ A : Set ℕ, A.Finite ∧ ∀ N : Marking L p ρ (E.primes K p) (FieldLevel.finite L) A,
      ∃ _ : DecidableEq N.J, MatrixLevels N B₀ s₀ S₀ τ₀ D₁ := by
  letI := matrixOrder ι
  obtain ⟨hD⟩ := hd J u ha
  obtain ⟨c,π,h₁⟩ := hr J ha κ r T' hπ
  letI := Valued.mk' c.A.valuation
  letI := TopologicalSpace.induced (algebraMap D₀.D (Coefficient.Closure D₀.D)) inferInstance
  obtain ⟨hc₁,hc₂,hc₃,hu⟩ := c.topology
  haveI := Coefficient.closure_algebraic D₀.D
  have hi := Coefficient.closure_injective D₀.D
  have hx := h₁.initial h hs hg ht
  obtain ⟨A,hA,hf⟩ := hL J h ha hs B₀ hn a he c
  refine ⟨A,hA,?_⟩
  intro N
  obtain ⟨dc,hN⟩ := hf N
  exact ⟨dc,hN.matrices hi hu hx ha hD hc hn⟩

end DefiniteCatalogue

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.PuncturedSections
section



/-! # Full cohomological data on sections and the punctured base -/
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
    {U : Parameters.{u}} {Λ : CoefficientTheory.{u}}



open Coefficient Crystalline
variable {B : Rings.{u}}
variable {T : Middle (quadraticSign Q d) pr e k 2}
    {R : Middle (quadraticSign Q d) pr e k₁ ℓ}
    {h : (D.m : k) ≠ 0} {h₁ : (D.m : k₁) ≠ 0} {hz : IsPrimitiveRoot ζ D.m}
    {C : Comparison.Punctures D pr (T.lattice h).system (R.lattice h₁).system}
set_option maxHeartbeats 7800000
set_option synthInstance.maxHeartbeats 620000

def FullSections (B : Rings.{u}) (hn : Nonreal N)
    (P : LinePaths pr D.m) (e : ι ≃ Index D.r) (hz : IsPrimitiveRoot ζ D.m)
    (T : Middle (quadraticSign Q d) pr e k 2) (R : Middle (quadraticSign Q d) pr e k₁ ℓ)
    (h₁ : (D.m : k₁) ≠ 0) {A : Generators pr} (X : Middle.Descent A R) : Prop :=
  ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [IsGalois L H] [Algebra N K] [Algebra H K] [Algebra L K]
    [IsScalarTower L H K] [IsScalarTower L N K]
    (w : FieldView L H) (z : FieldView N K) (Q' : FieldView H K),
    RealBase H → finrank H K = 2 →
    ∀ hs : ∀ y, Q.emb (z.emb y) = w.emb (Q'.emb y),
    ∀ (t : H) (ht : t ^ D.m ≠ 1),
      letI := matrixOrder ι
      let J := sectionAt P Q d hn w z Q' hs t ht
      let ht' := hz.map_of_injective (algebraMap N K).injective
      T.moving J ht' (algebraMap H K t) ∧ R.moving J ht' (algebraMap H K t) ∧
        R.HodgeComparison J (algebraMap N K ζ) ∧
        R.specialAt J B h₁ (algebraMap H K t) ∧
        X.atInfinity J (algebraMap H K t)

omit [NumberField N] in
theorem FullSections.smooth {A : Generators pr}
    (M : Monodromy A (T.lattice h) e) {X : Middle.Descent A R} (x : X.LocalTypes h₁)
    (a : FullSections B hn P e hz T R h₁ X) :
    SmoothSections B hn P e hz T R h h₁ (punctures M (X.monodromy h₁ x) h h₁) := by
  intro H K _ _ _ _ _ _ _ _ _ _ _ w z Q' hr hK hs t ht
  obtain ⟨a₁,a₂,b,c,f⟩ := a w z Q' hr hK hs t ht
  exact ⟨a₁,a₂,b,c,X.boundary h₁ x f⟩

end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.DyadicPencilSystems
section



/-! # Punctured-base comparison and polarization for the integral pencil -/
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

open Crystalline Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {U : Parameters.{u}} {B : Rings.{u}}


variable [CharP k 2] [CharP k₁ ℓ] {hz : IsPrimitiveRoot ζ D.m} {hd : D.m ∣ ℓ-1}

inductive PencilActions (B : Rings.{u}) (Q : FieldView L N)
    (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) (k : Type u) [Field k] [CharP k 2]
    (ℓ : ℕ) [Fact ℓ.Prime] (hd : D.m ∣ ℓ-1) (k₁ : Type u) [Field k₁] [CharP k₁ ℓ] : Prop
  | sheaves {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (pr : Γ →* GK L) (cont : Continuous pr) (P : LinePaths pr D.m) (classify : P.Classifies)
    (A : Generators pr)
    (T : PencilSystem Q d hz e P A 2 (unit_at_two D k))
    (R : PencilSystem Q d hz e P A ℓ (unit_at_auxiliary (k := k₁) hd))
    (points : FullSections B hn P e hz T.middle R.middle (unit_at_auxiliary hd) R.descent)

def PencilFamilies (B : Rings.{u}) : Prop :=
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N), RealBase L → ∀ (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] [Finite k] [CharP k 2]
      (e : ι ≃ Index D.r), Nat.card k = 2^(2*D.d) →
    ∃ b : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2*(D.n+1) < ℓ → ∀ hd : D.m ∣ ℓ-1,
      ∀ {k₁ : Type u} [Field k₁] [Finite k₁] [CharP k₁ ℓ], Nat.card k₁ = ℓ →
        PencilActions B Q hn d hz e k ℓ hd k₁

theorem PencilActions.smooth (h : PencilActions B Q hn d hz e k ℓ hd k₁) :
    SmoothActions B Q hn d hz e k ℓ hd k₁ := by
  cases h with
  | sheaves pr cont P classify A T R points =>
    exact .sheaves pr cont P classify A T R (FullSections.smooth (hz := hz) T.mon R.localTypes points)

theorem PencilFamilies.smooth (h : PencilFamilies B) : SmoothFamilies B := by
  intro L N _ _ _ _ _ Q hr hn d D ζ hz ι k _ _ _ _ _ e hc
  obtain ⟨b,hb⟩ := h Q hr hn d D ζ hz e hc
  exact ⟨b,fun ℓ _ hl hs hd _ _ _ _ hk ↦ (hb ℓ hl hs hd hk).smooth⟩

end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.BettiPencilSystems
section



/-! # Two realizations of one integral pencil -/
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

open Crystalline Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {U : Parameters.{u}} {B : Rings.{u}}


variable [CharP k 2] [CharP k₁ ℓ] {hz : IsPrimitiveRoot ζ D.m} {hd : D.m ∣ ℓ-1}

inductive BettiActions (B : Rings.{u}) (Q : FieldView L N)
    (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) (k : Type u) [Field k] [CharP k 2]
    (ℓ : ℕ) [Fact ℓ.Prime] (hd : D.m ∣ ℓ-1) (k₁ : Type u) [Field k₁] [CharP k₁ ℓ] : Prop
  | sheaves {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (pr : Γ →* GK L) (cont : Continuous pr) (P : LinePaths pr D.m) (classify : P.Classifies)
    (A : Generators pr)
    (C : Betti A e hz) (types : C.LocalTypes)
    (T : EtaleStalk C (quadraticSign Q d) k 2)
    (R : EtaleStalk C (quadraticSign Q d) k₁ ℓ)
    (ot : T.middle.atOrigin Q P hz) (oh : R.middle.atOrigin Q P hz)
    (points : FullSections B hn P e hz T.middle R.middle (unit_at_auxiliary hd) R.descent)

def BettiFamilies (B : Rings.{u}) : Prop :=
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N), RealBase L → ∀ (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] [Finite k] [CharP k 2]
      (e : ι ≃ Index D.r), Nat.card k = 2^(2*D.d) →
    ∃ b : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2*(D.n+1) < ℓ → ∀ hd : D.m ∣ ℓ-1,
      ∀ {k₁ : Type u} [Field k₁] [Finite k₁] [CharP k₁ ℓ], Nat.card k₁ = ℓ →
        BettiActions B Q hn d hz e k ℓ hd k₁

theorem BettiActions.pencils (h : BettiActions B Q hn d hz e k ℓ hd k₁) :
    PencilActions B Q hn d hz e k ℓ hd k₁ := by
  cases h with
  | sheaves pr cont P classify A C types T R ot oh points =>
    exact .sheaves pr cont P classify A
      ⟨T.middle,T.descent,ot,T.localTypes types _⟩
      ⟨R.middle,R.descent,oh,R.localTypes types _⟩ points

theorem BettiFamilies.pencils (h : BettiFamilies B) : PencilFamilies B := by
  intro L N _ _ _ _ _ Q hr hn d D ζ hz ι k _ _ _ _ _ e hc
  obtain ⟨b,hb⟩ := h Q hr hn d D ζ hz e hc
  exact ⟨b,fun ℓ _ hl hs hd _ _ _ _ hk ↦ (hb ℓ hl hs hd hk).pencils⟩

end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.EquivariantSmoothComparison
section


/-! # Comparison before the character projection at any place of smooth reduction -/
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
open Fermat Coefficient OrderedFlag Integral Integral.Diagonal
open scoped Classical
variable {e : ι ≃ Index D.r} {A : Generators pr} {ζ : N} {hz : IsPrimitiveRoot ζ D.m}
set_option synthInstance.maxHeartbeats 540000
set_option maxHeartbeats 6200000
namespace Middle
variable (T : Middle δ pr e k p) (h : (D.m : k) ≠ 0)
    (J : Path δ pr Q')
open Crystalline Specialization GoodPencil

local instance fibreResidue' (w : Place K) [w.val.IsMaximal] : Field (residueAt w) :=
  Ideal.Quotient.field w.val

def cycleAt (w : RootIdeal K) : decomp w →* (Closure T.V.D)ˣ :=
  (Units.map (T.scalars.comp T.κ).toMonoidHom).comp ((epsilon K p).comp (decomp w).subtype)

def smoothAt (J : Path δ pr Q') (B : Rings.{u}) (x : K) : Prop :=
  ∀ (v : atPrime K p) (r : ReductionAt v.val x D.m) (w : RootIdeal K) (hw : Above w v.val),
    letI := res_max v.val
    (B.atPlace T.κ v w hw).trivializes (fun g ↦ T.s (J.inside g.val)) ∧
      (r.geometric = 0 → ∃ X : CommonFibre p e (Closure T.V.D), X.ξ = T.root ∧
        X.comparison T.symmetryAt
          (fun g : decomp w ↦ T.scalars.mapMatrix (T.s (J.inside g.val))) (T.cycleAt w))

omit [NumberField L] [NumberField H] [Algebra L H] in
theorem special_of_smooth (B : Rings.{u}) (x : K) (a : T.smoothAt J B x) :
    T.specialAt J B h x := by
  intro v r w hw
  obtain ⟨ht,hs⟩ := a v r w hw
  refine ⟨ht,fun hr ↦ ?_⟩
  letI := matrixOrder ι
  obtain ⟨X,_,hX⟩ := hs hr
  let V : decomp w →* GL ι (Closure T.V.D) := ((T.lattice h).extended J).comp (decomp w).subtype
  exact ⟨X.projected (T := V) hX (T.overClosure h) (fun g ↦ T.action_in_closure h J g.val)⟩

end Middle

end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.EquivariantSections
section



/-! # Sections and smooth specialization before choosing a character -/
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
    {U : Parameters.{u}} {Λ : CoefficientTheory.{u}}



open Coefficient Crystalline
variable {B : Rings.{u}}
variable {T : Middle (quadraticSign Q d) pr e k 2}
    {R : Middle (quadraticSign Q d) pr e k₁ ℓ}
    {h : (D.m : k) ≠ 0} {h₁ : (D.m : k₁) ≠ 0} {hz : IsPrimitiveRoot ζ D.m}
    {C : Comparison.Punctures D pr (T.lattice h).system (R.lattice h₁).system}
set_option maxHeartbeats 7800000
set_option synthInstance.maxHeartbeats 620000

def EquivariantSections (B : Rings.{u}) (hn : Nonreal N)
    (P : LinePaths pr D.m) (e : ι ≃ Index D.r) (hz : IsPrimitiveRoot ζ D.m)
    (T : Middle (quadraticSign Q d) pr e k 2) (R : Middle (quadraticSign Q d) pr e k₁ ℓ)
    {A : Generators pr} (X : Middle.Descent A R) : Prop :=
  ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [IsGalois L H] [Algebra N K] [Algebra H K] [Algebra L K]
    [IsScalarTower L H K] [IsScalarTower L N K]
    (w : FieldView L H) (z : FieldView N K) (Q' : FieldView H K),
    RealBase H → finrank H K = 2 →
    ∀ hs : ∀ y, Q.emb (z.emb y) = w.emb (Q'.emb y),
    ∀ (t : H) (ht : t ^ D.m ≠ 1),
      letI := matrixOrder ι
      let J := sectionAt P Q d hn w z Q' hs t ht
      let ht' := hz.map_of_injective (algebraMap N K).injective
      T.moving J ht' (algebraMap H K t) ∧ R.moving J ht' (algebraMap H K t) ∧
        R.HodgeComparison J (algebraMap N K ζ) ∧
        R.smoothAt J B (algebraMap H K t) ∧
        X.atInfinity J (algebraMap H K t)

omit [NumberField N] in
theorem EquivariantSections.full {A : Generators pr} {X : Middle.Descent A R}
    (a : EquivariantSections B hn P e hz T R X) (h₁ : (D.m : k₁) ≠ 0) :
    FullSections B hn P e hz T R h₁ X := by
  intro H K _ _ _ _ _ _ _ _ _ _ _ w z Q' hr hK hs t ht
  obtain ⟨a₁,a₂,b,c,f⟩ := a w z Q' hr hK hs t ht
  exact ⟨a₁,a₂,b,R.special_of_smooth h₁ _ _ _ c,f⟩


end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.EquivariantPencils
section



/-! # Two realizations with one smooth filtered comparison -/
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

open Crystalline Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {U : Parameters.{u}} {B : Rings.{u}}


variable [CharP k 2] [CharP k₁ ℓ] {hz : IsPrimitiveRoot ζ D.m} {hd : D.m ∣ ℓ-1}

inductive EquivariantActions (B : Rings.{u}) (Q : FieldView L N)
    (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) (k : Type u) [Field k] [CharP k 2]
    (ℓ : ℕ) [Fact ℓ.Prime] (hd : D.m ∣ ℓ-1) (k₁ : Type u) [Field k₁] [CharP k₁ ℓ] : Prop
  | sheaves {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (pr : Γ →* GK L) (cont : Continuous pr) (P : LinePaths pr D.m) (classify : P.Classifies)
    (A : Generators pr)
    (C : Betti A e hz) (types : C.LocalTypes)
    (T : EtaleStalk C (quadraticSign Q d) k 2)
    (R : EtaleStalk C (quadraticSign Q d) k₁ ℓ)
    (ot : T.middle.atOrigin Q P hz) (oh : R.middle.atOrigin Q P hz)
    (points : EquivariantSections B hn P e hz T.middle R.middle R.descent)

def EquivariantFamilies (B : Rings.{u}) : Prop :=
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N), RealBase L → ∀ (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] [Finite k] [CharP k 2]
      (e : ι ≃ Index D.r), Nat.card k = 2^(2*D.d) →
    ∃ b : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2*(D.n+1) < ℓ → ∀ hd : D.m ∣ ℓ-1,
      ∀ {k₁ : Type u} [Field k₁] [Finite k₁] [CharP k₁ ℓ], Nat.card k₁ = ℓ →
        EquivariantActions B Q hn d hz e k ℓ hd k₁

theorem EquivariantActions.betti (h : EquivariantActions B Q hn d hz e k ℓ hd k₁) :
    BettiActions B Q hn d hz e k ℓ hd k₁ := by
  cases h with
  | sheaves pr cont P classify A C types T R ot oh points =>
    exact .sheaves pr cont P classify A C types T R ot oh (points.full _)

theorem EquivariantFamilies.betti (h : EquivariantFamilies B) : BettiFamilies B := by
  intro L N _ _ _ _ _ Q hr hn d D ζ hz ι k _ _ _ _ _ e hc
  obtain ⟨b,hb⟩ := h Q hr hn d D ζ hz e hc
  exact ⟨b,fun ℓ _ hl hs hd _ _ _ _ hk ↦ (hb ℓ hl hs hd hk).betti⟩

end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.IntegralLineModel
section



/-! # The fundamental group over the integral base and the two paths into it -/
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

open Crystalline Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {U : Parameters.{u}} {B : Rings.{u}}



open Specialization
variable {A : Generators pr} {T : Middle δ pr e k p}


/-- The fundamental group after spreading out the curve over the
CM ring of integers with the bad primes removed. -/
structure IntegralModel (δ : GK L →* ℤ) (pr : Γ →* GK L) where
  Base : Type u
  [group : Group Base]
  q : (δ.comp pr).ker →* Base
  onto : Function.Surjective q

attribute [instance] IntegralModel.group

namespace IntegralModel
variable (M : IntegralModel δ pr)

def sectionMap (J : Path δ pr Q') : GK K →* M.Base :=
  M.q.comp (J.inside.codRestrict (δ.comp pr).ker J.positive)

def infinity (A : Generators pr) (m : ℕ) (ha : A.w (A.a^m) = 1) : M.Base :=
  M.q ⟨A.j ⟨_,ha⟩,by rw [MonoidHom.mem_ker,MonoidHom.comp_apply,A.trivial,map_one]⟩

def charts (A : Generators pr) (m p : ℕ) (ha : A.w (A.a^m) = 1)
    (J : Path δ pr Q') (t : K) : Prop :=
  ∀ v : Place K, ¬ Primes.below v ∣ m → Primes.below v ≠ p → Small v 1 t →
    ∀ w, Above w v → Nonempty (RadicalCover.Diagram w t (M.sectionMap J) (M.infinity A m ha))

structure Lisse (T : Middle δ pr e k p) where
  ρ : M.Base →* Matrix T.W T.W T.V.D
  generic : ∀ x, ρ (M.q x) = T.s x.val

end IntegralModel
end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.LisseCharacterBoundary
section


/-! # The full integral cohomology at infinity from the two fundamental group maps -/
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

open Crystalline Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {U : Parameters.{u}} {B : Rings.{u}}



open Specialization
variable {A : Generators pr} {T : Middle δ pr e k p}


namespace IntegralModel.Lisse
variable {M : IntegralModel δ pr} (Y : M.Lisse T)

omit [NumberField L] [DecidableEq ι] in
theorem commutes (g : M.Base) (z : T.groupAtZero) :
    Y.ρ g * T.integralAction z = T.integralAction z * Y.ρ g := by
  obtain ⟨x,rfl⟩ := M.onto g
  rw [Y.generic]
  have hx : δ (pr x.val) = 1 := x.property
  simpa only [hx,if_true] using T.conjugate x.val z

omit [NumberField L] [NumberField H] [NumberField K] [Algebra L H] [DecidableEq ι] in
theorem along_section (J : Path δ pr Q') (g : GK K) :
    Y.ρ (M.sectionMap J g) = T.s (J.inside g) := Y.generic _

omit [NumberField L] in
theorem along_loop (R : Middle.Descent A T) (ha : A.w (A.a^D.m) = 1) :
    Y.ρ (M.infinity A D.m ha) = R.r (A.a ^ D.m) :=
  (Y.generic _).trans (R.pull ⟨_,ha⟩)

include Y in
omit [NumberField L] [NumberField H] [NumberField K] [Algebra L H] in
theorem boundary (R : Middle.Descent A T) (ha : A.w (A.a^D.m) = 1)
    {J : Path δ pr Q'} {t : K} (h : M.charts A D.m p ha J t) :
    R.atInfinity J t := by
  intro v hv hp ht w hw
  obtain ⟨D₀⟩ := h v hv hp ht w hw
  have he := RadicalCover.lisse D₀ hw.1 ht.1 Y.ρ T.integralAction Y.commutes
  simp only [Y.along_section,Y.along_loop R] at he
  exact he

end IntegralModel.Lisse
end CharacterPair
end BUFM.PositiveBG

end
end
