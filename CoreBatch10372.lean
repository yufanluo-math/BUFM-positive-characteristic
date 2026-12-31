import CoreBatch10355
import CoreBatch10344
import CoreBatch10332
import CoreBatch10337
import CoreBatch10356


-- Positive.RestrictedSpectrum
section



/-! # From local components on one restricted product to the adelic formulation -/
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

def restricted (R₁ : ReciprocitySystem.{u}) (E : Arithmetic.{u}) : Prop :=
  ∀ {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    {ι Z R T : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι] [Group Z] [Field R] [Fintype T]
    {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Rˣ} {ρ : GK K →* Point d ν}
    {S : Set (Place K)} {L : Catalogue S T} {p : ℕ} [Fact p.Prime]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {ψ : Z →* V.Dˣ}
    (J : FieldView K K') {ℓ : ℕ}, ∀ (hp : PositiveField J ρ) (ha : Admissible J S ℓ),
    ∃ W : LocalIndices.Roster L ι J,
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

variable {D} {E : Arithmetic.{u}} {R₁ : ReciprocitySystem.{u}}

theorem restricted.adeles (h : D.restricted R₁ E) : D.adeles R₁ E := by
  intro K K' _ _ _ _ _ ι Z R T _ _ _ _ _ _ P d ν ρ S L p _ V _ ψ J ℓ hp ha
  obtain ⟨W,hW⟩ := h (L:=L) (p:=p) (V:=V) (ψ:=ψ) J hp ha
  intro hs B₀ κ θ ht b l a _ S₀ τ₀ D₁ hR c j hj v
  letI := Valued.mk' c.A.valuation
  refine ⟨∅,Set.finite_empty,fun N ↦ ?_⟩
  obtain ⟨d,hN⟩ := hW hs B₀ ht a hR c hj N
  exact ⟨d,hN.realization v⟩

end DefiniteCatalogue

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.WeilRestrictions
section




/-! # The homomorphisms from the local Weil groups to the polarized Galois subgroup -/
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


open DefiniteCatalogue LocalWeil

open LocalWeil
variable {B₀ : Ground L p ρ} {E : ReciprocitySystem.{u}}

omit [DecidableEq N.J] in
theorem inside_cm (B : Ground L p ρ) (z : FixedPlace N) : group z.z ≤ cmGroup ρ := by
  refine lifted_iff ?_ ((cmGroup ρ).inv_mem_iff.mp z.cm)
  intro x hx
  change d.δ (ρ x).tag = 1
  rw [B.unramified z.z.v z.hv _ z.z.frob.1 x hx, Point.tag_one, map_one]

def markedRestriction (B : Ground L p ρ) (N : Marking L p ρ C hS A) (m : ℕ) (k : N.J) :
    group (N.run.y m k) →* cmGroup ρ :=
  Subgroup.inclusion (inside_cm B (markedFixed N m k))

def oldRestriction (B : Ground L p ρ) (k : X.s) :
    group ((OldDepth.sites X).z k) →* cmGroup ρ :=
  (cmOld B k).comp (Subgroup.inclusion (LocalWeil.inside (K:=K) ((OldDepth.sites X).z k)))

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.WeilValuesAtMarks
section


/-! # Values of the scalar twist on the two prescribed Weil elements -/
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
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 522000


open DefiniteCatalogue LocalWeil

open LocalWeil
variable {B₀ : Ground L p ρ} {E : ReciprocitySystem.{u}}

variable {m : ℕ}

omit [DecidableEq N.J] in
theorem at_marks (B₁ : Ground L p ρ) {k : N.J} {φ τ : cmGroup ρ} (h : markSites N m k φ τ) :
    markedRestriction B₁ N m k (lifted ((inertiaMarks N m).b k)) = φ ∧
      markedRestriction B₁ N m k (LocalWeil.atInertia ((inertiaMarks N m).b k)) = τ :=
  ⟨Subtype.ext ((at_lift ((inertiaMarks N m).b k)).trans h.1.symm),Subtype.ext h.2.symm⟩

def scalarAt (F : Type u) [Field F] [Algebra D₀.D F] (θ : GK K →* D₀.Dˣ) (z : Frobenius K) :=
  (Isobaric.values (Tate.pass F θ)).comp (group z).subtype

omit [Fact p.Prime] [NumberField K] [IsTopologicalRing F] [TopologicalSpace F] in
theorem scalar_unramified {z : Frobenius K} (h : Primes.Unramified θ z.v)
    (b : Primes.Pair z) : scalarAt F θ z (LocalWeil.atInertia b) = 1 := by
  change algebraMap D₀.D F (θ b.τ).val = 1
  rw [h _ z.frob.1 _ b.inert,Units.val_one,map_one]

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.WeilTwistValues
section


/-! # The scalar on arithmetic Frobenius is the inverse of the geometric normalization -/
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
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 522000


open DefiniteCatalogue LocalWeil

open LocalWeil
variable {B₀ : Ground L p ρ} {E : ReciprocitySystem.{u}}

omit [Fact p.Prime] [NumberField K] [IsTopologicalRing F] [TopologicalSpace F] in
theorem scalar_frobenius {z : Frobenius K} (h : Primes.Unramified θ z.v)
    (b : Primes.Pair z) :
    scalarAt F θ z (lifted b) = algebraMap D₀.D F (θ z.φ).val := by
  change algebraMap D₀.D F (θ (lifted b).val).val = _
  rw [at_lift,(b.reduce h).1]

omit [DecidableEq N.J] [TopologicalSpace F] [IsTopologicalRing F] in
theorem scalar_twist (h : Tate.Normalization κ ρ ψ θ)
    {l m : ℕ} (hd : AtDepth N m l b₀) (k : N.J) :
    scalarAt F θ (N.run.y m k) (lifted ((inertiaMarks N m).b k)) =
      algebraMap D₀.D F ((markedWeights (factorAt N θ) hd).twist k).val := by
  have un : Primes.Unramified θ (N.run.y m k).v :=
    (h.outside ((N.run.good m).away k)).2
  rw [scalar_frobenius un]
  change _ = algebraMap D₀.D F ((θ (N.run.y m k).φ⁻¹)⁻¹).val
  rw [map_inv,inv_inv]

namespace Transfer
variable {hv : ContainsP V₀ p} (V : Transfer L ρ κ hv j)
omit [IsTopologicalRing F]

omit [Fintype T] [DecidableEq X.WeightIndex] in
theorem old_twist (B₀ : Ground L p ρ) (k : X.s)
    (s : group ((OldDepth.sites X).z k)) :
    V.rep θ (oldRestriction B₀ k s) = scalarAt F θ ((OldDepth.sites X).z k) s •
      (V.untwisted.comp (oldRestriction B₀ k)) s := V.twisted θ _

omit [DecidableEq N.J] in
theorem new_twist (B₀ : Ground L p ρ) (m : ℕ) (k : N.J)
    (s : group (N.run.y m k)) :
    V.rep θ (markedRestriction B₀ N m k s) = scalarAt F θ (N.run.y m k) s •
      (V.untwisted.comp (markedRestriction B₀ N m k)) s := V.twisted θ _

end Transfer

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.OrdinaryAtRetained
section



/-! # Local models for the retained old and marked characters -/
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
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 522000


open DefiniteCatalogue LocalWeil

open LocalWeil
variable {B₀ : Ground L p ρ} {E : ReciprocitySystem.{u}}

variable (hZ : BZ.{u}) (R₁ : ReciprocitySystem.{u}) (R₂ : Reciprocity R₁)
    {a l m : ℕ} (hj : OldDepth X a) (j : ℂ ≃+* F)

def oldData (k : X.s) : Panel.AtResidue (oldUnits R₁ hj) k F :=
  letI : NumberField (OldDepth.sites X).K := inferInstanceAs (NumberField K)
  R₁.original (OldDepth.sites X) hj.params (fun _ ↦ rfl) hZ j k

open LocalIndices LocalIndices.Roster

def newUnits (N : Marking L p ρ C hS A) (m : ℕ) (k : N.J) :
    (panel (marked N m k)).Oˣ :=
  letI : NumberField (inertiaMarks N m).K := inferInstanceAs (NumberField K)
  R₂.choices (inertiaMarks N m) k

def newData (θ : GK K →* D₀.Dˣ) (hd : AtDepth N m l b₀) (k : N.J) :
    Panel.AtResidue (auxMaps (newUnits R₁ R₂ N m) R₁ (factorAt N θ) hd) k F :=
  letI : NumberField (inertiaMarks N m).K := inferInstanceAs (NumberField K)
  R₁.adjusted (inertiaMarks N m) (markedWeights (factorAt N θ) hd)
    (fun _ ↦ rfl) hZ j (newUnits R₁ R₂ N m) k

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.MarkedFromMonodromy
section


/-! # Weil comparison at the prescribed Frobenius and inertia elements -/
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

def newComparison (B₀ : Ground L p ρ) (θ : GK K →* D₀.Dˣ) (hd : AtDepth N m l b₀) (k : N.J)
    (r : Panel.localGL (markedFamily (newUnits R₁ R₂ N m)) ι k →* Module.End F W) :=
  (newData hZ R₁ R₂ j θ hd k).FromGalois r (V.untwisted.comp (markedRestriction B₀ N m k))
    (R₂.atFrob (N.run.y m k)).toUnits

variable {V R₁ R₂ hZ}
omit [IsTopologicalRing F] in
theorem newComparison.weil [CharZero F] {k : N.J} {hd : AtDepth N m l b₀}
    {r : Panel.localGL (markedFamily (newUnits R₁ R₂ N m)) ι k →* Module.End F W}
    {e : Panel.localGL (markedFamily (newUnits R₁ R₂ N m)) ι k →* H}
    (h : V.newComparison R₁ hZ R₂ B₀ θ hd k r)
    (ht : Tate.Normalization κ ρ ψ θ) (hl : 0 < l)
    (hc : letI : TopologicalSpace (markedFamily (newUnits R₁ R₂ N m) k).F :=
              (placeTopology (marked N m k)).top
          Continuous e)
    {φ τ : cmGroup ρ} (hh : markSites N m k φ τ) :
    Nonempty (Panel.WeilOnSimple (auxMaps (newUnits R₁ R₂ N m) R₁ (factorAt N θ) hd) k
      e r (V.rep θ) φ τ) := by
  let z : Frobenius K := N.run.y m k
  let b : Primes.Pair z := (inertiaMarks N m).b k
  have hu : Primes.Unramified θ z.v := (ht.outside ((N.run.good m).away k)).2
  obtain ⟨hφ,hτ⟩ := at_marks B₀ hh
  rw [← hφ,← hτ]
  exact ⟨Panel.AtResidue.FromGalois.auxiliary (e:=e) (D:=newData hZ R₁ R₂ j θ hd k)
    (π:=markedRestriction B₀ N m k) (ρ:=V.rep θ) (η:=scalarAt F θ z) (u:=LocalWeil.atInertia b)
    (f:=lifted b) h (V.new_twist B₀ m k) hc (R₂.at_lifted b)
    ((R₂.atFrob z).on_inertia b) (scalar_unramified (z:=z) hu b) hl (scalar_twist ht hd k)⟩

end Transfer

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.OldFromMonodromy
section


/-! # The old inertial comparison for the specified transfer before twisting -/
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

def oldComparison (B₀ : Ground L p ρ) (hj : OldDepth X a) (k : X.s)
    (r : Panel.localGL (oldFamily X) ι k →* Module.End F W) :=
  let z : Frobenius K := (OldDepth.sites X).z k
  (oldData hZ R₁ hj j k).FromGalois r (V.untwisted.comp (oldRestriction B₀ k))
    (R₂.atFrob z).toUnits

variable {V R₁ R₂ hZ}
omit [DecidableEq X.WeightIndex] [IsTopologicalRing F] [Fintype T] in
theorem oldComparison.weil [CharZero F] {k : X.s}
    {r : Panel.localGL (oldFamily X) ι k →* Module.End F W}
    {e : Panel.localGL (oldFamily X) ι k →* H}
    (h : V.oldComparison R₁ hZ R₂ B₀ hj k r)
    (hu : Primes.Unramified θ (L.primes k).val)
    (hc : letI := (placeTopology (L.primes k).val).top; Continuous e) :
    Nonempty (Panel.OldWeil (oldUnits R₁ hj) k e r (V.rep θ) (cmOld B₀ k (X.away k).τ)) := by
  let z : Frobenius K := (OldDepth.sites X).z k
  let b : Primes.Pair z := (OldDepth.sites X).b k
  obtain ⟨f,hf⟩ := (R₂.atFrob z).prescribed
  exact ⟨Panel.AtResidue.FromGalois.old (e:=e) (D:=oldData hZ R₁ hj j k)
    (π:=oldRestriction B₀ k) (ρ:=V.rep θ) (η:=scalarAt F θ z) (u:=LocalWeil.atInertia b)
    h (V.old_twist B₀ k) hc hf ((R₂.atFrob z).on_inertia b) (scalar_unramified (z:=z) hu b)⟩

end Transfer

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.MarkedWeilCondition
section



/-! # The comparison on each simple constituent at a marked prime -/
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

def newLocal (f : D.model.AutomorphicPart Y) (B₀ : Ground L p ρ)
    (θ : GK K →* D₀.Dˣ) (hd : AtDepth N m l b₀) : Prop :=
  ∀ k : N.J, ∀ M : Submodule F Y, ∀ h : SimplePart
    (f.atPlace ((D.fresh sp (newUnits R₁ R₂ N m)).sel.inl.comp
      (Panel.enter (markedFamily (newUnits R₁ R₂ N m)) ι k))) M,
    V.newComparison (W:=↥M) R₁ hZ R₂ B₀ θ hd k h.2.1.subaction

variable {D R₁ R₂ hZ V sp}

theorem newLocal.apply [CharZero F] [Nonempty ι] {hd : AtDepth N m l b₀}
    (h : D.newLocal sp R₁ V hZ R₂ f B₀ θ hd) (ht : Tate.Normalization κ ρ ψ θ)
    (hl : 0 < l) (t : D.Canonical) (k : N.J) (φ τ : cmGroup ρ) (hh : markSites N m k φ τ) :
    Panel.OnSimple (auxMaps (newUnits R₁ R₂ N m) R₁ (factorAt N θ) hd) k f
      ((D.fresh sp (newUnits R₁ R₂ N m)).sel.inl.comp
        (Panel.enter (markedFamily (newUnits R₁ R₂ N m)) ι k)) (V.rep θ) φ τ := by
  intro M hf
  exact Transfer.newComparison.weil (W:=↥M) (h k M hf) ht hl
    (t.auxiliary sp (newUnits R₁ R₂ N m) k) hh

end LocalIndices.Roster

end BUFM.Primes.Marking.Ambient.Projection

end
end
