import CoreBatch10212
import CoreBatch10213
import Positive.RootsOfCenter
import CoreBatch00247
import CoreBatch00253
import CoreBatch00258
import CoreBatch00252
import CoreBatch00195
import BUFM.UniformizerCongruence


-- Positive.PacketRow
section



/-! # At classical eigensystems the Galois lattice is automatic -/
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

open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.IntegralModel Patch.Coefficients
open Patch.IntegralHecke Patch.RawRing
variable {X : FullSpace L p b₀ ι O} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {θ : X.WeightIndex → Oˣ} {η : Ω₀ →* Oˣ}
    {w : Full X.WeightIndex Ω₀ O p b' →+* F}

structure PacketRow (B : Primes.Ground L p ρ) (χ : Z →* Oˣ) (S₀ : X.Directions)
    (θ : X.WeightIndex → Oˣ) (η : Ω₀ →* Oˣ) (V₀ : Set (Place K))
    (w : Full X.WeightIndex Ω₀ O p b' →+* F) (r : cmGroup ρ →* Matrix ι ι F) : Prop where
  realization : Nonempty (RealizedPacket L χ V₀ r)
  pAdic : ∀ k : X.t, Nonempty (Periods.LocalMatch (S₀ k) θ w
      (fun i t ↦ ⟨k,i,t⟩) (r.comp (cmOld B k)))
  away : ∀ k : X.s, ∀ c : Choice, Assigned (match c with
    | .distinct => η | _ => 1) w → Patch.OldAt r (cmOld B k (X.away k).τ)
      (w.comp (constants _ _ _ p b') ∘ Patch.System.oldRoots (X.V k) c)



variable [CharZero K] [CharZero O] [CharP (ResidueField O) p] [Finite (ResidueField O)]
    [TopologicalSpace O] [CompactSpace O] [IsAlgClosed F] [Algebra.IsAlgebraic O F] [T2Space F]

omit [Fintype Ω₀] in
theorem PacketRow.automorphic (A₀ : PacketRow B₀ χ S₀ θ η V₀ w r)
    (hf : Function.Injective (algebraMap O F)) (hc : Continuous (algebraMap O F)) :
    AutomorphicRow B₀ χ S₀ θ η V₀ w r := by
  obtain ⟨a⟩ := A₀.realization
  exact ⟨⟨a⟩,a.models B₀ hf hc,A₀.pAdic,A₀.away⟩

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.ArithmeticUnits
section



/-! # Unit scalars from the local reciprocity coordinates -/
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

open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.IntegralModel Patch.Coefficients
open Patch.IntegralHecke Patch.RawRing
variable {X : FullSpace L p b₀ ι O} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {θ : X.WeightIndex → Oˣ} {η : Ω₀ →* Oˣ}
    {w : Full X.WeightIndex Ω₀ O p b' →+* F}


open BUFM.PositiveBG.AtCoefficient BUFM.Diagonal
variable {k : X.t}

structure UnitScalars (S₀ : X.Directions) (θ : X.WeightIndex → Oˣ) (k : X.t) where
  A : Abelian (L.w k) p
  u : Fin (X.ord k).D → inertia (L.w k)
  lift : ∀ t, BUFM.PositiveBG.AtCoefficient.incl (L.w k) (u t) = (S₀ k).atUnit t
  ξ : L.oldGroup k → Oˣ
  ε : inertia (L.w k) → Oˣ
  cycl : ∀ t, ε (A.art.root t) = 1
  fixed : ∀ t, ξ (BUFM.PositiveBG.AtCoefficient.incl (L.w k) (A.art.root t)) = 1
  values : ∀ j l, θ ⟨k,j,l⟩ = ξ (BUFM.PositiveBG.AtCoefficient.incl (L.w k) (u l)) * ε (u l) ^ j.val

variable (D₀ : UnitScalars S₀ θ k)

def UnitScalars.shifted (D₀ : UnitScalars S₀ θ k) (F : Type u) [Field F] [Algebra O F]
    (t : L.oldGroup k) := algebraMap O F (D₀.ξ t).val

def UnitScalars.cyclotomic (D₀ : UnitScalars S₀ θ k) (F : Type u) [Field F] [Algebra O F]
    (t : inertia (L.w k)) := algebraMap O F (D₀.ε t).val

abbrev UnitScalars.Actions (D₀ : UnitScalars S₀ θ k) (b' : ℕ) :=
  Fin (Fintype.card ι) → (D₀.A.E →* GroupOf X.WeightIndex (p^b'))

def UnitScalars.inertial (D₀ : UnitScalars S₀ θ k) (ω : D₀.Actions b')
    (w : Full X.WeightIndex Ω₀ O p b' →+* F)
    (j : Fin (Fintype.card ι)) (t : inertia (L.w k)) : F :=
  w (MonoidAlgebra.of O (Factors X.WeightIndex Ω₀ p b')
     (ω j (D₀.A.art.ab (BUFM.PositiveBG.AtCoefficient.incl (L.w k) t)).2,1))

omit [Fintype Ω₀] [IsTopologicalRing F] [IsDiscreteValuationRing O] [IsDomain O]
    [IsLocalRing O] [Algebra O F] [TopologicalSpace F] [DecidableEq X.WeightIndex] in
theorem UnitScalars.trivial (ω : D₀.Actions b')
    (w : Full X.WeightIndex Ω₀ O p b' →+* F) (d : D₀.A.T) (j : Fin (Fintype.card ι)) :
    D₀.inertial ω w j (D₀.A.art.root d) = 1 := by
  unfold inertial
  rw [D₀.A.art.read]
  simp
  exact map_one w

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.DiamondDirections
section



/-! # Constructing all continuous characters for the diamond action -/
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

open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.IntegralModel Patch.Coefficients
open Patch.IntegralHecke Patch.RawRing
variable {X : FullSpace L p b₀ ι O} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {θ : X.WeightIndex → Oˣ} {η : Ω₀ →* Oˣ}
    {w : Full X.WeightIndex Ω₀ O p b' →+* F}


open BUFM.PositiveBG.AtCoefficient BUFM.Diagonal
variable {k : X.t}


namespace UnitScalars
variable (D₀ : UnitScalars S₀ θ k)

omit [IsLocalRing O] [IsDomain O] [IsDiscreteValuationRing O]

def ContinuousActions (b' : ℕ) (a : D₀.Actions b') : Prop :=
  ((∀ j, IsLocallyConstant ((a j).comp D₀.A.art.projection)) ∧
     ∀ j, AtP.UnitGroup.Normalized (X.ord k) D₀.A.art (a j)) ∧
    ∀ j l, a j (D₀.A.art.ab (BUFM.PositiveBG.AtCoefficient.incl (L.w k) (D₀.u l))).2 =
      BUFM.Diagonal.generator (p^b') ⟨k,j,l⟩

theorem actions_exist (b' : ℕ) : ∃ a : D₀.Actions b', D₀.ContinuousActions b' a := by
  have h (j : Fin (Fintype.card ι)) := (S₀ k).prescribe_free D₀.A.art D₀.A.primary D₀.A.onto
    (Box.prime X.WeightIndex p b') (fun l ↦ BUFM.Diagonal.generator (p^b') ⟨k,j,l⟩)
  choose a hn hc he using h
  refine ⟨a,⟨hc,hn⟩,?_⟩
  intro j l
  rw [D₀.lift l]
  exact he j l

def diamonds (b' : ℕ) : D₀.Actions b' := (D₀.actions_exist b').choose

theorem on_coordinates (b' : ℕ) : D₀.ContinuousActions b' (D₀.diamonds b') :=
  (D₀.actions_exist b').choose_spec

end UnitScalars

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.InertialDiamond
section


/-! # The finite diamond homomorphism on arithmetic inertia -/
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

open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.IntegralModel Patch.Coefficients
open Patch.IntegralHecke Patch.RawRing
variable {X : FullSpace L p b₀ ι O} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {θ : X.WeightIndex → Oˣ} {η : Ω₀ →* Oˣ}
    {w : Full X.WeightIndex Ω₀ O p b' →+* F}


open BUFM.PositiveBG.AtCoefficient BUFM.Diagonal
variable {k : X.t}


namespace UnitScalars
variable (D₀ : UnitScalars S₀ θ k)
omit [IsLocalRing O] [IsDomain O] [IsDiscreteValuationRing O]
local notation "σ₀" => BUFM.PositiveBG.AtCoefficient.incl (L.w k)

def localDiamond (b' : ℕ) (j : Fin (Fintype.card ι)) :
    inertia (L.w k) →* GroupOf X.WeightIndex (p^b') :=
  ((D₀.diamonds b' j).comp D₀.A.art.projection).comp σ₀

theorem local_basis (b' : ℕ) (j : Fin (Fintype.card ι)) (l : Fin (X.ord k).D) :
    D₀.localDiamond b' j (D₀.u l) = BUFM.Diagonal.generator (p^b') ⟨k,j,l⟩ :=
  (D₀.on_coordinates b').2 j l

theorem local_constant (b' : ℕ) (j : Fin (Fintype.card ι)) :
    IsLocallyConstant (D₀.localDiamond b' j) :=
  ((D₀.on_coordinates b').1.1 j).comp_continuous (show Continuous
    (σ₀ : inertia (L.w k) → decomp (L.w k)) from continuous_subtype_val.subtype_mk _)

theorem local_root (b' : ℕ) (j : Fin (Fintype.card ι)) (t : D₀.A.T) :
    D₀.localDiamond b' j (D₀.A.art.root t) = 1 := by
  change D₀.diamonds b' j (D₀.A.art.ab (σ₀ (D₀.A.art.root t))).2 = 1
  rw [D₀.A.art.read]
  exact map_one _

end UnitScalars

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.DiagonalInertia
section



/-! # The product of the inertia groups surjects onto the full weight group -/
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

open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.IntegralModel Patch.Coefficients
open Patch.IntegralHecke Patch.RawRing
variable {X : FullSpace L p b₀ ι O} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {θ : X.WeightIndex → Oˣ} {η : Ω₀ →* Oˣ}
    {w : Full X.WeightIndex Ω₀ O p b' →+* F}


open BUFM.PositiveBG.AtCoefficient BUFM.Diagonal
variable {k : X.t}


namespace UnitScalars
variable (D₁ : ∀ k, UnitScalars S₀ θ k)
omit [IsLocalRing O] [IsDomain O] [IsDiscreteValuationRing O]
open scoped Classical

abbrev DiagonalInertia (X : FullSpace L p b₀ ι O) :=
  ∀ t : X.t × Fin (Fintype.card ι), inertia (L.w t.1)

def diagonalMap (b' : ℕ) : DiagonalInertia X →* GroupOf X.WeightIndex (p^b') where
  toFun g := ∏ t, (D₁ t.1).localDiamond b' t.2 (g t)
  map_one' := by simp
  map_mul' x y := by simp [Finset.prod_mul_distrib]

theorem one_slot (b' : ℕ) (k : X.t) (j : Fin (Fintype.card ι)) (x : inertia (L.w k)) :
    diagonalMap D₁ b' (Pi.mulSingle (k,j) x) = (D₁ k).localDiamond b' j x := by
  change ∏ t : X.t × Fin (Fintype.card ι), (D₁ t.1).localDiamond b' t.2 ((Pi.mulSingle (f := fun t : X.t ×
    Fin (Fintype.card ι) ↦ inertia (L.w t.1)) (k,j) x) t) = _
  rw [Finset.prod_eq_single (k,j)]
  · simp
  · intro i _ hi
    rw [Pi.mulSingle_eq_of_ne hi,map_one]
  simp

theorem onto (b' : ℕ) : Function.Surjective (diagonalMap D₁ b') := by
  apply BUFM.Diagonal.onto_from_generators
  rintro ⟨k,j,l⟩
  refine ⟨Pi.mulSingle (k,j) ((D₁ k).u l),?_⟩
  rw [one_slot,local_basis]

end UnitScalars

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.CompatibleDiamonds
section




/-! # Compatibility of the diamond quotients at every positive power and at level zero -/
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

open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.IntegralModel Patch.Coefficients
open Patch.IntegralHecke Patch.RawRing
variable {X : FullSpace L p b₀ ι O} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {θ : X.WeightIndex → Oˣ} {η : Ω₀ →* Oˣ}
    {w : Full X.WeightIndex Ω₀ O p b' →+* F}


open BUFM.PositiveBG.AtCoefficient BUFM.Diagonal
variable {k : X.t}


namespace UnitScalars
variable (D₀ : UnitScalars S₀ θ k)
omit [IsLocalRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {a b : ℕ}

theorem change (h : a ≤ b) (j : Fin (Fintype.card ι)) :
    (BUFM.Diagonal.reductionMap X.WeightIndex (pow_dvd_pow p h)).comp (D₀.diamonds b j)
      = D₀.diamonds a j := by
  apply (S₀ k).change_coordinates D₀.A.art D₀.A.onto (Box.prime X.WeightIndex p a)
    ((D₀.on_coordinates b).1.2 j) ((D₀.on_coordinates a).1.2 j)
  intro i
  rw [← D₀.lift i]
  change BUFM.Diagonal.reductionMap _ _
    (D₀.localDiamond b j (D₀.u i)) = D₀.localDiamond a j (D₀.u i)
  rw [local_basis,local_basis,BUFM.Diagonal.reduce_basis]

theorem local_change (h : a ≤ b) (j : Fin (Fintype.card ι)) (x : inertia (L.w k)) :
    BUFM.Diagonal.reductionMap X.WeightIndex (pow_dvd_pow p h) (D₀.localDiamond b j x)
      = D₀.localDiamond a j x :=
  DFunLike.congr_fun (D₀.change h j) _

variable (D₁ : ∀ k, UnitScalars S₀ θ k)
theorem compatible (h : a ≤ b) (x : DiagonalInertia X) :
    BUFM.Diagonal.reductionMap X.WeightIndex (pow_dvd_pow p h) (diagonalMap D₁ b x) =
      diagonalMap D₁ a x := by
  simp only [diagonalMap,MonoidHom.coe_mk,OneHom.coe_mk,map_prod,local_change _ h]

end UnitScalars

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.DiamondFactor
section




/-! # Every bounded free unit character factors through the chosen diamond quotient -/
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

open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.IntegralModel Patch.Coefficients
open Patch.IntegralHecke Patch.RawRing
variable {X : FullSpace L p b₀ ι O} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {θ : X.WeightIndex → Oˣ} {η : Ω₀ →* Oˣ}
    {w : Full X.WeightIndex Ω₀ O p b' →+* F}


open BUFM.PositiveBG.AtCoefficient BUFM.Diagonal
variable {k : X.t}


namespace UnitScalars
variable (D₀ : UnitScalars S₀ θ k)
omit [IsLocalRing O] [IsDomain O] [IsDiscreteValuationRing O]
local notation "σ₀" => BUFM.PositiveBG.AtCoefficient.incl (L.w k)

def Compared (X : FullSpace L p b₀ ι O) (k : X.t) : Prop :=
  (∃ a : ℕ, (X.ord k).q ∣ p^a) ∧
  ∃ B : AtP p (L.oldGroup k), Nonempty B.UnitGroup ∧
    AtP.Comparison (X.ord k) B (BUFM.PositiveBG.AtCoefficient.incl (L.w k))

variable {C : Type u} [CommGroup C] [Finite C]

theorem factors (h : Compared X k) (j : Fin (Fintype.card ι)) (hc : ∀ c : C, c^(p^b') = 1)
    {f : L.oldGroup k →* C} (hf : IsLocallyConstant f) (ht : f (X.ord k).gen = 1) :
    ∃ ρ : GroupOf X.WeightIndex (p^b') →* C, ρ.comp (D₀.localDiamond b' j) = f.comp σ₀ := by
  obtain ⟨_,B,⟨U⟩,m⟩ := h
  have hi : Function.Injective (fun l : Fin (X.ord k).D ↦ (⟨k,j,l⟩ : X.WeightIndex)) := by
    intro l l' he
    simpa using he
  obtain ⟨ρ,hρ⟩ := BUFM.Diagonal.prescribe_at hi hc (fun i ↦ f ((S₀ k).atUnit i))
  have e := (D₀.on_coordinates b').1.2 j
  obtain ⟨a,ha,ht',_,ea⟩ := e
  refine ⟨ρ,?_⟩
  unfold localDiamond
  rw [ea,← MonoidHom.comp_assoc]
  apply m.determined U (S₀ k) (fun x ↦ ⟨b',hc x⟩) ((ha.comp_continuous
    (X.ord k).pro.onto.continuous).comp ρ) hf _ ht
  · intro i
    have he := (D₀.on_coordinates b').2 j i
    rw [D₀.lift] at he
    change ((D₀.diamonds b' j).comp D₀.A.art.projection) ((S₀ k).atUnit i) = _ at he
    rw [ea] at he
    rw [MonoidHom.comp_apply,he,hρ]
  rw [MonoidHom.comp_apply,MonoidHom.comp_apply,AtP.gen_eq,ht',map_one]

end UnitScalars


end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.SimultaneousDiamonds
section



/-! # A single arithmetic lift for a compatible family of finite diagonal classes -/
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

open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.IntegralModel Patch.Coefficients
open Patch.IntegralHecke Patch.RawRing
variable {X : FullSpace L p b₀ ι O} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {θ : X.WeightIndex → Oˣ} {η : Ω₀ →* Oˣ}
    {w : Full X.WeightIndex Ω₀ O p b' →+* F}


open BUFM.PositiveBG.AtCoefficient BUFM.Diagonal
variable {k : X.t}


namespace UnitScalars
variable (D₁ : ∀ k, UnitScalars S₀ θ k)
omit [IsLocalRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem diagonal_constant (b : ℕ) : IsLocallyConstant (diagonalMap D₁ b) := by
  classical
  suffices h : ∀ s : Finset (X.t × Fin (Fintype.card ι)), IsLocallyConstant
      (fun x : DiagonalInertia X ↦ ∏ t ∈ s, (D₁ t.1).localDiamond b t.2 (x t)) from
    h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty]
      exact IsLocallyConstant.const _
  | @insert t s ht ih =>
      simp only [Finset.prod_insert ht]
      exact (((D₁ t.1).local_constant b t.2).comp_continuous (continuous_apply t)).mul ih

theorem simultaneous [CharZero K] (y : ∀ b : ℕ, GroupOf X.WeightIndex (p^b))
    (h : ∀ b, BUFM.Diagonal.reductionMap X.WeightIndex (pow_dvd_pow p (Nat.le_succ b))
      (y (b+1)) = y b) : ∃ x : DiagonalInertia X, ∀ b, diagonalMap D₁ b x = y b := by
  letI (t : X.t × Fin (Fintype.card ι)) : CompactSpace (inertia (L.w t.1)) :=
    compact_inertia _
  let s (b : ℕ) := {x | diagonalMap D₁ b x = y b}
  have hc (b : ℕ) : IsClosed (s b) := (diagonal_constant D₁ b).isClosed_fiber (y b)
  have hd (b : ℕ) : s (b+1) ⊆ s b := by
    intro x hx
    change diagonalMap D₁ (b+1) x = y (b+1) at hx
    change diagonalMap D₁ b x = y b
    rw [← compatible D₁ (Nat.le_succ b),hx,h]
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed s hd
    (fun b ↦ onto D₁ b (y b)) (hc 0).isCompact hc
  exact ⟨x,Set.mem_iInter.mp hx⟩

end UnitScalars

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.BoundedInertia
section



/-! # Factoring characters of bounded inertial exponent, with arbitrary Frobenius -/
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

open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.IntegralModel Patch.Coefficients
open Patch.IntegralHecke Patch.RawRing
variable {X : FullSpace L p b₀ ι O} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {θ : X.WeightIndex → Oˣ} {η : Ω₀ →* Oˣ}
    {w : Full X.WeightIndex Ω₀ O p b' →+* F}


open BUFM.PositiveBG.AtCoefficient BUFM.Diagonal
variable {k : X.t}


namespace UnitScalars
variable (D₀ : UnitScalars S₀ θ k)
omit [IsLocalRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {C : Type u} [CommGroup C] [Finite C]

theorem factors_bounded (h : Compared X k) (j : Fin (Fintype.card ι)) (hc : IsPGroup p C)
    {f : L.oldGroup k →* C} (hf : IsLocallyConstant f) (ht : f (X.ord k).gen = 1)
    (he : ∀ x, (f ((BUFM.PositiveBG.AtCoefficient.incl (L.w k)) x))^(p^b') = 1) :
    ∃ ρ : GroupOf X.WeightIndex (p^b') →* C, ρ.comp (D₀.localDiamond b' j) = f.comp (BUFM.PositiveBG.AtCoefficient.incl (L.w k)) := by
  obtain ⟨_,B,⟨U⟩,m⟩ := h
  have hi : Function.Injective (fun l : Fin (X.ord k).D ↦ (⟨k,j,l⟩ : X.WeightIndex)) := by
    intro l l' he
    simpa using he
  let V := (powMonoidHom (α := C) (p^b')).ker
  have hv : ∀ c : V, c^(p^b') = 1 := fun c ↦ Subtype.ext c.prop
  obtain ⟨r,hr⟩ := BUFM.Diagonal.prescribe_at hi hv (fun i ↦
    (⟨f ((S₀ k).atUnit i),by rw [← D₀.lift];exact he _⟩ : V))
  let ρ := V.subtype.comp r
  have hρ (i) : ρ (BUFM.Diagonal.generator (p^b') (⟨k,j,i⟩ : X.WeightIndex)) =
      f ((S₀ k).atUnit i) := congrArg Subtype.val (hr i)
  have e := (D₀.on_coordinates b').1.2 j
  obtain ⟨a,ha,ht',_,ea⟩ := e
  refine ⟨ρ,?_⟩
  unfold localDiamond
  rw [ea,← MonoidHom.comp_assoc]
  apply m.determined U (S₀ k) hc ((ha.comp_continuous
    (X.ord k).pro.onto.continuous).comp ρ) hf _ ht
  · intro i
    have he := (D₀.on_coordinates b').2 j i
    rw [D₀.lift] at he
    change ((D₀.diamonds b' j).comp D₀.A.art.projection) ((S₀ k).atUnit i) = _ at he
    rw [ea] at he
    rw [MonoidHom.comp_apply,he,hρ]
  change ρ (a ((X.ord k).pr (X.ord k).gen)) = 1
  rw [AtP.gen_eq,ht',map_one]

end UnitScalars


end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.DiamondKernel
section




/-! # The intrinsic kernel of every labelled unit quotient -/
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

open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.IntegralModel Patch.Coefficients
open Patch.IntegralHecke Patch.RawRing
variable {X : FullSpace L p b₀ ι O} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {θ : X.WeightIndex → Oˣ} {η : Ω₀ →* Oˣ}
    {w : Full X.WeightIndex Ω₀ O p b' →+* F}


open BUFM.PositiveBG.AtCoefficient BUFM.Diagonal
variable {k : X.t}


namespace UnitScalars
variable (D₀ : UnitScalars S₀ θ k)
omit [IsLocalRing O] [IsDomain O] [IsDiscreteValuationRing O]
local notation "σ₁" => BUFM.PositiveBG.AtCoefficient.incl (L.w k)

open AtP.Test
abbrev freeUnit : inertia (L.w k) →* D₀.A.E := D₀.A.art.projection.comp σ₁

theorem implies_powers (h : Compared X k) (j : Fin (Fintype.card ι))
    {x : inertia (L.w k)} (hx : D₀.localDiamond b' j x = 1) (t : AtP.Test D₀.A.art) :
    ∃ y : inertia (L.w k), t.eval y ^ (p^b') = t.eval x := by
  let m := p^b'
  let f := (t.modPowers m).comp D₀.A.art.projection
  have hf : IsLocallyConstant f := t.lc.comp (QuotientGroup.mk' (t.powers m))
  obtain ⟨a,ha⟩ := h.1
  have ht : f (X.ord k).gen = 1 := by
    have e : D₀.A.art.projection (X.ord k).gen = 1 :=
      D₀.A.art.free_trivial (AtP.gen_torsion ha)
    rw [show f _ = _ from MonoidHom.comp_apply _ _ _,e,map_one]
  obtain ⟨ρ,hρ⟩ := D₀.factors_bounded (b' := b') h j
    (t.primary.to_quotient (t.powers m)) hf ht (t.bounded m)
  apply (t.quotient_iff m x).mp
  change (f.comp σ₁) x = 1
  rw [← hρ,MonoidHom.comp_apply,hx,map_one]

theorem kernel [CharZero K] (h : Compared X k) (b' : ℕ)
    (j : Fin (Fintype.card ι)) (x : inertia (L.w k)) :
    D₀.localDiamond b' j x = 1 ↔
      ∃ y : inertia (L.w k), D₀.freeUnit y ^ (p^b') = D₀.freeUnit x := by
  letI : CompactSpace (inertia (L.w k)) := compact_inertia _
  have hs : Continuous σ₁ := continuous_subtype_val.subtype_mk _
  refine ⟨fun hx ↦ AtP.Test.simultaneous hs x (D₀.implies_powers h j hx),?_⟩
  rintro ⟨y,hy⟩
  change D₀.diamonds b' j (D₀.freeUnit x) = 1
  rw [← hy,map_pow]
  exact BUFM.Patch.Coefficients.pow_group _

end UnitScalars


end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.UnitSlices
section


/-! # Projection to any one of the labelled unit factors -/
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

open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.IntegralModel Patch.Coefficients
open Patch.IntegralHecke Patch.RawRing
variable {X : FullSpace L p b₀ ι O} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {θ : X.WeightIndex → Oˣ} {η : Ω₀ →* Oˣ}
    {w : Full X.WeightIndex Ω₀ O p b' →+* F}


open BUFM.PositiveBG.AtCoefficient BUFM.Diagonal
variable {k : X.t}


namespace UnitScalars
variable (D₀ : UnitScalars S₀ θ k)
omit [IsLocalRing O] [IsDomain O] [IsDiscreteValuationRing O]

open scoped Classical
variable (D₁ : ∀ k, UnitScalars S₀ θ k)

def slice (X : FullSpace L p b₀ ι O) (b : ℕ) (t : X.t × Fin (Fintype.card ι)) :
    GroupOf X.WeightIndex (p^b) →* GroupOf X.WeightIndex (p^b) where
  toFun g i := if (i.1,i.2.1) = t then g i else 1
  map_one' := by funext i;simp
  map_mul' := by intro g h;funext i;simp;split <;> simp

variable {t : X.t × Fin (Fintype.card ι)} {j : Fin (Fintype.card ι)} {b : ℕ}

theorem slice_generator (l : Fin (X.ord k).D) :
    slice X b t (BUFM.Diagonal.generator (p^b) ⟨k,j,l⟩) =
      if (k,j) = t then BUFM.Diagonal.generator (p^b) ⟨k,j,l⟩ else 1 := by
  funext i
  by_cases he : i = (⟨k,j,l⟩ : X.WeightIndex)
  · subst i
    split <;> simp [slice, *]
  split <;> simp [slice,BUFM.Diagonal.generator,he]

omit [DecidableEq X.WeightIndex] in
theorem normalized_trivial :
    AtP.UnitGroup.Normalized (X.ord k) D₀.A.art (1 : D₀.A.E →* GroupOf X.WeightIndex (p^b)) :=
  ⟨1,IsLocallyConstant.const _,rfl,rfl,rfl⟩

theorem sliced_action :
    (slice X b t).comp (D₀.diamonds b j) =
      if (k,j) = t then D₀.diamonds b j else 1 := by
  have hn := (D₀.on_coordinates b).1.2 j
  refine (S₀ k).change_coordinates D₀.A.art D₀.A.onto (Box.prime X.WeightIndex p b)
    hn ?_ _ ?_
  · split
    · exact hn
    exact D₀.normalized_trivial
  intro l
  rw [← D₀.lift l]
  have he : D₀.diamonds b j (D₀.A.art.projection
      (BUFM.PositiveBG.AtCoefficient.incl (L.w k) (D₀.u l))) =
      BUFM.Diagonal.generator (p^b) ⟨k,j,l⟩ := D₀.local_basis b j l
  rw [he,slice_generator]
  split
  · exact he.symm
  rfl
end UnitScalars


end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.DiagonalKernel
section


/-! # The exact kernel of the product of the finite level maps -/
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

open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.IntegralModel Patch.Coefficients
open Patch.IntegralHecke Patch.RawRing
variable {X : FullSpace L p b₀ ι O} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {θ : X.WeightIndex → Oˣ} {η : Ω₀ →* Oˣ}
    {w : Full X.WeightIndex Ω₀ O p b' →+* F}


open BUFM.PositiveBG.AtCoefficient BUFM.Diagonal
variable {k : X.t}


namespace UnitScalars
variable (D₀ : UnitScalars S₀ θ k)
omit [IsLocalRing O] [IsDomain O] [IsDiscreteValuationRing O]

open scoped Classical
variable (D₁ : ∀ k, UnitScalars S₀ θ k)

theorem slice_local (t : X.t × Fin (Fintype.card ι)) (b : ℕ)
    (j : Fin (Fintype.card ι)) (x : inertia (L.w k)) :
    slice X b t (D₀.localDiamond b j x) = if (k,j) = t then D₀.localDiamond b j x else 1 := by
  let a := D₀.A.art.projection (BUFM.PositiveBG.AtCoefficient.incl (L.w k) x)
  change ((slice X b t).comp (D₀.diamonds b j)) a = _
  rw [sliced_action]
  split <;> rfl

theorem read_slot (b : ℕ) (x : DiagonalInertia X) (t : X.t × Fin (Fintype.card ι)) :
    slice X b t (diagonalMap D₁ b x) = (D₁ t.1).localDiamond b t.2 (x t) := by
  change slice X b t (∏ i, (D₁ i.1).localDiamond b i.2 (x i)) = _
  rw [map_prod,Finset.prod_eq_single t]
  · rw [slice_local,if_pos Prod.mk.eta]
  · intro i _ hi
    rw [slice_local,if_neg (by simpa using hi)]
  simp

abbrev FreePowers (b : ℕ) (x : DiagonalInertia X) :=
  ∀ t, ∃ y, (D₁ t.1).freeUnit y ^ (p^b) = (D₁ t.1).freeUnit (x t)

theorem kernel_product [CharZero K] (h : ∀ k, Compared X k) (b : ℕ) (x : DiagonalInertia X) :
    diagonalMap D₁ b x = 1 ↔ FreePowers D₁ b x := by
  constructor
  · intro hx t
    apply ((D₁ t.1).kernel (h _) b t.2 _).mp
    rw [← read_slot D₁ b x t,hx,map_one]
  intro hx
  exact Finset.prod_eq_one fun t _ ↦ ((D₁ t.1).kernel (h _) b t.2 _).mpr (hx t)

end UnitScalars


end BUFM.Primes.Marking.Ambient.Projection

end
end
