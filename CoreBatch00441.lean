import CoreBatch00373
import BUFM.CommuteAtLimit
import CoreBatch00324
import BUFM.TameValues
import BUFM.ChangeOrigins
import BUFM.PolarPolynomial
import BUFM.OldOperators
import CoreBatch00262
import BUFM.SupportFlags
import BUFM.MixedSupport
import BUFM.EvenLimit


-- BUFM.AmbientFramed
section


/-! # Identification of an old word and its framed matrix in the ambient coordinates -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {F : FixedBase d p} {f : GK K →* F.Γ}
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {z : J → Frobenius K} {H₀ : Subgroup F.Γ}
variable {R : Type u} [Field R] {ν : Z →* Rˣ}

open Pattern IsLocalRing

variable [Fintype ι] [DecidableEq ι] {L : Catalogue S T}
    {ρ : GK K →* Point d ν}
variable [NumberField K] [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {s : ι → ℤ}

open Ordinary Matrix TameGeometry Series Curves
variable {N : Marking L p ρ C hS A} {b a : ℕ}
open Catalogue Catalogue.FullSpace Flags Geometry Conormal
variable {O Λ : Type u} [CommRing O] [IsLocalRing O] [CommRing Λ] [IsLocalRing Λ]
    [IsNoetherianRing Λ] [Finite (ResidueField Λ)] [IsAdicComplete (maximalIdeal Λ) Λ]
    {π : O} {X : FullSpace L p b ι O} {V : X.ProductAt π} {I₀ : Ideal V.R}
    {m δ gap : ℕ} {U : X.Mixed V I₀ m} {B : Family.Bases X.F U.old.S} {c : Choice}
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {Y : Entries U Q}
    {μ : Z →* (ChartRing U)ˣ} {ω : Z →* Λˣ}

variable {G : T → Chart ι (ResidueField O)} {χ : Z →* Oˣ}
namespace Marking
variable {i : T} {t : N.words.B.U →* Point e ω} {W₀ : T → Point e ω} {g₀ : N.J → Polynomial Λ}
    {r : Reps L ι Λ} {a₀ : U.old.S →+* Λ} {z₀ : X.Coord → Λ}
    {f₀ : ChartRing U →+* Λ}
open Presentation

variable {j : ResidueField R →+* ResidueField O} {u₀ : N.coords → O}

variable [IsNoetherianRing (MvPowerSeries N.coords O)]

namespace Ambient
variable {D : N.Ambient e χ j i}
    {q : MvPowerSeries N.coords O →+* Λ}

variable {W : D.Projection V} {S₀ : X.Directions} {D₁ : Type u} [Field D₁]
    {u₁ : Space N X →+* D₁} {P₀ : Ideal (Space N X)}
open Incidence
set_option maxHeartbeats 1500000


theorem tag_old (D : N.Ambient e χ j i) (k : T) (x : L.oldGroup k) :
    (D.M.raw.t (N.words.m.localWord k x)).tag = 1 :=
  (D.M.tags.prescribed k x).trans (by rw [D.old];rfl)

def atOld (D : N.Ambient e χ j i) (k : T) (x : L.oldGroup k) : D.Even :=
  D.pos _ (D.tag_old k x)

def atFrob (D : N.Ambient e χ j i) (k : N.J) : D.Even :=
  D.pos _ (D.M.tags.frob k)

def atInertia (D : N.Ambient e χ j i) (k : N.J) : D.Even :=
  D.pos _ (D.M.tags.inertia k)

namespace Projection

def frame (W : D.Projection V) (u₁ : Space N X →+* D₁) (k : T) : GL ι D₁ :=
  Units.map (u₁.comp W.incl).mapMatrix.toMonoidHom (D.M.raw.Y k).mat

def evalRep (W : D.Projection V) (u₁ : Space N X →+* D₁) :=
  u₁.mapMatrix.toMonoidHom.comp W.rep

theorem framed_matrix (W : D.Projection V) (u₁ : Space N X →+* D₁) (k : T)
    (x : L.oldGroup k) :
    (u₁.comp W.incl).mapMatrix (D.M.framedAt k x).mat.val =
      (W.frame u₁ k).inv * W.evalRep u₁ (D.atOld k x) * (W.frame u₁ k).val := by
  rw [framedAt,Point.positive _ _ (by rw [Point.tag_mul,Point.tag_inv,D.M.raw.tag,D.tag_old,
      inv_one,one_mul,map_one]),Point.positive _ _ (by rw [Point.tag_inv,D.M.raw.tag,inv_one,map_one]),
    inv_pos _ (by rw [D.M.raw.tag,map_one]),Units.val_mul,Units.val_mul,map_mul,map_mul]
  rfl

theorem old_matrix (W : D.Projection V) (u₁ : Space N X →+* D₁) (k : X.s) (β : Bool) :
    value ((u₁.comp W.old).comp (V.w k)) β =
      (W.frame u₁ k).inv * W.evalRep u₁ (D.atOld k (oldElement X k β)) * (W.frame u₁ k).val := by
  rw [← W.framed_matrix,← W.entries]
  exact (value_map (f := W.map.comp (V.w k)) (u₁.comp W.incl) β).symm

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.AmbientCommute
section



/-! # Commutation on the positive part of the actual arithmetic marking -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {F : FixedBase d p} {f : GK K →* F.Γ}
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {z : J → Frobenius K} {H₀ : Subgroup F.Γ}
variable {R : Type u} [Field R] {ν : Z →* Rˣ}

open Pattern IsLocalRing

variable [Fintype ι] [DecidableEq ι] {L : Catalogue S T}
    {ρ : GK K →* Point d ν}
variable [NumberField K] [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {s : ι → ℤ}

open Ordinary Matrix TameGeometry Series Curves
variable {N : Marking L p ρ C hS A} {b a : ℕ}
open Catalogue Catalogue.FullSpace Flags Geometry Conormal
variable {O Λ : Type u} [CommRing O] [IsLocalRing O] [CommRing Λ] [IsLocalRing Λ]
    [IsNoetherianRing Λ] [Finite (ResidueField Λ)] [IsAdicComplete (maximalIdeal Λ) Λ]
    {π : O} {X : FullSpace L p b ι O} {V : X.ProductAt π} {I₀ : Ideal V.R}
    {m δ gap : ℕ} {U : X.Mixed V I₀ m} {B : Family.Bases X.F U.old.S} {c : Choice}
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {Y : Entries U Q}
    {μ : Z →* (ChartRing U)ˣ} {ω : Z →* Λˣ}

variable {G : T → Chart ι (ResidueField O)} {χ : Z →* Oˣ}
namespace Marking
variable {i : T} {t : N.words.B.U →* Point e ω} {W₀ : T → Point e ω} {g₀ : N.J → Polynomial Λ}
    {r : Reps L ι Λ} {a₀ : U.old.S →+* Λ} {z₀ : X.Coord → Λ}
    {f₀ : ChartRing U →+* Λ}
open Presentation

variable {j : ResidueField R →+* ResidueField O} {u₀ : N.coords → O}

variable [IsNoetherianRing (MvPowerSeries N.coords O)]

namespace Ambient
variable {D : N.Ambient e χ j i}
    {q : MvPowerSeries N.coords O →+* Λ}

variable {W : D.Projection V} {S₀ : X.Directions} {D₁ : Type u} [Field D₁]
    {u₁ : Space N X →+* D₁} {P₀ : Ideal (Space N X)}
open Incidence
set_option maxHeartbeats 1500000

theorem marked_commutator (D : N.Ambient e χ j i) (k : N.J) :
    ((D.atFrob k * D.atInertia k) * (D.atInertia k * D.atFrob k)⁻¹).val ∈
      limit N.run.seq.kernels := by
  let Y := fun n ↦ (N.run.seq.U n).level (N.run.seq.free n) N.data.points
  exact commute_level (H₀ := N.M.a.ker) (N.M.finite.isClosed_fiber 1) Y
    (fun n ↦ (N.run.seq.free n).fixed) (fun n ↦ (N.run.seq.U n).M.kernel.ge) k

namespace Projection

theorem commute_aux
    (h : ∀ g : D.Even, g.val ∈ limit N.run.seq.kernels → W.evalRep u₁ g = 1)
    (k : N.J) :
    Commute (W.evalRep u₁ (D.atFrob k)) (W.evalRep u₁ (D.atInertia k)) := by
  have hx := h _ (D.marked_commutator k)
  have hh := congrArg (fun z ↦ z * W.evalRep u₁ (D.atInertia k * D.atFrob k)) hx
  dsimp only at hh
  rw [← map_mul,inv_mul_cancel_right,one_mul,map_mul,map_mul] at hh
  exact hh

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.AmbientAway
section




/-! # The tame matrix equation on a prime containing the global equations -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {F : FixedBase d p} {f : GK K →* F.Γ}
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {z : J → Frobenius K} {H₀ : Subgroup F.Γ}
variable {R : Type u} [Field R] {ν : Z →* Rˣ}

open Pattern IsLocalRing

variable [Fintype ι] [DecidableEq ι] {L : Catalogue S T}
    {ρ : GK K →* Point d ν}
variable [NumberField K] [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {s : ι → ℤ}

open Ordinary Matrix TameGeometry Series Curves
variable {N : Marking L p ρ C hS A} {b a : ℕ}
open Catalogue Catalogue.FullSpace Flags Geometry Conormal
variable {O Λ : Type u} [CommRing O] [IsLocalRing O] [CommRing Λ] [IsLocalRing Λ]
    [IsNoetherianRing Λ] [Finite (ResidueField Λ)] [IsAdicComplete (maximalIdeal Λ) Λ]
    {π : O} {X : FullSpace L p b ι O} {V : X.ProductAt π} {I₀ : Ideal V.R}
    {m δ gap : ℕ} {U : X.Mixed V I₀ m} {B : Family.Bases X.F U.old.S} {c : Choice}
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {Y : Entries U Q}
    {μ : Z →* (ChartRing U)ˣ} {ω : Z →* Λˣ}

variable {G : T → Chart ι (ResidueField O)} {χ : Z →* Oˣ}
namespace Marking
variable {i : T} {t : N.words.B.U →* Point e ω} {W₀ : T → Point e ω} {g₀ : N.J → Polynomial Λ}
    {r : Reps L ι Λ} {a₀ : U.old.S →+* Λ} {z₀ : X.Coord → Λ}
    {f₀ : ChartRing U →+* Λ}
open Presentation

variable {j : ResidueField R →+* ResidueField O} {u₀ : N.coords → O}

variable [IsNoetherianRing (MvPowerSeries N.coords O)]

namespace Ambient
variable {D : N.Ambient e χ j i}
    {q : MvPowerSeries N.coords O →+* Λ}

variable {W : D.Projection V} {S₀ : X.Directions} {D₁ : Type u} [Field D₁]
    {u₁ : Space N X →+* D₁} {P₀ : Ideal (Space N X)}
open Incidence
set_option maxHeartbeats 1500000

namespace Projection
variable [Finite Z]

abbrev oldValue (W : D.Projection V) (k : X.s) (β : Bool) :=
  value (W.old.comp (V.w k)) β

variable [CharP (ResidueField Λ) p]

omit [IsAdicComplete (maximalIdeal Λ) Λ] in
theorem away_coeff {u : Space N X →+* Λ} (h : W.ideal true ≤ RingHom.ker u) (k : X.s) :
    u.mapMatrix (W.oldValue k false) * u.mapMatrix (W.oldValue k true) =
    u.mapMatrix (W.oldValue k true) ^ (X.V k).q * u.mapMatrix (W.oldValue k false) := by
  have hh := (W.equation _ _).mp h
  let f := u.comp W.incl
  have hq (z) : f (Polar.induced (MvPowerSeries.C N.coords O) χ z).val =
      (Polar.induced (u.comp W.base) χ z).val := rfl
  obtain ⟨r,hr,hf⟩ := D.matrices _ hq hh
  have h₀ (β) : u.mapMatrix (W.oldValue k β) = (r k (oldElement X k β)).val := by
    rw [oldValue,old, RingHom.comp_assoc,← value_map,W.entries,← hf]
    unfold Sequence.inFrame
    rw [← D.M.map_framed]
    rfl
  rw [h₀,h₀]
  have he := ((X.away k).typed (X.norm_eq k)).values (hr k)
  have ht := congrArg Units.val he
  rw [Units.val_mul,Units.val_mul,Units.val_pow_eq_pow_val] at ht
  exact ht

theorem away_field (hc : Coefficient p (Space N X)) (h : W.ideal true ≤ RingHom.ker u₁)
    (k : X.s) :
    value ((u₁.comp W.old).comp (V.w k)) false * value ((u₁.comp W.old).comp (V.w k)) true =
    value ((u₁.comp W.old).comp (V.w k)) true ^ (X.V k).q *
      value ((u₁.comp W.old).comp (V.w k)) false := by
  haveI := hc.noetherian
  haveI := hc.residue
  haveI := hc.prime
  haveI := RingHom.ker_isPrime u₁
  let z := Ideal.Quotient.mk (RingHom.ker u₁)
  have hs : Function.Surjective z := Ideal.Quotient.mk_surjective
  haveI := IsLocalRing.of_surjective' z hs
  haveI := IsLocalHom.of_surjective z hs
  haveI := Finite.of_surjective _ (surj_residue z hs)
  haveI := push_char (p := p) z
  have hh : W.ideal true ≤ RingHom.ker z := by rw [Ideal.mk_ker]; exact h
  let g := Ideal.Quotient.lift (RingHom.ker u₁) u₁ (fun _ hv ↦ RingHom.mem_ker.mp hv)
  have he := congrArg g.mapMatrix (away_coeff hh k)
  rw [map_mul,map_mul,map_pow] at he
  rw [RingHom.comp_assoc,← value_map u₁ false,← value_map u₁ true]
  exact he

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.AmbientEquations
section




/-! # Equations of the ambient marked matrix ideal at a field point -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {F : FixedBase d p} {f : GK K →* F.Γ}
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {z : J → Frobenius K} {H₀ : Subgroup F.Γ}
variable {R : Type u} [Field R] {ν : Z →* Rˣ}

open Pattern IsLocalRing

variable [Fintype ι] [DecidableEq ι] {L : Catalogue S T}
    {ρ : GK K →* Point d ν}
variable [NumberField K] [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {s : ι → ℤ}

open Ordinary Matrix TameGeometry Series Curves
variable {N : Marking L p ρ C hS A} {b a : ℕ}
open Catalogue Catalogue.FullSpace Flags Geometry Conormal
variable {O Λ : Type u} [CommRing O] [IsLocalRing O] [CommRing Λ] [IsLocalRing Λ]
    [IsNoetherianRing Λ] [Finite (ResidueField Λ)] [IsAdicComplete (maximalIdeal Λ) Λ]
    {π : O} {X : FullSpace L p b ι O} {V : X.ProductAt π} {I₀ : Ideal V.R}
    {m δ gap : ℕ} {U : X.Mixed V I₀ m} {B : Family.Bases X.F U.old.S} {c : Choice}
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {Y : Entries U Q}
    {μ : Z →* (ChartRing U)ˣ} {ω : Z →* Λˣ}

variable {G : T → Chart ι (ResidueField O)} {χ : Z →* Oˣ}
namespace Marking
variable {i : T} {t : N.words.B.U →* Point e ω} {W₀ : T → Point e ω} {g₀ : N.J → Polynomial Λ}
    {r : Reps L ι Λ} {a₀ : U.old.S →+* Λ} {z₀ : X.Coord → Λ}
    {f₀ : ChartRing U →+* Λ}
open Presentation

variable {j : ResidueField R →+* ResidueField O} {u₀ : N.coords → O}

variable [IsNoetherianRing (MvPowerSeries N.coords O)]

namespace Ambient
variable {D : N.Ambient e χ j i}
    {q : MvPowerSeries N.coords O →+* Λ}

variable {W : D.Projection V} {S₀ : X.Directions} {D₁ : Type u} [Field D₁]
    {u₁ : Space N X →+* D₁} {P₀ : Ideal (Space N X)}
open Incidence
set_option maxHeartbeats 1500000

namespace Projection
open Filter Polynomial
variable {S₂ V₂ κ : Type u} [CommRing S₂] [CommRing V₂] [Algebra S₂ V₂]
    [Fintype κ] [DecidableEq κ]
    [IsLocalRing S₂] [IsNoetherianRing S₂] [IsAdicComplete (maximalIdeal S₂) S₂]
    [Finite (ResidueField S₂)] {I₂ : ℕ → Ideal S₂} {T₂ : Patch.System V₂ κ I₂}
    {B₂ E₂ : ℕ → Type u} [∀ n, CommRing (B₂ n)] {K₂ : Type u} [Field K₂]
    {z₂ : D.Even → V₂} {a₂ : V₂ →+* Space N X}
    {l₂ : O →+* V₂} {p₂ : ι × ι → V₂} {w₂ : X.WeightIndex → V₂}
    {b₂ : N.J → Fin (Fintype.card ι) → V₂}


theorem global_equations (hf : ∀ i j, Q i j)
    (hk : ∀ g : D.Even, g.val ∈ limit N.run.seq.kernels → W.evalRep u₁ g = 1)
    (ha : (W.frame u₁ i).val = 1)
    (hm : ∀ k : N.J, W.evalRep u₁ (D.atInertia k) =
      1 + aeval (W.evalRep u₁ (D.atFrob k)) (D.M.raw.marks (u₁.comp W.incl) k)) :
    W.ideal true ≤ RingHom.ker u₁ := by
  apply (W.equation _ _).mpr
  apply (D.M.raw.kill_global _ _ _ _).mpr
  refine ⟨fun t ↦ congrArg _ (D.M.full_coordinates hf t),?_⟩
  intro M M' h
  cases h with
  | kill x hx =>
    rw [_root_.map_one]
    exact hk (D.pos x (D.M.tags.kill _ hx)) hx
  | anchor => rw [_root_.map_one]; exact ha
  | marked k _ =>
    rw [_root_.map_add,_root_.map_one,Polar.map_eval]
    exact hm k

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.AmbientOld
section




/-! # Old type incidence on the support, using only eigensystems before reduction -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {F : FixedBase d p} {f : GK K →* F.Γ}
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {z : J → Frobenius K} {H₀ : Subgroup F.Γ}
variable {R : Type u} [Field R] {ν : Z →* Rˣ}

open Pattern IsLocalRing

variable [Fintype ι] [DecidableEq ι] {L : Catalogue S T}
    {ρ : GK K →* Point d ν}
variable [NumberField K] [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {s : ι → ℤ}

open Ordinary Matrix TameGeometry Series Curves
variable {N : Marking L p ρ C hS A} {b a : ℕ}
open Catalogue Catalogue.FullSpace Flags Geometry Conormal
variable {O Λ : Type u} [CommRing O] [IsLocalRing O] [CommRing Λ] [IsLocalRing Λ]
    [IsNoetherianRing Λ] [Finite (ResidueField Λ)] [IsAdicComplete (maximalIdeal Λ) Λ]
    {π : O} {X : FullSpace L p b ι O} {V : X.ProductAt π} {I₀ : Ideal V.R}
    {m δ gap : ℕ} {U : X.Mixed V I₀ m} {B : Family.Bases X.F U.old.S} {c : Choice}
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {Y : Entries U Q}
    {μ : Z →* (ChartRing U)ˣ} {ω : Z →* Λˣ}

variable {G : T → Chart ι (ResidueField O)} {χ : Z →* Oˣ}
namespace Marking
variable {i : T} {t : N.words.B.U →* Point e ω} {W₀ : T → Point e ω} {g₀ : N.J → Polynomial Λ}
    {r : Reps L ι Λ} {a₀ : U.old.S →+* Λ} {z₀ : X.Coord → Λ}
    {f₀ : ChartRing U →+* Λ}
open Presentation

variable {j : ResidueField R →+* ResidueField O} {u₀ : N.coords → O}

variable [IsNoetherianRing (MvPowerSeries N.coords O)]

namespace Ambient
variable {D : N.Ambient e χ j i}
    {q : MvPowerSeries N.coords O →+* Λ}

variable {W : D.Projection V} {S₀ : X.Directions} {D₁ : Type u} [Field D₁]
    {u₁ : Space N X →+* D₁} {P₀ : Ideal (Space N X)}
open Incidence
set_option maxHeartbeats 1500000

namespace Projection
open Filter Polynomial
variable {S₂ V₂ κ : Type u} [CommRing S₂] [CommRing V₂] [Algebra S₂ V₂]
    [Fintype κ] [DecidableEq κ]
    [IsLocalRing S₂] [IsNoetherianRing S₂] [IsAdicComplete (maximalIdeal S₂) S₂]
    [Finite (ResidueField S₂)] {I₂ : ℕ → Ideal S₂} {T₂ : Patch.System V₂ κ I₂}
    {B₂ E₂ : ℕ → Type u} [∀ n, CommRing (B₂ n)] {K₂ : Type u} [Field K₂]
    {z₂ : D.Even → V₂} {a₂ : V₂ →+* Space N X}
    {l₂ : O →+* V₂} {p₂ : ι × ι → V₂} {w₂ : X.WeightIndex → V₂}
    {b₂ : N.J → Fin (Fintype.card ι) → V₂}

variable [Nonempty ι] [Finite Z] [Infinite K₂] {l₃ : ∀ n, O →+* B₂ n}


def AtType (X : FullSpace L p b ι O) (D : N.Ambient e χ j i)
    {z₂ : D.Even → V₂} (H₂ : T₂.Family z₂ ι B₂ E₂ K₂) (l₃ : ∀ n, O →+* B₂ n) (c : Choice) : Prop :=
  ∀ k : X.s, ∀ᶠ n in atTop, ∀ r, Patch.OldLocal
    (H₂.r n r (D.atOld k (X.away k).τ))
    ((H₂.q n r).comp (l₃ n) ∘ Patch.System.oldRoots (X.V k) c)

theorem old_locus [IsAlgClosed D₁]
    (J₂ : Patch.System.AtTrace T₂ z₂ (u₁.comp a₂) (W.evalRep u₁))
    (H₂ : T₂.Family z₂ ι B₂ E₂ K₂)
    (hc : Coefficient p (Space N X)) (h : W.ideal true ≤ RingHom.ker u₁)
    (ht : c ≠ .unramified) (hl : a₂.comp l₂ = W.base)
    (ha : ∀ᶠ n in atTop, (T₂.act n).comp l₂ = (H₂.β n).comp (l₃ n))
    (he : AtType X D H₂ l₃ c) :
    V.locus c ≤ RingHom.ker (u₁.comp W.old) := by
  apply (V.test c _).mpr
  intro k hk
  rw [RingHom.comap_ker,equations_iff]
  refine ⟨?_,away_field hc h k⟩
  rw [RingHom.comp_assoc,V.compat k hk,W.origin,← hl,← RingHom.comp_assoc,W.old_matrix]
  refine J₂.old H₂ ht ?_ (W.frame u₁ k)
  filter_upwards [ha,he k] with n hn h'
  exact (H₂.eigen n).old_action (T₂.act n) (H₂.β n) h' hn

omit [Nonempty ι] [Finite Z] in
theorem over_locus {Y₁ : X.Frames D₁} (hi : W.ideal true ≤ RingHom.ker u₁)
    (hh : V.locus c ≤ RingHom.ker (u₁.comp W.old)) (hf : W.point S₀ u₁ Y₁) :
    BasisSpace.Over (W.family S₀) W.old (V.locus c) u₁ Y₁ := by
  let v := Ideal.Quotient.lift (V.locus c) (u₁.comp W.old) (fun _ hx ↦ RingHom.mem_ker.mp (hh hx))
  exact ⟨v,lies.mpr ⟨hi,rfl,hf⟩⟩

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.AmbientOrdinary
section



/-! # The ordinary incidence equation at a point of the common matrix space -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {F : FixedBase d p} {f : GK K →* F.Γ}
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {z : J → Frobenius K} {H₀ : Subgroup F.Γ}
variable {R : Type u} [Field R] {ν : Z →* Rˣ}

open Pattern IsLocalRing

variable [Fintype ι] [DecidableEq ι] {L : Catalogue S T}
    {ρ : GK K →* Point d ν}
variable [NumberField K] [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {s : ι → ℤ}

open Ordinary Matrix TameGeometry Series Curves
variable {N : Marking L p ρ C hS A} {b a : ℕ}
open Catalogue Catalogue.FullSpace Flags Geometry Conormal
variable {O Λ : Type u} [CommRing O] [IsLocalRing O] [CommRing Λ] [IsLocalRing Λ]
    [IsNoetherianRing Λ] [Finite (ResidueField Λ)] [IsAdicComplete (maximalIdeal Λ) Λ]
    {π : O} {X : FullSpace L p b ι O} {V : X.ProductAt π} {I₀ : Ideal V.R}
    {m δ gap : ℕ} {U : X.Mixed V I₀ m} {B : Family.Bases X.F U.old.S} {c : Choice}
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {Y : Entries U Q}
    {μ : Z →* (ChartRing U)ˣ} {ω : Z →* Λˣ}

variable {G : T → Chart ι (ResidueField O)} {χ : Z →* Oˣ}
namespace Marking
variable {i : T} {t : N.words.B.U →* Point e ω} {W₀ : T → Point e ω} {g₀ : N.J → Polynomial Λ}
    {r : Reps L ι Λ} {a₀ : U.old.S →+* Λ} {z₀ : X.Coord → Λ}
    {f₀ : ChartRing U →+* Λ}
open Presentation

variable {j : ResidueField R →+* ResidueField O} {u₀ : N.coords → O}

variable [IsNoetherianRing (MvPowerSeries N.coords O)]

namespace Ambient
variable {D : N.Ambient e χ j i}
    {q : MvPowerSeries N.coords O →+* Λ}

variable {W : D.Projection V} {S₀ : X.Directions} {D₁ : Type u} [Field D₁]
    {u₁ : Space N X →+* D₁} {P₀ : Ideal (Space N X)}
open Incidence
set_option maxHeartbeats 1500000

namespace Projection
open Filter Polynomial
variable {S₂ V₂ κ : Type u} [CommRing S₂] [CommRing V₂] [Algebra S₂ V₂]
    [Fintype κ] [DecidableEq κ]
    [IsLocalRing S₂] [IsNoetherianRing S₂] [IsAdicComplete (maximalIdeal S₂) S₂]
    [Finite (ResidueField S₂)] {I₂ : ℕ → Ideal S₂} {T₂ : Patch.System V₂ κ I₂}
    {B₂ E₂ : ℕ → Type u} [∀ n, CommRing (B₂ n)] {K₂ : Type u} [Field K₂]
    {z₂ : D.Even → V₂} {a₂ : V₂ →+* Space N X}
    {l₂ : O →+* V₂} {p₂ : ι × ι → V₂} {w₂ : X.WeightIndex → V₂}
    {b₂ : N.J → Fin (Fintype.card ι) → V₂}

variable [Nonempty ι]

theorem ordinary (J₂ : Patch.System.AtTrace T₂ z₂ (u₁.comp a₂) (W.evalRep u₁))
    (H₂ : T₂.Family z₂ ι B₂ E₂ K₂) (hw : ∀ x, a₂ (w₂ x) = W.weight x)
    {v₂ : ∀ n, X.WeightIndex → B₂ n}
    (ha : ∀ᶠ n in atTop, ∀ x, T₂.act n (w₂ x) = H₂.β n (v₂ n x))
    (he : ∀ᶠ n in atTop, ∀ l, ∃ U,
      FlaggedPoint S₀ (fun k ↦ H₂.r n l ∘ D.atOld k) (H₂.q n l ∘ v₂ n) U)
    (hs : W.separated (RingHom.ker u₁)) : ∃ U, W.point S₀ u₁ U := by
  have hh : (u₁.comp a₂) ∘ w₂ = u₁ ∘ W.weight :=
    funext fun x ↦ congrArg u₁ (hw x)
  obtain ⟨U,hU⟩ := support_flags (S₀ := S₀) (w := fun k ↦ D.atOld k)
    J₂ H₂ ha he (by rw [hh]; exact distinct hs) (fun k ↦ W.frame u₁ k)
  rw [hh] at hU
  have hf : (fun (k : X.t) (x : L.oldGroup k) ↦ u₁.mapMatrix (W.mat k x)) =
      fun (k : X.t) x ↦ (W.frame u₁ k).inv * W.evalRep u₁ (D.atOld k x) * (W.frame u₁ k).val :=
    funext fun k ↦ funext fun x ↦ W.framed_matrix u₁ k x
  refine ⟨U,?_⟩
  rw [point,hf]
  exact hU

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.AmbientPolynomial
section




/-! # The polynomial marking at a spanning point of the patched support -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {F : FixedBase d p} {f : GK K →* F.Γ}
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {z : J → Frobenius K} {H₀ : Subgroup F.Γ}
variable {R : Type u} [Field R] {ν : Z →* Rˣ}

open Pattern IsLocalRing

variable [Fintype ι] [DecidableEq ι] {L : Catalogue S T}
    {ρ : GK K →* Point d ν}
variable [NumberField K] [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {s : ι → ℤ}

open Ordinary Matrix TameGeometry Series Curves
variable {N : Marking L p ρ C hS A} {b a : ℕ}
open Catalogue Catalogue.FullSpace Flags Geometry Conormal
variable {O Λ : Type u} [CommRing O] [IsLocalRing O] [CommRing Λ] [IsLocalRing Λ]
    [IsNoetherianRing Λ] [Finite (ResidueField Λ)] [IsAdicComplete (maximalIdeal Λ) Λ]
    {π : O} {X : FullSpace L p b ι O} {V : X.ProductAt π} {I₀ : Ideal V.R}
    {m δ gap : ℕ} {U : X.Mixed V I₀ m} {B : Family.Bases X.F U.old.S} {c : Choice}
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {Y : Entries U Q}
    {μ : Z →* (ChartRing U)ˣ} {ω : Z →* Λˣ}

variable {G : T → Chart ι (ResidueField O)} {χ : Z →* Oˣ}
namespace Marking
variable {i : T} {t : N.words.B.U →* Point e ω} {W₀ : T → Point e ω} {g₀ : N.J → Polynomial Λ}
    {r : Reps L ι Λ} {a₀ : U.old.S →+* Λ} {z₀ : X.Coord → Λ}
    {f₀ : ChartRing U →+* Λ}
open Presentation

variable {j : ResidueField R →+* ResidueField O} {u₀ : N.coords → O}

variable [IsNoetherianRing (MvPowerSeries N.coords O)]

namespace Ambient
variable {D : N.Ambient e χ j i}
    {q : MvPowerSeries N.coords O →+* Λ}

variable {W : D.Projection V} {S₀ : X.Directions} {D₁ : Type u} [Field D₁]
    {u₁ : Space N X →+* D₁} {P₀ : Ideal (Space N X)}
open Incidence
set_option maxHeartbeats 1500000

namespace Projection
open Filter Polynomial
variable {S₂ V₂ κ : Type u} [CommRing S₂] [CommRing V₂] [Algebra S₂ V₂]
    [Fintype κ] [DecidableEq κ]
    [IsLocalRing S₂] [IsNoetherianRing S₂] [IsAdicComplete (maximalIdeal S₂) S₂]
    [Finite (ResidueField S₂)] {I₂ : ℕ → Ideal S₂} {T₂ : Patch.System V₂ κ I₂}
    {B₂ E₂ : ℕ → Type u} [∀ n, CommRing (B₂ n)] {K₂ : Type u} [Field K₂]
    {z₂ : D.Even → V₂} {a₂ : V₂ →+* Space N X}
    {l₂ : O →+* V₂} {p₂ : ι × ι → V₂} {w₂ : X.WeightIndex → V₂}
    {b₂ : N.J → Fin (Fintype.card ι) → V₂}

variable [Nonempty ι]

omit [Nonempty ι] in
theorem separable_at (hd : W.disc ∉ RingHom.ker u₁) (k : N.J) :
    Discriminant.value (W.evalRep u₁ (D.atFrob k)) ≠ 0 := by
  change u₁ W.disc ≠ 0 at hd
  rw [disc,_root_.map_prod] at hd
  have hz := (Finset.prod_ne_zero_iff.mp hd k (Finset.mem_univ _))
  rw [Discriminant.base_change] at hz
  exact hz

def markValue (W : D.Projection V) (k : N.J) (l : Fin (Fintype.card ι)) : Space N X :=
  W.incl ((D.M.raw.f k).coeff l.val)

theorem marked_on_support [IsAlgClosed D₁]
    (J₂ : Patch.System.AtTrace T₂ z₂ (u₁.comp a₂) (W.evalRep u₁))
    (hd : W.disc ∉ RingHom.ker u₁)
    (hk : ∀ g : D.Even, g.val ∈ limit N.run.seq.kernels → W.evalRep u₁ g = 1)
    (hb : ∀ k l, a₂ (b₂ k l) = W.markValue k l)
    (hm : ∀ k, T₂.Mixed z₂ (D.atFrob k) (D.atInertia k) (b₂ k)) (k : N.J) :
    W.evalRep u₁ (D.atInertia k) =
      1 + aeval (W.evalRep u₁ (D.atFrob k)) (D.M.raw.marks (u₁.comp W.incl) k) := by
  apply J₂.poly (hm k) (commute_aux hk k) (separable_at hd k) (D.M.raw.mark_degree _ _)
  intro l
  rw [RingHom.comp_apply,hb,Raw.marks,coeff_map]
  rfl

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.AmbientTrace
section



/-! # On-support trace tests for the actual marked group and the distinguished frame -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {F : FixedBase d p} {f : GK K →* F.Γ}
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {z : J → Frobenius K} {H₀ : Subgroup F.Γ}
variable {R : Type u} [Field R] {ν : Z →* Rˣ}

open Pattern IsLocalRing

variable [Fintype ι] [DecidableEq ι] {L : Catalogue S T}
    {ρ : GK K →* Point d ν}
variable [NumberField K] [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {s : ι → ℤ}

open Ordinary Matrix TameGeometry Series Curves
variable {N : Marking L p ρ C hS A} {b a : ℕ}
open Catalogue Catalogue.FullSpace Flags Geometry Conormal
variable {O Λ : Type u} [CommRing O] [IsLocalRing O] [CommRing Λ] [IsLocalRing Λ]
    [IsNoetherianRing Λ] [Finite (ResidueField Λ)] [IsAdicComplete (maximalIdeal Λ) Λ]
    {π : O} {X : FullSpace L p b ι O} {V : X.ProductAt π} {I₀ : Ideal V.R}
    {m δ gap : ℕ} {U : X.Mixed V I₀ m} {B : Family.Bases X.F U.old.S} {c : Choice}
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {Y : Entries U Q}
    {μ : Z →* (ChartRing U)ˣ} {ω : Z →* Λˣ}

variable {G : T → Chart ι (ResidueField O)} {χ : Z →* Oˣ}
namespace Marking
variable {i : T} {t : N.words.B.U →* Point e ω} {W₀ : T → Point e ω} {g₀ : N.J → Polynomial Λ}
    {r : Reps L ι Λ} {a₀ : U.old.S →+* Λ} {z₀ : X.Coord → Λ}
    {f₀ : ChartRing U →+* Λ}
open Presentation

variable {j : ResidueField R →+* ResidueField O} {u₀ : N.coords → O}

variable [IsNoetherianRing (MvPowerSeries N.coords O)]

namespace Ambient
variable {D : N.Ambient e χ j i}
    {q : MvPowerSeries N.coords O →+* Λ}

variable {W : D.Projection V} {S₀ : X.Directions} {D₁ : Type u} [Field D₁]
    {u₁ : Space N X →+* D₁} {P₀ : Ideal (Space N X)}
open Incidence
set_option maxHeartbeats 1500000

namespace Projection
open Filter Polynomial
variable {S₂ V₂ κ : Type u} [CommRing S₂] [CommRing V₂] [Algebra S₂ V₂]
    [Fintype κ] [DecidableEq κ]
    [IsLocalRing S₂] [IsNoetherianRing S₂] [IsAdicComplete (maximalIdeal S₂) S₂]
    [Finite (ResidueField S₂)] {I₂ : ℕ → Ideal S₂} {T₂ : Patch.System V₂ κ I₂}
    {B₂ E₂ : ℕ → Type u} [∀ n, CommRing (B₂ n)] {K₂ : Type u} [Field K₂]
    {z₂ : D.Even → V₂} {a₂ : V₂ →+* Space N X}
    {l₂ : O →+* V₂} {p₂ : ι × ι → V₂} {w₂ : X.WeightIndex → V₂}
    {b₂ : N.J → Fin (Fintype.card ι) → V₂}


theorem on_support [Fintype (Polar.Cells Q)] (hf : ∀ i j, Q i j)
    (hz : ∀ g, a₂ (z₂ g) = (W.rep g).trace) (hs : W.spanning (RingHom.ker u₁))
    (hp : T₂.support a₂ ≤ RingHom.ker u₁) :
    Patch.System.AtTrace T₂ z₂ (u₁.comp a₂) (W.evalRep u₁) :=
  Patch.System.on_support _ _ hz (spans hf hs) hp

def frameValue (W : D.Projection V) (v : ι × ι) : Space N X :=
  W.incl ((D.M.raw.Y i).mat.val v.1 v.2) - (1 : Matrix ι ι (Space N X)) v.1 v.2

theorem anchored (J₂ : Patch.System.AtTrace T₂ z₂ (u₁.comp a₂) (W.evalRep u₁))
    (hp : ∀ x, a₂ (p₂ x) = W.frameValue x) (ht : ∀ x, T₂.op (p₂ x) = 0) :
    (W.frame u₁ i).val = 1 := by
  ext y t
  have hh := RingHom.mem_ker.mp (J₂.ker (RingHom.mem_ker.mpr (ht (y,t))))
  rw [RingHom.comp_apply,hp,frameValue,_root_.map_sub,sub_eq_zero] at hh
  simpa only [Matrix.one_apply,apply_ite u₁,_root_.map_one,_root_.map_zero]
    using hh

variable [Nonempty ι] {d₂ : ℕ → ℕ}

theorem kills (J₂ : Patch.System.AtTrace T₂ z₂ (u₁.comp a₂) (W.evalRep u₁))
    (RB : Patch.RestrictedBurnside.{u}) (h : Diagonal N.run.seq.kernels d₂)
    (H₂ : T₂.Family z₂ ι B₂ E₂ K₂) (hl : ∀ n, IsLocallyConstant (T₂.act n ∘ z₂))
    (he : ∀ᶠ n in atTop, ∀ l, ∀ x : D.Even, x.val ∈ N.run.seq.kernels (d₂ n) →
      H₂.r n l x = 1) :
    ∀ g : D.Even, g.val ∈ limit N.run.seq.kernels → W.evalRep u₁ g = 1 := by
  have hd : IsLocallyConstant (Point.sign.comp D.M.raw.t) :=
    (D.M.raw.adic 0).comp (fun y ↦ e.δ y.tag)
  exact J₂.limit_kernel RB D.M.dense hd h H₂ hl he

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.SupportInput
section





/-! # Finite level conditions for incidence on the comparison open -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {F : FixedBase d p} {f : GK K →* F.Γ}
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {z : J → Frobenius K} {H₀ : Subgroup F.Γ}
variable {R : Type u} [Field R] {ν : Z →* Rˣ}

open Pattern IsLocalRing

variable [Fintype ι] [DecidableEq ι] {L : Catalogue S T}
    {ρ : GK K →* Point d ν}
variable [NumberField K] [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {s : ι → ℤ}

open Ordinary Matrix TameGeometry Series Curves
variable {N : Marking L p ρ C hS A} {b a : ℕ}
open Catalogue Catalogue.FullSpace Flags Geometry Conormal
variable {O Λ : Type u} [CommRing O] [IsLocalRing O] [CommRing Λ] [IsLocalRing Λ]
    [IsNoetherianRing Λ] [Finite (ResidueField Λ)] [IsAdicComplete (maximalIdeal Λ) Λ]
    {π : O} {X : FullSpace L p b ι O} {V : X.ProductAt π} {I₀ : Ideal V.R}
    {m δ gap : ℕ} {U : X.Mixed V I₀ m} {B : Family.Bases X.F U.old.S} {c : Choice}
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {Y : Entries U Q}
    {μ : Z →* (ChartRing U)ˣ} {ω : Z →* Λˣ}

variable {G : T → Chart ι (ResidueField O)} {χ : Z →* Oˣ}
namespace Marking
variable {i : T} {t : N.words.B.U →* Point e ω} {W₀ : T → Point e ω} {g₀ : N.J → Polynomial Λ}
    {r : Reps L ι Λ} {a₀ : U.old.S →+* Λ} {z₀ : X.Coord → Λ}
    {f₀ : ChartRing U →+* Λ}
open Presentation

variable {j : ResidueField R →+* ResidueField O} {u₀ : N.coords → O}

variable [IsNoetherianRing (MvPowerSeries N.coords O)]

namespace Ambient
variable {D : N.Ambient e χ j i}
    {q : MvPowerSeries N.coords O →+* Λ}

variable {W : D.Projection V} {S₀ : X.Directions} {D₁ : Type u} [Field D₁]
    {u₁ : Space N X →+* D₁} {P₀ : Ideal (Space N X)}
open Incidence
set_option maxHeartbeats 1500000

namespace Projection
open Filter Polynomial
variable {S₂ V₂ κ : Type u} [CommRing S₂] [CommRing V₂] [Algebra S₂ V₂]
    [Fintype κ] [DecidableEq κ]
    [IsLocalRing S₂] [IsNoetherianRing S₂] [IsAdicComplete (maximalIdeal S₂) S₂]
    [Finite (ResidueField S₂)] {I₂ : ℕ → Ideal S₂} {T₂ : Patch.System V₂ κ I₂}
    {B₂ E₂ : ℕ → Type u} [∀ n, CommRing (B₂ n)] {K₂ : Type u} [Field K₂]
    {z₂ : D.Even → V₂} {a₂ : V₂ →+* Space N X}
    {l₂ : O →+* V₂} {p₂ : ι × ι → V₂} {w₂ : X.WeightIndex → V₂}
    {b₂ : N.J → Fin (Fintype.card ι) → V₂}

variable {d₂ : ℕ → ℕ}


structure Coordinates (W : D.Projection V) (a₂ : V₂ →+* Space N X) (l₂ : O →+* V₂)
    (p₂ : ι × ι → V₂) (z₂ : D.Even → V₂) (w₂ : X.WeightIndex → V₂)
    (b₂ : N.J → Fin (Fintype.card ι) → V₂) : Prop where
  trace : ∀ g, a₂ (z₂ g) = (W.rep g).trace
  coeff : a₂.comp l₂ = W.base
  frame : ∀ x, a₂ (p₂ x) = W.frameValue x
  weight : ∀ x, a₂ (w₂ x) = W.weight x
  mark : ∀ k l, a₂ (b₂ k l) = W.markValue k l

structure FiniteLevels (S₀ : X.Directions) (c : Choice) (d₂ : ℕ → ℕ)
    (H₂ : T₂.Family z₂ ι B₂ E₂ K₂) (l₂ : O →+* V₂)
    (p₂ : ι × ι → V₂) (w₂ : X.WeightIndex → V₂)
    (b₂ : N.J → Fin (Fintype.card ι) → V₂) where
  lc : ∀ n, IsLocallyConstant (T₂.act n ∘ z₂)
  kill : ∀ᶠ n in atTop, ∀ l, ∀ x : D.Even, x.val ∈ N.run.seq.kernels (d₂ n) →
    H₂.r n l x = 1
  zero : ∀ n x, T₂.act n (p₂ x) = 0
  base : ∀ n, O →+* B₂ n
  scalar : ∀ᶠ n in atTop, (T₂.act n).comp l₂ = (H₂.β n).comp (base n)
  typed : AtType X D H₂ base c
  v : ∀ n, X.WeightIndex → B₂ n
  weight : ∀ᶠ n in atTop, ∀ x, T₂.act n (w₂ x) = H₂.β n (v n x)
  ord : ∀ᶠ n in atTop, ∀ l, ∃ U,
    FlaggedPoint S₀ (fun k ↦ H₂.r n l ∘ D.atOld k) (H₂.q n l ∘ v n) U
  mixed : ∀ k, T₂.Mixed z₂ (D.atFrob k) (D.atInertia k) (b₂ k)

variable {H₂ : T₂.Family z₂ ι B₂ E₂ K₂}

theorem FiniteLevels.anchor (Y : FiniteLevels S₀ c d₂ H₂ l₂ p₂ w₂ b₂) (x : ι × ι) :
    T₂.op (p₂ x) = 0 := by
  rw [← _root_.map_zero T₂.op]
  apply T₂.transfer_eq
  exact Eventually.of_forall fun n ↦ (Y.zero _ _).trans (_root_.map_zero _).symm

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end
