import BUFM.SeedFlags
import CoreBatch00374
import BUFM.RestrictGlobal
import CoreBatch00261
import CoreBatch00105
import CoreBatch00325
import CoreBatch00107
import BUFM.EnteringBlocks


-- BUFM.RecordedPoint
section




/-! # A global and local point together with its image in the full matrix space -/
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
variable {O Λ : Type u} [CommRing O] [IsLocalRing O] [CommRing Λ]
    {π : O} {X : FullSpace L p b ι O} {V : X.ProductAt π} {I₀ : Ideal V.R}
    {m δ gap : ℕ} {U : X.Mixed V I₀ m} {B : Family.Bases X.F U.old.S} {c : Choice}
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {Y : Entries U Q}
    {μ : Z →* (ChartRing U)ˣ} {ω : Z →* Λˣ}

variable {G : T → Chart ι (ResidueField O)} {χ : Z →* Oˣ}
namespace Marking
variable {i : T}
    {r : Reps L ι Λ} {a₀ : U.old.S →+* Λ} {z₀ : X.Coord → Λ}
    {f₀ : ChartRing U →+* Λ}
open Presentation

variable {j : ResidueField R →+* ResidueField O} {u₀ : N.coords → O}

variable [IsNoetherianRing (MvPowerSeries N.coords O)]

    {P₀ : ι → ι → Prop} {e₀ : Symmetry P₀ Z} {l : O →+* Λ}
    {B₀ : X.Frames Λ}
namespace Ambient
variable {D : N.Ambient e χ j i} {S₀ : X.Directions} {W : D.Projection V}
local notation "𝔸" => MvPowerSeries N.coords Λ
local notation "j₀" => MvPowerSeries.C N.coords Λ

namespace Projection
open Incidence

open BasisSpace
variable {u : Space N X →+* Λ} {Γ : Type u} [CommRing Γ] {v₀ : Space N X →+* Γ}
    {B₁ : X.Frames Γ}

open FlagFamily FlagFamily.Display
variable {w₁ : Ideal (Space N X)}

variable [IsNoetherianRing Λ] [IsLocalRing Λ]
    {t : N.words.B.U →* Point e₀ ω} {W₀ : T → Point e₀ ω} {g₀ : N.J → Polynomial Λ}


structure Recorded (W : D.Projection V) (S₀ : X.Directions) (u : Space N X →+* Λ)
    (t : N.words.B.U →* Point e₀ ω) (W₀ : T → Point e₀ ω) (g₀ : N.J → Polynomial Λ)
    (r : Reps L ι Λ) (B₀ : X.Frames Λ) : Prop where
  equations : Global N.words.m N.run.seq.kernels i t W₀ g₀
  near : N.Near χ D.M.c (u.comp W.base) t W₀ g₀
  local_rep : N.fitted t W₀ r
  special : X.OrdinaryBasis r B₀
  old : (u.comp W.base) π = 0 → ∀ k : X.s, r k (X.away k).τ = 1
  recorded : ∀ s, record N.words.B.w t W₀ g₀ s = (u.comp W.incl) (translated D.M.c s)
  weights : FullSpace.prescribed S₀ r B₀ = u ∘ W.weight

theorem Recorded.on_special (z : W.Recorded S₀ u t W₀ g₀ r B₀)
    (hu : (u.comp W.base) π = 0) : X.Special r B₀ :=
  z.special.specialize (z.old hu)

variable {P₁ : ι → ι → Prop} {e₁ : Symmetry P₁ Z}

theorem Recorded.cut (z : W.Recorded S₀ u t W₀ g₀ r B₀)
    (he : Refines e₁ e₀) (ha : ∀ i, Meets P₁ (t i)) (hb : ∀ i, Meets P₁ (W₀ i)) :
    ∃ (v : N.words.B.U →* Point e₁ ω) (B : T → Point e₁ ω), W.Recorded S₀ u v B g₀ r B₀ := by
  obtain ⟨v,B,hv,ht,hB⟩ := he.cut z.equations ha hb
  have hn := z.near
  have hl := z.local_rep
  have hc := z.recorded
  rw [← ht,← hB] at hn hl hc
  refine ⟨v,B,hv,⟨hn.1,hn.2.1,fun s ↦ ?_⟩,?_,z.special,z.old,fun s ↦ ?_,z.weights⟩
  · rw [← he.record_extend]
    exact hn.2.2 s
  · intro k x
    have h := hl k x
    rw [Sequence.inFrame,Function.comp_apply,MonoidHom.comp_apply,← map_inv,← map_mul,← map_mul] at h
    exact h
  rw [← he.record_extend]
  exact hc s

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.ReadSupported
section



/-! # Reading the global point and its local restrictions with the smaller support -/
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
variable {O Λ : Type u} [CommRing O] [IsLocalRing O] [CommRing Λ]
    {π : O} {X : FullSpace L p b ι O} {V : X.ProductAt π} {I₀ : Ideal V.R}
    {m δ gap : ℕ} {U : X.Mixed V I₀ m} {B : Family.Bases X.F U.old.S} {c : Choice}
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {Y : Entries U Q}
    {μ : Z →* (ChartRing U)ˣ} {ω : Z →* Λˣ}

variable {G : T → Chart ι (ResidueField O)} {χ : Z →* Oˣ}
namespace Marking
variable {i : T}
    {r : Reps L ι Λ} {a₀ : U.old.S →+* Λ} {z₀ : X.Coord → Λ}
    {f₀ : ChartRing U →+* Λ}
open Presentation

variable {j : ResidueField R →+* ResidueField O} {u₀ : N.coords → O}

variable [IsNoetherianRing (MvPowerSeries N.coords O)]

    {P₀ : ι → ι → Prop} {e₀ : Symmetry P₀ Z} {l : O →+* Λ}
    {B₀ : X.Frames Λ}
namespace Ambient
variable {D : N.Ambient e χ j i} {S₀ : X.Directions} {W : D.Projection V}
local notation "𝔸" => MvPowerSeries N.coords Λ
local notation "j₀" => MvPowerSeries.C N.coords Λ

namespace Projection
open Incidence

open BasisSpace
variable {u : Space N X →+* Λ} {Γ : Type u} [CommRing Γ] {v₀ : Space N X →+* Γ}
    {B₁ : X.Frames Γ}

open FlagFamily FlagFamily.Display
variable {w₁ : Ideal (Space N X)}

variable [IsNoetherianRing Λ] [IsLocalRing Λ]
    {t : N.words.B.U →* Point e₀ ω} {W₀ : T → Point e₀ ω} {g₀ : N.J → Polynomial Λ}

variable [Finite (ResidueField Λ)] [Finite Z]


variable {P₁ : ι → ι → Prop} {e₁ : Symmetry P₁ Z}

omit [Finite Z] [IsNoetherianRing Λ] [IsLocalRing Λ] [Finite (ResidueField Λ)] in
theorem first_test (h : BasisSpace.Over (W.family S₀) W.old V.first.val u B₀) :
    W.ideal true ≤ RingHom.ker u ∧ W.point S₀ u B₀ ∧ (u.comp W.base) π = 0 ∧
    ∀ k : X.s, (u.comp W.incl).mapMatrix (D.M.framedAt k (X.away k).τ).mat.val = 1 := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨hi,hh,hb⟩ := lies.mp ha
  have h₁ : V.first.val ≤ RingHom.ker (u.comp W.old) := by
    rw [← hh]
    intro x hx
    rw [RingHom.mem_ker,RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem.mpr hx,map_zero]
  obtain ⟨hτ,hπ⟩ := (V.at_first _).mp h₁
  refine ⟨hi,hb,?_,fun k ↦ ?_⟩
  · rw [← W.origin]; exact hπ
  have h₂ := hτ k (Finset.mem_univ _)
  rw [Projection.old,← RingHom.comp_assoc,RingHom.comp_assoc,← value_map,W.entries] at h₂
  exact h₂

set_option maxHeartbeats 1700000 in
theorem Supported.read (s : W.Supported P₀ u B₀)
    (he : Refines e₁ e) (hl : ∀ i j, P₀ i j → P₁ i j) (hfull : ∀ i j, Q i j)
    (h : BasisSpace.Over (W.family S₀) W.old V.first.val u B₀)
    (hc : ∀ z, (u.comp W.base) (χ z).val = (ω z).val) :
    ∃ (t₀ : N.words.B.U →* Point e₁ ω) (Y₁ : T → Point e₁ ω), ∃ g r,
      W.Recorded S₀ u t₀ Y₁ g r B₀ ∧ ∀ k x, On P₀ (r k x).val := by
  obtain ⟨hi,hb,_,hτ⟩ := first_test h
  have hh := (W.equation _ _).mp hi
  have hq (z) : (u.comp W.incl) (Polar.induced (MvPowerSeries.C N.coords O) χ z).val =
      (ω z).val := hc z
  let t' := D.M.raw.repr _ hq
  let Z' := D.M.raw.frames _ hq
  obtain ⟨v,hv,hf⟩ := D.matrices _ hq hh
  have h₀ (k x) : (u.comp W.incl).mapMatrix (D.M.framedAt k x).mat.val = (v k x).val := by
    rw [← hf]
    unfold Sequence.inFrame
    rw [← D.M.map_framed]
    rfl
  obtain ⟨hp,hw⟩ := (flag_iff (W.p_entry hf) hv).mp hb
  have hm : W.Recorded S₀ u t' Z' (D.M.raw.marks (u.comp W.incl)) v B₀ := by
    refine ⟨D.solution _ hq hh,D.near _ hq hh,hf,⟨hv,hp⟩,fun _ k ↦ ?_,fun x ↦ ?_,hw⟩
    · exact Units.ext ((h₀ _ _).symm.trans (hτ k))
    rw [D.M.full_coordinates hfull x]
    exact record_map _ _ _ _ _ hq _
  have ha (x) : Meets P₁ (t' x) := fun i j h₀' ↦ hl _ _ (of_not_not fun hn ↦
    h₀' (s.words x i j hn))
  have hy (k) : Meets P₁ (Z' k) := by
    intro i j h'
    rw [hm.equations.tag,map_one,Equiv.Perm.one_apply]
    exact hl _ _ (of_not_not fun hn ↦ h' (s.frames k i j hn))
  obtain ⟨t₀,Y₁,h₁⟩ := hm.cut he ha hy
  exact ⟨t₀,Y₁,_,v,h₁,fun k x ↦ (h₀ k x) ▸ s.locals k x⟩

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.TestResidue
section



/-! # Coefficients and residual bases of the integral test point -/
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
variable {O Λ : Type u} [CommRing O] [IsLocalRing O] [CommRing Λ]
    {π : O} {X : FullSpace L p b ι O} {V : X.ProductAt π} {I₀ : Ideal V.R}
    {m δ gap : ℕ} {U : X.Mixed V I₀ m} {B : Family.Bases X.F U.old.S} {c : Choice}
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {Y : Entries U Q}
    {μ : Z →* (ChartRing U)ˣ} {ω : Z →* Λˣ}

variable {G : T → Chart ι (ResidueField O)} {χ : Z →* Oˣ}
namespace Marking
variable {i : T}
    {r : Reps L ι Λ} {a₀ : U.old.S →+* Λ} {z₀ : X.Coord → Λ}
    {f₀ : ChartRing U →+* Λ}
open Presentation

variable {j : ResidueField R →+* ResidueField O} {u₀ : N.coords → O}

variable [IsNoetherianRing (MvPowerSeries N.coords O)]

    {P₀ : ι → ι → Prop} {e₀ : Symmetry P₀ Z} {l : O →+* Λ}
    {B₀ : X.Frames Λ}
namespace Ambient
variable {D : N.Ambient e χ j i} {S₀ : X.Directions} {W : D.Projection V}
local notation "𝔸" => MvPowerSeries N.coords Λ
local notation "j₀" => MvPowerSeries.C N.coords Λ

namespace Projection
open Incidence

open BasisSpace
variable {u : Space N X →+* Λ} {Γ : Type u} [CommRing Γ] {v₀ : Space N X →+* Γ}
    {B₁ : X.Frames Γ}

open FlagFamily FlagFamily.Display
variable {w₁ : Ideal (Space N X)}

variable {P₁ : ι → ι → Prop} {e₁ : Symmetry P₁ Z}
    [Fintype J] [DecidableEq J] {D₁ : X.Division P₁ J}
    (Z₁ : W.TestPoint S₀ P₀ w₁ G)
namespace TestPoint


theorem through_residue (hπ : maximalIdeal O = Ideal.span {π}) :
    ∃ a : ResidueField O →+* Z₁.B, a.comp (residue O) = Z₁.map.comp W.base := by
  have he := (first_test Z₁.flags).2.2.1
  have hk : maximalIdeal O ≤ RingHom.ker (Z₁.map.comp W.base) := by
    rw [hπ,Ideal.span_singleton_le_iff_mem,RingHom.mem_ker,he]
  exact ⟨Ideal.Quotient.lift _ _ (fun _ hx ↦ RingHom.mem_ker.mp (hk hx)),rfl⟩

variable {a : ResidueField O →+* Z₁.B}
theorem residual (ha : a.comp (residue O) = Z₁.map.comp W.base) :
    Incidence.change (residue Z₁.B) Z₁.frames =
      Incidence.change ((residue Z₁.B).comp a) (fun k : X.t ↦ (G k).U) := by
  funext k
  obtain ⟨U,hU,hb⟩ := Z₁.target k
  change GeneralLinearGroup.map (residue Z₁.B) _ = GeneralLinearGroup.map _ (G k).U
  rw [hb,← ha,← hU]
  rfl

theorem basis (ha : a.comp (residue O) = Z₁.map.comp W.base) (k : X.t) :
    On P₀ (G k).U.val := by
  have hh := congrFun (Z₁.residual ha) k
  intro i j hn
  apply ((residue Z₁.B).comp a).injective
  rw [map_zero]
  exact (congrArg (fun X : GL ι (ResidueField Z₁.B) ↦ X.val i j) hh.symm).trans
    ((congrArg (residue Z₁.B) (Z₁.support.bases k i j hn)).trans (map_zero _))

end TestPoint
end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.TestBlocks
section


/-! # The ordinary data of a completed point satisfy the triangular block conditions -/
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
variable {O Λ : Type u} [CommRing O] [IsLocalRing O] [CommRing Λ]
    {π : O} {X : FullSpace L p b ι O} {V : X.ProductAt π} {I₀ : Ideal V.R}
    {m δ gap : ℕ} {U : X.Mixed V I₀ m} {B : Family.Bases X.F U.old.S} {c : Choice}
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {Y : Entries U Q}
    {μ : Z →* (ChartRing U)ˣ} {ω : Z →* Λˣ}

variable {G : T → Chart ι (ResidueField O)} {χ : Z →* Oˣ}
namespace Marking
variable {i : T}
    {r : Reps L ι Λ} {a₀ : U.old.S →+* Λ} {z₀ : X.Coord → Λ}
    {f₀ : ChartRing U →+* Λ}
open Presentation

variable {j : ResidueField R →+* ResidueField O} {u₀ : N.coords → O}

variable [IsNoetherianRing (MvPowerSeries N.coords O)]

    {P₀ : ι → ι → Prop} {e₀ : Symmetry P₀ Z} {l : O →+* Λ}
    {B₀ : X.Frames Λ}
namespace Ambient
variable {D : N.Ambient e χ j i} {S₀ : X.Directions} {W : D.Projection V}
local notation "𝔸" => MvPowerSeries N.coords Λ
local notation "j₀" => MvPowerSeries.C N.coords Λ

namespace Projection
open Incidence

open BasisSpace
variable {u : Space N X →+* Λ} {Γ : Type u} [CommRing Γ] {v₀ : Space N X →+* Γ}
    {B₁ : X.Frames Γ}

open FlagFamily FlagFamily.Display
variable {w₁ : Ideal (Space N X)}

variable {P₁ : ι → ι → Prop} {e₁ : Symmetry P₁ Z}
    [Fintype J] [DecidableEq J] {D₁ : X.Division P₁ J}
    (Z₁ : W.TestPoint S₀ P₀ w₁ G)
namespace TestPoint

variable {a : ResidueField O →+* Z₁.B}


instance noetherian : IsNoetherianRing Z₁.B := Z₁.coeff.noetherian
instance complete : IsAdicComplete (maximalIdeal Z₁.B) Z₁.B := Z₁.coeff.complete
instance finite : Finite (ResidueField Z₁.B) := Z₁.coeff.residue

omit [Fintype J] [DecidableEq J] in
theorem enters (ha : a.comp (residue O) = Z₁.map.comp W.base)
    (hl : ∀ i j, P₀ i j → P₁ i j) (hm : ∀ k : X.t, k ∈ D₁.mov)
    (hk : ∀ (k : D₁.mov) i j, P₀ i j → D₁.label k i = D₁.label k j)
    {v : Reps L ι Z₁.B} (h : X.Special v Z₁.frames)
    (hv : ∀ k x, On P₀ (v k x).val) :
    D₁.Input (fun k : X.t ↦ (G k).U) a v Z₁.frames := by
  refine ⟨fun k i j hn ↦ Z₁.basis ha _ i j (fun hp ↦ hn (hl i j hp)),
    h,Z₁.residual ha,fun k i j hn ↦ Z₁.support.bases _ i j (fun hp ↦ hn (hl i j hp)),
    fun k hh ↦ (hh (hm k)).elim,?_,
    fun k i j hn ↦ hv k (X.away k).σ i j (fun hp ↦ hn (hl i j hp))⟩
  intro k x
  have ho := SumBlocks.order (D₁.label k)
  have hu : On (SumBlocks.same (D₁.label k)) (Z₁.frames k.val).val :=
    fun i j hn ↦ Z₁.support.bases k.val i j (fun hp ↦ hn (hk k i j hp))
  have hr : On (SumBlocks.same (D₁.label k)) (v k.val x).val :=
    fun i j hn ↦ hv k.val x i j (fun hp ↦ hn (hk k i j hp))
  rw [transport_apply,inv_inv,Units.val_mul,Units.val_mul]
  exact multiply ho (multiply ho (Pattern.inverse ho hu (Z₁.frames k.val).val_inv) hr) hu

end TestPoint
end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.RecordedImage
section




/-! # The map from a smaller chart recovers the full point, including its weights -/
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
    {Q : ι → ι → Prop} {e : Symmetry Q Z} 
    {μ : Z →* (ChartRing U)ˣ} {ω : Z →* Λˣ}

variable {G : T → Chart ι (ResidueField O)} {χ : Z →* Oˣ}
namespace Marking
variable {i : T} {t : N.words.B.U →* Point e ω} {W₀ : T → Point e ω} {g₀ : N.J → Polynomial Λ}
    {r : Reps L ι Λ} {a₀ : U.old.S →+* Λ} {z₀ : X.Coord → Λ}
    {f₀ : ChartRing U →+* Λ}
open Presentation

variable {j : ResidueField R →+* ResidueField O} {u₀ : N.coords → O}

variable [IsNoetherianRing (MvPowerSeries N.coords O)]
    [IsNoetherianRing (MvPowerSeries N.coords Λ)]
    {P₀ : ι → ι → Prop} {e₀ : Symmetry P₀ Z} {l : O →+* Λ}
    {M : Presentation N.words.B.w e₀ ω N.run.seq.kernels N.words.m i}
    {B₀ : X.Frames Λ}

variable {Y : ∀ i, LocalDatum (L.oldGroup i) P₀ Λ}
    {E : N.Compatible (LocalDatum.old Y e₀ ω)}

variable {Δ : Type u} [CommRing Δ] [IsNoetherianRing Δ] [IsLocalRing Δ]
    [Finite (ResidueField Δ)] [IsAdicComplete (maximalIdeal Δ) Δ]
    {ψ : Z →* Δˣ} {t₁ : N.words.B.U →* Point e₀ ψ} {W₁ : T → Point e₀ ψ}
    {g₁ : N.J → Polynomial Δ} {f : Λ →+* Δ} {a₁ : O →+* Δ}
    {v₁ : Reps L ι Δ}
namespace Ambient
variable {D : N.Ambient e χ j i} {S₀ : X.Directions} {W : D.Projection V}
local notation "𝔸" => MvPowerSeries N.coords Λ
local notation "j₀" => MvPowerSeries.C N.coords Λ

namespace Projection
open Incidence

variable {u : Space N X →+* Δ} {B₁ : X.Frames Δ} {q : MvPowerSeries N.coords Λ →+* Δ}


omit [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [Finite (ResidueField Λ)] in
set_option maxHeartbeats 1750000 in
theorem Recorded.image (z : W.Recorded S₀ u t₁ W₁ g₁ v₁ B₁)
    (F : W.Subchart S₀ M l r B₀) (hf : f.comp l = u.comp W.base)
    (h₁ : Incidence.change f B₀ = B₁)
    (h₂ : ∀ k, (GeneralLinearGroup.map f).comp (r k) = v₁ k)
    (hq : M.Evaluates f t₁ W₁ g₁ q) : q.comp F.pull = u := by
  refine F.coordinates hq.2.1 ?_ (fun s ↦ (hq.2.2 s).trans (z.recorded s)) ?_
  · rw [hq.1,hf]
  intro w
  change (q.comp j₀) _ = (u ∘ W.weight) w
  rw [hq.1,← z.weights,← h₁,FullSpace.prescribed_at]
  dsimp only [FullSpace.prescribed]
  rw [transport_apply,inv_inv,Units.val_mul,Units.val_mul,← h₂]
  rfl

omit [IsAdicComplete (maximalIdeal Λ) Λ] [Finite (ResidueField Λ)] in
set_option maxHeartbeats 1550000 in
theorem Recorded.chart (z : W.Recorded S₀ u t₁ W₁ g₁ v₁ B₁)
    (F : W.Subchart S₀ M l (fun i ↦ (Y i).rep) B₀)
    (he : E.Over l j)
    (hm : M.AtResidual (LocalDatum.old Y e₀ ω).values (E.bar.comp N.run.v))
    (h₀ : ∀ s, residue Λ (M.c s) = seed N.words.B.w (E.bar.comp N.run.v) s)
    (hf : f.comp l = u.comp W.base) (h₁ : Incidence.change f B₀ = B₁)
    (h₂ : ∀ k, (GeneralLinearGroup.map f).comp (Y k).rep = v₁ k) :
    ∃ q : 𝔸 →+* Δ, M.ideal ≤ RingHom.ker q ∧ q.comp F.pull = u := by
  obtain ⟨q,hq⟩ := he.evaluate D.centers hm h₀ z.equations z.near F.scalars z.local_rep hf h₂
  exact ⟨q,hq.2.1,z.image F hf h₁ h₂ hq⟩

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- Positive.SliceTestBlocks
section



/-! # The ordinary data of a completed point satisfy the triangular block conditions -/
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
variable {O Λ : Type u} [CommRing O] [IsLocalRing O] [CommRing Λ]
    {π : O} {X : FullSpace L p b ι O} {V : X.ProductAt π} {I₀ : Ideal V.R}
    {m δ gap : ℕ} {U : X.Mixed V I₀ m} {B : Family.Bases X.F U.old.S} {c : Choice}
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {Y : Entries U Q}
    {μ : Z →* (ChartRing U)ˣ} {ω : Z →* Λˣ}

variable {G : T → Chart ι (ResidueField O)} {χ : Z →* Oˣ}
namespace Marking
variable {i : T}
    {r : Reps L ι Λ} {a₀ : U.old.S →+* Λ} {z₀ : X.Coord → Λ}
    {f₀ : ChartRing U →+* Λ}
open Presentation

variable {j : ResidueField R →+* ResidueField O} {u₀ : N.coords → O}

variable [IsNoetherianRing (MvPowerSeries N.coords O)]

    {P₀ : ι → ι → Prop} {e₀ : Symmetry P₀ Z} {l : O →+* Λ}
    {B₀ : X.Frames Λ}
namespace Ambient
variable {D : N.Ambient e χ j i} {S₀ : X.Directions} {W : D.Projection V}

namespace Projection
open Incidence

open BasisSpace
variable {u : Space N X →+* Λ} {Γ : Type u} [CommRing Γ] {v₀ : Space N X →+* Γ}
    {B₁ : X.Frames Γ}

open FlagFamily FlagFamily.Display
variable {w₁ : Ideal (Space N X)}

variable {P₁ : ι → ι → Prop} {e₁ : Symmetry P₁ Z}
    {D₁ : X.Slice P₁}
    (Z₁ : W.TestPoint S₀ P₀ w₁ G)
namespace TestPoint

variable {a : ResidueField O →+* Z₁.B}


theorem sparse_enters (ha : a.comp (residue O) = Z₁.map.comp W.base)
    (hl : ∀ i j, P₀ i j → P₁ i j) (hm : ∀ k : X.t, k ∈ D₁.mov)
    {v : Reps L ι Z₁.B} (h : X.Special v Z₁.frames)
    (hv : ∀ k x, On P₀ (v k x).val) :
    D₁.Input (fun k : X.t ↦ (G k).U) a v Z₁.frames := by
  refine ⟨fun k i j hn ↦ Z₁.basis ha _ i j (fun hp ↦ hn (hl i j hp)),
    h,Z₁.residual ha,fun k i j hn ↦ Z₁.support.bases _ i j (fun hp ↦ hn (hl i j hp)),
    fun k hh ↦ (hh (hm k)).elim,?_,
    fun k i j hn ↦ hv k (X.away k).σ i j (fun hp ↦ hn (hl i j hp))⟩
  intro k x
  have ho := D₁.order
  have hu : On P₁ (Z₁.frames k.val).val :=
    fun i j hn ↦ Z₁.support.bases k.val i j (fun hp ↦ hn (hl i j hp))
  have hr : On P₁ (v k.val x).val :=
    fun i j hn ↦ hv k.val x i j (fun hp ↦ hn (hl i j hp))
  rw [transport_apply,inv_inv,Units.val_mul,Units.val_mul]
  exact multiply ho (multiply ho (Pattern.inverse ho hu (Z₁.frames k.val).val_inv) hr) hu

end TestPoint
end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- Positive.SliceTestOnTriangle
section



/-! # A specialization from the block diagonal chart factors sparse_through the triangular one -/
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
variable {O Λ : Type u} [CommRing O] [IsLocalRing O] [CommRing Λ]
    {π : O} {X : FullSpace L p b ι O} {V : X.ProductAt π} {I₀ : Ideal V.R}
    {m δ gap : ℕ} {U : X.Mixed V I₀ m} {B : Family.Bases X.F U.old.S} {c : Choice}
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {Y : Entries U Q}
    {μ : Z →* (ChartRing U)ˣ} {ω : Z →* Λˣ}

variable {G : T → Chart ι (ResidueField O)} {χ : Z →* Oˣ}
namespace Marking
variable {i : T}
    {r : Reps L ι Λ} {a₀ : U.old.S →+* Λ} {z₀ : X.Coord → Λ}
    {f₀ : ChartRing U →+* Λ}
open Presentation

variable {j : ResidueField R →+* ResidueField O} {u₀ : N.coords → O}

variable [IsNoetherianRing (MvPowerSeries N.coords O)]

    {P₀ : ι → ι → Prop} {e₀ : Symmetry P₀ Z} {l : O →+* Λ}
    {B₀ : X.Frames Λ}
namespace Ambient
variable {D : N.Ambient e χ j i} {S₀ : X.Directions} {W : D.Projection V}

namespace Projection
open Incidence

open BasisSpace
variable {u : Space N X →+* Λ} {Γ : Type u} [CommRing Γ] {v₀ : Space N X →+* Γ}
    {B₁ : X.Frames Γ}

open FlagFamily FlagFamily.Display
variable {w₁ : Ideal (Space N X)}

variable {P₁ : ι → ι → Prop} {e₁ : Symmetry P₁ Z}
    {D₁ : X.Slice P₁}
    (Z₁ : W.TestPoint S₀ P₀ w₁ G)
namespace TestPoint

variable {V₁ : D₁.Chart (ResidueField O) 0}
    {R₁ : Reps L ι (ResidueField O)} {Y₁ : Slice.Data V₁}
    [Finite Z] [Fintype (Polar.Cells P₁)]
    [IsNoetherianRing (D₁.Ring V₁)] [IsNoetherianRing (MvPowerSeries N.coords (D₁.Ring V₁))]
    {μ₁ : Z →* (D₁.Ring V₁)ˣ}
    {M₁ : Presentation N.words.B.w e₁ μ₁ N.run.seq.kernels N.words.m i}
    {E₁ : N.Compatible (LocalDatum.old Y₁ e₁ μ₁)}


include Z₁ in
set_option maxHeartbeats 2200000 in
theorem sparse_on_chart (hπ : maximalIdeal O = Ideal.span {π})
    (hl : ∀ i j, P₀ i j → P₁ i j) (hm : ∀ k : X.t, k ∈ D₁.mov)
    (B : Slice.Model V₁ (fun k : X.t ↦ (G k).U) R₁ Y₁)
    (F : W.Subchart S₀ M₁ ((D₁.base V₁).comp (residue O)) (Slice.repr Y₁) (Slice.frames V₁ (fun k : X.t ↦ (G k).U)))
    (he : E₁.Over ((D₁.base V₁).comp (residue O)) j)
    (hM : M₁.AtResidual (LocalDatum.old Y₁ e₁ μ₁).values (E₁.bar.comp N.run.v))
    (h₀ : ∀ s, residue _ (M₁.c s) = seed N.words.B.w (E₁.bar.comp N.run.v) s) :
    ∃ q : (MvPowerSeries N.coords (D₁.Ring V₁)) →+* Z₁.B, M₁.ideal ≤ RingHom.ker q ∧ q.comp F.pull = Z₁.map := by
  haveI := Z₁.coeff.prime
  obtain ⟨a,ha⟩ := Z₁.through_residue hπ
  obtain ⟨t',Y',g',v',z,hv⟩ := Z₁.support.read F.refines hl F.full Z₁.flags
    (ω := Polar.induced (Z₁.map.comp W.base) χ) (fun _ ↦ rfl)
  have hI := Z₁.sparse_enters ha hl hm (z.on_special (first_test Z₁.flags).2.2.1) hv
  obtain ⟨f,hf,hb,hh⟩ := B.realize hI (fun k he ↦ (he (hm k)).elim)
  have hu : f.comp ((D₁.base V₁).comp (residue O)) = Z₁.map.comp W.base := by
    rw [← RingHom.comp_assoc,hf,ha]
  exact z.chart F he hM h₀ hu hb hh

end TestPoint
end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- Positive.SliceTriangularCenter
section



/-! # Specialization of the unique component to the final triangular flags -/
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
variable {O Λ : Type u} [CommRing O] [IsLocalRing O] [CommRing Λ]
    {π : O} {X : FullSpace L p b ι O} {V : X.ProductAt π} {I₀ : Ideal V.R}
    {m δ gap : ℕ} {U : X.Mixed V I₀ m} {B : Family.Bases X.F U.old.S} {c : Choice}
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {Y : Entries U Q}
    {μ : Z →* (ChartRing U)ˣ} {ω : Z →* Λˣ}

variable {G : T → Chart ι (ResidueField O)} {χ : Z →* Oˣ}
namespace Marking
variable {i : T}
    {r : Reps L ι Λ} {a₀ : U.old.S →+* Λ} {z₀ : X.Coord → Λ}
    {f₀ : ChartRing U →+* Λ}
open Presentation

variable {j : ResidueField R →+* ResidueField O} {u₀ : N.coords → O}

variable [IsNoetherianRing (MvPowerSeries N.coords O)]

    {P₀ : ι → ι → Prop} {e₀ : Symmetry P₀ Z} {l : O →+* Λ}
    {B₀ : X.Frames Λ}
namespace Ambient
variable {D : N.Ambient e χ j i} {S₀ : X.Directions} {W : D.Projection V}

namespace Projection
open Incidence

open BasisSpace
variable {u : Space N X →+* Λ} {Γ : Type u} [CommRing Γ] {v₀ : Space N X →+* Γ}
    {B₁ : X.Frames Γ}

open FlagFamily FlagFamily.Display
variable {w₁ : Ideal (Space N X)}

variable {P₁ : ι → ι → Prop} {e₁ : Symmetry P₁ Z}
    {D₁ : X.Slice P₁}
    (Z₁ : W.TestPoint S₀ P₀ w₁ G)
namespace TestPoint

variable {V₁ : D₁.Chart (ResidueField O) 0}
    {R₁ : Reps L ι (ResidueField O)} {Y₁ : Slice.Data V₁}
    [Finite Z] [Fintype (Polar.Cells P₁)]
    [IsNoetherianRing (D₁.Ring V₁)] [IsNoetherianRing (MvPowerSeries N.coords (D₁.Ring V₁))]
    {μ₁ : Z →* (D₁.Ring V₁)ˣ}
    {M₁ : Presentation N.words.B.w e₁ μ₁ N.run.seq.kernels N.words.m i}
    {E₁ : N.Compatible (LocalDatum.old Y₁ e₁ μ₁)}

variable {G₁ : T → Flags.Chart ι (ResidueField O)}
    {I₁ : Ideal (MvPowerSeries N.coords (D₁.Ring V₁))}


omit [Finite Z] [IsNoetherianRing (D₁.Ring V₁)] in
set_option maxHeartbeats 2000000 in
theorem sparse_second_center (hO : Coefficient p O) (CA : CommutativeAlgebra.{u})
    (hm : ∀ k : X.t, k ∈ D₁.mov)
    (hv : D₁.supported (fun k : X.t ↦ (G₁ k).U))
    (B : Slice.Model V₁ (fun k : X.t ↦ (G k).U) R₁ Y₁)
    (F : W.Subchart S₀ M₁ ((D₁.base V₁).comp (residue O)) (Slice.repr Y₁) (Slice.frames V₁ (fun k : X.t ↦ (G k).U)))
    (hu : ∀ H ∈ M₁.ideal.minimalPrimes, H = I₁) : F.Centered I₁ G₁ := by
  haveI := hO.residue
  haveI := hO.prime
  haveI := field_complete (ResidueField O)
  haveI : Finite (ResidueField (ResidueField O)) := Finite.of_surjective _ residue_surjective
  obtain ⟨β,hβ,g,hg⟩ := B.residue_line CA (residue O) hm hv
  let f := β.comp (MvPowerSeries.constantCoeff N.coords (D₁.Ring V₁))
  have hf : f.comp (MvPowerSeries.C N.coords (D₁.Ring V₁)) = β :=
    RingHom.ext fun a ↦ by rw [RingHom.comp_apply,show f = _ from rfl,
      RingHom.comp_apply,MvPowerSeries.constantCoeff_C]
  have hi : M₁.ideal ≤ RingHom.ker f := by rw [finite_ker]; exact M₁.proper
  refine F.endpoint CA hO hi (b₁ := g) (B₁ := fun k : X.t ↦ (G₁ k).U)
    (by rw [hf]; exact hg) ?_ ?_
  · rw [hf,← RingHom.comp_assoc,hβ,RingHom.id_comp]
    intro k
    obtain ⟨Y,hY⟩ := lift_matrix (G₁ k).U
    exact ⟨Y,hY,congrArg (GeneralLinearGroup.map (residue (ResidueField O))) hY.symm⟩
  intro I hI h _
  obtain ⟨P,hP,hPI⟩ := Ideal.exists_minimalPrimes_le h
  exact hu P hP ▸ hPI

end TestPoint
end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.RecordedBlocks
section



/-! # Recovering the block restriction from the recorded global representation -/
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
variable {O Λ : Type u} [CommRing O] [IsLocalRing O] [CommRing Λ]
    {π : O} {X : FullSpace L p b ι O} {V : X.ProductAt π} {I₀ : Ideal V.R}
    {m δ gap : ℕ} {U : X.Mixed V I₀ m} {B : Family.Bases X.F U.old.S} {c : Choice}
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {Y : Entries U Q}
    {μ : Z →* (ChartRing U)ˣ} {ω : Z →* Λˣ}

variable {G : T → Chart ι (ResidueField O)} {χ : Z →* Oˣ}
namespace Marking
variable {i : T}
    {r : Reps L ι Λ} {a₀ : U.old.S →+* Λ} {z₀ : X.Coord → Λ}
    {f₀ : ChartRing U →+* Λ}
open Presentation

variable {j : ResidueField R →+* ResidueField O} {u₀ : N.coords → O}

variable [IsNoetherianRing (MvPowerSeries N.coords O)]

    {P₀ : ι → ι → Prop} {e₀ : Symmetry P₀ Z} {l : O →+* Λ}
    {B₀ : X.Frames Λ}
namespace Ambient
variable {D : N.Ambient e χ j i} {S₀ : X.Directions} {W : D.Projection V}
local notation "𝔸" => MvPowerSeries N.coords Λ
local notation "j₀" => MvPowerSeries.C N.coords Λ

namespace Projection
open Incidence

open BasisSpace
variable {u : Space N X →+* Λ} {Γ : Type u} [CommRing Γ] {v₀ : Space N X →+* Γ}
    {B₁ : X.Frames Γ}

open FlagFamily FlagFamily.Display
variable {w₁ : Ideal (Space N X)}

variable [IsNoetherianRing Λ] [IsLocalRing Λ]
    {t : N.words.B.U →* Point e₀ ω} {W₀ : T → Point e₀ ω} {g₀ : N.J → Polynomial Λ}



variable (h : W.Recorded S₀ u t W₀ g₀ r B₀)
include h
theorem Recorded.on_blocks (k) (x : L.oldGroup k) : On P₀ (r k x).val := by
  have ht : (t (N.words.m.localWord k x)).tag = 1 := by
    rw [← h.near.2.1,← D.tags]
    exact (D.M.tags.prescribed _ _).trans (by rw [D.old k x];rfl)
  rw [← h.local_rep k x]
  apply tag_support
  simp only [Sequence.inFrame,Point.tag_mul,Point.tag_inv,h.equations.tag,ht,inv_one,one_mul]

theorem Recorded.input {D₀ : X.Division P₀ J} (hu : (u.comp W.base) π = 0) (hb : D₀.supported B₀)
    (hl : ∀ (k : D₀.mov) i j, P₀ i j → D₀.label k i = D₀.label k j) :
    D₀.Input B₀ (RingHom.id Λ) r B₀ := by
  refine ⟨hb,h.on_special hu,rfl,hb,fun _ _ ↦ ?_,?_,fun k ↦ h.on_blocks k _⟩
  · exact Units.ext rfl
  intro k x i j hn
  rw [Ordinary.transport_apply,inv_inv]
  have hi := Pattern.inverse D₀.order (hb k) (B₀ k.val).val_inv
  exact multiply D₀.order (multiply D₀.order hi (h.on_blocks k.val x)) (hb k)
    i j (fun hx ↦ hn (hl k i j hx))

theorem Recorded.character (hc : ∀ z, χ z = 1) : ∀ z, ω z = 1 := by
  intro z
  apply Units.ext
  rw [← h.near.1,hc,Units.val_one,map_one,Units.val_one]


end Projection
end Ambient
end Marking
end BUFM.Primes

end
end
