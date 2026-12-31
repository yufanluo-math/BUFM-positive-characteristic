import Positive.DeleteDescent
import BUFM.WordPoint
import BUFM.CompleteCurve
import BUFM.MatrixDiscriminant
import Positive.FullSlope
import BUFM.SiteRealization
import Positive.FrobSlot
import BUFM.JetStable


-- Positive.DeleteBack
section


/-! # Descent of all continuous finite representations killing the second inertia groups -/
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J W I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {F : FixedBase d p} {f : GK K →* F.Γ}
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {z : J → Frobenius K} {H₀ : Subgroup F.Γ}
variable {R : Type u} [Field R] {ν : Z →* Rˣ}

open Pattern IsLocalRing

variable [Fintype ι] [DecidableEq ι] {L : Catalogue S T}
    {ρ : GK K →* Point d ν}
variable [NumberField K] [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {s : ι → ℤ}


open Filter
namespace Marking
variable (N : Marking L p ρ C hS A) {J' : Type u} [Fintype J'] (D : N.Second J')
    (W : N.G.Run (N.goals D))
variable {N} {D : N.Second J'} {W : N.G.Run (N.goals D)}
    (R₀ : N.Deletion D) {i n : ℕ}
    (Y : Enlargement (N.levelAt i) ((N.append D W).levelAt n).s (n+1) D.t)
    (he : ∀ x, Y.π ((N.append D W).absAt n x) = N.absAt i x)
    {B : Type u} [Group B]
    {u : (N.levelAt i).D →* B} {u' : ((N.append D W).levelAt n).D →* B}
    (hover : ((N.append D W).levelAt n).β = (N.levelAt i).β.comp Y.π)
open CompactSupport

open Patch
set_option maxHeartbeats 1200000

include R₀ in
theorem Deletion.descend [Finite B] (hW : N.Follows D W)
    (b : (N.subWords J').B.U →* B) (hc : IsLocallyConstant b)
    (hk : limit W.seq.kernels ≤ b.ker)
    (ht : ∀ j : J', b ((N.subWords J').m.inertia (.inr j)) = 1) :
    ∃ u : N.words.B.U →* B, IsLocallyConstant u ∧ limit N.run.seq.kernels ≤ u.ker ∧
      b = u.comp R₀.r := by
  obtain ⟨n,ha,hn⟩ := (((through W.seq.kernels b hc).mp hk).and
    ((eventually_ge_atTop (Nat.card B)).filter_mono track_le)).exists
  have hb := hn.trans (Nat.le_succ _)
  obtain ⟨i,hp,y,hy,he⟩ := hW n
  obtain ⟨u',hc',hu'⟩ := (N.append D W).read_at (i := n) hc ha
  obtain ⟨u,hu,hs⟩ := descent (W := W) (i := i) (n := n) y hy hc'
    (fun j ↦ (DFunLike.congr_fun hu' _).trans (ht j))
  let a := u.comp (N.levelAt i).p₀
  have hac : IsLocallyConstant a := hu.comp_continuous (N.levelAt i).links.words.continuous
  refine ⟨a,hac,?_,hu'.symm.trans (R₀.project (W := W) (i := i) (n := n) y he hs hu hc' hb)⟩
  rw [← Subgroup.map_eq_bot_iff,← same_image a hac hb hp.compatible,Subgroup.map_eq_bot_iff]
  intro x hx
  exact (congrArg u (show (N.levelAt i).p₀ x = 1 from hx)).trans (map_one _)

end Marking
end BUFM.Primes

end
end


-- Positive.DeleteQuotient
section


/-! # Identification of the first marked quotient inside the second construction -/
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J W I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {F : FixedBase d p} {f : GK K →* F.Γ}
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {z : J → Frobenius K} {H₀ : Subgroup F.Γ}
variable {R : Type u} [Field R] {ν : Z →* Rˣ}

open Pattern IsLocalRing

variable [Fintype ι] [DecidableEq ι] {L : Catalogue S T}
    {ρ : GK K →* Point d ν}
variable [NumberField K] [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {s : ι → ℤ}


open Filter
namespace Marking
variable (N : Marking L p ρ C hS A) {J' : Type u} [Fintype J'] (D : N.Second J')
    (W : N.G.Run (N.goals D))
variable {N} {D : N.Second J'} {W : N.G.Run (N.goals D)}
    (R₀ : N.Deletion D) {i n : ℕ}
    (Y : Enlargement (N.levelAt i) ((N.append D W).levelAt n).s (n+1) D.t)
    (he : ∀ x, Y.π ((N.append D W).absAt n x) = N.absAt i x)
    {B : Type u} [Group B]
    {u : (N.levelAt i).D →* B} {u' : ((N.append D W).levelAt n).D →* B}
    (hover : ((N.append D W).levelAt n).β = (N.levelAt i).β.comp Y.π)
open CompactSupport

set_option maxHeartbeats 1300000
namespace Deletion
omit [Fintype J'] in
theorem onto : Function.Surjective R₀.r := by
  apply MonoidHom.range_eq_top.mp
  apply generated N.words.B.free.dense (isCompact_range R₀.cont).isClosed
  rintro (j|⟨t,z⟩|x|j|j)
  · exact ⟨_,R₀.base j⟩
  · exact ⟨_,R₀.old t z⟩
  · exact ⟨_,R₀.real⟩
  · exact ⟨_,R₀.old_frob j⟩
  · exact ⟨_,R₀.old_inertia j⟩

theorem quotient (hW : N.Follows D W) :
    (limit N.run.seq.kernels).comap R₀.r =
      addInertia (limit W.seq.kernels) (fun j : J' ↦ (N.subWords J').m.inertia (.inr j)) := by
  have hclosed : IsClosed (((limit N.run.seq.kernels).comap R₀.r) :
      Set (N.subWords J').B.U) := (Marked.closed _).preimage R₀.cont
  haveI : ∀ k, (W.seq.kernels k).Normal := fun _ ↦ MonoidHom.normal_ker _
  haveI : ∀ k, (N.run.seq.kernels k).Normal := fun _ ↦ MonoidHom.normal_ker _
  apply le_antisymm
  · apply detect_kernel (V := addInertia (limit W.seq.kernels)
      (fun j : J' ↦ (N.subWords J').m.inertia (.inr j))) (Subgroup.isClosed_topologicalClosure _)
    intro B _ _ b hb hh
    obtain ⟨hk,ht⟩ := (Marked.add_le (hb.isClosed_fiber 1)).mp hh
    obtain ⟨u,_,hu,rfl⟩ := R₀.descend hW b hb hk ht
    exact fun _ hx ↦ hu hx
  · refine (Marked.add_le hclosed).mpr ⟨?_,fun j ↦ ?_⟩
    · rw [← Subgroup.map_le_iff_le_comap]
      apply detect_kernel (Marked.closed _)
      intro B _ _ b hb hk
      rintro _ ⟨y,hy,rfl⟩
      exact R₀.transfer hW hb hk hy
    · rw [Subgroup.mem_comap,R₀.new_inertia]
      exact Subgroup.one_mem _

end Deletion
end Marking
end BUFM.Primes

end
end


-- Positive.DeleteOld
section


/-! # Arbitrary old local words agree modulo the first limit -/
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J W I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {F : FixedBase d p} {f : GK K →* F.Γ}
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {z : J → Frobenius K} {H₀ : Subgroup F.Γ}
variable {R : Type u} [Field R] {ν : Z →* Rˣ}

open Pattern IsLocalRing

variable [Fintype ι] [DecidableEq ι] {L : Catalogue S T}
    {ρ : GK K →* Point d ν}
variable [NumberField K] [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {s : ι → ℤ}


open Filter
namespace Marking
variable (N : Marking L p ρ C hS A) {J' : Type u} [Fintype J'] (D : N.Second J')
    (W : N.G.Run (N.goals D))

variable {N} {D : N.Second J'} {W : N.G.Run (N.goals D)}
    (R₀ : N.Deletion D)
namespace Deletion
set_option maxHeartbeats 1100000

omit [Fintype J'] in
theorem local_equation (i : T) (x : L.oldGroup i) (n : ℕ) :
    (N.run.seq.free n).a (R₀.r ((N.subWords J').m.localWord i x)) =
      (N.run.seq.free n).a (N.words.m.localWord i x) := by
  let a := N.run.seq.free n
  let b := (N.run.seq.U n).M.r
  let c := (N.run.seq.U n).D.π
  let y := b.comp (N.G.O.fixed c i)
  have hy : Continuous y := (N.run.seq.U n).M.onto.continuous.comp
    (((N.run.seq.U n).D.restricted.quotient.continuous).comp (N.G.O.cont i))
  have h (z) : y (N.G.gen.l i z) =
      (a.a.comp R₀.r) ((N.subWords J').B.w (Letters.old i z)) :=
    (a.reads.letters (Letters.old i z)).symm.trans (congrArg a.a (R₀.old i z).symm)
  exact ((N.subWords J').reads i y (a.a.comp R₀.r) hy
    (a.reads.cont.comp R₀.cont) h x).symm.trans (a.reads.at_old i x).symm

omit [Fintype J'] in
theorem fixed {B : Type u} [Group B] (b : N.words.B.U →* B)
    (hk : limit N.run.seq.kernels ≤ b.ker) (i : T) (x : L.oldGroup i) :
    b (R₀.r ((N.subWords J').m.localWord i x)) = b (N.words.m.localWord i x) := by
  apply mul_inv_eq_one.mp
  rw [← map_inv,← map_mul]
  apply hk
  refine hit_of_tendsto (f := fun _ ↦ _) tendsto_const_nhds (Eventually.of_forall fun n ↦ ?_)
  change _ ∈ (N.run.seq.free n).a.ker
  rw [MonoidHom.mem_ker,map_mul,map_inv,R₀.local_equation,mul_inv_cancel]

end Deletion
end Marking
end BUFM.Primes

end
end


-- Positive.DeleteProjection
section


/-! # The projections of both word spaces to the unmarked arithmetic group -/
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J W I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {F : FixedBase d p} {f : GK K →* F.Γ}
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {z : J → Frobenius K} {H₀ : Subgroup F.Γ}
variable {R : Type u} [Field R] {ν : Z →* Rˣ}

open Pattern IsLocalRing

variable [Fintype ι] [DecidableEq ι] {L : Catalogue S T}
    {ρ : GK K →* Point d ν}
variable [NumberField K] [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {s : ι → ℤ}


open Filter
namespace Marking
variable (N : Marking L p ρ C hS A) {J' : Type u} [Fintype J'] (D : N.Second J')
    (W : N.G.Run (N.goals D))

variable {N} {D : N.Second J'} {W : N.G.Run (N.goals D)}
    (R₀ : N.Deletion D)
namespace Deletion
set_option maxHeartbeats 1100000

theorem original (W : N.G.Run (N.goals D)) (x : (N.subWords J').B.U) :
    W.v x = N.run.v (R₀.r x) := by
  apply all_tests (D := N.M.G)
  intro B _ _ a h
  have e : a.comp W.v = (a.comp N.run.v).comp R₀.r := by
    apply determined (N.subWords J').B.free.dense (h.comp_continuous W.words.cont)
      ((h.comp_continuous N.run.words.cont).comp_continuous R₀.cont)
    intro b
    refine (congrArg a (W.words.letters b)).trans (Eq.trans ?_
      (congrArg (fun g ↦ a (N.run.v g)) (R₀.eq b).symm))
    rcases b with j | ⟨t,z⟩ | y | (j|j) | (j|j)
    · exact congrArg a (N.run.words.fixed j).symm
    · exact congrArg a (N.run.words.letters (Letters.old t z)).symm
    · exact congrArg a N.run.words.at_real.symm
    · rfl
    · rfl
    · exact congrArg a (N.run.words.at_inertia j).symm
    · exact congrArg a (map_one N.run.v).symm
  exact DFunLike.congr_fun e x

variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ]
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {μ : Z →* Λˣ}
    {Y : OldPoints L.oldGroup e μ}

def compatible (W : N.G.Run (N.goals D)) (E : N.Compatible Y) :
    (N.append D W).Compatible Y :=
  ⟨E.pattern,E.j,E.scalars,E.real,E.trivial⟩

theorem same_bar (W : N.G.Run (N.goals D)) (E : N.Compatible Y)
    (x : (N.subWords J').B.U) :
    (compatible W E).bar (W.v x) = E.bar (N.run.v (R₀.r x)) :=
  congrArg E.bar (R₀.original W x)

end Deletion
end Marking
end BUFM.Primes

end
end


-- Positive.DeleteRelations
section


/-! # Extending local equations with zero polynomial at the added places -/
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J W I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {F : FixedBase d p} {f : GK K →* F.Γ}
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {z : J → Frobenius K} {H₀ : Subgroup F.Γ}
variable {R : Type u} [Field R] {ν : Z →* Rˣ}

open Pattern IsLocalRing

variable [Fintype ι] [DecidableEq ι] {L : Catalogue S T}
    {ρ : GK K →* Point d ν}
variable [NumberField K] [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {s : ι → ℤ}


open Filter
namespace Marking
variable (N : Marking L p ρ C hS A) {J' : Type u} [Fintype J'] (D : N.Second J')
    (W : N.G.Run (N.goals D))

variable {N} {D : N.Second J'} {W : N.G.Run (N.goals D)}
    (R₀ : N.Deletion D)
namespace Deletion
set_option maxHeartbeats 1100000

open Polynomial Series Matrix Conormal
variable {Λ B : Type u} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ]
    [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {μ : Z →* Λˣ}
    {ω : Z →* Bˣ} {Y : OldPoints L.oldGroup e μ}
    {t : N.words.B.U →* Point e ω} {Z₀ : T → Point e ω} {g : N.J → B[X]}
    {L₀ : LocalValues L.oldGroup e ω} {i : T}

omit [Fintype J'] in
theorem equations (ht : AdicEquations N.words.m t L₀ Z₀ g)
    (hk : limit N.run.seq.kernels ≤ t.ker)
    (hy : ∀ j, (t (D.t j).val).tag = 1) :
    AdicEquations (N.subWords J').m (t.comp R₀.r) L₀ Z₀ (Sum.elim g 0) := by
  refine ⟨fun n ↦ (ht.cont n).comp_continuous R₀.cont,ht.tag,fun i x ↦
    (R₀.fixed t hk i x).trans (ht.at_old i x),?_⟩
  rintro (j|j)
  · rw [MonoidHom.comp_apply,MonoidHom.comp_apply,R₀.old_frob,R₀.old_inertia]
    exact ht.at_aux j
  rw [MonoidHom.comp_apply,MonoidHom.comp_apply,R₀.new_frob,R₀.new_inertia,map_one]
  change MarkedAt _ _ (0 : B[X])
  exact ⟨hy j,rfl,by rw [map_zero,add_zero,Point.mat_one,Units.val_one],zero_mem _⟩

omit [IsLocalRing B] in
theorem kernel (hW : N.Follows D W) (hk : limit N.run.seq.kernels ≤ t.ker) :
    limit W.seq.kernels ≤ (t.comp R₀.r).ker :=
  calc
    _ ≤ addInertia (limit W.seq.kernels) (fun j : J' ↦ (N.subWords J').m.inertia (.inr j)) :=
      le_sup_left.trans (Subgroup.le_topologicalClosure _)
    _ = _ := (R₀.quotient hW).symm
    _ ≤ _ := fun _ hx ↦ hk hx

end Deletion
end Marking
end BUFM.Primes

end
end


-- Positive.DeleteSeed
section


/-! # Prescribed reduction on the two deformation problems -/
noncomputable section
namespace BUFM.Polar
open Matrix Pattern IsLocalRing Marked Conormal
universe u
variable {ι Z ξ U T J : Type u} [Fintype ι] [DecidableEq ι] [Group Z] [Group U]
    [TopologicalSpace U] {w : ξ → U} {Λ : Type u} [CommRing Λ] [IsLocalRing Λ]
variable {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Λˣ}
    {L : T → Type u} {m : Words U L J} {a : T} [IsTopologicalGroup U]
    {K : ℕ → Subgroup U} {σ : ℕ → ℕ}
variable [IsNoetherianRing (MvPowerSeries (Position ξ ι T J) Λ)]


open Series Polynomial
variable [IsNoetherianRing Λ] {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {μ : Z →* Rˣ} {X₀ : LocalValues L d ν} {ρ : U →* Point d (induced (residue Λ) ν)}
    {t : U →* Point d μ} {Y : T → Point d μ} {g : J → R[X]}
    {f : Λ →+* R} [IsLocalHom f] {hf : ∀ z, f (ν z).val = (μ z).val}
    {A : Presentation w d ν K m a}
local notation "DVars" => Position ξ ι T J
local notation "DSeries" => MvPowerSeries DVars Λ
local notation "DMap" => MvPowerSeries.C DVars Λ
set_option maxHeartbeats 1100000
namespace Presentation

structure Based (f : Λ →+* R) [IsLocalHom f]
    (ρ : U →* Point d (induced (residue Λ) ν)) (t : U →* Point d μ)
    (Y : T → Point d μ) (g : J → R[X]) : Prop where
  tags : ∀ x, (ρ x).tag = (t x).tag
  mat : ∀ x, (residue R).mapMatrix (t x).mat.val = (ResidueField.map f).mapMatrix (ρ x).mat.val
  frames : ∀ i, (residue R).mapMatrix (Y i).mat.val = 1
  marks : ∀ j (i : Fin (Fintype.card ι)), residue R ((g j).coeff i) = 0

omit [IsNoetherianRing Λ] in
theorem Based.near (h : Based f ρ t Y g)
    (hs : ∀ s, residue Λ (A.c s) = seed w ρ s) (s) :
    record w t Y g s - f (A.c s) ∈ maximalIdeal R := by
  rw [← residue_eq_zero_iff,map_sub,sub_eq_zero,← ResidueField.map_residue,hs]
  rcases s with ⟨k,i,j⟩ | (⟨k,i,j⟩|⟨k,i⟩)
  · exact Matrix.ext_iff.mpr (h.mat (w k)) i j
  · change (residue R).mapMatrix (Y k).mat.val i j = (ResidueField.map f).mapMatrix 1 i j
    rw [h.frames,map_one]
  change residue R _ = ResidueField.map f ((0 : (ResidueField Λ)[X]).coeff i)
  rw [coeff_zero,map_zero]
  exact h.marks k i

theorem based {q : DSeries →+* R} [IsLocalHom q]
    {hφ : ∀ z, q (induced DMap ν z).val = (μ z).val}
    (h : A.AtResidual X₀ ρ) (hs : ∀ s, residue Λ (A.c s) = seed w ρ s)
    (he : q.comp DMap = f) :
    Based f ρ (A.raw.repr q hφ) (A.raw.frames q hφ) (A.raw.marks q) := by
  haveI := base_local (σ := DVars) (R := Λ)
  refine ⟨fun x ↦ (h.2 x).1.symm,fun x ↦ ?_,fun i ↦ ?_,fun j i ↦ ?_⟩
  · rw [← (h.2 x).2]
    ext i j
    let a := (A.raw.t x).mat.val i j
    change residue R (q a) = ResidueField.map f (residue Λ (MvPowerSeries.constantCoeff _ _ a))
    rw [ResidueField.map_residue,← he,RingHom.comp_apply,← ResidueField.map_residue,
      ← ResidueField.map_residue q (DMap _),← ResidueField.map_residue DMap,residue_constant]
  · have ht := strict_frames hs i
    change (residue R).mapMatrix (q.mapMatrix (A.raw.Y i).mat.val) = 1
    have hh := congrArg (ResidueField.map q).mapMatrix ht
    rw [map_one] at hh
    rw [← hh]
    ext a b
    exact (ResidueField.map_residue q _).symm
  · change residue R ((Polynomial.map q (A.raw.f j)).coeff i) = 0
    rw [coeff_map,← ResidueField.map_residue,(residue_eq_zero_iff _).mpr
      (A.raw.small j i),map_zero]

end Presentation
end BUFM.Polar

end
end


-- Positive.DeleteBased
section


/-! # Preserving the origin under deletion -/
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J W I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {F : FixedBase d p} {f : GK K →* F.Γ}
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {z : J → Frobenius K} {H₀ : Subgroup F.Γ}
variable {R : Type u} [Field R] {ν : Z →* Rˣ}

open Pattern IsLocalRing

variable [Fintype ι] [DecidableEq ι] {L : Catalogue S T}
    {ρ : GK K →* Point d ν}
variable [NumberField K] [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {s : ι → ℤ}


open Filter
namespace Marking
variable (N : Marking L p ρ C hS A) {J' : Type u} [Fintype J'] (D : N.Second J')
    (W : N.G.Run (N.goals D))

variable {N} {D : N.Second J'} {W : N.G.Run (N.goals D)}
    (R₀ : N.Deletion D)
namespace Deletion
set_option maxHeartbeats 1100000

open Polynomial Series Matrix Conormal
variable {Λ B : Type u} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ]
    [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {μ : Z →* Λˣ}
    {ω : Z →* Bˣ} {Y : OldPoints L.oldGroup e μ}
    {t : N.words.B.U →* Point e ω} {Z₀ : T → Point e ω} {g : N.J → B[X]}
    {L₀ : LocalValues L.oldGroup e ω} {i : T}

variable {E : N.Compatible Y} {u : Λ →+* B} [IsLocalHom u]
    {hu : ∀ z, u (μ z).val = (ω z).val}

theorem extend_origin (W : N.G.Run (N.goals D))
    (h : Presentation.Based u (E.bar.comp N.run.v) t Z₀ g) :
    Presentation.Based u ((compatible W E).bar.comp W.v) (t.comp R₀.r)
      Z₀ (Sum.elim g (0 : J' → B[X])) := by
  refine ⟨fun x ↦ ?_,fun x ↦ ?_,h.frames,?_⟩
  · exact (congrArg Point.tag (R₀.same_bar W E x)).trans (h.tags _)
  · exact (h.mat (R₀.r x)).trans (congrArg (fun y ↦ (ResidueField.map u).mapMatrix y.mat.val)
      (R₀.same_bar W E x).symm)
  · rintro (j|j) i
    · exact h.marks j i
    · change residue B ((0 : B[X]).coeff i) = 0
      rw [coeff_zero,map_zero]

omit [Fintype J'] in
theorem targets (D : N.Second J')
    (h : Presentation.Based u (E.bar.comp N.run.v) t Z₀ g) (j : J') :
    (t (D.t j).val).tag = 1 := by
  rw [← h.tags]
  change (N.point (N.run.v (D.t j).val)).tag = 1
  refine (N.data.tags _).trans ?_
  exact (congrArg N.base.ζ (MonoidHom.mem_ker.mp (D.t j).property)).trans (map_one _)

end Deletion
end Marking
end BUFM.Primes

end
end


-- Positive.DeleteEvaluation
section



/-! # Evaluating the second presentation on the first family -/
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J W I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {F : FixedBase d p} {f : GK K →* F.Γ}
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {z : J → Frobenius K} {H₀ : Subgroup F.Γ}
variable {R : Type u} [Field R] {ν : Z →* Rˣ}

open Pattern IsLocalRing

variable [Fintype ι] [DecidableEq ι] {L : Catalogue S T}
    {ρ : GK K →* Point d ν}
variable [NumberField K] [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {s : ι → ℤ}


open Filter
namespace Marking
variable (N : Marking L p ρ C hS A) {J' : Type u} [Fintype J'] (D : N.Second J')
    (W : N.G.Run (N.goals D))

variable {N} {D : N.Second J'} {W : N.G.Run (N.goals D)}
    (R₀ : N.Deletion D)
namespace Deletion
set_option maxHeartbeats 1100000

open Polynomial Series Matrix Conormal
variable {Λ B : Type u} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ]
    [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {μ : Z →* Λˣ}
    {ω : Z →* Bˣ} {Y : OldPoints L.oldGroup e μ}
    {t : N.words.B.U →* Point e ω} {Z₀ : T → Point e ω} {g : N.J → B[X]}
    {L₀ : LocalValues L.oldGroup e ω} {i : T}

variable {E : N.Compatible Y} {u : Λ →+* B} [IsLocalHom u]
    {hu : ∀ z, u (μ z).val = (ω z).val}

local notation "S₁" => MvPowerSeries N.coords Λ
local notation "S₂" => MvPowerSeries (Position (Letters N.I (N.J ⊕ J') N.G.gen.Y) ι T (N.J ⊕ J')) Λ
variable [IsNoetherianRing (MvPowerSeries (Position (Letters N.I (N.J ⊕ J') N.G.gen.Y) ι T (N.J ⊕ J')) Λ)]
    [IsAdicComplete (maximalIdeal B) B] [Finite (ResidueField B)]
    {P₂ : Presentation (N.subWords J').B.w e μ W.seq.kernels (N.subWords J').m i}

theorem writes (hW : N.Follows D W)
    (hp : P₂.AtResidual Y.values ((compatible W E).bar.comp W.v))
    (hs : ∀ s, residue Λ (P₂.c s) =
      seed (N.subWords J').B.w ((compatible W E).bar.comp W.v) s)
    (h : Presentation.Based u (E.bar.comp N.run.v) t Z₀ g)
    (ht : AdicEquations N.words.m t (changeValues u hu Y.values) Z₀ g)
    (hk : limit N.run.seq.kernels ≤ t.ker) (ha : Z₀ i = 1) :
    ∃ q : S₂ →+* B, P₂.ideal ≤ RingHom.ker q ∧
      ∀ x, q.mapMatrix (P₂.raw.t x).mat.val = (t (R₀.r x)).mat.val := by
  letI : Fintype (Letters N.I (N.J ⊕ J') N.G.gen.Y) := Fintype.ofFinite _
  have H := R₀.extend_origin W h
  obtain ⟨q,_,hq,he,_⟩ := Presentation.represent hp (R₀.equations ht hk (targets D h))
    (R₀.kernel hW hk) ha H.tags (H.near hs)
  exact ⟨q,hq,he⟩

end Deletion
end Marking
end BUFM.Primes

end
end


-- Positive.DeleteSource
section



/-! # The source family over a complete test ring -/
noncomputable section
namespace BUFM.Polar
open Matrix Pattern IsLocalRing Marked Conormal
universe u
variable {ι Z ξ U T J : Type u} [Fintype ι] [DecidableEq ι] [Group Z] [Group U]
    [TopologicalSpace U] {w : ξ → U} {Λ : Type u} [CommRing Λ] [IsLocalRing Λ]
variable {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Λˣ}
    {L : T → Type u} {m : Words U L J} {a : T} [IsTopologicalGroup U]
    {K : ℕ → Subgroup U} {σ : ℕ → ℕ}
variable [IsNoetherianRing (MvPowerSeries (Position ξ ι T J) Λ)]


open Series Polynomial
variable [IsNoetherianRing Λ] {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {μ : Z →* Rˣ} {X₀ : LocalValues L d ν} {ρ : U →* Point d (induced (residue Λ) ν)}
    {t : U →* Point d μ} {Y : T → Point d μ} {g : J → R[X]}
    {f : Λ →+* R} [IsLocalHom f] {hf : ∀ z, f (ν z).val = (μ z).val}
    {A : Presentation w d ν K m a}
local notation "DsVars" => Position ξ ι T J
local notation "DsSeries" => MvPowerSeries DsVars Λ
local notation "DsMap" => MvPowerSeries.C DsVars Λ
set_option maxHeartbeats 1100000
namespace Presentation

theorem source [Finite (ResidueField R)] {q : DsSeries →+* R} [IsLocalHom q]
    (h : A.AtResidual X₀ ρ) (hs : ∀ s, residue Λ (A.c s) = seed w ρ s)
    (hv : A.ideal ≤ RingHom.ker q) :
    let v := q.comp DsMap
    let θ := induced v ν
    let t₀ := A.raw.repr (μ := θ) q (fun _ ↦ rfl)
    let Z₀ := A.raw.frames (μ := θ) q (fun _ ↦ rfl)
    let g₀ := A.raw.marks q
    haveI : IsLocalHom v := toward_finite v
    Based v ρ t₀ Z₀ g₀ ∧ AdicEquations m t₀ (changeValues v (fun _ ↦ rfl) X₀) Z₀ g₀ ∧
      limit K ≤ t₀.ker ∧ Z₀ a = 1 := by
  let v := q.comp DsMap
  let θ := induced v ν
  haveI := toward_finite (q.comp DsMap)
  have H := A.raw.adic_special (μ := θ) q (fun _ ↦ rfl) _ _ _ _ A.tags hv
  refine ⟨based h hs rfl,?_,H.kernel,H.anchor⟩
  have E := H.equations
  rw [h.1] at E
  exact E

end Presentation
end BUFM.Polar

end
end


-- Positive.DeleteMap
section



/-! # Pulling back the tautological matrices -/
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J W I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {F : FixedBase d p} {f : GK K →* F.Γ}
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {z : J → Frobenius K} {H₀ : Subgroup F.Γ}
variable {R : Type u} [Field R] {ν : Z →* Rˣ}

open Pattern IsLocalRing

variable [Fintype ι] [DecidableEq ι] {L : Catalogue S T}
    {ρ : GK K →* Point d ν}
variable [NumberField K] [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {s : ι → ℤ}


open Filter
namespace Marking
variable (N : Marking L p ρ C hS A) {J' : Type u} [Fintype J'] (D : N.Second J')
    (W : N.G.Run (N.goals D))

variable {N} {D : N.Second J'} {W : N.G.Run (N.goals D)}
    (R₀ : N.Deletion D)
namespace Deletion
set_option maxHeartbeats 1100000

open Polynomial Series Matrix Conormal
variable {Λ B : Type u} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ]
    [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {μ : Z →* Λˣ}
    {ω : Z →* Bˣ} {Y : OldPoints L.oldGroup e μ}
    {t : N.words.B.U →* Point e ω} {Z₀ : T → Point e ω} {g : N.J → B[X]}
    {L₀ : LocalValues L.oldGroup e ω} {i : T}

variable {E : N.Compatible Y} {u : Λ →+* B} [IsLocalHom u]
    {hu : ∀ z, u (μ z).val = (ω z).val}

local notation "dx₁" => MvPowerSeries N.coords Λ
local notation "dx₂" => MvPowerSeries (Position (Letters N.I (N.J ⊕ J') N.G.gen.Y) ι T (N.J ⊕ J')) Λ
variable [IsNoetherianRing (MvPowerSeries (Position (Letters N.I (N.J ⊕ J') N.G.gen.Y) ι T (N.J ⊕ J')) Λ)]
    [IsAdicComplete (maximalIdeal B) B] [Finite (ResidueField B)]
    {P₂ : Presentation (N.subWords J').B.w e μ W.seq.kernels (N.subWords J').m i}

variable [IsNoetherianRing (MvPowerSeries N.coords Λ)]
    {P₁ : Presentation N.words.B.w e μ N.run.seq.kernels N.words.m i}

theorem pull (hW : N.Follows D W)
    (hp : P₂.AtResidual Y.values ((compatible W E).bar.comp W.v))
    (hs : ∀ s, residue Λ (P₂.c s) =
      seed (N.subWords J').B.w ((compatible W E).bar.comp W.v) s)
    (hk : P₁.AtResidual Y.values (E.bar.comp N.run.v))
    (hn : ∀ s, residue Λ (P₁.c s) = seed N.words.B.w (E.bar.comp N.run.v) s)
    (q : dx₁ →+* B) (hv : P₁.ideal ≤ RingHom.ker q) :
    ∃ l : dx₂ →+* B, P₂.ideal ≤ RingHom.ker l ∧
      ∀ x, l.mapMatrix (P₂.raw.t x).mat.val = q.mapMatrix (P₁.raw.t (R₀.r x)).mat.val := by
  haveI := toward_finite q
  haveI := toward_finite (q.comp (MvPowerSeries.C N.coords Λ))
  obtain ⟨h₁,h₂,h₃,h₄⟩ := Presentation.source hk hn hv
  exact R₀.writes hW hp hs h₁ h₂ h₃ h₄

end Deletion
end Marking
end BUFM.Primes

end
end


-- Positive.DeleteDiscriminant
section




/-! # Transport of individual discriminants along the deletion map -/
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J W I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {F : FixedBase d p} {f : GK K →* F.Γ}
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {z : J → Frobenius K} {H₀ : Subgroup F.Γ}
variable {R : Type u} [Field R] {ν : Z →* Rˣ}

open Pattern IsLocalRing

variable [Fintype ι] [DecidableEq ι] {L : Catalogue S T}
    {ρ : GK K →* Point d ν}
variable [NumberField K] [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {s : ι → ℤ}


open Filter
namespace Marking
variable (N : Marking L p ρ C hS A) {J' : Type u} [Fintype J'] (D : N.Second J')
    (W : N.G.Run (N.goals D))

variable {N} {D : N.Second J'} {W : N.G.Run (N.goals D)}
    (R₀ : N.Deletion D)
namespace Deletion
set_option maxHeartbeats 1100000

open Polynomial Series Matrix Conormal
variable {Λ B : Type u} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ]
    [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {μ : Z →* Λˣ}
    {ω : Z →* Bˣ} {Y : OldPoints L.oldGroup e μ}
    {t : N.words.B.U →* Point e ω} {Z₀ : T → Point e ω} {g : N.J → B[X]}
    {L₀ : LocalValues L.oldGroup e ω} {i : T}

variable {E : N.Compatible Y} {u : Λ →+* B} [IsLocalHom u]
    {hu : ∀ z, u (μ z).val = (ω z).val}

local notation "mD₁" => MvPowerSeries N.coords Λ
local notation "mD₂" => MvPowerSeries (Position (Letters N.I (N.J ⊕ J') N.G.gen.Y) ι T (N.J ⊕ J')) Λ
variable [IsNoetherianRing (MvPowerSeries (Position (Letters N.I (N.J ⊕ J') N.G.gen.Y) ι T (N.J ⊕ J')) Λ)]
    [IsAdicComplete (maximalIdeal B) B] [Finite (ResidueField B)]
    {P₂ : Presentation (N.subWords J').B.w e μ W.seq.kernels (N.subWords J').m i}

variable [IsNoetherianRing (MvPowerSeries N.coords Λ)]
    {P₁ : Presentation N.words.B.w e μ N.run.seq.kernels N.words.m i}

open Curves
variable [Finite (ResidueField Λ)] [IsAdicComplete (maximalIdeal Λ) Λ]
    {I₁ : Ideal (MvPowerSeries N.coords Λ)}
    {I₂ : Ideal (MvPowerSeries (Position (Letters N.I (N.J ⊕ J') N.G.gen.Y) ι T (N.J ⊕ J')) Λ)}

theorem preserves (CA : CommutativeAlgebra.{u}) (hW : N.Follows D W)
    (hp : P₂.AtResidual Y.values ((compatible W E).bar.comp W.v))
    (hs : ∀ s, residue Λ (P₂.c s) =
      seed (N.subWords J').B.w ((compatible W E).bar.comp W.v) s)
    (hk : P₁.AtResidual Y.values (E.bar.comp N.run.v))
    (hn : ∀ s, residue Λ (P₁.c s) = seed N.words.B.w (E.bar.comp N.run.v) s)
    (hj : I₁ ∈ P₁.ideal.minimalPrimes) (huq : ∀ l ∈ P₂.ideal.minimalPrimes, l = I₂)
    (x : (N.subWords J').B.U) (hd : Discriminant.value (P₁.raw.t (R₀.r x)).mat.val ∉ I₁) :
    Discriminant.value (P₂.raw.t x).mat.val ∉ I₂ := by
  letI : Fintype N.coords := Fintype.ofFinite _
  haveI := hj.1.1
  haveI := (CA.complete Λ N.coords).2
  haveI := residue_series (Λ := Λ) (τ := N.coords)
  let q := Ideal.Quotient.mk I₁
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  haveI := IsLocalRing.of_surjective' q hq
  haveI := IsLocalHom.of_surjective q hq
  haveI := quot_complete q hq
  haveI := Finite.of_surjective _ (surj_residue q hq)
  have he : RingHom.ker q = I₁ := Ideal.mk_ker
  obtain ⟨l,hl,heq⟩ := R₀.pull hW hp hs hk hn q (by rw [he]; exact hj.1.2)
  haveI := RingHom.ker_isPrime l
  obtain ⟨J,hJ,hJ'⟩ := Ideal.exists_minimalPrimes_le hl
  intro h₀
  have H := RingHom.mem_ker.mp (hJ' ((huq J hJ).symm ▸ h₀))
  rw [Discriminant.base_change,heq,← Discriminant.base_change] at H
  exact hd (Ideal.Quotient.eq_zero_iff_mem.mp H)

end Deletion
end Marking
end BUFM.Primes

end
end


-- Positive.JetSlope
section



/-! # Passage from one stabilized arithmetic lift to relative gradients -/
noncomputable section
namespace BUFM.Polar
open Matrix Pattern IsLocalRing Marked Conormal
universe u
variable {ι Z ξ U T J : Type u} [Fintype ι] [DecidableEq ι] [Group Z] [Group U]
    [TopologicalSpace U] {w : ξ → U} {Λ : Type u} [CommRing Λ] [IsLocalRing Λ]
variable {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Λˣ}
    {L : T → Type u} {m : Words U L J} {a : T} [IsTopologicalGroup U]
    {K : ℕ → Subgroup U} {σ : ℕ → ℕ}
local notation "VarsJs" => Position ξ ι T J
local notation "SeriesRingJs" => MvPowerSeries VarsJs Λ
local notation "baseMapJs" => MvPowerSeries.C VarsJs Λ
variable [IsNoetherianRing (MvPowerSeries (Position ξ ι T J) Λ)]

open Jet
namespace Presentation
open KernelSize
variable {A : Presentation w d ν K m a} [Finite Z] [Fintype ξ] [Fintype T] [Fintype J]
    {p : ℕ} [Fact p.Prime] {loss : ℕ} {sharp : Bool}
    {Q : Ideal (MvPowerSeries (Position ξ ι T J) Λ)} {x : MvPowerSeries (Position ξ ι T J) Λ}
open Curves Series

open CompactSupport Characters
variable {B : Type u} [CommRing B] [Finite B] [IsLocalRing B] [IsNoetherianRing B]
    {t : MvPowerSeries (Position ξ ι T J) Λ →+* B} {μ : Z →* Bˣ}
    {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    [Fintype (Cells P)] {ys : Cells P → U} {π : B} {k h c n : ℕ}


variable {G D W : Type u} [Group G] [TopologicalSpace G] [Group D] [TopologicalSpace D]
    {Ω : Places G (T ⊕ J ⊕ W)} {s : Markers Ω} {r : G →* Point d μ}
    {p₀ : U →* D} {q₁ : G →* D} {l : Links m s p₀ q₁} {X : Prescribed Ω d μ}
    {ht : ∀ i, t (induced (MvPowerSeries.C (Position ξ ι T J) Λ) ν i).val = (μ i).val} {α : B}

omit [Finite Z] [Fintype (Cells P)] in
set_option maxHeartbeats 950000 in
theorem jet_slope (hi : A.ideal ≤ RingHom.ker t) (hp : ∀ i j, P i j)
    (H : Connection l (limit K) (A.raw.repr t ht) r (changeValues t ht A.old) X)
    (j : J)
    (hj : ∀ V : Space P B, ∃ (x : VariationData s r (A.raw.marks t) a) (Y : Space P B),
      x.z.val (s.frob j) = α • V + d₀ ((restricted d μ).comp r) Y (s.frob j)) :
    FullSlope A.ideal t (A.raw.t (m.frob j)).mat.val α := by
  let R := A.raw.special t ht (limit K) m a A.old A.tags hi
  have hr := H.matching (m.frob j) (s.frob j) (l.frob_eq j)
  have htag : (r (s.frob j)).tag = 1 := by rw [← hr]; exact A.tags.frob j
  have hm : t.mapMatrix (A.raw.t (m.frob j)).mat.val = (r (s.frob j)).mat.val :=
    congrArg (fun x ↦ x.mat.val) hr
  intro N
  let V : Space P B := ⟨N * (r (s.frob j)).mat.inv,fun i j hij ↦ False.elim (hij (hp i j))⟩
  obtain ⟨x,Y,hx⟩ := hj V
  let z := Jet.realize (H.equations R.equations) R.anchor x
  obtain ⟨b,hb,_,_⟩ := toWords H z
  obtain ⟨q,hq⟩ := eval_surjective R A.relative A.dense (Raw.series_substitution A.c) b
  have he : (evaluate R A.relative q).t (m.frob j) = z.t (s.frob j) := by
    rw [hq]
    exact hb _ _ (l.frob_eq j)
  change _ = shift (r (s.frob j)) (x.z.val (s.frob j)) at he
  rw [hx] at he
  refine ⟨fun i ↦ (Jet.split q).d (MvPowerSeries.X i),Y.val,?_,?_⟩
  · intro y hy
    rw [Jet.gradient_eq]
    change coef B (q.val y) = 0
    rw [RingHom.mem_ker.mp (q.property.2.2 hy),map_zero]
  rw [Jet.gradient_eq,hm]
  change ((evaluate R A.relative q).t (m.frob j)).mat.val.map (coef B) + _ = _
  rw [he,Discriminant.coefficient]
  apply Discriminant.adjust_ring htag (α • V) Y
  change (α • (N * _)) * _ = _
  rw [Matrix.smul_mul,Matrix.mul_assoc,Units.inv_val,mul_one]

end Presentation
end BUFM.Polar

end
end


-- Positive.SlopeSite
section




/-! # Full Frobenius directions at one finite level -/
noncomputable section
namespace BUFM.Polar
open Matrix Pattern IsLocalRing Marked Conormal
universe u
variable {ι Z ξ U T J : Type u} [Fintype ι] [DecidableEq ι] [Group Z] [Group U]
    [TopologicalSpace U] {w : ξ → U} {Λ : Type u} [CommRing Λ] [IsLocalRing Λ]
variable {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Λˣ}
    {L : T → Type u} {m : Words U L J} {a : T} [IsTopologicalGroup U]
    {K : ℕ → Subgroup U} {σ : ℕ → ℕ}
local notation "VarsSsi" => Position ξ ι T J
local notation "SeriesRingSsi" => MvPowerSeries VarsSsi Λ
local notation "baseMapSsi" => MvPowerSeries.C VarsSsi Λ
variable [IsNoetherianRing (MvPowerSeries (Position ξ ι T J) Λ)]

open Jet
namespace Presentation
open KernelSize
variable {A : Presentation w d ν K m a} [Finite Z] [Fintype ξ] [Fintype T] [Fintype J]
    {p : ℕ} [Fact p.Prime] {loss : ℕ} {sharp : Bool}
    {Q : Ideal (MvPowerSeries (Position ξ ι T J) Λ)} {x : MvPowerSeries (Position ξ ι T J) Λ}
open Curves Series

open CompactSupport Characters
variable {B : Type u} [CommRing B] [Finite B] [IsLocalRing B] [IsNoetherianRing B]
    {t : MvPowerSeries (Position ξ ι T J) Λ →+* B} {μ : Z →* Bˣ}
    {C : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    [Fintype (Cells P)] {ys : Cells P → U} {π : B} {k h c n : ℕ}

variable {I : Type u} [CharP (ResidueField B) p]

set_option maxHeartbeats 1200000 in
theorem slope_site (hd : Diagonal K σ) (hi : A.ideal ≤ RingHom.ker t)
    (ht : ∀ i, t (induced baseMapSsi ν i).val = (μ i).val)
    (V : Site A.raw (K (σ n)) m A.old ys C p k h c loss)
    (hc : c = Nat.card (Point d μ))
    (hh : h = correction (Space P B →+ Tors p k (Additive Cˣ)) (Point d μ))
    (hn : c ≤ n) (hl : Nat.card (Point d (up μ)) ≤ n)
    (hp : Precision p k π) (hp₀ : ∀ i j, P i j) (u : I → J)
    (j : J) (hu : ∀ i, u i ≠ j)
    (Ad : Additional p (2*Nat.card ι^2) h V.q V.H (V.s.frob ∘ u) (V.s.inertia ∘ u)) :
    FullSlope A.ideal t (A.raw.t (m.frob j)).mat.val (t (A.raw.basisElement ys)^4) := by
  have M := A.raw.special t ht (limit K) m a A.old A.tags hi
  obtain ⟨r,hm,h₁,h₂⟩ := V.representative (A.raw.repr t ht) M.equations.lc
    ((at_size hd (hc ▸ hn) _ M.equations.lc).mpr M.kernel)
  have H := V.atPoint t ht hm hp h₁ h₂ M.equations
  let E := V.tests t ht hm hc hh
  have hc' := stabilized hd hp V.links hl V.kernel V.killed E.residualTag
    E.residualMatrix E.residualCyclo (V.at_old t ht) hm
  refine jet_slope hi hp₀ hc' j ?_
  apply H.frob_slot E u a j hu (V.duality.specialize h₁ hp.bound).1 V.duality.boundary
  subst h
  exact Ad

end Presentation
end BUFM.Polar

end
end
