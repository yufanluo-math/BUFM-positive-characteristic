import CoreBatch00543
import CoreBatch00542
import BUFM.TraceCongruence
import BUFM.StableWord
import BUFM.FiniteComparison
import BUFM.SimultaneousLevels
import BUFM.IntegralMarks


-- BUFM.InitialData
section




/-! # Intrinsic matrix criteria for the initial characteristic-zero point -/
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
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {H₀ : Subgroup F.Γ}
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
variable (H : N.FullHypotheses X e χ G gap) {D : N.Ambient e χ H.j i}
    {q : MvPowerSeries N.coords O →+* Λ}

variable {W : D.Projection V} {S₀ : X.Directions} {D₁ : Type u} [Field D₁]
    {u₁ : Space N X →+* D₁} {P₀ : Ideal (Space N X)}
open Incidence
set_option maxHeartbeats 1500000

open Patch.RawRing
namespace Projection
variable [Fintype (Polar.Cells Q)]

variable [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    (CA : CommutativeAlgebra.{u}) (CF : Patch.CompleteFinite.{u})
    (RB : Patch.RestrictedBurnside.{u}) (hp : Irreducible π)
    (M : WeightMap W)


variable {t₀ : N.words.B.U →* Point e χ} {Y₀ : T → Point e χ}
    {r₀ : Reps L ι O} {B₀ : X.Frames O} {u' : Space N X →+* O}

structure InitialData (W : D.Projection V) (S₀ : X.Directions)
    (t₀ : N.words.B.U →* Point e χ) (Y₀ : T → Point e χ)
    (r₀ : Reps L ι O) (B₀ : X.Frames O) : Prop where
  equations : Global N.words.m N.run.seq.kernels i t₀ Y₀ 0
  near : N.Near χ D.M.c (RingHom.id O) t₀ Y₀ 0
  local_rep : N.fitted t₀ Y₀ r₀
  flag : X.OrdinaryBasis r₀ B₀
  parameter : π ≠ 0
  distinct : X.distinctWeights (FullSpace.prescribed S₀ r₀ B₀)
  regular : ∀ k : N.J, Discriminant.value (t₀ (N.words.m.frob k)).mat.val ≠ 0
  spread : ∃ ys : Polar.Cells Q → N.words.B.U, (∀ a, N.base.q (N.run.v (ys a)) = 1) ∧
    basisDet Q (fun a ↦ (t₀ (ys a)).mat.val) ≠ 0 ∧
    ∀ (k : X.t) (x : L.oldGroup k) (j b : ι), ∃ a ∈ maximalIdeal O,
      ((r₀ k x).val - 1) j b = basisDet Q (fun t ↦ (t₀ (ys t)).mat.val) ^ 8 * a

theorem InitialData.realize [Finite (ResidueField O)]
    (B : InitialData H W S₀ t₀ Y₀ r₀ B₀) :
    ∃ u', AtZero H (W := W) S₀ u' ∧ W.Recorded S₀ u' t₀ Y₀ 0 r₀ B₀ := by
  obtain ⟨u',hb,z⟩ := record_at W S₀ B.equations B.near B.local_rep B.flag
    (fun h ↦ (B.parameter h).elim)
  have h : Refines e e := ⟨fun _ _ ↦ id,rfl,rfl⟩
  obtain ⟨ys,hy,hd,hc⟩ := B.spread
  exact ⟨u',⟨hb,z.ideal h,⟨B₀,z.flag h⟩,z.close h ys hy hd hc,z.separated B.distinct,
    z.disc h B.regular⟩,z⟩

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.InitialWeight
section



/-! # Evaluation at the first weight and zero auxiliary parameters -/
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
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {H₀ : Subgroup F.Γ}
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
variable (H : N.FullHypotheses X e χ G gap) {D : N.Ambient e χ H.j i}
    {q : MvPowerSeries N.coords O →+* Λ}

variable {W : D.Projection V} {S₀ : X.Directions} {D₁ : Type u} [Field D₁]
    {u₁ : Space N X →+* D₁} {P₀ : Ideal (Space N X)}
open Incidence
set_option maxHeartbeats 1500000

open Patch.RawRing
namespace Projection
variable [Fintype (Polar.Cells Q)]

variable [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    (CA : CommutativeAlgebra.{u}) (CF : Patch.CompleteFinite.{u})
    (RB : Patch.RestrictedBurnside.{u}) (hp : Irreducible π)
    (M : WeightMap W)


variable {t₀ : N.words.B.U →* Point e χ} {Y₀ : T → Point e χ}
    {r₀ : Reps L ι O} {B₀ : X.Frames O} {u' : Space N X →+* O}


structure InitialWeight (S₀ : X.Directions) (r₀ : Reps L ι O) (B₀ : X.Frames O)
    (σ : N.WeightAlgebra X →+* O) : Prop where
  coeff : σ.comp (weightC N X) = RingHom.id O
  weight : ∀ w, σ (wVar N X w) = FullSpace.prescribed S₀ r₀ B₀ w
  mark : ∀ k l, σ (mVar N X k l) = 0

variable [Finite (ResidueField O)] {σ : N.WeightAlgebra X →+* O}

omit [IsNoetherianRing (MvPowerSeries N.coords O)] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O] [Fintype (Polar.Cells Q)] in
theorem InitialWeight.ext [IsHausdorff (maximalIdeal O) O] {τ : N.WeightAlgebra X →+* O}
    (h : InitialWeight S₀ r₀ B₀ σ) (h' : InitialWeight S₀ r₀ B₀ τ) : σ = τ := by
  apply variables_ext (h.coeff.trans h'.coeff.symm)
  rintro (k|⟨k,l⟩)
  · have he := (h.weight k).trans (h'.weight k).symm
    simpa only [wVar,_root_.map_add,_root_.map_one,add_right_inj] using he
  exact (h.mark k l).trans (h'.mark k l).symm

omit [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)] [Fintype (Polar.Cells Q)] in
theorem Recorded.initial_weight (z₀ : W.Recorded S₀ u' t₀ Y₀ 0 r₀ B₀)
    (hb : u'.comp W.base = RingHom.id O) : InitialWeight S₀ r₀ B₀ (u'.comp M.hom) := by
  refine ⟨by rw [RingHom.comp_assoc,M.coeff,hb],?_,?_⟩
  · intro w
    rw [RingHom.comp_apply,M.weight]
    exact (congrFun z₀.weights w).symm
  intro k l
  rw [RingHom.comp_apply,M.mark,z₀.mark]
  exact Polynomial.coeff_zero _

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.FirstTrace
section



/-! # Identifying the initial specialization and the eigenvector from the fixed ordinary level -/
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
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {H₀ : Subgroup F.Γ}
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
variable (H : N.FullHypotheses X e χ G gap) {D : N.Ambient e χ H.j i}
    {q : MvPowerSeries N.coords O →+* Λ}

variable {W : D.Projection V} {S₀ : X.Directions} {D₁ : Type u} [Field D₁]
    {u₁ : Space N X →+* D₁} {P₀ : Ideal (Space N X)}
open Incidence
set_option maxHeartbeats 1500000

open Patch.RawRing
namespace Projection
variable {κ : Type u} [Fintype κ] [DecidableEq κ]
    {I₂ : ℕ → Ideal (N.WeightAlgebra X)}
    {T₂ T₃ : Patch.System (D.Symbols X) κ I₂}
    {d₂ : ℕ → ℕ} [Fintype (Polar.Cells Q)]

variable [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    (CA : CommutativeAlgebra.{u}) (CF : Patch.CompleteFinite.{u})
    (RB : Patch.RestrictedBurnside.{u}) (hp : Irreducible π)
    (M : WeightMap W)


variable {t₀ : N.words.B.U →* Point e χ} {Y₀ : T → Point e χ}
    {r₀ : Reps L ι O} {B₀ : X.Frames O} {u' : Space N X →+* O}


structure FixedForm (S₀ : X.Directions) (T₂ : Patch.System (D.Symbols X) κ I₂)
    (t₀ : N.words.B.U →* Point e χ) (r₀ : Reps L ι O) (B₀ : X.Frames O) where
  σ : N.WeightAlgebra X →+* O
  first : InitialWeight S₀ r₀ B₀ σ
  v : κ → O
  ne : v ≠ 0
  trace : ∀ g : D.Even, ∃ A : Matrix κ κ O,
    Patch.StableAt σ (maximalIdeal O) T₂.act (symbol g) A ∧
    A.mulVec v = (t₀ g.val).mat.val.trace • v

set_option maxHeartbeats 2100000 in
theorem start_from_form [Finite (ResidueField O)]
    (B : InitialData H W S₀ t₀ Y₀ r₀ B₀) (ht : Layers S₀ .trivial d₂ T₂)
    (F : FixedForm H S₀ T₂ t₀ r₀ B₀) :
    ∃ u', AtZero H (W := W) S₀ u' ∧ Nonempty (FirstVector M T₂ u') := by
  obtain ⟨u,h₀,z⟩ := B.realize H
  have h : Refines e e := ⟨fun _ _ ↦ id,rfl,rfl⟩
  have he := F.first.ext (z.initial_weight H M h₀.base)
  have ha (c) : (u.comp (read M)) (scalar D X c) = (u.comp M.hom) c :=
    congrArg u (read_base M c)
  have hs (g : D.Even) : Patch.EigenAt (u.comp M.hom) (maximalIdeal O) T₂.act
      (u.comp (read M)) F.v (symbol g) := by
    obtain ⟨A,hA,hv⟩ := F.trace g
    rw [he] at hA
    exact ⟨A,hA,by rw [RingHom.comp_apply,z.trace h M]; exact hv⟩
  obtain ⟨A,hA,hv⟩ := Patch.trace_eigen ha ht.levels.zero (z.anchor H.full M) hs
  exact ⟨u,h₀,⟨A,hA,F.v,F.ne,hv⟩⟩

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.FixedAction
section




/-! # Comparison with the fixed hyperspecial lattice -/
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
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {H₀ : Subgroup F.Γ}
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
variable {H : N.FullHypotheses X e χ G gap} {D : N.Ambient e χ H.j i}
    {q : MvPowerSeries N.coords O →+* Λ}

variable {W : D.Projection V} {S₀ : X.Directions} {D₁ : Type u} [Field D₁]
    {u₁ : Space N X →+* D₁} {P₀ : Ideal (Space N X)}
open Incidence
set_option maxHeartbeats 1500000

open Patch.RawRing
namespace Projection
variable {κ : Type u} [Fintype κ] [DecidableEq κ]

    {I₂ : ℕ → Ideal (N.WeightAlgebra X)}
    {d₂ : ℕ → ℕ} [Nonempty ι]

open Filter
variable {K₂ : Type u} [Field K₂]

    {I₃ : Ideal (N.WeightAlgebra X)} {Y₂ : Level D κ K₂ I₃}
    {Y₃ : ∀ n, Level D κ K₂ (I₂ n)}

variable [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    {t₀ : N.words.B.U →* Point e χ} {r₀ : Reps L ι O} {B₀ : X.Frames O}

structure FixedAction (N : Marking L p ρ C hS A) (X : FullSpace L p b ι O) (κ : Type u) [Fintype κ] [DecidableEq κ] where
  σ : N.WeightAlgebra X →+* O
  v : κ → O
  ne : v ≠ 0
  a : N.base.Γ → Matrix κ κ O
  lc : ∀ k : ℕ, IsLocallyConstant (Patch.proj (maximalIdeal O ^ k) ∘ a)

namespace FixedAction
variable (F₀ : FixedAction N X κ)

def matchesAt (F₀ : FixedAction N X κ) (n m : ℕ) (Y : Level D κ K₂ I₃) :=
  ∀ g : D.Even, Patch.TestsAt F₀.σ I₃ (maximalIdeal O^(n+1)) (Y.act (symbol g))
    (F₀.a (N.run.seq.u m g.val))

def fixed (F₀ : FixedAction N X κ)
    (hc : Patch.Cofinal (maximalIdeal (N.WeightAlgebra X)) I₂)
    (hd : Diagonal N.run.seq.kernels d₂)
    (h₀ : InitialWeight S₀ r₀ B₀ F₀.σ)
    (he : ∀ g : D.Even, (F₀.a (N.run.v g.val)).mulVec F₀.v =
      (t₀ g.val).mat.val.trace • F₀.v)
    (hy : ∀ n, F₀.matchesAt n (d₂ n) (Y₃ n)) :
    FixedForm H S₀ (Patch.Sample.system Y₃ hc) t₀ r₀ B₀ where
  σ := F₀.σ
  first := h₀
  v := F₀.v
  ne := F₀.ne
  trace g := by
    have hg := ((N.run.tower N.data.points).move.convergence g.val).comp
      hd.growing.tendsto_atTop
    exact ⟨_,Patch.stable_word hg F₀.lc (fun n ↦ hy n g),he g⟩
end FixedAction

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.ClassicalPart
section



/-! # The data supplied by the classical summands before taking the two old types -/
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
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {H₀ : Subgroup F.Γ}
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
variable {H : N.FullHypotheses X e χ G gap} {D : N.Ambient e χ H.j i}
    {q : MvPowerSeries N.coords O →+* Λ}

variable {W : D.Projection V} {S₀ : X.Directions} {D₁ : Type u} [Field D₁]
    {u₁ : Space N X →+* D₁} {P₀ : Ideal (Space N X)}
open Incidence
set_option maxHeartbeats 1500000

open Patch.RawRing
namespace Projection
variable {κ : Type u} [Fintype κ] [DecidableEq κ]

    {I₂ : ℕ → Ideal (N.WeightAlgebra X)}
    {d₂ : ℕ → ℕ} [Nonempty ι]

open Filter
variable {K₂ : Type u} [Field K₂]

    {I₃ : Ideal (N.WeightAlgebra X)} {Y₂ : Level D κ K₂ I₃}
    {Y₃ : ∀ n, Level D κ K₂ (I₂ n)}

variable {l₀ : ℕ} {J₃ : Patch.FiniteHecke p n l₀ (N.WeightAlgebra X) D.Even κ ι K₂}
open Patch.FiniteHecke

structure ClassicalPart (S₀ : X.Directions) (m : ℕ)
    (J₃ : Patch.FiniteHecke p n l₀ (N.WeightAlgebra X) D.Even κ ι K₂) where
  ιO : O →+* J₃.Λ
  y : X.WeightIndex → J₃.Λ
  constants : ∀ t, J₃.u₀ (ιO t) = J₃.l (weightC N X t)
  parameters : ∀ x, J₃.u₀ (y x) = J₃.l (wVar N X x)
  trace : IsLocallyConstant (fun g ↦ J₃.a (Patch.firstCoeff ι J₃.c g))
  kill : ∀ l, ∀ x : D.Even, x.val ∈ N.run.seq.kernels m → J₃.r l x = 1
  dual : ∀ l, ∃ P : GL ι K₂, ∀ g : D.Even,
    J₃.r l (Patch.across (sign D) N.words.real g) =
      P.val * ((J₃.w₀ l (ιO (χ (D.M.raw.t g.val).tag).val)) • (J₃.r l g⁻¹)ᵀ) * P.inv
  ord : ∀ l, ∃ U, FlaggedPoint S₀ (fun k ↦ J₃.r l ∘ D.atOld k) (J₃.w₀ l ∘ y) U
  marks : ∀ k : N.J, J₃.AtMark (D.atFrob k) (D.atInertia k) (mVar N X k)

namespace ClassicalPart
variable {M : J₃.Matrices} (P₀ : ClassicalPart S₀ m J₃) (U' : J₃.Evaluation I₃)

def ofType (P₀ : ClassicalPart S₀ m J₃) (U' : J₃.Evaluation I₃) (c : Choice) :=
  ∀ k : X.s, ∀ l, Patch.IsType U'.z (J₃.w₀ l) → Patch.OldLocal
    (J₃.r l (D.atOld k (X.away k).τ))
    ((J₃.w₀ l).comp P₀.ιO ∘ Patch.System.oldRoots (X.V k) c)

def atLevel (P₀ : ClassicalPart S₀ m J₃) (U' : J₃.Evaluation I₃)
    (M : J₃.Matrices) (ht : P₀.ofType U' c) :
    AtLevel S₀ c m (U'.take M (ι × ι)) where
  lc := U'.continuous_trace _ P₀.trace
  kill l := P₀.kill l.val
  base := (U'.actΛ M _).comp P₀.ιO
  scalar := RingHom.ext fun x ↦ U'.compatible M (P₀.constants x)
  dual l := by
    obtain ⟨P,hP⟩ := P₀.dual l.val
    refine ⟨P,fun g ↦ ?_⟩
    rw [RingHom.comp_apply,U'.at_coeff]
    exact hP g
  typed k l := by
    have he : ((U'.take M (ι × ι)).q l).comp ((U'.actΛ M _).comp P₀.ιO) =
        (J₃.w₀ l.val).comp P₀.ιO := RingHom.ext fun _ ↦ U'.at_coeff M _ l
    rw [he]
    exact ht k l.val l.property
  v := (U'.actΛ M _) ∘ P₀.y
  weight x := U'.compatible M (P₀.parameters x)
  ord l := by
    have he : (U'.take M (ι × ι)).q l ∘ (U'.actΛ M _) ∘ P₀.y =
        J₃.w₀ l.val ∘ P₀.y := funext fun _ ↦ U'.at_coeff M _ l
    rw [he]
    exact P₀.ord l.val
  mixed k h := U'.mixed M (P₀.marks k) h.val

end ClassicalPart

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.OldPair
section



/-! # Comparison of the two types at a single precision -/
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
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {H₀ : Subgroup F.Γ}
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
variable {H : N.FullHypotheses X e χ G gap} {D : N.Ambient e χ H.j i}
    {q : MvPowerSeries N.coords O →+* Λ}

variable {W : D.Projection V} {S₀ : X.Directions} {D₁ : Type u} [Field D₁]
    {u₁ : Space N X →+* D₁} {P₀ : Ideal (Space N X)}
open Incidence
set_option maxHeartbeats 1500000

open Patch.RawRing
namespace Projection
variable {κ : Type u} [Fintype κ] [DecidableEq κ]

    {I₂ : ℕ → Ideal (N.WeightAlgebra X)}
    {d₂ : ℕ → ℕ}

open Filter
variable {K₂ : Type u} [Field K₂]

    {I₃ : Ideal (N.WeightAlgebra X)} {Y₂ : Level D κ K₂ I₃}
    {Y₃ : ∀ n, Level D κ K₂ (I₂ n)}

variable {l₀ : ℕ} {J₃ : Patch.FiniteHecke p n l₀ (N.WeightAlgebra X) D.Even κ ι K₂}
open Patch.FiniteHecke

variable {F₀ : FixedAction N X κ}

structure OldPair (π : O) (S₀ : X.Directions) (F₀ : FixedAction N X κ) (n m : ℕ)
    (I₃ : Ideal (N.WeightAlgebra X))
    (J₃ : Patch.FiniteHecke p (n+1) l₀ (N.WeightAlgebra X) D.Even κ ι K₂) where
  P : ClassicalPart S₀ m J₃
  U : J₃.Evaluation I₃
  V : J₃.Evaluation I₃
  trivial : P.ofType U .trivial
  distinct : P.ofType V .distinct
  same : (Ideal.Quotient.factor (show I₃ ≤ I₃ ⊔ Ideal.span {weightC N X π} from le_sup_left)).comp
    (U.ψ.comp J₃.g) =
    (Ideal.Quotient.factor (show I₃ ≤ I₃ ⊔ Ideal.span {weightC N X π} from le_sup_left)).comp
    (V.ψ.comp J₃.g)
  f : (N.WeightAlgebra X) ⧸ I₃ →+* O ⧸ (maximalIdeal O)^(n+1)
  f' : J₃.A →+* O ⧸ (maximalIdeal O)^(n+1)
  hf : f.comp (Ideal.Quotient.mk I₃) =
    (Ideal.Quotient.mk ((maximalIdeal O)^(n+1))).comp F₀.σ
  comm : f.comp (U.ψ.comp J₃.g) = f'.comp J₃.q
  fixed : ∀ g : D.Even, f'.mapMatrix (J₃.split.L *
      RegularAction.augment J₃.q (J₃.a (Patch.firstCoeff ι J₃.c g)) * J₃.split.P) =
    Patch.proj ((maximalIdeal O)^(n+1)) (F₀.a (N.run.seq.u m g.val))

namespace OldPair
variable {J₄ : Patch.FiniteHecke p (n+1) l₀ (N.WeightAlgebra X) D.Even κ ι K₂}
    (B₃ : OldPair π S₀ F₀ n m I₃ J₄)

abbrev first (B₃ : OldPair π S₀ F₀ n m I₃ J₄) : Level D κ K₂ I₃ :=
  B₃.U.take (J₄.matrices (Nat.succ_pos n)) (ι × ι)

abbrev second (B₃ : OldPair π S₀ F₀ n m I₃ J₄) : Level D κ K₂ I₃ :=
  B₃.V.take (J₄.matrices (Nat.succ_pos n)) (ι × ι)

def left [Nonempty ι] (B₃ : OldPair π S₀ F₀ n m I₃ J₄) : AtLevel S₀ .trivial m B₃.first :=
  B₃.P.atLevel _ _ B₃.trivial
def right [Nonempty ι] (B₃ : OldPair π S₀ F₀ n m I₃ J₄) : AtLevel S₀ .distinct m B₃.second :=
  B₃.P.atLevel _ _ B₃.distinct

theorem matches_fixed : F₀.matchesAt n m B₃.first :=
  fun g ↦ B₃.U.tests _ B₃.f B₃.f' B₃.hf B₃.comm g _ (B₃.fixed g)

theorem congruent (g : D.Even) :
    Patch.descend (show I₃ ≤ I₃ ⊔ Ideal.span {weightC N X π} from le_sup_left)
      (B₃.first.act (symbol g)) =
    Patch.descend (show I₃ ≤ I₃ ⊔ Ideal.span {weightC N X π} from le_sup_left)
      (B₃.second.act (symbol g)) :=
  B₃.U.compare _ B₃.V _ B₃.same g

end OldPair

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.HeckeLevels
section


/-! # Assembling the finite precision comparisons into the two towers -/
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
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {H₀ : Subgroup F.Γ}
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
variable {H : N.FullHypotheses X e χ G gap} {D : N.Ambient e χ H.j i}
    {q : MvPowerSeries N.coords O →+* Λ}

variable {W : D.Projection V} {S₀ : X.Directions} {D₁ : Type u} [Field D₁]
    {u₁ : Space N X →+* D₁} {P₀ : Ideal (Space N X)}
open Incidence
set_option maxHeartbeats 1500000

open Patch.RawRing
namespace Projection
variable {κ : Type u} [Fintype κ] [DecidableEq κ]

    {I₂ : ℕ → Ideal (N.WeightAlgebra X)}
    {d₂ : ℕ → ℕ} [Nonempty ι]

open Filter
variable {K₂ : Type u} [Field K₂]

    {I₃ : Ideal (N.WeightAlgebra X)} {Y₂ : Level D κ K₂ I₃}
    {Y₃ : ∀ n, Level D κ K₂ (I₂ n)}

variable {l₀ : ℕ} {J₃ : Patch.FiniteHecke p n l₀ (N.WeightAlgebra X) D.Even κ ι K₂}
open Patch.FiniteHecke

variable [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    {t₀ : N.words.B.U →* Point e χ} {r₀ : Reps L ι O} {B₀ : X.Frames O}
    {F₀ : FixedAction N X κ}

structure TraceInputs (π : O) (D : N.Ambient e χ H.j i)
    (S₀ : X.Directions) (d₂ : ℕ → ℕ) (I₂ : ℕ → Ideal (N.WeightAlgebra X))
    (κ : Type u) [Fintype κ] [DecidableEq κ]
    (t₀ : N.words.B.U →* Point e χ) (r₀ : Reps L ι O) (B₀ : X.Frames O) where
  diagonal : Diagonal N.run.seq.kernels d₂
  T₂ : Patch.System (D.Symbols X) κ I₂
  T₃ : Patch.System (D.Symbols X) κ I₂
  first : Layers S₀ .trivial d₂ T₂
  second : Layers S₀ .distinct d₂ T₃
  same : ∀ g, Patch.AgreeAt (Ideal.span {weightC N X π}) T₂.act T₃.act (symbol g)
  fixed : FixedForm H S₀ T₂ t₀ r₀ B₀

structure HeckeLevels (π : O) (D : N.Ambient e χ H.j i)
    (S₀ : X.Directions) (d₂ : ℕ → ℕ) (I₂ : ℕ → Ideal (N.WeightAlgebra X))
    (F₀ : FixedAction N X κ) (K₂ : Type u) [Field K₂] where
  hd : Diagonal N.run.seq.kernels d₂
  hc : Patch.Cofinal (maximalIdeal (N.WeightAlgebra X)) I₂
  j : ℕ → ℕ
  data : ∀ n, Patch.FiniteHecke p (n+1) (j n) (N.WeightAlgebra X) D.Even κ ι K₂
  pairs : ∀ n, OldPair π S₀ F₀ n (d₂ n) (I₂ n) (data n)

def HeckeLevels.inputs [IsAlgClosed K₂] [Infinite K₂]
    (Y : HeckeLevels π D S₀ d₂ I₂ F₀ K₂) (hO : Coefficient p O)
    (h₀ : InitialWeight S₀ r₀ B₀ F₀.σ)
    (he : ∀ g : D.Even, (F₀.a (N.run.v g.val)).mulVec F₀.v =
      (t₀ g.val).mat.val.trace • F₀.v) :
    TraceInputs π D S₀ d₂ I₂ κ t₀ r₀ B₀ where
  diagonal := Y.hd
  T₂ := Patch.Sample.system (fun n ↦ (Y.pairs n).first) Y.hc
  T₃ := Patch.Sample.system (fun n ↦ (Y.pairs n).second) Y.hc
  first := assemble Y.hc (fun n ↦ (Y.pairs n).left) hO
  second := assemble Y.hc (fun n ↦ (Y.pairs n).right) hO
  same g := Eventually.of_forall (fun n ↦ (Y.pairs n).congruent g)
  fixed := F₀.fixed Y.hc Y.hd h₀ he (fun n ↦ (Y.pairs n).matches_fixed)

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.AvailableLevels
section



/-! # It suffices to realize each precision at every sufficiently deep set of primes -/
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
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {H₀ : Subgroup F.Γ}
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
variable {H : N.FullHypotheses X e χ G gap} {D : N.Ambient e χ H.j i}
    {q : MvPowerSeries N.coords O →+* Λ}

variable {W : D.Projection V} {S₀ : X.Directions} {D₁ : Type u} [Field D₁]
    {u₁ : Space N X →+* D₁} {P₀ : Ideal (Space N X)}
open Incidence
set_option maxHeartbeats 1500000

open Patch.RawRing
namespace Projection
variable {κ : Type u} [Fintype κ] [DecidableEq κ]

    {I₂ : ℕ → Ideal (N.WeightAlgebra X)}
    {d₂ : ℕ → ℕ}

open Filter
variable {K₂ : Type u} [Field K₂]

    {I₃ : Ideal (N.WeightAlgebra X)} {Y₂ : Level D κ K₂ I₃}
    {Y₃ : ∀ n, Level D κ K₂ (I₂ n)}

variable {l₀ : ℕ} {J₃ : Patch.FiniteHecke p n l₀ (N.WeightAlgebra X) D.Even κ ι K₂}
open Patch.FiniteHecke

variable {F₀ : FixedAction N X κ}

abbrev targetIdeal (N : Marking L p ρ C hS A) (X : FullSpace L p b ι O) (n : ℕ) :=
  (maximalIdeal (N.WeightAlgebra X)) ^ (n+1)

def Available (π : O) (D : N.Ambient e χ H.j i) (S₀ : X.Directions)
    (F₀ : FixedAction N X κ) (K₂ : Type u) [Field K₂] (n m : ℕ) : Prop :=
  ∃ j, ∃ J₄ : Patch.FiniteHecke p (n+1) j (N.WeightAlgebra X) D.Even κ ι K₂,
    Nonempty (OldPair π S₀ F₀ n m (targetIdeal N X n) J₄)

theorem select_levels (h : ∀ n, ∀ᶠ m in atTop, Available π D S₀ F₀ K₂ n m) :
    ∃ d₂, Nonempty (HeckeLevels π D S₀ d₂ (targetIdeal N X) F₀ K₂) := by
  obtain ⟨d₂,hd,hv⟩ := Marked.select_with N.run.seq.kernels N.words.B.free.dense _ h
  unfold Available at hv
  choose j Y hY using hv
  refine ⟨d₂,⟨hd,?_,j,Y,fun n ↦ Classical.choice (hY n)⟩⟩
  intro k
  filter_upwards [eventually_ge_atTop k] with n hn
  exact Ideal.pow_le_pow_right (by omega : k ≤ n+1)

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.AtClassical
section



/-! # The characteristic-zero local statements on one ordinary module -/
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
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {H₀ : Subgroup F.Γ}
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
variable {H : N.FullHypotheses X e χ G gap} {D : N.Ambient e χ H.j i}
    {q : MvPowerSeries N.coords O →+* Λ}

variable {W : D.Projection V} {S₀ : X.Directions} {D₁ : Type u} [Field D₁]
    {u₁ : Space N X →+* D₁} {P₀ : Ideal (Space N X)}
open Incidence
set_option maxHeartbeats 1500000

open Patch.RawRing
namespace Projection
variable {κ : Type u} [Fintype κ] [DecidableEq κ]

    {I₂ : ℕ → Ideal (N.WeightAlgebra X)}
    {d₂ : ℕ → ℕ}

open Filter
variable {K₂ : Type u} [Field K₂]

    {I₃ : Ideal (N.WeightAlgebra X)} {Y₂ : Level D κ K₂ I₃}
    {Y₃ : ∀ n, Level D κ K₂ (I₂ n)}


variable {l₀ : ℕ} [DecidableEq N.J] {F₀ : FixedAction N X κ}
    {J₄ : Patch.IntegralHecke p (n+1) l₀ O D.Even κ ι K₂ N.J X.WeightIndex}
open Patch.IntegralHecke Patch.Truncated
set_option synthInstance.maxHeartbeats 170000
set_option maxHeartbeats 3000000

structure AtClassical (S₀ : X.Directions) (m : ℕ)
    (J₄ : Patch.IntegralHecke p (n+1) l₀ O D.Even κ ι K₂ N.J X.WeightIndex) : Prop where
  trace : IsLocallyConstant (fun g ↦ J₄.modj.mapMatrix (J₄.a₀ (Patch.firstCoeff ι J₄.c g)))
  kill : ∀ l, ∀ x : D.Even, x.val ∈ N.run.seq.kernels m → J₄.r l x = 1
  dual : ∀ l, ∃ P : GL ι K₂, ∀ g : D.Even,
    J₄.r l (Patch.across (sign D) N.words.real g) =
      P.val * ((J₄.w₀ l (J₄.ιO (χ (D.M.raw.t g.val).tag).val)) • (J₄.r l g⁻¹)ᵀ) * P.inv
  ord : ∀ l, ∃ U, FlaggedPoint S₀ (fun k ↦ J₄.r l ∘ D.atOld k) (J₄.w₀ l ∘ J₄.y) U
  marks : ∀ k : N.J, J₄.Piece k (D.atFrob k) (D.atInertia k)

variable {f₄ g₄ : J₄.A →+* Out X.WeightIndex N.J ι O (n+1)}
    {U₄ : J₄.TypeAt f₄} {V₄ : J₄.TypeAt g₄}

def HasOldType (U₄ : J₄.TypeAt f₄) (c : Choice) :=
  ∀ k : X.s, ∀ l, Patch.IsType U₄.z (J₄.w₀ l) → Patch.OldLocal
    (J₄.r l (D.atOld k (X.away k).τ))
    ((J₄.w₀ l).comp J₄.ιO ∘ Patch.System.oldRoots (X.V k) c)

def AtClassical.classicalPart [CharP (ResidueField O) p] (P₀ : AtClassical S₀ m J₄)
    (f₄ g₄ : J₄.A →+* Out X.WeightIndex N.J ι O (n+1)) :
    ClassicalPart S₀ m (J₄.finite (Nat.succ_pos n) f₄ g₄) where
  ιO := J₄.ιO
  y := J₄.y
  constants x := ((J₄.weights (Nat.succ_pos n)).scalars x).symm
  parameters x := ((J₄.weights (Nat.succ_pos n)).weights x).symm
  trace := J₄.lc _ _ _ P₀.trace
  kill := P₀.kill
  dual := P₀.dual
  ord := P₀.ord
  marks k := J₄.atMark _ _ _ k (P₀.marks k)

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end
