import CoreBatch00476
import CoreBatch00442
import BUFM.ProfiniteDimension
import BUFM.EigenSigns
import BUFM.FinitePatch
import BUFM.MarkedBase
import BUFM.RawOperators
import CoreBatch00400
import CoreBatch00441
import BUFM.UnrestrictedLift


-- BUFM.WeightCount
section






/-! # Dimensions of the weight algebra and of the ambient word space -/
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


abbrev Parameters (N : Marking L p ρ C hS A) (X : FullSpace L p b ι O) :=
  X.WeightIndex ⊕ (N.J × Fin (Fintype.card ι))

abbrev WeightAlgebra (N : Marking L p ρ C hS A) (X : FullSpace L p b ι O) :=
  MvPowerSeries (N.Parameters X) O

abbrev weightDim (N : Marking L p ρ C hS A) (X : FullSpace L p b ι O) :=
  1 + Fintype.card (N.Parameters X)

abbrev frameDim (_N : Marking L p ρ C hS A) := Fintype.card T * Fintype.card ι ^ 2

omit [IsLocalRing O] in
theorem balance_weights (h : (∑ i, X.deg i) = Fintype.card L.real.W) :
    N.weightDim X + N.frameDim = N.fullDim 1 := by
  simp only [weightDim,frameDim,Parameters,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
    X.weight_count,h,fullDim]
  ring

variable [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]

theorem base_dim (CA : CommutativeAlgebra.{u}) (hp : Irreducible π) :
    ringKrullDim (N.WeightAlgebra X) = ↑(N.weightDim X) := by
  exact CA.dim O (N.Parameters X) (d := 1) (by rw [Nat.cast_one]; exact dim_dvr CA hp)

theorem space_dim [Fintype N.letters] (CA : CommutativeAlgebra.{u}) (hp : Irreducible π) :
    ringKrullDim (Ambient.Space N X) =
      ((N.weightDim X + N.frameDim + Fintype.card N.letters * Fintype.card ι ^ 2 : ℕ) : WithBot ℕ∞) := by
  obtain ⟨_,_⟩ := CA.complete O N.coords
  have h := CA.dim O N.coords (d := 1) (by rw [Nat.cast_one]; exact dim_dvr CA hp)
  unfold Ambient.Space
  rw [CA.dim _ _ h]
  congr 1
  simp only [weightDim,frameDim,Parameters,coords,Position,Fintype.card_sum,Fintype.card_prod]
  ring

end Marking
end BUFM.Primes

end
end


-- BUFM.AmbientBase
section



/-! # The actual weight extension on the ambient word algebra -/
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
abbrev weightC (N : Marking L p ρ C hS A) (X : FullSpace L p b ι O) :=
  MvPowerSeries.C (N.Parameters X) O

abbrev wVar (N : Marking L p ρ C hS A) (X : FullSpace L p b ι O) (k : X.WeightIndex) :
    N.WeightAlgebra X := 1 + MvPowerSeries.X (.inl k)
abbrev mVar (N : Marking L p ρ C hS A) (X : FullSpace L p b ι O) (k : N.J)
    (l : Fin (Fintype.card ι)) : N.WeightAlgebra X :=
  MvPowerSeries.X (.inr (k,l))

structure WeightMap (W : D.Projection V) where
  hom : N.WeightAlgebra X →+* Space N X
  flat : Flat hom
  coeff : hom.comp (weightC N X) = W.base
  weight : ∀ k, hom (wVar N X k) = W.weight k
  mark : ∀ k l, hom (mVar N X k l) = W.markValue k l

theorem center_small (D : N.Ambient e χ j i) (k : N.J × Fin (Fintype.card ι)) :
    D.M.c (.inr (.inr k)) ∈ maximalIdeal O := by
  rw [← residue_eq_zero_iff,D.centers]
  change j (residue R ((0 : Polynomial R).coeff _)) = 0
  rw [Polynomial.coeff_zero,_root_.map_zero,_root_.map_zero]

theorem weight_map [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O]
    [Finite (ResidueField O)] (W : D.Projection V)
    (CA : CommutativeAlgebra.{u}) (DP : DepthCriteria.{u}) :
    Nonempty (WeightMap W) := by
  letI : Fintype N.letters := Fintype.ofFinite _
  obtain ⟨r,hf,he,hw,hm⟩ := marked_base (σ := X.WeightIndex) (α := N.letters × ι × ι)
    (β := T × ι × ι) CA DP _ (center_small D)
  refine ⟨r,hf,he,?_,?_⟩
  · intro k
    rw [wVar,_root_.map_add,_root_.map_one,hw]
    rfl
  intro k l
  rw [markValue,← D.M.raw.mark]
  exact hm (k,l)

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.TraceCoordinatesRing
section



/-! # The trace-symbol algebra and the map to the word representation -/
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

open Patch.RawRing
abbrev Symbols (D : N.Ambient e χ j i) (X : FullSpace L p b ι O) :=
  Patch.RawRing (N.WeightAlgebra X) D.Even (ι × ι)
namespace Projection
abbrev scalar (D : N.Ambient e χ j i) (X : FullSpace L p b ι O) :=
  algebraMap (N.WeightAlgebra X) (D.Symbols X)
abbrev inO (D : N.Ambient e χ j i) (X : FullSpace L p b ι O) :=
  (scalar D X).comp (weightC N X)
abbrev inWeight (D : N.Ambient e χ j i) (X : FullSpace L p b ι O) :=
  scalar D X ∘ wVar N X
abbrev inMark (D : N.Ambient e χ j i) (X : FullSpace L p b ι O) (k : N.J) :=
  scalar D X ∘ mVar N X k

def read (M : WeightMap W) : D.Symbols X →+* Space N X :=
  readAt M.hom (fun g ↦ (W.rep g).trace) W.frameValue

theorem read_base (M : WeightMap W) (x : N.WeightAlgebra X) :
    read M (scalar D X x) = M.hom x := on_base x

theorem read_coords (M : WeightMap W) :
    Coordinates W (read M) (inO D X) Patch.RawRing.frame symbol (inWeight D X) (inMark D X) := by
  refine ⟨fun _ ↦ on_trace _,?_,fun _ ↦ on_frame _,?_,?_⟩
  · exact RingHom.ext fun x ↦ (read_base _ _).trans (DFunLike.congr_fun M.coeff x)
  · intro x
    exact (read_base _ _).trans (M.weight x)
  · intro k l
    exact (read_base _ _).trans (M.mark k l)

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.LayerDimension
section


/-! # Dimension of the support from the finite eigensystems and incidence -/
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

variable {d₂ : ℕ → ℕ} [Nonempty ι] [Fintype (Polar.Cells Q)]
    {H₂ : T₂.Family z₂ ι B₂ E₂ K₂}
    [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    [IsDomain S₂] [Algebra S₂ (Space N X)] [Module.Flat S₂ (Space N X)]
    [IsAlgClosed K₂] {ω₂ : Z →* S₂ˣ}

set_option maxHeartbeats 3500000 in
theorem layer_dimension (CA : CommutativeAlgebra.{u}) (CF : Patch.CompleteFinite.{u})
    (RB : Patch.RestrictedBurnside.{u}) (hp : Irreducible π) (hc : Coefficient p (Space N X))
    (C₂ : Coordinates W a₂ l₂ p₂ z₂ w₂ b₂)
    (Z₀ : FiniteLevels S₀ c d₂ H₂ l₂ p₂ w₂ b₂)
    (laws : Patch.System.Family.Signs e (Point.tags.comp D.M.raw.t) N.words.real ω₂ H₂)
    (hν : ∀ z, algebraMap S₂ (Space N X) (ω₂ z).val = W.base (χ z).val)
    (hj : ∀ s, a₂ (algebraMap S₂ V₂ s) = algebraMap S₂ (Space N X) s)
    (ht : Patch.Determines T₂.op a₂ p₂ z₂)
    (hn : ringKrullDim S₂ = ↑(N.weightDim X))
    {I' : Ideal (Space N X)} (pure : PureOn I' W.omega (N.weightDim X + N.frameDim))
    (inc : ∀ P₀, Ideal.IsPrime P₀ → W.omega P₀ → T₂.support a₂ ≤ P₀ → I' ≤ P₀) :
    T₂.RelativeDimension a₂ W.omega N.frameDim := by
  haveI : IsDomain (Space N X) := NoZeroDivisors.to_isDomain _
  haveI := hc.noetherian
  haveI := hc.complete
  haveI := hc.residue
  haveI := toward_finite (algebraMap S₂ (Space N X))
  haveI := toward_finite W.incl
  letI : Fintype N.letters := Fintype.ofFinite _
  let σ := Patch.pushWord W.incl D.M.raw.t
  have ha : AdicPoints σ := D.M.raw.adic.push W.incl (fun _ ↦ rfl)
  have he (x) : (σ x).tag = (Point.tags.comp D.M.raw.t) x := rfl
  exact T₂.profinite_dimension (u := N.words.B.w) (h₀ := Letters.real) (p := p₂)
    CA.heights CF RB (H₂.laws laws) hν he ha D.M.dense hj Z₀.anchor ht
    (H₂.traces Z₀.lc) C₂.trace (fun _ _ ho ↦ spans laws.full ho.1.1)
    (space_dim CA hp) (fun _ _ _ h ho ↦ omega_up ho h) pure hn inc

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.RecordExists
section



/-! # Recording a framed global point in the ambient power series space -/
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
variable {P₁ : ι → ι → Prop} {e₁ : Symmetry P₁ Z} {l : O →+* Λ}
    {B₀ : X.Frames Λ} {u : Space N X →+* Λ}
    {t₁ : N.words.B.U →* Point e₁ ω} {Y₁ : T → Point e₁ ω}

omit [Finite (ResidueField Λ)] in
theorem record_at (W : D.Projection V) (S₀ : X.Directions)
    (h : Global N.words.m N.run.seq.kernels i t₁ Y₁ g₀)
    (hn : N.Near χ D.M.c l t₁ Y₁ g₀) (hr : N.fitted t₁ Y₁ r)
    (hz : X.OrdinaryBasis r B₀)
    (ho : l π = 0 → ∀ k : X.s, r k (X.away k).τ = 1) :
    ∃ u : Space N X →+* Λ, u.comp W.base = l ∧ W.Recorded S₀ u t₁ Y₁ g₀ r B₀ := by
  letI : Fintype N.letters := Fintype.ofFinite _
  let z (s : N.coords) := record N.words.B.w t₁ Y₁ g₀ s - l (D.M.c s)
  obtain ⟨a,ha,he⟩ := at_complete (maximalIdeal Λ) l z hn.2.2
  let y := FullSpace.prescribed S₀ r B₀
  obtain ⟨u,hu,hx⟩ := at_complete (maximalIdeal Λ) a (fun w ↦ y w - 1) (hz.small S₀)
  have hb : u.comp W.incl = a := RingHom.ext hu
  have hc : u.comp W.base = l := by
    rw [base,← RingHom.comp_assoc]
    exact (congrArg (fun f : MvPowerSeries N.coords O →+* Λ ↦
      f.comp (MvPowerSeries.C _ O)) hb).trans (RingHom.ext ha)
  refine ⟨u,hc,h,by rw [hc]; exact hn,hr,hz,by rw [hc]; exact ho,?_,?_⟩
  · intro s
    rw [hb,translated,_root_.map_add,ha,he]
    exact (add_sub_cancel _ _).symm
  funext w
  rw [Function.comp_apply,weight,_root_.map_add,_root_.map_one,hx]
  exact (add_sub_cancel _ _).symm

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.TraceLayers
section



/-! # Size of a patched module over the polynomial algebra of trace symbols -/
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

open Patch.RawRing
namespace Projection
variable {κ : Type u} [Fintype κ] [DecidableEq κ]
    [IsNoetherianRing (N.WeightAlgebra X)]
    [IsAdicComplete (maximalIdeal (N.WeightAlgebra X)) (N.WeightAlgebra X)]
    [Finite (ResidueField (N.WeightAlgebra X))]
    {I₂ : ℕ → Ideal (N.WeightAlgebra X)}
    {T₂ T₃ : Patch.System (D.Symbols X) κ I₂}
    {d₂ : ℕ → ℕ} [Nonempty ι] [Fintype (Polar.Cells Q)]

structure Layers (S₀ : X.Directions) (c : Choice) (d₂ : ℕ → ℕ)
    (T₂ : Patch.System (D.Symbols X) κ I₂) where
  B : ℕ → Type u
  E : ℕ → Type u
  K : Type u
  [ring : ∀ n, CommRing (B n)]
  [field : Field K]
  [closed : IsAlgClosed K]
  [inf : Infinite K]
  H : T₂.Family Patch.RawRing.symbol ι B E K
  signs : Patch.System.Family.Signs e (Point.tags.comp D.M.raw.t) N.words.real
    (Polar.induced (weightC N X) χ) H
  levels : FiniteLevels S₀ c d₂ H (inO D X) Patch.RawRing.frame (inWeight D X) (inMark D X)

attribute [instance] Layers.ring Layers.field Layers.closed Layers.inf

variable [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    (CA : CommutativeAlgebra.{u}) (CF : Patch.CompleteFinite.{u})
    (RB : Patch.RestrictedBurnside.{u}) (hp : Irreducible π) (hc : Coefficient p (Space N X))
    (M : WeightMap W)

include CA CF RB hp hc

set_option maxHeartbeats 3500000 in
theorem Layers.dimension (H : Layers S₀ c d₂ T₂)
    {I' : Ideal (Space N X)} (pure : PureOn I' W.omega (N.weightDim X + N.frameDim))
    (inc : ∀ P₀, Ideal.IsPrime P₀ → W.omega P₀ → T₂.support (read M) ≤ P₀ → I' ≤ P₀) :
    T₂.RelativeDimension (read M) W.omega N.frameDim := by
  letI := M.hom.toAlgebra
  haveI : Module.Flat (N.WeightAlgebra X) (Space N X) := M.flat
  haveI : IsDomain (N.WeightAlgebra X) := NoZeroDivisors.to_isDomain _
  exact layer_dimension CA CF RB hp hc (read_coords M) H.levels H.signs
    (fun z ↦ DFunLike.congr_fun M.coeff (χ z).val) (read_base M)
    (Patch.RawRing.determines T₂.op _ _) (base_dim CA hp) pure inc

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.RecordedRecovery
section



/-! # Recovering the prescribed matrices after refining the pattern -/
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
    [IsNoetherianRing Λ] [Finite (ResidueField Λ)] [IsHausdorff (maximalIdeal Λ) Λ]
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
variable {P₁ : ι → ι → Prop} {e₁ : Symmetry P₁ Z} {l : O →+* Λ}
    {B₀ : X.Frames Λ} {u : Space N X →+* Λ}
    {t₁ : N.words.B.U →* Point e₁ ω} {Y₁ : T → Point e₁ ω}

variable (z : W.Recorded S₀ u t₁ Y₁ g₀ r B₀) (h : Refines e₁ e)

include z h

theorem Recorded.recover :
    D.M.raw.repr (u.comp W.incl) (μ := ω) z.near.1 = (h.extend ω).comp t₁ ∧
    D.M.raw.frames (u.comp W.incl) (μ := ω) z.near.1 = h.extend ω ∘ Y₁ ∧
    D.M.raw.marks (u.comp W.incl) = g₀ := by
  haveI := toward_finite (u.comp W.incl)
  exact D.M.raw.recover_adic _ _ D.M.dense _ _ _ (h.adic_extend z.equations.cont)
    (fun k ↦ (D.tags _).trans (z.near.2.1 _)) z.equations.tag
    (fun k ↦ (z.equations.at_aux k).degree)
    (fun s ↦ (z.recorded s).symm.trans (h.record_extend s).symm)

theorem Recorded.matrix (g : N.words.B.U) :
    u.mapMatrix (W.ambientMatrix g) = (t₁ g).mat.val := by
  exact congrArg (fun t : N.words.B.U →* Point e ω ↦ (t g).mat.val) (z.recover h).1

theorem Recorded.eval (a : Λ →+* D₁) (g : D.Even) :
    W.evalRep (a.comp u) g = a.mapMatrix (t₁ g.val).mat.val := by
  rw [← z.matrix h g.val]
  rfl

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.LayerComparison
section


/-! # Finiteness on a terminal block from two systems of trace actions -/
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

open Patch.RawRing
namespace Projection
variable {κ : Type u} [Fintype κ] [DecidableEq κ]
    [IsNoetherianRing (N.WeightAlgebra X)]
    [IsAdicComplete (maximalIdeal (N.WeightAlgebra X)) (N.WeightAlgebra X)]
    [Finite (ResidueField (N.WeightAlgebra X))]
    {I₂ : ℕ → Ideal (N.WeightAlgebra X)}
    {T₂ T₃ : Patch.System (D.Symbols X) κ I₂}
    {d₂ : ℕ → ℕ} [Nonempty ι] [Fintype (Polar.Cells Q)]

variable [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    (CA : CommutativeAlgebra.{u}) (CF : Patch.CompleteFinite.{u})
    (RB : Patch.RestrictedBurnside.{u}) (hp : Irreducible π) (hc : Coefficient p (Space N X))
    (M : WeightMap W)

variable [Finite Z] {u' : Space N X →+* O} {Ξ : Type u}
    {C₀ C₁ : V.Label → Ideal (Space N X)} {Cχ : Ideal (Space N X)}
    (Δ₀ : FlagFamily.System p (W.family S₀) W.old)

structure FirstVector (M : WeightMap W) (T₂ : Patch.System (D.Symbols X) κ I₂)
    (u' : Space N X →+* O) where
  A : D.Symbols X → Matrix κ κ O
  special : Patch.Specializes (u'.comp M.hom) (maximalIdeal O) T₂.act A
  v : κ → O
  ne : v ≠ 0
  eigen : ∀ x, (A x).mulVec v = u' (read M x) • v

structure LastBlock (M : WeightMap W) (u₁ : Space N X →+* D₁) (s : ι → Ξ) : Prop where
  base : maximalIdeal (N.WeightAlgebra X) ≤ RingHom.ker (u₁.comp M.hom)
  block : ∀ i j, s i = s j → Matrix.stdBasisMatrix i j 1 ∈ matrixSpan (W.evalRep u₁)
  col : ∀ g i j k, W.evalRep u₁ g i j ≠ 0 → W.evalRep u₁ g k j ≠ 0 → s k = s i

include CA CF RB hp hc

set_option maxHeartbeats 3800000 in
theorem layer_comparison
    (hd : Diagonal N.run.seq.kernels d₂)
    (ht : Layers S₀ .trivial d₂ T₂) (hz : Layers S₀ .distinct d₂ T₃)
    (cong : Patch.Congruent (Ideal.span {weightC N X π}) T₂.act T₃.act)
    (first : FirstVector M T₂ u') (s : ι → Ξ) (last : LastBlock M u₁ s)
    (geom : Comparison V.first (Δ₀.image V.left) (Δ₀.single V.right)
      (RingHom.ker u') (RingHom.ker u₁) C₀ C₁ Cχ (W.base π) W.omega
      (N.weightDim X + N.frameDim)) :
    (Set.range (W.evalRep u₁)).Finite := by
  haveI : IsDomain (N.WeightAlgebra X) := NoZeroDivisors.to_isDomain _
  haveI := Coefficient.residue hc
  haveI := toward_finite W.base
  haveI : Finite (ResidueField O) := Finite.of_injective _
    (ResidueField.map W.base).injective
  haveI := toward_finite (u'.comp M.hom)
  have hσ : maximalIdeal _ ≤ Ideal.comap (u'.comp M.hom) (maximalIdeal O) :=
    Ideal.map_le_iff_le_comap.mp (Curves.map_local _)
  have h₀ := trivial_support RB hc ht.signs.full hd (read_coords M) Δ₀ ht.levels
  have h₁ := distinct_support RB hc hz.signs.full hd (read_coords M) Δ₀ hz.levels
  have dim₀ := Layers.dimension CA CF RB hp hc M ht geom.z₁ h₀
  have dim₁ := Layers.dimension CA CF RB hp hc M hz geom.zχ h₁
  let l := Ideal.Quotient.lift (maximalIdeal _) (u₁.comp M.hom)
    (fun _ hx ↦ RingHom.mem_ker.mp (last.base hx))
  refine Patch.finite_patch (i₀ := V.first) (C₁ := C₀) (C := C₁) (Cχ := Cχ) T₂ T₃ (read M) u' u₁ (weightC N X π) cong
    _ hσ first.A first.special first.v first.ne first.eigen (base_dim CA hp)
    ?_ dim₀ dim₁ h₀ h₁ l ?_ _ ?_ s last.block last.col
  · have he : read M (scalar D X (weightC N X π)) = W.base π :=
      DFunLike.congr_fun (read_coords M).coeff π
    rw [← he] at geom
    exact geom
  · intro x
    exact congrArg u₁ (read_base M x)
  intro g
  exact ⟨symbol g,(congrArg u₁ ((read_coords M).trace g)).trans
    (AddMonoidHom.map_trace u₁ (W.rep g))⟩

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.RecordedEquations
section



/-! # The initial global equations and the exact framed matrices -/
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
    [IsNoetherianRing Λ] [Finite (ResidueField Λ)] [IsHausdorff (maximalIdeal Λ) Λ]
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
variable {P₁ : ι → ι → Prop} {e₁ : Symmetry P₁ Z} {l : O →+* Λ}
    {B₀ : X.Frames Λ} {u : Space N X →+* Λ}
    {t₁ : N.words.B.U →* Point e₁ ω} {Y₁ : T → Point e₁ ω}

variable (z : W.Recorded S₀ u t₁ Y₁ g₀ r B₀) (h : Refines e₁ e)
    {Ξ : Type u} {label : ι → Ξ} {α : Λ →+* D₁}

include z h

theorem Recorded.ideal : W.ideal true ≤ RingHom.ker u := by
  obtain ⟨ht,hy,hg⟩ := z.recover h
  have he := h.global_extend z.equations
  apply (W.equation _ _).mpr
  apply (D.M.raw.global_iff _ (μ := ω) z.near.1 _ _ _ _ D.M.tags).mpr
  rw [← hg,← ht,← hy] at he
  refine ⟨he.kernel,he.anchor,fun _ ↦ he.at_aux,?_⟩
  intro v
  rw [ht,hy,hg,h.record_extend]
  exact (z.recorded v).symm

theorem Recorded.at_local (k : T) (x : L.oldGroup k) :
    (u.comp W.incl).mapMatrix (D.M.framedAt k x).mat.val = (r k x).val := by
  obtain ⟨ht,hy,_⟩ := z.recover h
  let a := Point.map e (u.comp W.incl) (μ := ω)
    (ν := Polar.induced (MvPowerSeries.C N.coords O) χ) z.near.1
  have eq : a (D.M.framedAt k x) = h.extend ω
      (Sequence.inFrame (A := N.words) N.words.m t₁ Y₁ k x) := by
    rw [framedAt,_root_.map_mul,_root_.map_mul,_root_.map_inv]
    have he : a (D.M.raw.Y k) = h.extend ω (Y₁ k) := congrFun hy k
    have hf : a (D.M.raw.t (N.words.m.localWord k x)) =
        h.extend ω (t₁ (N.words.m.localWord k x)) := DFunLike.congr_fun ht _
    rw [he,hf,Sequence.inFrame,_root_.map_mul,_root_.map_mul,_root_.map_inv]
  exact (congrArg (fun t ↦ t.mat.val) eq).trans (congrArg Units.val (z.local_rep k x))

theorem Recorded.flag : W.point S₀ u B₀ :=
  (FullSpace.flag_iff (fun k x ↦ z.at_local h k x) z.special.cont).mpr
    ⟨z.special.at_p,z.weights⟩

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end
