import CoreBatch00649
import CoreBatch00703
import CoreBatch00112
import BUFM.SphericalLattice
import BUFM.GoodAtSplit
import CoreBatch00704
import CoreBatch00109


-- BUFM.SplitClassical
section





/-! # The hypotheses at a classical level in terms of the split lattice -/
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




variable (h : Aligned D m)

variable {b' : ℕ} {Ω₀ : Type u} [CommGroup Ω₀] [DecidableEq N.J]
    {J₀ : Patch.ClassicalMatrices p a b' O (subgroup N m) κ ι K₂ N.J X.WeightIndex Ω₀}
    {F₀ : FixedAction N X κ}

open Patch.IntegralModel Patch.Coefficients
variable [DecidableEq X.WeightIndex] {θ : X.WeightIndex → Oˣ} {η : Ω₀ →* Oˣ}
  [IsDomain O] [CharZero O] [IsDiscreteValuationRing O] [Finite (ResidueField O)]
  (hθ : ∀ i, (θ i).val - 1 ∈ maximalIdeal O)
  (hj : n+1 + (n+1-1)*padicValNat p (Patch.NormVal N.J ι) ≤ a)
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 170000

variable [CharP (ResidueField O) p] [Fintype Ω₀] (ha : 2*(n+1) ≤ b')
open Patch.IntegralHecke

variable [TopologicalSpace K₂] [IsTopologicalRing K₂] [T2Space K₂]
variable [TopologicalSpace O]
    {B₂ : Patch.SplitMatrices p a b' O (subgroup N m) κ ι K₂ N.J X.WeightIndex Ω₀}


def SplitOld (h : Aligned D m) (η : Ω₀ →* Oˣ) (c : Choice)
    (B₂ : Patch.SplitMatrices p a b' O (subgroup N m) κ ι K₂ N.J X.WeightIndex Ω₀) :=
  ∀ k : X.s, ∀ l, Assigned η (B₂.w₀ l) → Patch.OldAt
    (B₂.r l) (evenMap h (D.atOld k (X.away k).τ))
    ((B₂.w₀ l).comp (constants _ _ _ p b') ∘ Patch.System.oldRoots (X.V k) c)



structure SplitClassical (h : Aligned D m) (S₀ : X.Directions) (θ : X.WeightIndex → Oˣ)
    (F₀ : FixedAction N X κ)
    (B₂ : Patch.SplitMatrices p a b' O (subgroup N m) κ ι K₂ N.J X.WeightIndex Ω₀) : Prop where
  constants_cont : ∀ l, Continuous ((B₂.w₀ l).comp (constants _ _ _ p b'))
  reps : ∀ l i r, Continuous fun g ↦ B₂.r l g i r
  spherical : ∀ z : Frobenius K, z.v ∉ expand S (N.run.y m) →
    ∀ x : subgroup N m, levelπ N m z.φ⁻¹ = x.val →
    ∃ (u : (Full X.WeightIndex Ω₀ O p b')ˣ), ∃ T s,
      B₂.Good x (Primes.norm z.v) u T s ∧ B₂.agrees (u.val • T 1) (F₀.a (N.M.π z.φ⁻¹))
  dual : ∀ l, ∃ P : GL ι K₂, ∀ g : subgroup N m,
    B₂.r l (Patch.across (signedLevel N m) (levelπ N m (arch L)) g) =
      P.val * ((B₂.w₀ l (constants _ _ _ p b' (χ (levelTag N m g.val)).val)) •
        (B₂.r l g⁻¹)ᵀ) * P.inv
  ordinary : ∀ l, ∀ k : X.t, Nonempty (Periods.LocalMatch (S₀ k) θ (B₂.w₀ l)
      (fun i t ↦ ⟨k,i,t⟩) ((B₂.r l).comp (localMapAt h k)))
  marks : ∀ (k : N.J) l, Patch.AuxiliaryAt (B₂.w₀ l) (B₂.P l) (fun i ↦ B₂.C.X (k,i))
    (fun i ↦ B₂.δ (BUFM.Diagonal.generator _ (k,i))) (B₂.r l)
    (evenMap h (D.atFrob k)) (evenMap h (D.atInertia k))

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.SplitLaws
section



/-! # The integral classical laws from the separated local comparisons -/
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




variable (h : Aligned D m)

variable {b' : ℕ} {Ω₀ : Type u} [CommGroup Ω₀] [DecidableEq N.J]
    {J₀ : Patch.ClassicalMatrices p a b' O (subgroup N m) κ ι K₂ N.J X.WeightIndex Ω₀}
    {F₀ : FixedAction N X κ}

open Patch.IntegralModel Patch.Coefficients
variable [DecidableEq X.WeightIndex] {θ : X.WeightIndex → Oˣ} {η : Ω₀ →* Oˣ}
  [IsDomain O] [CharZero O] [IsDiscreteValuationRing O] [Finite (ResidueField O)]
  (hθ : ∀ i, (θ i).val - 1 ∈ maximalIdeal O)
  (hj : n+1 + (n+1-1)*padicValNat p (Patch.NormVal N.J ι) ≤ a)
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 170000

variable [CharP (ResidueField O) p] [Fintype Ω₀] (ha : 2*(n+1) ≤ b')
open Patch.IntegralHecke

variable [TopologicalSpace K₂] [IsTopologicalRing K₂] [T2Space K₂]
variable [TopologicalSpace O]
    {B₂ : Patch.SplitMatrices p a b' O (subgroup N m) κ ι K₂ N.J X.WeightIndex Ω₀}

variable [IsAlgClosed K₂] [Infinite K₂] [CharZero K₂] [Nonempty ι]
    (hd : ∀ k : X.t, ∀ x : L.oldGroup k, digit K p x.val = 1)
    (hp : ∀ k : X.t, ∃ a, (X.ord k).q ∣ p^a)
    (hm : IsLocallyConstant (Patch.Coefficients.mk O (p^a)))

omit [IsDomain O] [CharZero O] [IsDiscreteValuationRing O] [Finite (ResidueField O)]
    [CharP (ResidueField O) p] in
include hd hp hm in
theorem SplitClassical.laws (hB : SplitClassical h S₀ θ F₀ B₂) :
    letI := B₂.topology
    ClassicalLaws h S₀ θ F₀ B₂.build := by
  letI := B₂.topology
  refine ⟨B₂.values hB.constants_cont,hB.reps,B₂.reduced hm,?_,?_,hB.dual,?_,?_⟩
  · intro z hv x hx k
    exact Patch.SplitMatrices.Comparison.coeff (B := B₂) (g := x) (q := Primes.norm z.v)
      (R := F₀.a (N.M.π z.φ⁻¹)) (hB.spherical z hv x hx) k
  · intro z hv x hx
    exact Patch.SplitMatrices.Comparison.first (B := B₂) (g := x) (q := Primes.norm z.v)
      (R := F₀.a (N.M.π z.φ⁻¹)) (hB.spherical z hv x hx)
  · exact matched_at_p (J₀ := B₂.build) h H.point S₀ hB.reps hd hp hB.ordinary
  · exact fun k l ↦ (hB.marks k l).piece

omit [DecidableEq X.WeightIndex] [IsDomain O] [CharZero O] [IsDiscreteValuationRing O]
  [Finite (ResidueField O)] [CharP (ResidueField O) p] [Fintype Ω₀] [TopologicalSpace K₂]
  [IsTopologicalRing K₂] [T2Space K₂] [TopologicalSpace O] [CharZero K₂] [Nonempty ι] in
theorem SplitOld.laws (hb : SplitOld h η c B₂) :
    ClassicalOld h η c B₂.build :=
  fun k l ha ↦ (hb k l ha).local_type

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.CMConditions
section






/-! # The characteristic-zero systems on the full CM subgroup, before quotienting -/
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




variable (h : Aligned D m)

variable {b' : ℕ} {Ω₀ : Type u} [CommGroup Ω₀] [DecidableEq N.J]
    {J₀ : Patch.ClassicalMatrices p a b' O (subgroup N m) κ ι K₂ N.J X.WeightIndex Ω₀}
    {F₀ : FixedAction N X κ}

open Patch.IntegralModel Patch.Coefficients
variable [DecidableEq X.WeightIndex] {θ : X.WeightIndex → Oˣ} {η : Ω₀ →* Oˣ}
  [IsDomain O] [CharZero O] [IsDiscreteValuationRing O] [Finite (ResidueField O)]
  (hθ : ∀ i, (θ i).val - 1 ∈ maximalIdeal O)
  (hj : n+1 + (n+1-1)*padicValNat p (Patch.NormVal N.J ι) ≤ a)
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 170000

variable [CharP (ResidueField O) p] [Fintype Ω₀] (ha : 2*(n+1) ≤ b')
open Patch.IntegralHecke

variable [TopologicalSpace K₂] [IsTopologicalRing K₂] [T2Space K₂]
variable [TopologicalSpace O] [Algebra O K₂]
    {B₂ : Patch.SplitMatrices p a b' O (subgroup N m) κ ι K₂ N.J X.WeightIndex Ω₀}


variable {B₃ : Patch.SplitMatrices p a b' O (cmGroup ρ) κ ι K₂ N.J X.WeightIndex Ω₀}
    {r₂ : B₃.E → subgroup N m →* Matrix ι ι K₂}
    {u : FixedPlace N → Oˣ} {A₀ : FixedPlace N → ℕ → Matrix κ κ O}
open Isobaric

def oldCMType (B : Primes.Ground L p ρ) (η : Ω₀ →* Oˣ) (c : Choice)
    (B₃ : Patch.SplitMatrices p a b' O (cmGroup ρ) κ ι K₂ N.J X.WeightIndex Ω₀) :=
  ∀ k : X.s, ∀ l, Assigned η (B₃.w₀ l) → Patch.OldAt
    (B₃.r l) (cmOld B k (X.away k).τ)
    ((B₃.w₀ l).comp (constants _ _ _ p b') ∘ Patch.System.oldRoots (X.V k) c)

def AuxiliaryCM (B₃ : Patch.SplitMatrices p a b' O (cmGroup ρ) κ ι K₂ N.J X.WeightIndex Ω₀)
    (m : ℕ) :=
  ∀ (k : N.J) l (φ τ : cmGroup ρ),
    φ.val = (N.G.O.pair (N.run.y m k)).σ → τ.val = (N.G.O.pair (N.run.y m k)).τ →
    Patch.AuxiliaryAt (B₃.w₀ l) (B₃.P l) (fun i ↦ B₃.C.X (k,i))
      (fun i ↦ B₃.δ (BUFM.Diagonal.generator _ (k,i))) (B₃.r l) φ τ

structure CMConditions (B : Primes.Ground L p ρ) (χ : Z →* Oˣ) (S₀ : X.Directions)
    (θ : X.WeightIndex → Oˣ) (u : FixedPlace N → Oˣ)
    (A₀ : FixedPlace N → ℕ → Matrix κ κ O) (m : ℕ)
    (B₃ : Patch.SplitMatrices p a b' O (cmGroup ρ) κ ι K₂ N.J X.WeightIndex Ω₀) : Prop where
  scalar : ∀ l, (B₃.w₀ l).comp (constants _ _ _ p b') = algebraMap O K₂
  continuous : ∀ l i j, Continuous fun g ↦ B₃.r l g i j
  localized : ∀ l, ∃ Y : IntegralModelAt p (B₃.r l),
    Surviving (O := O) Y (expand S (N.run.y m))
  ramification : ∀ l, CMUnramified (expand S (N.run.y m)) (B₃.r l)
  polar : ∀ l, Isobaric.Form (Patch.across (d.δ.comp (tag ρ)) (arch L))
    (fun g ↦ algebraMap O K₂ (χ (ρ g.val).tag).val) (B₃.r l)
  good : ∀ z : FixedPlace N, z.z.v ∉ expand S (N.run.y m) →
    B₃.Comparison z.element (Primes.norm z.z.v) (Patch.normalizedFirst u A₀ z)
  ordinary : ∀ l, ∀ k : X.t, Nonempty (Periods.LocalMatch (S₀ k) θ (B₃.w₀ l)
      (fun i t ↦ ⟨k,i,t⟩) ((B₃.r l).comp (cmOld B k)))
  auxiliary : AuxiliaryCM (N := N) (X := X) B₃ m

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.SplitLevel
section


/-! # Assembly at every aligned classical level -/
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




variable (h : Aligned D m)

variable {b' : ℕ} {Ω₀ : Type u} [CommGroup Ω₀] [DecidableEq N.J]
    {J₀ : Patch.ClassicalMatrices p a b' O (subgroup N m) κ ι K₂ N.J X.WeightIndex Ω₀}
    {F₀ : FixedAction N X κ}

open Patch.IntegralModel Patch.Coefficients
variable [DecidableEq X.WeightIndex] {θ : X.WeightIndex → Oˣ} {η : Ω₀ →* Oˣ}
  [IsDomain O] [CharZero O] [IsDiscreteValuationRing O] [Finite (ResidueField O)]
  (hθ : ∀ i, (θ i).val - 1 ∈ maximalIdeal O)
  (hj : n+1 + (n+1-1)*padicValNat p (Patch.NormVal N.J ι) ≤ a)
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 170000

variable [CharP (ResidueField O) p] [Fintype Ω₀] (ha : 2*(n+1) ≤ b')
open Patch.IntegralHecke

variable [TopologicalSpace K₂] [IsTopologicalRing K₂] [T2Space K₂]
variable [TopologicalSpace O]
    {B₂ : Patch.SplitMatrices p a b' O (subgroup N m) κ ι K₂ N.J X.WeightIndex Ω₀}

variable [IsAlgClosed K₂] [Infinite K₂] [CharZero K₂] [Nonempty ι]
    (hd : ∀ k : X.t, ∀ x : L.oldGroup k, digit K p x.val = 1)
    (hp : ∀ k : X.t, ∃ a, (X.ord k).q ∣ p^a)
    (hm : IsLocallyConstant (Patch.Coefficients.mk O (p^a)))

def SplitAt (D : N.Ambient e χ H.j i) (S₀ : X.Directions) (θ : X.WeightIndex → Oˣ)
    (F₀ : FixedAction N X κ) (η : Ω₀ →* Oˣ) (K₂ : Type u) [Field K₂] [TopologicalSpace K₂]
    (m a b' : ℕ) :=
  ∀ h : Aligned D m, ∃ B : Patch.SplitMatrices p a b' O (subgroup N m) κ ι K₂ N.J
       X.WeightIndex Ω₀, SplitClassical h S₀ θ F₀ B ∧ SplitOld h 1 .trivial B ∧
       SplitOld h η .distinct B

omit [IsDomain O] [CharZero O] [IsDiscreteValuationRing O] [Finite (ResidueField O)]
    [CharP (ResidueField O) p] in
include hd hp hm in
theorem SplitAt.classical [CompactSpace O] [IsTopologicalRing O]
    (hv : SplitAt D S₀ θ F₀ η K₂ m a b') : ClassicalAt D S₀ θ F₀ η K₂ m a b' := by
  intro h₁
  obtain ⟨B,hB,h₁₁,h₁₂⟩ := hv h₁
  exact ⟨B.build,B.topology,B.compact hB.constants_cont,B.ring,
    hB.laws h₁ hd hp hm,h₁₁.laws h₁,h₁₂.laws h₁⟩

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.CMFactors
section


/-! # Simultaneous factorization of localized systems and their polarizations -/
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




variable (h : Aligned D m)

variable {b' : ℕ} {Ω₀ : Type u} [CommGroup Ω₀] [DecidableEq N.J]
    {J₀ : Patch.ClassicalMatrices p a b' O (subgroup N m) κ ι K₂ N.J X.WeightIndex Ω₀}
    {F₀ : FixedAction N X κ}

open Patch.IntegralModel Patch.Coefficients
variable {θ : X.WeightIndex → Oˣ} {η : Ω₀ →* Oˣ}
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 170000
open Patch.IntegralHecke

variable
    {B₂ : Patch.SplitMatrices p a b' O (subgroup N m) κ ι K₂ N.J X.WeightIndex Ω₀}


variable {B₃ : Patch.SplitMatrices p a b' O (cmGroup ρ) κ ι K₂ N.J X.WeightIndex Ω₀}
    {r₂ : B₃.E → subgroup N m →* Matrix ι ι K₂}
    {u : FixedPlace N → Oˣ} {A₀ : FixedPlace N → ℕ → Matrix κ κ O}
open Isobaric
variable (hr : ∀ l g, r₂ l (cmMap N m g) = B₃.r l g)

variable [Algebra O K₂] [TopologicalSpace K₂] [DecidableEq X.WeightIndex]
    (hCM : CMConditions H.point χ S₀ θ u A₀ m B₃)

omit [IsNoetherianRing (MvPowerSeries N.coords O)] in
include hCM in
theorem CMConditions.realize :
    ∃ y : B₃.E → subgroup N m →* Matrix ι ι K₂, ∀ l g, y l (cmMap N m g) = B₃.r l g := by
  have h₁ (l : B₃.E) : ∃ y : subgroup N m →* Matrix ι ι K₂, ∀ g,
      y (cmMap N m g) = B₃.r l g := by
    obtain ⟨Y,hY⟩ := hCM.localized l
    exact realized N m H.point Y (hS.union (Set.finite_range _)) hY.agrees (hCM.ramification l)
  choose y hy using h₁
  exact ⟨y,hy⟩

omit [IsNoetherianRing (MvPowerSeries N.coords O)] in
include hCM hr in
theorem CMConditions.dual (l : B₃.E) : ∃ P : GL ι K₂, ∀ g : subgroup N m,
    r₂ l (Patch.across (signedLevel N m) (levelπ N m (arch L)) g) =
      P.val * ((B₃.w₀ l (constants _ _ _ p b' (χ (levelTag N m g.val)).val)) •
        (r₂ l g⁻¹)ᵀ) * P.inv := by
  have he : Isobaric.Form (Patch.across (d.δ.comp (tag ρ)) (arch L))
      (fun g ↦ ((B₃.w₀ l).comp (constants _ _ _ p b')) (χ (ρ g.val).tag).val)
      (B₃.r l) := by
    rw [hCM.scalar]
    exact hCM.polar l
  obtain ⟨P,_,hP⟩ := realized_dual (χ := χ) (hr l) ((B₃.w₀ l).comp (constants _ _ _ p b')) he
  exact ⟨P,hP⟩

omit [IsNoetherianRing (MvPowerSeries N.coords O)] in
include hCM hr in
theorem CMConditions.good_level (z : Frobenius K) (hz : z.v ∉ expand S (N.run.y m))
    (x : subgroup N m) (hx : levelπ N m z.φ⁻¹ = x.val) :
    (B₃.transport r₂).Comparison x (Primes.norm z.v)
      (Patch.normalizedFirst u A₀ (at_base z hz x hx)) := by
  apply (hCM.good (at_base z hz x hx) hz).transport
  intro l
  exact (congrArg (r₂ l) (FixedPlace.read_level z hz x hx).symm).trans (hr l _)

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.CMTypes
section


/-! # Passage of the old and auxiliary types through the actual CM quotient -/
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




variable (h : Aligned D m)

variable {b' : ℕ} {Ω₀ : Type u} [CommGroup Ω₀] [DecidableEq N.J]
    {J₀ : Patch.ClassicalMatrices p a b' O (subgroup N m) κ ι K₂ N.J X.WeightIndex Ω₀}
    {F₀ : FixedAction N X κ}

open Patch.IntegralModel Patch.Coefficients
variable {θ : X.WeightIndex → Oˣ} {η : Ω₀ →* Oˣ}
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 170000
open Patch.IntegralHecke

variable
    {B₂ : Patch.SplitMatrices p a b' O (subgroup N m) κ ι K₂ N.J X.WeightIndex Ω₀}


variable {B₃ : Patch.SplitMatrices p a b' O (cmGroup ρ) κ ι K₂ N.J X.WeightIndex Ω₀}
    {r₂ : B₃.E → subgroup N m →* Matrix ι ι K₂}
    {u : FixedPlace N → Oˣ} {A₀ : FixedPlace N → ℕ → Matrix κ κ O}
open Isobaric
variable (hr : ∀ l g, r₂ l (cmMap N m g) = B₃.r l g)

include hr in
theorem oldCMType.descend (h₀ : oldCMType H.point η c B₃) : SplitOld h η c (B₃.transport r₂) := by
  intro k l hh
  have hx := (h₀ k l hh).through (hr l)
  have e : cmMap N m (cmOld H.point k (X.away k).τ) =
      evenMap h (D.atOld k (X.away k).τ) := DFunLike.congr_fun (cm_local h k) (X.away k).τ
  rw [e] at hx
  exact hx

include hr in
theorem AuxiliaryCM.descend (h₀ : AuxiliaryCM (N := N) (X := X) B₃ m)
    (k : N.J) (l : B₃.E) :
    Patch.AuxiliaryAt (B₃.w₀ l) (B₃.P l) (fun i ↦ B₃.C.X (k,i))
      (fun i ↦ B₃.δ (BUFM.Diagonal.generator _ (k,i))) (r₂ l)
      (evenMap h (D.atFrob k)) (evenMap h (D.atInertia k)) := by
  obtain ⟨φ,hφ,eφ⟩ := lift_cm (N := N) (m := m) (x := evenMap h (D.atFrob k)) (frob_at h k).symm
  obtain ⟨τ,hτ,eτ⟩ := lift_cm (N := N) (m := m) (x := evenMap h (D.atInertia k)) (inertia_at h k).symm
  rw [← eφ,← eτ]
  exact (h₀ k l φ τ hφ hτ).through (hr l)

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.CMRealization
section




/-! # Descent of the simultaneous matrix systems from the original Galois group -/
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




variable (h : Aligned D m)

variable {b' : ℕ} {Ω₀ : Type u} [CommGroup Ω₀] [DecidableEq N.J]
    {J₀ : Patch.ClassicalMatrices p a b' O (subgroup N m) κ ι K₂ N.J X.WeightIndex Ω₀}
    {F₀ : FixedAction N X κ}

open Patch.IntegralModel Patch.Coefficients
variable {θ : X.WeightIndex → Oˣ} {η : Ω₀ →* Oˣ}
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 170000
open Patch.IntegralHecke

variable
    {B₂ : Patch.SplitMatrices p a b' O (subgroup N m) κ ι K₂ N.J X.WeightIndex Ω₀}


variable {B₃ : Patch.SplitMatrices p a b' O (cmGroup ρ) κ ι K₂ N.J X.WeightIndex Ω₀}
    {r₂ : B₃.E → subgroup N m →* Matrix ι ι K₂}
    {u : FixedPlace N → Oˣ} {A₀ : FixedPlace N → ℕ → Matrix κ κ O}
open Isobaric
variable (hr : ∀ l g, r₂ l (cmMap N m g) = B₃.r l g)

variable [Algebra O K₂] [TopologicalSpace K₂] [DecidableEq X.WeightIndex]
    (hCM : CMConditions H.point χ S₀ θ u A₀ m B₃)
variable [TopologicalSpace O] (hc : Continuous (algebraMap O K₂))
    (hF : ∀ z : FixedPlace N, F₀.a (N.M.π z.z.φ⁻¹) = Patch.normalizedFirst u A₀ z)

include hCM hc hF in
theorem CMConditions.lifted
    (ho : oldCMType H.point 1 .trivial B₃) (hd : oldCMType H.point η .distinct B₃) :
    ∃ Y : Patch.SplitMatrices p a b' O (subgroup N m) κ ι K₂ N.J X.WeightIndex Ω₀,
      SplitClassical h S₀ θ F₀ Y ∧ SplitOld h 1 .trivial Y ∧ SplitOld h η .distinct Y := by
  obtain ⟨r,hr⟩ := hCM.realize (H := H)
  refine ⟨B₃.transport r,?_,ho.descend h hr,hd.descend h hr⟩
  refine ⟨?_,fun l ↦ realized_cont H.point (hr l) (hCM.continuous l),?_,hCM.dual (H := H) (r₂ := r) hr,?_,
    hCM.auxiliary.descend (r₂ := r) h hr⟩
  · intro l
    change Continuous ((B₃.w₀ l).comp (constants _ _ _ p b'))
    rw [hCM.scalar]
    exact hc
  · intro z hz x hx
    have he : F₀.a (N.M.π z.φ⁻¹) = Patch.normalizedFirst u A₀ (at_base z hz x hx) :=
      hF (at_base z hz x hx)
    rw [he]
    exact hCM.good_level (H := H) (r₂ := r) hr z hz x hx
  · intro l k
    change Nonempty (Periods.LocalMatch (S₀ k) θ (B₃.w₀ l)
      (fun i t ↦ ⟨k,i,t⟩) ((r l).comp (localMapAt h k)))
    rw [rep_local h (hr l)]
    exact hCM.ordinary l k

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.ClassicalPassage
section


/-! # Dense extension and the spherical comparison on the classical summands -/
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




variable (h : Aligned D m)

variable {b' : ℕ} {Ω₀ : Type u} [CommGroup Ω₀] [DecidableEq N.J]
    {J₀ : Patch.ClassicalMatrices p a b' O (subgroup N m) κ ι K₂ N.J X.WeightIndex Ω₀}
    {F₀ : FixedAction N X κ}

open Patch.IntegralModel Patch.Coefficients
variable [DecidableEq X.WeightIndex] {θ : X.WeightIndex → Oˣ} {η : Ω₀ →* Oˣ}
  [IsDomain O] [CharZero O] [IsDiscreteValuationRing O] [Finite (ResidueField O)]
  (hθ : ∀ i, (θ i).val - 1 ∈ maximalIdeal O)
  (hj : n+1 + (n+1-1)*padicValNat p (Patch.NormVal N.J ι) ≤ a)
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 170000

variable [CharP (ResidueField O) p] [Fintype Ω₀] (ha : 2*(n+1) ≤ b')
open Patch.IntegralHecke

variable [TopologicalSpace K₂] [IsTopologicalRing K₂] [T2Space K₂]
  [TopologicalSpace J₀.L] [CompactSpace J₀.L] [IsTopologicalRing J₀.L]

omit [IsDomain O] [CharZero O] [IsDiscreteValuationRing O] [Finite (ResidueField O)]
  [CharP (ResidueField O) p] [Fintype Ω₀] in
theorem ClassicalLaws.into_level (B : ClassicalLaws h S₀ θ F₀ J₀) :
    ∃ (c : subgroup N m → ℕ → J₀.L) (hc : Patch.EigenValues J₀.q₀ J₀.r c),
      LevelLaws h S₀ θ (J₀.integral c hc) ∧ GoodAction F₀ (J₀.integral c hc) := by
  have hd := dense_level (N := N) H.point m
    (S' := expand S (N.run.y m)) (hS.union (Set.finite_range _))
  obtain ⟨c,hc,ht⟩ := J₀.complete hd B.values B.reps B.locallyFinite
    (by rintro x ⟨z,hz,he⟩; exact B.unramified z hz x he)
  refine ⟨c,hc,⟨ht,B.dual,B.ord,B.marks⟩,?_⟩
  intro z hz x he
  obtain ⟨y,hy,ho⟩ := B.operator z hz x he
  exact ⟨y,hy,J₀.over hc ho⟩


include hθ hj ha in
theorem from_classical [Nonempty ι] (P₀ : ClassicalLaws h S₀ θ F₀ J₀)
    (hz : ClassicalOld h 1 .trivial J₀) (hd : ClassicalOld h η .distinct J₀)
    (he : ∀ t, π ∣ 1 - (η t).val)
    (hb : F₀.σ.comp (weightC N X) = RingHom.id O)
    (hw : ∀ i, F₀.σ (wVar N X i) = (θ i).val) :
    Realizable π D S₀ F₀ K₂ n m := by
  obtain ⟨c,hc,hL,hG⟩ := ClassicalLaws.into_level h P₀
  exact arithmetic_realizable h hθ hj ha hL hz hd he hG hb hw

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end
