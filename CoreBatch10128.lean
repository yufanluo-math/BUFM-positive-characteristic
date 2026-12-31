import CoreBatch00759
import CoreBatch00703
import CoreBatch00704
import CoreBatch00108
import CoreBatch00121


-- BUFM.ClassicalLevels
section



/-! # All finite operator tests from levels with adequate norms -/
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

include hθ in
theorem classical_levels [Nonempty ι] {u₀ : ℕ}
    (levels : ∀ a b' : ℕ, 0 < a → 0 < b' → ∀ m, AtDepth N m a u₀ →
      ClassicalAt D S₀ θ F₀ η K₂ m a b')
    (he : ∀ t, π ∣ 1 - (η t).val)
    (hb : F₀.σ.comp (weightC N X) = RingHom.id O)
    (hw : ∀ i, F₀.σ (wVar N X i) = (θ i).val)
    (n : ℕ) : ∀ᶠ m in atTop, Realizable π D S₀ F₀ K₂ n m := by
  let a := n+1 + (n+1-1)*padicValNat p (Patch.NormVal N.J ι)
  have ha : 0 < a := by unfold a; omega
  filter_upwards [deep_levels N a u₀,aligned D] with m hm h
  obtain ⟨J₀,top,cp,rg,hL,h₁,h₂⟩ := levels a (2*(n+1)) ha (by omega) m hm h
  exact from_classical h hθ (n := n) le_rfl le_rfl hL h₁ h₂ he hb hw

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.ClassicalInputs
section


/-! # Trace inputs for the finite-image argument from the simultaneous classical systems -/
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

variable {t₀ : N.words.B.U →* Point e χ} {r₀ : Reps L ι O} {B₀ : X.Frames O}

include hθ in
theorem classical_towers [Nonempty ι] [IsAlgClosed K₂] [Infinite K₂] {u₀ : ℕ}
    (levels : ∀ a b' : ℕ, 0 < a → 0 < b' → ∀ m, AtDepth N m a u₀ →
      ClassicalAt D S₀ θ F₀ η K₂ m a b')
    (he : ∀ t, π ∣ 1 - (η t).val)
    (hO : Coefficient p O) (h₀ : InitialWeight S₀ r₀ B₀ F₀.σ)
    (ht : ∀ g : D.Even, (F₀.a (N.run.v g.val)).mulVec F₀.v =
      (t₀ g.val).mat.val.trace • F₀.v)
    (hw : ∀ i, FullSpace.prescribed S₀ r₀ B₀ i = (θ i).val) :
    ∃ d₂, Nonempty (TraceInputs π D S₀ d₂ (targetIdeal N X) κ t₀ r₀ B₀) := by
  have hh := classical_levels hθ levels he h₀.coeff
    (fun i ↦ (h₀.weight i).trans (hw i))
  exact towers hO h₀ ht hh

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.SplitTowers
section





/-! # Fixed ordinary data and all sufficiently deep split systems give the patching inputs -/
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

variable [CompactSpace O] [IsTopologicalRing O] [T2Space O]
    {t₀ : N.words.B.U →* Point e χ} {r₀ : Reps L ι O} {B₀ : X.Frames O}
    {j₂ : O →+* K₂} {u : FixedPlace N → Oˣ} {A₀ : FixedPlace N → ℕ → Matrix κ κ O}
    {t₂ : baseGroup N → O}

include hd hp hθ in
theorem split_towers {u₀ : ℕ} (levels : ∀ a b' : ℕ, 0 < a → 0 < b' → ∀ m, AtDepth N m a u₀ →
      SplitAt D S₀ θ F₀ η K₂ m a b')
    (he : ∀ t, π ∣ 1 - (η t).val)
    (hO : Coefficient p O) (h₀ : InitialWeight S₀ r₀ B₀ F₀.σ)
    (ht : ∀ g : D.Even, (F₀.a (N.run.v g.val)).mulVec F₀.v =
      (t₀ g.val).mat.val.trace • F₀.v)
    (hw : ∀ i, FullSpace.prescribed S₀ r₀ B₀ i = (θ i).val) :
    ∃ d₂, Nonempty (TraceInputs π D S₀ d₂ (targetIdeal N X) κ t₀ r₀ B₀) := by
  apply classical_towers (K₂ := K₂) (u₀ := u₀) hθ _ he hO h₀ ht hw
  exact fun a b' ha hb m hm ↦
    (levels a b' ha hb m hm).classical hd hp (rational_mod p a)

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.FixedTraceInputs
section


/-! # From the initial eigensystem and its simultaneous good operators to the trace inputs -/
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

variable [CompactSpace O] [IsTopologicalRing O] [T2Space O]
    {t₀ : N.words.B.U →* Point e χ} {r₀ : Reps L ι O} {B₀ : X.Frames O}
    {j₂ : O →+* K₂} {u : FixedPlace N → Oˣ} {A₀ : FixedPlace N → ℕ → Matrix κ κ O}
    {t₂ : baseGroup N → O}

include hd hp hθ in
theorem fixed_trace_inputs {u₀ : ℕ} {σ : N.WeightAlgebra X →+* O}
    (hf : Function.Injective j₂) (hc : Continuous j₂) (ht : Continuous t₂)
    (B : Patch.FixedSpectrum ι j₂ FixedPlace.x (fun z ↦ Primes.norm z.z.v) u A₀ t₂)
    (ha : ∀ g : D.Even, t₂ (baseEven D g) = (t₀ g.val).mat.val.trace)
    (levels : ∀ F₀ : FixedAction N X κ,
      (∀ z : FixedPlace N, F₀.a (N.M.π z.z.φ⁻¹) = Patch.normalizedFirst u A₀ z) →
      ∀ a b' : ℕ, 0 < a → 0 < b' → ∀ m, AtDepth N m a u₀ →
      SplitAt D S₀ θ F₀ η K₂ m a b')
    (he : ∀ t, π ∣ 1 - (η t).val)
    (hO : Coefficient p O) (h₀ : InitialWeight S₀ r₀ B₀ σ)
    (hw : ∀ i, FullSpace.prescribed S₀ r₀ B₀ i = (θ i).val) :
    ∃ d₂, Nonempty (TraceInputs π D S₀ d₂ (targetIdeal N X) κ t₀ r₀ B₀) := by
  obtain ⟨F₀,hσ,hF,hv⟩ := fixed_initial σ hf hc local_mod ht B ha
  have hW : InitialWeight S₀ r₀ B₀ F₀.σ := hσ.symm ▸ h₀
  exact split_towers hθ hd hp (levels F₀ hF) he hO hW hv hw

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.CMTrace
section



/-! # Trace inputs with every representation initially on the CM Galois group -/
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

variable [CompactSpace O] [IsTopologicalRing O] [T2Space O]
    {t₀ : N.words.B.U →* Point e χ} {r₀ : Reps L ι O} {B₀ : X.Frames O}
    {j₂ : O →+* K₂} {u : FixedPlace N → Oˣ} {A₀ : FixedPlace N → ℕ → Matrix κ κ O}
    {t₂ : baseGroup N → O}

variable [Algebra O K₂]

def CMAt (B : Primes.Ground L p ρ) (χ : Z →* Oˣ) (S₀ : X.Directions) (θ : X.WeightIndex → Oˣ)
    (u : FixedPlace N → Oˣ) (A₀ : FixedPlace N → ℕ → Matrix κ κ O) (η : Ω₀ →* Oˣ)
    (K₂ : Type u) [Field K₂] [TopologicalSpace K₂] [Algebra O K₂] (m a b' : ℕ) :=
  ∃ B₃ : Patch.SplitMatrices p a b' O (cmGroup ρ) κ ι K₂ N.J X.WeightIndex Ω₀,
    CMConditions B χ S₀ θ u A₀ m B₃ ∧ oldCMType B 1 .trivial B₃ ∧ oldCMType B η .distinct B₃

include hd hp hθ in
theorem cm_trace_inputs {u₀ : ℕ} {σ : N.WeightAlgebra X →+* O}
    (hf : Function.Injective (algebraMap O K₂)) (hc : Continuous (algebraMap O K₂))
    (ht : Continuous t₂)
    (B : Patch.FixedSpectrum ι (algebraMap O K₂) FixedPlace.x (fun z ↦ Primes.norm z.z.v) u A₀ t₂)
    (ha : ∀ g : D.Even, t₂ (baseEven D g) = (t₀ g.val).mat.val.trace)
    (levels : ∀ a b' : ℕ, 0 < a → 0 < b' → ∀ m, AtDepth N m a u₀ →
      CMAt H.point χ S₀ θ u A₀ η K₂ m a b')
    (he : ∀ t, π ∣ 1 - (η t).val)
    (hO : Coefficient p O) (h₀ : InitialWeight S₀ r₀ B₀ σ)
    (hw : ∀ i, FullSpace.prescribed S₀ r₀ B₀ i = (θ i).val) :
    ∃ d₂, Nonempty (TraceInputs π D S₀ d₂ (targetIdeal N X) κ t₀ r₀ B₀) := by
  apply fixed_trace_inputs (u₀ := u₀) hθ hd hp hf hc ht B ha _ he hO h₀ hw
  intro F₀ hF a b' ha hb m hm h
  obtain ⟨F,hC,ho,hE⟩ := levels a b' ha hb m hm
  exact hC.lifted (H := H) (F₀ := F₀) h hc hF ho hE

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.ConstituentRows
section


/-! # Conditions on an individual component at a CM level -/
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
  
  (hθ : ∀ i, (θ i).val - 1 ∈ maximalIdeal O)
  (hj : n+1 + (n+1-1)*padicValNat p (Patch.NormVal N.J ι) ≤ a)
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 170000

variable [CharP (ResidueField O) p] [Fintype Ω₀] (ha : 2*(n+1) ≤ b')
open Patch.IntegralHecke

variable [TopologicalSpace K₂]
variable [Algebra O K₂]
    {B₂ : Patch.SplitMatrices p a b' O (subgroup N m) κ ι K₂ N.J X.WeightIndex Ω₀}


variable {B₃ : Patch.SplitMatrices p a b' O (cmGroup ρ) κ ι K₂ N.J X.WeightIndex Ω₀}
    {r₂ : B₃.E → subgroup N m →* Matrix ι ι K₂}
    {u : FixedPlace N → Oˣ} {A₀ : FixedPlace N → ℕ → Matrix κ κ O}
open Isobaric


def RegularAtOld (B : Primes.Ground L p ρ) (η : Ω₀ →* Oˣ) (c : Choice)
    (w : Full X.WeightIndex Ω₀ O p b' →+* K₂) (r : cmGroup ρ →* Matrix ι ι K₂) :=
  ∀ k : X.s, Assigned η w → Patch.OldAt r (cmOld B k (X.away k).τ)
    (w.comp (constants _ _ _ p b') ∘ Patch.System.oldRoots (X.V k) c)

structure Constituent (B : Primes.Ground L p ρ) (χ : Z →* Oˣ) (S₀ : X.Directions)
    (θ : X.WeightIndex → Oˣ) (η : Ω₀ →* Oˣ) (V₀ : Set (Place K))
    (w : Full X.WeightIndex Ω₀ O p b' →+* K₂) (r : cmGroup ρ →* Matrix ι ι K₂) : Prop where
  continuous : ∀ i j, Continuous fun g ↦ r g i j
  localized : ∃ Y : IntegralModelAt p r, Surviving (O := O) Y V₀
  ramification : CMUnramified V₀ r
  polar : Isobaric.Form (Patch.across (d.δ.comp (tag ρ)) (arch L))
    (fun g ↦ algebraMap O K₂ (χ (ρ g.val).tag).val) r
  ordinary : ∀ k : X.t, Nonempty (Periods.LocalMatch (S₀ k) θ w
      (fun i t ↦ ⟨k,i,t⟩) (r.comp (cmOld B k)))
  unipotent : RegularAtOld B 1 .trivial w r
  distinct : RegularAtOld B η .distinct w r

def sphericalSites (u : FixedPlace N → Oˣ) (A₀ : FixedPlace N → ℕ → Matrix κ κ O)
    (m : ℕ) (g : cmGroup ρ) (q : ℕ) (v : Oˣ) (M : Matrix κ κ O) :=
  ∃ z : FixedPlace N, z.z.v ∉ expand S (N.run.y m) ∧ g = z.element ∧
    q = Primes.norm z.z.v ∧ v = u z ∧ M = A₀ z 1

def markSites (N : Marking L p ρ C hS A) (m : ℕ) (k : N.J) (φ τ : cmGroup ρ) :=
  φ.val = (N.G.O.pair (N.run.y m k)).σ ∧ τ.val = (N.G.O.pair (N.run.y m k)).τ

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.CMSpaces
section



/-! # Full classical spaces at the varying depth suffice for all CM conditions -/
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
  
  (hθ : ∀ i, (θ i).val - 1 ∈ maximalIdeal O)
  (hj : n+1 + (n+1-1)*padicValNat p (Patch.NormVal N.J ι) ≤ a)
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 170000

variable [CharP (ResidueField O) p] [Fintype Ω₀] (ha : 2*(n+1) ≤ b')
open Patch.IntegralHecke

variable [TopologicalSpace K₂]
variable [Algebra O K₂]
    {B₂ : Patch.SplitMatrices p a b' O (subgroup N m) κ ι K₂ N.J X.WeightIndex Ω₀}


variable {B₃ : Patch.SplitMatrices p a b' O (cmGroup ρ) κ ι K₂ N.J X.WeightIndex Ω₀}
    {r₂ : B₃.E → subgroup N m →* Matrix ι ι K₂}
    {u : FixedPlace N → Oˣ} {A₀ : FixedPlace N → ℕ → Matrix κ κ O}
open Isobaric


open Control.Cover

def CMSpaces (B : Primes.Ground L p ρ) (χ : Z →* Oˣ) (S₀ : X.Directions) (θ : X.WeightIndex → Oˣ)
    (u : FixedPlace N → Oˣ) (A₀ : FixedPlace N → ℕ → Matrix κ κ O) (η : Ω₀ →* Oˣ)
    (K₂ : Type u) [Field K₂] [TopologicalSpace K₂] [Algebra O K₂] (m a b' : ℕ) :=
  InSpaces p a b' X.WeightIndex Ω₀
    (Constituent (K₂ := K₂) (b' := b') B χ S₀ θ η (expand S (N.run.y m)))
    (sphericalSites u A₀ m) (markSites N m)

omit [IsNoetherianRing (MvPowerSeries N.coords O)] in
theorem CMSpaces.level (hΩ : ∀ t : Ω₀, ∃ n : ℕ, t^(p^n) = 1)
    (h : CMSpaces H.point χ S₀ θ u A₀ η K₂ m a b') :
    CMAt H.point χ S₀ θ u A₀ η K₂ m a b' := by
  obtain ⟨B₃,h₁,h₂,h₃,h₄⟩ := InSpaces.realize hΩ h
  refine ⟨B₃,⟨h₁,fun l ↦ (h₂ l).continuous,fun l ↦ (h₂ l).localized,
    fun l ↦ (h₂ l).ramification,fun l ↦ (h₂ l).polar,?_,fun l ↦ (h₂ l).ordinary,?_⟩,
    fun k l ↦ (h₂ l).unipotent k,fun k l ↦ (h₂ l).distinct k⟩
  · exact fun z hz ↦ h₃ z.element (Primes.norm z.z.v) (u z) (A₀ z 1)
      ⟨z,hz,rfl,rfl,rfl,rfl⟩
  · exact fun k l φ τ hφ hτ ↦ h₄ k l φ τ ⟨hφ,hτ⟩

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.TraceFromSpaces
section



/-! # Trace patching data from classical functions and the initial form -/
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

open Control
variable {M₀ I₁ : Type u} [AddCommGroup M₀] [Module O M₀]
    [Fintype I₁] [DecidableEq I₁] {b₁ : Basis I₁ O M₀} {c₀ D₀ : Module.End O M₀}
variable [CompactSpace O] [IsTopologicalRing O] [T2Space O]
    {t₀ : N.words.B.U →* Point e χ} {r₀ : Reps L ι O} {B₀ : X.Frames O}
    {j₂ : O →+* K₂} {u : FixedPlace N → Oˣ} {A₀ : FixedPlace N → ℕ → Module.End O M₀}
    {t₂ : baseGroup N → O}

variable [Algebra O K₂]

variable {R₀ : baseGroup N → Matrix ι ι O}
    [IsAdicComplete (maximalIdeal O) O]
    {E₀ : Type u} {Y₁ : E₀ → Type u} {P₂ : ∀ l, LinearMap.range c₀ →ₗ[O] (Y₁ l → K₂)}
    {r₂ : E₀ → cmGroup ρ →* Matrix ι ι K₂} {β₂ : FixedPlace N → E₀ → ℕ → K₂}
    (B₂ : Basis κ O (LinearMap.range c₀))

include hd hp hθ in
theorem trace_from_spaces {u₀ : ℕ} {σ : N.WeightAlgebra X →+* O}
    (hf : Function.Injective (algebraMap O K₂)) (hc : Continuous (algebraMap O K₂))
    (ht : Continuous fun g ↦ (R₀ g).trace)
    (f : OriginalForm b₁ D₀ A₀ u R₀ c₀)
    (h : OriginalComponents b₁ A₀ u R₀ P₂ r₂ β₂)
    (ha : ∀ g : D.Even, R₀ (baseEven D g) = (t₀ g.val).mat.val)
    (hΩ : ∀ t : Ω₀, ∃ n : ℕ, t^(p^n) = 1)
    (levels : ∀ a b' : ℕ, 0 < a → 0 < b' → ∀ m, AtDepth N m a u₀ →
      CMSpaces H.point χ S₀ θ u (rawFixed B₂ A₀) η K₂ m a b')
    (he : ∀ t, π ∣ 1 - (η t).val)
    (hO : Coefficient p O) (h₀ : InitialWeight S₀ r₀ B₀ σ)
    (hw : ∀ i, FullSpace.prescribed S₀ r₀ B₀ i = (θ i).val) :
    ∃ d₂, Nonempty (TraceInputs π D S₀ d₂ (targetIdeal N X) κ t₀ r₀ B₀) := by
  obtain ⟨W⟩ := original_spectrum H.point B₂ hf f h
  exact cm_trace_inputs (u₀ := u₀) hθ hd hp hf hc ht W (fun g ↦ congrArg Matrix.trace (ha g))
    (fun a b' h₁ h₂ m hm ↦ CMSpaces.level (H := H) hΩ (levels a b' h₁ h₂ m hm))
    he hO h₀ hw

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end
