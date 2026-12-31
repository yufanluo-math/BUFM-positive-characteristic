import CoreBatch00648
import CoreBatch00542
import BUFM.ModelWords
import CoreBatch00106
import BUFM.SphericalOperators
import CoreBatch00649


-- BUFM.ClassicalComparison
section


/-! # Reduction to the two old type formulas and the comparison with the old module -/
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

variable {f₄ g₄ : J₄.A →+* Out X.WeightIndex N.J ι O (n+1)}
    {U₄ : J₄.TypeAt f₄} {V₄ : J₄.TypeAt g₄}

abbrev reduceOld (N : Marking L p ρ C hS A) (X : FullSpace L p b ι O) (n : ℕ) (π : O) :=
  Ideal.Quotient.factor (show targetIdeal N X n ≤
    targetIdeal N X n ⊔ Ideal.span {weightC N X π} from le_sup_left)

structure Compared (π : O) (F₀ : FixedAction N X κ) (m : ℕ)
    (U₄ : J₄.TypeAt f₄) (V₄ : J₄.TypeAt g₄) : Prop where
  trivial : HasOldType U₄ .trivial
  distinct : HasOldType V₄ .distinct
  same : (reduceOld N X n π).comp f₄ = (reduceOld N X n π).comp g₄
  fixed : ∀ q' : Out X.WeightIndex N.J ι O (n+1) →+* O ⧸ (maximalIdeal O)^(n+1),
    q'.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp F₀.σ →
    ∀ g : D.Even, (q'.comp f₄).mapMatrix (J₄.hyp (Patch.firstCoeff ι J₄.c g)) =
    Patch.proj ((maximalIdeal O)^(n+1)) (F₀.a (N.run.seq.u m g.val))

theorem Compared.available [CharP (ResidueField O) p]
    (P₀ : AtClassical S₀ m J₄) (E₀ : Compared π F₀ m U₄ V₄)
    (hb : F₀.σ.comp (weightC N X) = RingHom.id O)
    (hm : ∀ k l, F₀.σ (mVar N X k l) = 0) :
    Available π D S₀ F₀ K₂ n m := by
  obtain ⟨q',hq'⟩ := specialize_at (ι := X.WeightIndex) (σ := Params N.J ι) (n+1) F₀.σ hb
  have hq (s : Params N.J ι) :
      q' (red X.WeightIndex (Params N.J ι) O (n+1) (mark X.WeightIndex O s)) = 0 := by
    exact (DFunLike.congr_fun hq' _).trans
      ((congrArg (Ideal.Quotient.mk _) (hm s.1 s.2)).trans (map_zero _))
  let hn := Nat.succ_pos n
  refine ⟨l₀,J₄.finite hn f₄ g₄,⟨P₀.classicalPart f₄ g₄,U₄.first hn g₄,V₄.second hn f₄,
    E₀.trivial,E₀.distinct,expand_congruent _ E₀.same,q',q'.comp f₄,hq',
    expand_constant hn f₄ q' hq,?_⟩⟩
  intro x
  exact (congrArg (q'.comp f₄).mapMatrix
    (J₄.fixed_action hn f₄ g₄ (Patch.firstCoeff ι J₄.c x))).trans (E₀.fixed q' hq' x)

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.ClassicalTowers
section


/-! # The integral classical inputs imply all operator hypotheses in the finiteness criteria -/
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

def Realizable (π : O) (D : N.Ambient e χ H.j i) (S₀ : X.Directions)
    (F₀ : FixedAction N X κ) (K₂ : Type u) [Field K₂] (n m : ℕ) : Prop :=
  ∃ j, ∃ J₄ : Patch.IntegralHecke p (n+1) j O D.Even κ ι K₂ N.J X.WeightIndex,
    AtClassical S₀ m J₄ ∧
    ∃ f₄ g₄ : J₄.A →+* Out X.WeightIndex N.J ι O (n+1),
      ∃ (U₄ : J₄.TypeAt f₄) (V₄ : J₄.TypeAt g₄), Compared π F₀ m U₄ V₄

variable [IsDomain O] [IsDiscreteValuationRing O]
    {t₀ : N.words.B.U →* Point e χ} {r₀ : Reps L ι O} {B₀ : X.Frames O}

theorem towers [IsAlgClosed K₂] [Infinite K₂] [Nonempty ι]
    (hO : Coefficient p O) (h₀ : InitialWeight S₀ r₀ B₀ F₀.σ)
    (he : ∀ g : D.Even, (F₀.a (N.run.v g.val)).mulVec F₀.v =
      (t₀ g.val).mat.val.trace • F₀.v)
    (h : ∀ n, ∀ᶠ m in atTop, Realizable π D S₀ F₀ K₂ n m) :
    ∃ d₂, Nonempty (TraceInputs π D S₀ d₂ (targetIdeal N X) κ t₀ r₀ B₀) := by
  haveI := hO.prime
  have hh (n : ℕ) : ∀ᶠ m in atTop, Available π D S₀ F₀ K₂ n m := by
    filter_upwards [h n] with m hm
    obtain ⟨j,J₄,P₀,f₄,g₄,U₄,V₄,E₀⟩ := hm
    exact E₀.available P₀ h₀.coeff h₀.mark
  obtain ⟨d₂,⟨Y₄⟩⟩ := select_levels hh
  exact ⟨d₂,⟨Y₄.inputs hO h₀ he⟩⟩

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.LevelLaws
section




/-! # The finite-level local conditions directly on the arithmetic quotient -/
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
    {J₀ : Patch.IntegralModel p a b' O (subgroup N m) κ ι K₂ N.J X.WeightIndex Ω₀}
    {F₀ : FixedAction N X κ}

open Patch.IntegralModel Patch.Coefficients
variable [DecidableEq X.WeightIndex] {θ : X.WeightIndex → Oˣ} {η : Ω₀ →* Oˣ}
  [IsDomain O] [CharZero O] [IsDiscreteValuationRing O] [Finite (ResidueField O)]
  (hθ : ∀ i, (θ i).val - 1 ∈ maximalIdeal O)
  (hj : n+1 + (n+1-1)*padicValNat p (Patch.NormVal N.J ι) ≤ a)
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 170000

structure LevelLaws (h : Aligned D m) (S₀ : X.Directions) (θ : X.WeightIndex → Oˣ)
    (J₀ : Patch.IntegralModel p a b' O (subgroup N m) κ ι K₂ N.J X.WeightIndex Ω₀) : Prop where
  trace : J₀.continuousTraces
  dual : ∀ l, ∃ P : GL ι K₂, ∀ g : subgroup N m,
    J₀.r l (Patch.across (signedLevel N m) (levelπ N m (arch L)) g) =
      P.val * ((J₀.w₀ l (constants _ _ _ p b' (χ (levelTag N m g.val)).val)) •
        (J₀.r l g⁻¹)ᵀ) * P.inv
  ord : ∀ l, ∃ U, FlaggedPoint S₀ (fun k ↦ J₀.r l ∘ evenMap h ∘ D.atOld k)
    (J₀.w₀ l ∘ Patch.Coefficients.unit θ Ω₀ p b') U
  marks : ∀ (k : N.J) e, Patch.LocalPiece (J₀.w₀ e) (J₀.P e) (fun i ↦ J₀.X (k,i))
    (fun i ↦ J₀.δ (BUFM.Diagonal.generator _ (k,i))) (J₀.r e)
    (evenMap h (D.atFrob k)) (evenMap h (D.atInertia k))

def LevelOld (h : Aligned D m) (η : Ω₀ →* Oˣ) (c : Choice)
    (J₀ : Patch.IntegralModel p a b' O (subgroup N m) κ ι K₂ N.J X.WeightIndex Ω₀) :=
  ∀ k : X.s, ∀ l, Assigned η (J₀.w₀ l) → Patch.OldLocal
    (J₀.r l (evenMap h (D.atOld k (X.away k).τ)))
    ((J₀.w₀ l).comp (constants _ _ _ p b') ∘ Patch.System.oldRoots (X.V k) c)

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.ArithmeticPart
section



/-! # Transfer of the arithmetic local formulas to every positive word -/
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
    {J₀ : Patch.IntegralModel p a b' O (subgroup N m) κ ι K₂ N.J X.WeightIndex Ω₀}
    {F₀ : FixedAction N X κ}

open Patch.IntegralModel Patch.Coefficients
variable [DecidableEq X.WeightIndex] {θ : X.WeightIndex → Oˣ} {η : Ω₀ →* Oˣ}
  [IsDomain O] [CharZero O] [IsDiscreteValuationRing O] [Finite (ResidueField O)]
  (hθ : ∀ i, (θ i).val - 1 ∈ maximalIdeal O)
  (hj : n+1 + (n+1-1)*padicValNat p (Patch.NormVal N.J ι) ≤ a)
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 170000

include hθ hj in
theorem LevelLaws.at_classical (Y : LevelLaws h S₀ θ J₀) :
    AtClassical S₀ m ((J₀.precompose (evenMap h)).realize hθ hj) := by
  refine ⟨Y.trace.comp_continuous (even_cont h),?_,?_,Y.ord,?_⟩
  · intro l x hx
    exact (congrArg (J₀.r l) (even_ker h hx)).trans (map_one (J₀.r l))
  · intro l
    obtain ⟨P,hP⟩ := Y.dual l
    refine ⟨P,fun g ↦ ?_⟩
    have ht : levelTag N m (evenMap h g).val = (D.M.raw.t g.val).tag := h g.val
    exact (congrArg (J₀.r l) (even_conjugate h g)).trans ((hP (evenMap h g)).trans
      (congrArg₂ (fun (z : Z) (x : subgroup N m) ↦
        P.val * ((J₀.w₀ l (constants _ _ _ p b' (χ z).val)) • (J₀.r l x)ᵀ) * P.inv)
        ht (map_inv (evenMap h) g).symm))
  intro k l
  exact Patch.LocalPiece.precompose (evenMap h) (D.atFrob k) (D.atInertia k) (Y.marks k l)

variable [CharP (ResidueField O) p] [Fintype Ω₀] (ha : 2*(n+1) ≤ b')

theorem LevelOld.has_type (Y : LevelOld h η c J₀) :
    HasOldType ((J₀.precompose (evenMap h)).spec hθ hj ha η) c :=
  fun k l hl ↦ Y k l (assigned_iff.mpr hl)

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.GoodLevel
section




/-! # Pullback and summation need only be checked away from the ramification set -/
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
set_option maxHeartbeats 4700000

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
    {J₀ : Patch.IntegralModel p a b' O (subgroup N m) κ ι K₂ N.J X.WeightIndex Ω₀}
    {F₀ : FixedAction N X κ}

open Patch.IntegralModel
def GoodAction (F₀ : FixedAction N X κ)
    (J₀ : Patch.IntegralModel p a b' O (subgroup N m) κ ι K₂ N.J X.WeightIndex Ω₀) :=
  ∀ z : Frobenius K, z.v ∉ expand S (N.run.y m) → ∀ x : subgroup N m,
    levelπ N m z.φ⁻¹ = x.val →
      ∃ y, (∀ e, J₀.q₀ e y = (J₀.r e x).trace) ∧ J₀.Over y (F₀.a (N.M.π z.φ⁻¹))

theorem good_approx [Nonempty ι] (h : Aligned D m) (hc : J₀.continuousTraces)
    (ha : GoodAction F₀ J₀) (x : D.Even) (k : ℕ) :
    ∃ M, J₀.Pull (Patch.firstCoeff ι J₀.c (evenMap h x)) M ∧
      Patch.proj (maximalIdeal O ^ k) (summed M) =
        Patch.proj (maximalIdeal O ^ k) (F₀.a (N.run.seq.u m x.val)) := by
  let f := fun y : subgroup N m ↦ (N.run.seq.free m).b y.val
  have hf : Continuous f := (N.run.seq.free m).cont.comp continuous_subtype_val
  have hd := dense_level (N := N) H.point m
    (S' := expand S (N.run.y m)) (hS.union (Set.finite_range _))
  refine J₀.on_dense hc hd (z := F₀.a ∘ f)
    (fun k ↦ (F₀.lc k).comp_continuous hf) ?_ (evenMap h x) k
  rintro y ⟨z,hz,he⟩
  rw [Function.comp_apply,show f y = N.M.π z.φ⁻¹ by
    unfold f; rw [← he,level_pi]]
  exact ha z hz y he

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.TestedAction
section



/-! # Specialization to the old action from comparisons at good places -/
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
    {J₀ : Patch.IntegralModel p a b' O (subgroup N m) κ ι K₂ N.J X.WeightIndex Ω₀}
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

omit [Fintype Ω₀] in
include hθ hj ha in
theorem tested [Nonempty ι] (hc : J₀.continuousTraces)
    (hf : GoodAction F₀ J₀)
    (hb : F₀.σ.comp (weightC N X) = RingHom.id O)
    (hw : ∀ i, F₀.σ (wVar N X i) = (θ i).val)
    (q' : Out X.WeightIndex N.J ι O (n+1) →+* O ⧸ (maximalIdeal O)^(n+1))
    (hq : q'.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp F₀.σ)
    (x : D.Even) :
    let Y := (J₀.precompose (evenMap h)).realize hθ hj
    (q'.comp (Patch.IntegralModel.f (p := p) hθ hj ha (1 : Ω₀ →* Oˣ))).mapMatrix
      (Y.hyp (Patch.firstCoeff ι Y.c x)) =
    Patch.proj ((maximalIdeal O)^(n+1)) (F₀.a (N.run.seq.u m x.val)) := by
  obtain ⟨M,hM,he⟩ := good_approx h hc hf x (n+1)
  exact (hM.apply hθ hj ha F₀.σ hb hw q' hq).trans he

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.ArithmeticRealization
section



/-! # The single-level matrix and local hypotheses imply all finite operator tests -/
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
    {J₀ : Patch.IntegralModel p a b' O (subgroup N m) κ ι K₂ N.J X.WeightIndex Ω₀}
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

include hθ hj ha in
theorem arithmetic_realizable [Nonempty ι] (P₀ : LevelLaws h S₀ θ J₀)
    (hz : LevelOld h 1 .trivial J₀) (hd : LevelOld h η .distinct J₀)
    (he : ∀ t, π ∣ 1 - (η t).val)
    (hf : GoodAction F₀ J₀)
    (hb : F₀.σ.comp (weightC N X) = RingHom.id O)
    (hw : ∀ i, F₀.σ (wVar N X i) = (θ i).val) :
    Realizable π D S₀ F₀ K₂ n m := by
  let Y := J₀.precompose (evenMap h)
  refine ⟨a,Y.realize hθ hj,?_,_,_,Y.spec hθ hj ha 1,Y.spec hθ hj ha η,?_⟩
  · exact LevelLaws.at_classical h hθ hj P₀
  refine ⟨?_,?_,?_,?_⟩
  · exact LevelOld.has_type h hθ hj ha hz
  · exact LevelOld.has_type h hθ hj ha hd
  · exact Patch.Coefficients.same (p := p) (η := (1 : Ω₀ →* Oˣ)) (η' := η)
      ha (Nat.le_trans (Nat.le_add_right _ _) hj) hθ he
  exact tested h hθ hj ha P₀.trace hf hb hw

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.ClassicalLaws
section



/-! # Local and good-place data on the actual summands -/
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

structure ClassicalLaws (h : Aligned D m) (S₀ : X.Directions) (θ : X.WeightIndex → Oˣ)
    (F₀ : FixedAction N X κ)
    (J₀ : Patch.ClassicalMatrices p a b' O (subgroup N m) κ ι K₂ N.J X.WeightIndex Ω₀)
    [TopologicalSpace J₀.L] : Prop where
  values : ∀ l, Continuous (J₀.q₀ l)
  reps : ∀ l i r, Continuous fun g ↦ J₀.r l g i r
  locallyFinite : J₀.LocallyFinite
  unramified : ∀ z : Frobenius K, z.v ∉ expand S (N.run.y m) →
    ∀ x : subgroup N m, levelπ N m z.φ⁻¹ = x.val →
      ∀ k : ℕ, ∃ y, ∀ l, J₀.q₀ l y = (J₀.r l x).charpoly.coeff k
  operator : ∀ z : Frobenius K, z.v ∉ expand S (N.run.y m) →
    ∀ x : subgroup N m, levelπ N m z.φ⁻¹ = x.val →
      ∃ y, (∀ e, J₀.q₀ e y = (J₀.r e x).trace) ∧ J₀.Acts y (F₀.a (N.M.π z.φ⁻¹))
  dual : ∀ l, ∃ P : GL ι K₂, ∀ g : subgroup N m,
    J₀.r l (Patch.across (signedLevel N m) (levelπ N m (arch L)) g) =
      P.val * ((J₀.w₀ l (constants _ _ _ p b' (χ (levelTag N m g.val)).val)) •
        (J₀.r l g⁻¹)ᵀ) * P.inv
  ord : ∀ l, ∃ U, FlaggedPoint S₀ (fun k ↦ J₀.r l ∘ evenMap h ∘ D.atOld k)
    (J₀.w₀ l ∘ Patch.Coefficients.unit θ Ω₀ p b') U
  marks : ∀ (k : N.J) e, Patch.LocalPiece (J₀.w₀ e) (J₀.P e) (fun i ↦ J₀.C.X (k,i))
    (fun i ↦ J₀.δ (BUFM.Diagonal.generator _ (k,i))) (J₀.r e)
    (evenMap h (D.atFrob k)) (evenMap h (D.atInertia k))

def ClassicalOld (h : Aligned D m) (η : Ω₀ →* Oˣ) (c : Choice)
    (J₀ : Patch.ClassicalMatrices p a b' O (subgroup N m) κ ι K₂ N.J X.WeightIndex Ω₀) :=
  ∀ k : X.s, ∀ l, Assigned η (J₀.w₀ l) → Patch.OldLocal
    (J₀.r l (evenMap h (D.atOld k (X.away k).τ)))
    ((J₀.w₀ l).comp (constants _ _ _ p b') ∘ Patch.System.oldRoots (X.V k) c)


end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.ClassicalAt
section



/-! # The simultaneous unramified and two old local conditions at one level -/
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

def ClassicalAt (D : N.Ambient e χ H.j i) (S₀ : X.Directions) (θ : X.WeightIndex → Oˣ)
    (F₀ : FixedAction N X κ) (η : Ω₀ →* Oˣ) (K₂ : Type u) [Field K₂] [TopologicalSpace K₂]
    (m a b' : ℕ) :=
  ∀ h : Aligned D m, ∃ (B : Patch.ClassicalMatrices p a b' O (subgroup N m) κ ι K₂ N.J
       X.WeightIndex Ω₀) (_ : TopologicalSpace B.L) (_ : CompactSpace B.L) (_ : IsTopologicalRing B.L),
    ClassicalLaws h S₀ θ F₀ B ∧ ClassicalOld h 1 .trivial B ∧ ClassicalOld h η .distinct B

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end
