import CoreBatch00542
import CoreBatch00103
import BUFM.RankTwists
import CoreBatch00109
import CoreBatch00112
import BUFM.ClassicalMatrices
import CoreBatch00543


-- BUFM.DeepLevels
section


/-! # The required extra three powers in the marking congruences -/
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





def AtDepth (N : Marking L p ρ C hS A) (m a u₀ : ℕ) :=
  ∀ k, p^(3*a+u₀) ∣ norm (N.run.y m k).v - 1

theorem deep_levels (N : Marking L p ρ C hS A) (a u₀ : ℕ) :
    ∀ᶠ m in atTop, AtDepth N m a u₀ := by
  filter_upwards [eventually_ge_atTop (3*a+u₀)] with m hm
  intro k
  obtain ⟨x,hx⟩ := (N.run.good m).depth k
  rw [hx,Nat.add_sub_cancel_left]
  exact dvd_mul_of_dvd_left (pow_dvd_pow p hm) x

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.ClassicalSource
section




/-! # The marked level as a relative quotient of the absolute group -/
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
set_option maxHeartbeats 3400000

open Patch.RawRing
namespace Projection
variable {κ : Type u} [Fintype κ] [DecidableEq κ]

    {I₂ : ℕ → Ideal (N.WeightAlgebra X)}
    {d₂ : ℕ → ℕ}

open Filter
variable {K₂ : Type u} [Field K₂]

    {I₃ : Ideal (N.WeightAlgebra X)} {Y₂ : Level D κ K₂ I₃}
    {Y₃ : ∀ n, Level D κ K₂ (I₂ n)}





def levelSource (N : Marking L p ρ C hS A) (m : ℕ) :
    Source (expand S (N.run.y m)) p (cut p ρ) :=
  let U := N.run.seq.U m
  let f := N.run.seq.free m
  { G := level N m
    π := levelπ N m
    onto := U.M.onto.comp U.D.restricted.quotient
    E := { G := U.D.G
           π := U.D.π
           restricted := U.D.restricted
           β := U.M.r
           cont := U.M.onto.continuous
           fixed := fun _ ↦ rfl }
    a := N.M.a.comp f.b
    finite := N.M.finite.comp_continuous f.cont
    above := fun x ↦ (congrArg N.M.a (level_pi N m x)).trans (N.M.above x)
    relative := by
      refine U.M.kernel.trans (congrArg (CompactSupport.residual p) ?_)
      ext x
      change N.M.a (U.D.β x) = 1 ↔ N.M.a (f.b (U.M.r x)) = 1
      rw [f.projection] }

def cmMap (N : Marking L p ρ C hS A) (m : ℕ) : cmGroup ρ →* subgroup N m :=
  ((levelπ N m).comp (cmGroup ρ).subtype).codRestrict (subgroup N m)
    fun g ↦ (signed_galois N m g.val).trans g.property

theorem cm_onto (N : Marking L p ρ C hS A) (m : ℕ) : Function.Surjective (cmMap N m) := by
  intro x
  obtain ⟨g,hg⟩ := (levelSource N m).onto.surjective x.val
  change levelπ N m g = x.val at hg
  refine ⟨⟨g,?_⟩,Subtype.ext hg⟩
  exact (signed_galois N m g).symm.trans ((congrArg (signedLevel N m) hg).trans x.property)

theorem cm_quotient (N : Marking L p ρ C hS A) (m : ℕ) (B : Primes.Ground L p ρ) :
    IsQuotientMap (cmMap N m) := by
  haveI := Reduction.compact_galois (K := K)
  haveI : CompactSpace (cmGroup ρ) := isCompact_iff_compactSpace.mp
    ((B.lc.comp fun z ↦ d.δ z.tag).isClosed_fiber 1).isCompact
  have he : Continuous (cmMap N m) :=
    ((levelSource N m).onto.continuous.comp continuous_subtype_val).subtype_mk _
  exact he.isClosedMap.isQuotientMap he (cm_onto N m)

theorem cm_across (N : Marking L p ρ C hS A) (m : ℕ) (c : GK K) (g : cmGroup ρ) :
    cmMap N m (Patch.across (d.δ.comp (tag ρ)) c g) =
    Patch.across (signedLevel N m) (levelπ N m c) (cmMap N m g) := by
  apply Subtype.ext
  change levelπ N m (c*g.val*c⁻¹) = levelπ N m c * levelπ N m g.val * (levelπ N m c)⁻¹
  rw [map_mul,map_mul,map_inv]

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.LevelConstituent
section



/-! # An individual classical representation at a marked auxiliary level -/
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
set_option maxHeartbeats 3400000

open Patch.RawRing
namespace Projection
variable {κ : Type u} [Fintype κ] [DecidableEq κ]

    {I₂ : ℕ → Ideal (N.WeightAlgebra X)}
    {d₂ : ℕ → ℕ}

open Filter
variable {K₂ : Type u} [Field K₂]

    {I₃ : Ideal (N.WeightAlgebra X)} {Y₂ : Level D κ K₂ I₃}
    {Y₃ : ∀ n, Level D κ K₂ (I₂ n)}





open Isobaric
variable {S' : Set (Place K)} {s₁ : cmGroup ρ →* Matrix ι ι K₂}
    {y : subgroup N m →* Matrix ι ι K₂}

theorem realized (N : Marking L p ρ C hS A) (m : ℕ) (B : Primes.Ground L p ρ)
    (Y : IntegralModelAt p s₁) (hs : S'.Finite)
    (hf : Agrees S' Y.integral Y.j) (hu : CMUnramified (expand S (N.run.y m)) s₁) :
    ∃ y : subgroup N m →* Matrix ι ι K₂, ∀ g, y (cmMap N m g) = s₁ g := by
  apply Isobaric.factor (cm_onto N m)
  intro x hx
  exact Y.through (levelSource N m) B C.cheb hs hf hu x (congrArg Subtype.val hx)

theorem realized_cont [TopologicalSpace K₂] (B : Primes.Ground L p ρ)
    (h : ∀ g, y (cmMap N m g) = s₁ g)
    (hr : ∀ i j, Continuous fun x ↦ s₁ x i j) (i j) :
    Continuous fun g ↦ y g i j :=
  Isobaric.continuous_factor (cm_quotient N m B) h hr i j

omit [IsLocalRing O] [IsNoetherianRing (MvPowerSeries N.coords O)] in
theorem realized_dual (h : ∀ g, y (cmMap N m g) = s₁ g) (f : O →+* K₂)
    (hp : Isobaric.Form (Patch.across (d.δ.comp (tag ρ)) (arch L))
      (fun g ↦ f (χ (ρ g.val).tag).val) s₁) :
    Isobaric.Form (Patch.across (signedLevel N m) (levelπ N m (arch L)))
      (fun g ↦ f (χ (levelTag N m g.val)).val) y := by
  apply hp.descend (cm_onto N m) h (cm_across N m (arch L))
  intro x
  have he : levelTag N m (cmMap N m x).val = (ρ x.val).tag := by
    change N.V.ζ (N.V.q ((N.run.seq.free m).b (levelπ N m x.val))) = _
    rw [level_pi,N.tags]
    rfl
  rw [he]

theorem realized_good (h : ∀ g, y (cmMap N m g) = s₁ g)
    (z : Frobenius K) (x : subgroup N m) (he : levelπ N m z.φ⁻¹ = x.val) :
    ∃ g : cmGroup ρ, z.φ⁻¹ = g.val ∧ y x = s₁ g := by
  have hn : d.δ (ρ z.φ⁻¹).tag = 1 :=
    (signed_galois N m _).symm.trans ((congrArg (signedLevel N m) he).trans x.property)
  let g : cmGroup ρ := ⟨z.φ⁻¹,hn⟩
  exact ⟨g,rfl,(congrArg y (show cmMap N m g = x from Subtype.ext he)).symm.trans (h g)⟩

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.MatchedAtP
section




/-! # Ordinary flags of the classical summands in weight coordinates -/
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
set_option maxHeartbeats 3400000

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
open Patch.Coefficients
variable [DecidableEq X.WeightIndex] {θ : X.WeightIndex → Oˣ}
set_option synthInstance.maxHeartbeats 170000

theorem matched_at_p [TopologicalSpace K₂] [IsTopologicalRing K₂] [T2Space K₂] [CharZero K₂]
    (B : Primes.Ground L p ρ) (S₀ : X.Directions)
    (hr : ∀ l i j, Continuous fun g ↦ J₀.r l g i j)
    (hd : ∀ k : X.t, ∀ x : L.oldGroup k, digit K p x.val = 1)
    (hp : ∀ k : X.t, ∃ a, (X.ord k).q ∣ p^a)
    (hm : ∀ l, ∀ k : X.t, Nonempty (Periods.LocalMatch (S₀ k) θ (J₀.w₀ l)
      (fun i t ↦ ⟨k,i,t⟩) ((J₀.r l).comp (localMapAt h k)))) :
    ∀ l, ∃ U, FlaggedPoint S₀ (fun k ↦ J₀.r l ∘ evenMap h ∘ D.atOld k)
      (J₀.w₀ l ∘ Patch.Coefficients.unit θ Ω₀ p b') U := by
  intro l
  apply assembled_ord h B S₀ _ _ (hr l) hd hp
  exact fun k ↦ (hm l k).some.inertial (X.idx k)

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.WordFiniteness
section



/-! # The terminal characteristic-p word representation has finite image under the two tower hypotheses -/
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
variable (H : N.FullHypotheses X e χ G gap) {D : N.Ambient e χ H.j i}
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
    (RB : Patch.RestrictedBurnside.{u}) (hp : Irreducible π)
    (M : WeightMap W)

variable [Finite Z] {u' : Space N X →+* O} {Ξ : Type u}
    (Δ₀ : FlagFamily.System p (W.family S₀) W.old)
    (DP : DepthCriteria.{u}) (norm : Normalize.{u} p)
    (QF : QuasiFinite.{u}) (EL : EtaleLifts.{u})
    (LD : LocalDimensions.{u})
    (D₀ : N.FullSystem e χ G V i H.j)
open Incidence.FlagFamily

variable {P₁ : ι → ι → Prop} {e₁ : Symmetry P₁ Z} {l : O →+* Λ}
    {B₀ : X.Frames Λ} {u : Space N X →+* Λ}
    {t₁ : N.words.B.U →* Point e₁ ω} {Y₁ : T → Point e₁ ω}
    [Fintype (Polar.Cells P₁)] [IsDomain Λ] [IsDiscreteValuationRing Λ]
    {J₁ : Type u} {D₂ : X.Division P₁ J₁}

include CA CF RB hp DP norm QF EL LD D₀

set_option maxHeartbeats 4500000 in
theorem finite_word (hO : Coefficient p O) (hΔ : Δ₀.Functorial)
    (hD : D₀.Clear)
    (h₀ : AtZero H (W := W) S₀ u')
    (hd : Diagonal N.run.seq.kernels d₂)
    (ht : Layers S₀ .trivial d₂ T₂) (hz : Layers S₀ .distinct d₂ T₃)
    (cong : Patch.Congruent (Ideal.span {weightC N X π}) T₂.act T₃.act)
    (first : FirstVector M T₂ u')
    (z : W.Recorded S₀ u t₁ Y₁ g₀ r B₀) (h : Refines e₁ e)
    (hc : N.CloseBlock D₂ t₁ r) (hu : (u.comp W.base) π = 0)
    (hg : ∀ k, g₀ k = 0) (hw : ∀ k, FullSpace.prescribed S₀ r B₀ k = 1)
    (label : ι → Ξ) (hl : ∀ i j, label i = label j ↔ P₁ i j)
    (h₁ : (W.family S₀).Leads W.old V.first.val (selectedBasis V G) (RingHom.ker u)) :
    (Set.range t₁).Finite := by
  let α := algebraMap Λ (FractionRing Λ)
  have ha : Function.Injective α := IsFractionRing.injective _ _
  have hb : maximalIdeal O ≤ RingHom.ker (u.comp W.base) := by
    rw [hp.maximalIdeal_eq]
    exact (Ideal.span_singleton_le_iff_mem _).mpr hu
  obtain ⟨ys,hy,hy',_⟩ := hc
  have htarg := z.last h M hb hg hw ha hl ys hy hy'
  apply z.finite h ha
  refine finite_of_layers H CA CF RB hp M Δ₀ DP norm QF EL LD D₀ hO hΔ hD h₀ ?_
    hd ht hz cong first label htarg
  rw [RingHom.ker_comp_of_injective _ ha]
  exact h₁

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end
