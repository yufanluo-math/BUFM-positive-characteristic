import PatchScopeIntegral
import CoreBatch10128




/-! # The two specialized types and all mixed words on the same classical level -/
set_option autoImplicit false
set_option Elab.async false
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
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 520000

variable [CharP (ResidueField O) p] [Fintype Ω₀] (ha : 2*(n+1) ≤ b')
open Patch.IntegralHecke

variable [TopologicalSpace K₂] [IsTopologicalRing K₂] [T2Space K₂]
  [TopologicalSpace J₀.L] [CompactSpace J₀.L] [IsTopologicalRing J₀.L]

include hθ hj ha in
/-- The original lattice, its dense spherical extension, and the two evaluations
used in patching. All identities use the same coefficient function. -/
theorem ClassicalLaws.integral_level [Nonempty ι] [Infinite K₂]
    (P₀ : ClassicalLaws h S₀ θ F₀ J₀)
    (hz : ClassicalOld h 1 .trivial J₀) (hd : ClassicalOld h η .distinct J₀)
    (he : ∀ t, π ∣ 1 - (η t).val)
    (hb : F₀.σ.comp (weightC N X) = RingHom.id O)
    (hw : ∀ i, F₀.σ (wVar N X i) = (θ i).val) :
    ∃ (c : subgroup N m → ℕ → J₀.L) (hc : Patch.EigenValues J₀.q₀ J₀.r c),
      LevelLaws h S₀ θ (J₀.integral c hc) ∧ GoodAction F₀ (J₀.integral c hc) ∧
      (∀ k : N.J, J₀.MixedOnLattice c k
        (evenMap h (D.atFrob k)) (evenMap h (D.atInertia k))) ∧
      (∀ k : X.s, J₀.OldOnLattice c 1 (evenMap h (D.atOld k (X.away k).τ))
        (Patch.System.oldRoots (X.V k) .trivial)) ∧
      (∀ k : X.s, J₀.OldOnLattice c η (evenMap h (D.atOld k (X.away k).τ))
        (Patch.System.oldRoots (X.V k) .distinct)) ∧
      let Y := (J₀.integral c hc).precompose (evenMap h)
      AtClassical S₀ m (Y.realize hθ hj) ∧
        Compared π F₀ m (Y.spec hθ hj ha 1) (Y.spec hθ hj ha η) := by
  obtain ⟨c,hc,hL,hG⟩ := ClassicalLaws.into_level h P₀
  refine ⟨c,hc,hL,hG,?_,?_,?_,LevelLaws.at_classical h hθ hj hL,?_⟩
  · exact fun k ↦ Patch.ClassicalMatrices.mixed_on_lattice hc k _ _ (P₀.marks k)
  · exact fun k ↦ Patch.ClassicalMatrices.old_on_lattice hc 1 _ _ (hz k)
  · exact fun k ↦ Patch.ClassicalMatrices.old_on_lattice hc η _ _ (hd k)
  have hz' : LevelOld h 1 .trivial (J₀.integral c hc) := hz
  have hd' : LevelOld h η .distinct (J₀.integral c hc) := hd
  exact ⟨LevelOld.has_type h hθ hj ha hz',LevelOld.has_type h hθ hj ha hd',
    Patch.Coefficients.same (p := p) (η := (1 : Ω₀ →* Oˣ)) (η' := η)
      ha (Nat.le_trans (Nat.le_add_right _ _) hj) hθ he,
    tested h hθ hj ha hL.trace hG hb hw⟩

end Projection
end Ambient
end Marking
end BUFM.Primes

#print axioms BUFM.Primes.Marking.Ambient.Projection.ClassicalLaws.integral_level
