import PatchScopeLevel
import CoreBatch10530
import CoreBatch10128


-- PatchScopeSource
section



/-! Keep the original classical level and both specializations together. -/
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


variable {l₀ : ℕ} [DecidableEq N.J] {F₀ : FixedAction N X κ}
    {J₄ : Patch.IntegralHecke p (n+1) l₀ O D.Even κ ι K₂ N.J X.WeightIndex}
open Patch.IntegralHecke Patch.Truncated
set_option synthInstance.maxHeartbeats 170000
set_option maxHeartbeats 3000000

variable {f₄ g₄ : J₄.A →+* Out X.WeightIndex N.J ι O (n+1)}
    {U₄ : J₄.TypeAt f₄} {V₄ : J₄.TypeAt g₄}

theorem Compared.fixed_pair [CharP (ResidueField O) p]
    (P₀ : AtClassical S₀ m J₄) (E₀ : Compared π F₀ m U₄ V₄)
    (hb : F₀.σ.comp (weightC N X) = RingHom.id O)
    (hm : ∀ k l, F₀.σ (mVar N X k l) = 0) :
    Nonempty (OldPair π S₀ F₀ n m (targetIdeal N X n)
      (J₄.finite (Nat.succ_pos n) f₄ g₄)) := by
  obtain ⟨q',hq'⟩ := specialize_at (ι := X.WeightIndex) (σ := Params N.J ι) (n+1) F₀.σ hb
  have hq (s : Params N.J ι) :
      q' (red X.WeightIndex (Params N.J ι) O (n+1) (mark X.WeightIndex O s)) = 0 := by
    exact (DFunLike.congr_fun hq' _).trans
      ((congrArg (Ideal.Quotient.mk _) (hm s.1 s.2)).trans (map_zero _))
  let hn := Nat.succ_pos n
  refine ⟨⟨P₀.classicalPart f₄ g₄,U₄.first hn g₄,V₄.second hn f₄,
    E₀.trivial,E₀.distinct,expand_congruent _ E₀.same,q',q'.comp f₄,hq',
    expand_constant hn f₄ q' hq,?_⟩⟩
  intro x
  exact (congrArg (q'.comp f₄).mapMatrix
    (J₄.fixed_action hn f₄ g₄ (Patch.firstCoeff ι J₄.c x))).trans (E₀.fixed q' hq' x)

variable {Ω₀ : Type u} [CommGroup Ω₀] {b' : ℕ}
open Patch.IntegralModel Patch.Coefficients
variable [DecidableEq X.WeightIndex] {θ : X.WeightIndex → Oˣ} {η : Ω₀ →* Oˣ}
  [IsDomain O] [CharZero O] [IsDiscreteValuationRing O] [Finite (ResidueField O)]
  (hθ : ∀ i, (θ i).val - 1 ∈ maximalIdeal O)
  (hj : n+1 + (n+1-1)*padicValNat p (Patch.NormVal N.J ι) ≤ a)
set_option maxHeartbeats 7800000
set_option synthInstance.maxHeartbeats 520000

variable [CharP (ResidueField O) p] [Fintype Ω₀] (ha : 2*(n+1) ≤ b')
open Patch.IntegralHecke

variable [TopologicalSpace K₂] [IsTopologicalRing K₂] [T2Space K₂]

variable {t₀ : N.words.B.U →* Point e χ} {r₀ : Reps L ι O} {B₀ : X.Frames O}

/-- The finite Hecke object is exactly the specialization constructed
from these classical matrices. -/
def IntegralOrigin (D : N.Ambient e χ H.j i) (S₀ : X.Directions) (F₀ : FixedAction N X κ)
    (η : Ω₀ →* Oˣ) (hθ : ∀ i, (θ i).val - 1 ∈ maximalIdeal O) (m : ℕ)
    (Y₀ : Patch.FiniteHecke p (n+1) a (N.WeightAlgebra X) D.Even κ ι K₂) : Prop :=
  ∃ (h : Aligned D m) (b' : ℕ)
    (hj : n+1 + (n+1-1)*padicValNat p (Patch.NormVal N.J ι) ≤ a) (ha : 2*(n+1) ≤ b')
    (J₀ : Patch.ClassicalMatrices p a b' O (subgroup N m) κ ι K₂ N.J X.WeightIndex Ω₀),
    ∃ (c : subgroup N m → ℕ → J₀.L) (hc : Patch.EigenValues J₀.q₀ J₀.r c),
      LevelLaws h S₀ θ (J₀.integral c hc) ∧ GoodAction F₀ (J₀.integral c hc) ∧
      (∀ k : N.J, J₀.MixedOnLattice c k
        (evenMap h (D.atFrob k)) (evenMap h (D.atInertia k))) ∧
      (∀ k : X.s, J₀.OldOnLattice c 1 (evenMap h (D.atOld k (X.away k).τ))
        (Patch.System.oldRoots (X.V k) .trivial)) ∧
      (∀ k : X.s, J₀.OldOnLattice c η (evenMap h (D.atOld k (X.away k).τ))
        (Patch.System.oldRoots (X.V k) .distinct)) ∧
      let Y := (J₀.integral c hc).precompose (evenMap h)
      Y₀ = (Y.realize hθ hj).finite (Nat.succ_pos n)
        (Patch.IntegralModel.f (p := p) hθ hj ha (1 : Ω₀ →* Oˣ))
        (Patch.IntegralModel.f (p := p) hθ hj ha η)

include hθ hj ha in
theorem origin_at_level [Nonempty ι] [Infinite K₂] (h : Aligned D m)
    (level : ClassicalAt D S₀ θ F₀ η K₂ m a b')
    (he : ∀ t, π ∣ 1 - (η t).val)
    (hb : F₀.σ.comp (weightC N X) = RingHom.id O)
    (hw : ∀ i, F₀.σ (wVar N X i) = (θ i).val)
    (hm : ∀ k l, F₀.σ (mVar N X k l) = 0) :
    ∃ Y₀ : Patch.FiniteHecke p (n+1) a (N.WeightAlgebra X) D.Even κ ι K₂,
      Nonempty (OldPair π S₀ F₀ n m (targetIdeal N X n) Y₀) ∧
      IntegralOrigin D S₀ F₀ η hθ m Y₀ := by
  obtain ⟨J₀,top,cp,rg,hL,h₁,h₂⟩ := level h
  obtain ⟨c,hc,l,g,f,o,o',L₀,Q₀⟩ :=
    ClassicalLaws.integral_level h hθ hj ha hL h₁ h₂ he hb hw
  exact ⟨_,Compared.fixed_pair L₀ Q₀ hb hm,h,b',hj,ha,J₀,c,hc,l,g,f,o,o',rfl⟩

end Projection
end Ambient
end Marking
end BUFM.Primes

#print axioms BUFM.Primes.Marking.Ambient.Projection.origin_at_level

end
end


-- PatchScopeTowers
section



/-! One classical lattice and one graph at each index of the chosen sequence. -/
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
set_option maxHeartbeats 7200000
set_option synthInstance.maxHeartbeats 520000

variable [CharP (ResidueField O) p] [Fintype Ω₀] (ha : 2*(n+1) ≤ b')
open Patch.IntegralHecke

variable [TopologicalSpace K₂] [IsTopologicalRing K₂] [T2Space K₂]

variable {t₀ : N.words.B.U →* Point e χ} {r₀ : Reps L ι O} {B₀ : X.Frames O}

include hθ in
/-- The same lattice supplies every signed polynomial identity, the two
old characters, the full graph over the truncated ring, and the two trace
systems passed to the comparison of supports. -/
theorem classical_towers_integral [Nonempty ι] [IsAlgClosed K₂] [Infinite K₂] {u₀ : ℕ}
    (levels : ∀ a b' : ℕ, 0 < a → 0 < b' → ∀ m, AtDepth N m a u₀ →
      ClassicalAt D S₀ θ F₀ η K₂ m a b')
    (he : ∀ t, π ∣ 1 - (η t).val)
    (hO : Coefficient p O) (h₀ : InitialWeight S₀ r₀ B₀ F₀.σ)
    (ht : ∀ g : D.Even, (F₀.a (N.run.v g.val)).mulVec F₀.v =
      (t₀ g.val).mat.val.trace • F₀.v)
    (hw : ∀ i, FullSpace.prescribed S₀ r₀ B₀ i = (θ i).val) :
    ∃ (d₂ : ℕ → ℕ) (Y : HeckeLevels π D S₀ d₂ (targetIdeal N X) F₀ K₂)
      (A : TraceInputs π D S₀ d₂ (targetIdeal N X) κ t₀ r₀ B₀),
      Y.Selected A ∧ Y.FullPrecision A ∧
        ∀ n, IntegralOrigin D S₀ F₀ η hθ (d₂ n) (Y.data n) := by
  let j (n : ℕ) := n+1 + (n+1-1)*padicValNat p (Patch.NormVal N.J ι)
  obtain ⟨d,hd,hv⟩ := Marked.select_with N.run.seq.kernels N.words.B.free.dense
    (fun n m ↦ AtDepth N m (j n) u₀ ∧ Aligned D m)
    (fun n ↦ (deep_levels N (j n) u₀).and (aligned D))
  have full (n : ℕ) :
      ∃ Y : Patch.FiniteHecke p (n+1) (j n) (N.WeightAlgebra X) D.Even κ ι K₂,
        Nonempty (OldPair π S₀ F₀ n (d n) (targetIdeal N X n) Y) ∧
          IntegralOrigin D S₀ F₀ η hθ (d n) Y := by
    have hn : 0 < j n := by unfold j; omega
    have hL := levels (j n) (2*(n+1)) hn (by omega) (d n) (hv n).1
    exact origin_at_level hθ (n := n) le_rfl le_rfl (hv n).2 hL he h₀.coeff
      (fun i ↦ (h₀.weight i).trans (hw i)) h₀.mark
  choose data hdata using full
  have hco : Patch.Cofinal (maximalIdeal (N.WeightAlgebra X)) (targetIdeal N X) := by
    intro k
    filter_upwards [eventually_ge_atTop k] with n hn
    exact Ideal.pow_le_pow_right (by omega : k ≤ n+1)
  let Y : HeckeLevels π D S₀ d (targetIdeal N X) F₀ K₂ :=
    ⟨hd,hco,j,data,fun n ↦ Classical.choice (hdata n).1⟩
  obtain ⟨A,hs,hf⟩ := Y.select_full_graphs hO h₀ ht
  exact ⟨d,Y,A,hs,hf,fun n ↦ (hdata n).2⟩

include hθ in
theorem classical_towers_with_integral_proof [Nonempty ι] [IsAlgClosed K₂] [Infinite K₂] {u₀ : ℕ}
    (levels : ∀ a b' : ℕ, 0 < a → 0 < b' → ∀ m, AtDepth N m a u₀ →
      ClassicalAt D S₀ θ F₀ η K₂ m a b')
    (he : ∀ t, π ∣ 1 - (η t).val)
    (hO : Coefficient p O) (h₀ : InitialWeight S₀ r₀ B₀ F₀.σ)
    (ht : ∀ g : D.Even, (F₀.a (N.run.v g.val)).mulVec F₀.v =
      (t₀ g.val).mat.val.trace • F₀.v)
    (hw : ∀ i, FullSpace.prescribed S₀ r₀ B₀ i = (θ i).val) :
    ∃ d₂, Nonempty (TraceInputs π D S₀ d₂ (targetIdeal N X) κ t₀ r₀ B₀) := by
  obtain ⟨d,_,A,_⟩ := classical_towers_integral hθ levels he hO h₀ ht hw
  exact ⟨d,⟨A⟩⟩

end Projection
end Ambient
end Marking
end BUFM.Primes

#print axioms BUFM.Primes.Marking.Ambient.Projection.classical_towers_integral
#print axioms BUFM.Primes.Marking.Ambient.Projection.classical_towers_with_integral_proof

end
end


-- PatchScopeAugmentation
section


/-! The canonical augmentation of the common graph over the entire coefficient ring. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Patch.FiniteHecke
open Matrix RegularAction
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 390000
variable {p : ℕ} [Fact p.Prime] {n j : ℕ}
    {S G κ ι K : Type u} [CommRing S] [Group G] [Field K]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (D : FiniteHecke p n j S G κ ι K)

/-- Set the polynomial variables to zero after passage to precision n. -/
def zeroAt : D.atPrecision.T →+* Coefficients.Cut D.A (p^n) :=
  Coefficients.fromCut ((Coefficients.mk D.A (p^n)).comp D.q) (p := p) (j := n)
    (by rw [← Nat.cast_pow,Coefficients.vanishes])

theorem zeroAt_onto : Function.Surjective D.zeroAt := by
  intro t
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective t
  obtain ⟨x,rfl⟩ := D.onto a
  exact ⟨Coefficients.mk D.B (p^n) x,rfl⟩

/-- This equality is simultaneous in all joint operators. The split image
is the one fixed by the hyperspecial level before the graph was chosen. -/
theorem canonical_specialization (M : D.atPrecision.Matrices) (h : FullAction M)
    (y : JointRing D.B D.L) :
    D.zeroAt.mapMatrix (M.action y) =
      (Coefficients.mk D.A (p^n)).mapMatrix
        (D.split.L * augment D.q (JointRing.act D.a y) * D.split.P) :=
  h.specialize D.zeroAt (Coefficients.mk D.A (p^n)) rfl y

theorem common_rank [Nontrivial D.atPrecision.T] :
    Module.finrank D.atPrecision.T (κ → D.atPrecision.T) = Fintype.card κ := by
  rw [Module.finrank_pi]

end BUFM.Patch.FiniteHecke
#print axioms BUFM.Patch.FiniteHecke.zeroAt_onto
#print axioms BUFM.Patch.FiniteHecke.canonical_specialization
#print axioms BUFM.Patch.FiniteHecke.common_rank

end
end
