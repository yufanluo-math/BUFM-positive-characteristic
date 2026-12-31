import CoreBatch00559
import CoreBatch00558
import CoreBatch00348
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import CoreBatch00341
import CoreBatch00337
import BUFM.FlagComparison
import CoreBatch00373
import BUFM.GraphMatrices
import BUFM.CycloProduct
import BUFM.TraceGram


-- Extended755.E138
section




/-! # A fixed coefficient ring gives the required finite trace. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Primes.Catalogue
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes PositiveBG NormSymbol
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 230000
namespace CompactSecond.FiniteRing
open CompactFirst
variable {p b : ℕ} [Fact p.Prime]
variable {G M U K : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [Field K] {A : Action G M} {D : Action G (Mu K p b)}
    {Ω : Places G U} {ha : IsLocallyConstant A} {hd : IsLocallyConstant D}
variable [NumberField K] {e : G →* ℤ_[p]}
open Infinite

/-- Consequences of the first horizontal arrow for a *fixed*
coefficient ring. The finite generation assertion is used in degree two.
Finiteness in degree three follows from the adjoint itself. -/
def RingAt (Ω : Places G U) (K : Type u) [Field K]
    (e : G →* ℤ_[p]) (b : ℕ) : Prop :=
  ∃ w : Lim.three (Tate K e b) Ω →+ ZMod (p^b),
    ∀ (M : Type u) [AddCommGroup M] [Finite M] [Module (ZMod (p^b)) M] (A : Action G M),
      ∀ ha : IsLocallyConstant A, ∀ ht : IsLocallyConstant (Tate K e b),
        Finite (Lim.two A Ω) ∧ Nonempty (Adjoints Ω ha ht w)

theorem RingAt.atExponent (H : RingAt Ω K e b) : AtExponent Ω K e b := by
  obtain ⟨w,hw⟩ := H
  refine ⟨(character p b).comp w,?_⟩
  intro M _ _ A ha hm ht
  letI := AddCommGroup.zmodModule hm
  haveI := finite_mu K p b
  obtain ⟨hf,⟨h⟩⟩ := hw M A ha ht
  exact ⟨hf,h.finite_three,h.middle,rfl⟩

end CompactSecond.FiniteRing
end BUFM.Primes.Catalogue
end
end


-- Extended755.E139
section


/-! # Global duality from separate finite coefficient rings. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Primes.Catalogue
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes PositiveBG NormSymbol
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 230000
namespace CompactSecond.FiniteRing
open CompactFirst
variable {p b : ℕ} [Fact p.Prime]
variable {G M U K : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [Field K] {A : Action G M} {D : Action G (Mu K p b)}
    {Ω : Places G U} {ha : IsLocallyConstant A} {hd : IsLocallyConstant D}
variable [NumberField K] {e : G →* ℤ_[p]}
open Infinite

/-- Compact-first duality over each positive prime power separately. -/
def EachRing (K : Type u) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (S : Set (Place K)), S.Finite → ContainsP S p → ∀ (R : Infinity K)
    {U : Type u} [Fintype U] (f : U → Place K ⊕ R.W), Invariants.Enumeration S R f →
    ∀ (d : U → Subgroup (GK K)), (∀ i, Site R (f i) (d i)) →
    ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      (π : GK K →* G) (q : Restricted S π)
      (e : G →* ℤ_[p]), FiniteLevels e → ∀ _hc : ∀ g, e (π g) = cyclotomic K p g,
      let Ω := collection d q.quotient.continuous
      ∀ b : ℕ, 0 < b → RingAt Ω K e b


theorem EachRing.separate (h : EachRing K p) : Separate K p := by
  intro S hs hp R U _ f hf d hd G _ _ _ _ π q e hl hc _ b hb
  exact (h S hs hp R f hf d hd π q e hl hc b hb).atExponent

theorem EachRing.middle (h : EachRing K p) : MiddleMap K p :=
  h.separate.middle

end CompactSecond.FiniteRing
end BUFM.Primes.Catalogue
end
end


-- Positive.AssemblingUnequalBlocksIntoOneConjugacy
section







/-! # Assembling matrices indexed by a variable family of finite sets -/
noncomputable section
namespace BUFM.TameGeometry.Cyclic
open Matrix Polynomial IsLocalRing
universe u v w
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 360000
variable {R : Type u} [CommRing R]
    {ι κ γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype γ] [DecidableEq γ]
def byColumns {I : Type v} {d : I → ℕ}
    (C : ∀ i, Matrix ι (Fin (d i)) R) : Matrix ι (Σ i, Fin (d i)) R :=
  Matrix.of fun a p ↦ C p.1 a p.2

def byRows {I : Type v} {d : I → ℕ}
    (U : ∀ i, Matrix (Fin (d i)) ι R) : Matrix (Σ i, Fin (d i)) ι R :=
  Matrix.of fun p a ↦ U p.1 p.2 a

omit [Fintype ι] [DecidableEq ι] in
theorem compose_blocks {I : Type v} [Fintype I] {d : I → ℕ}
    (C : ∀ i, Matrix ι (Fin (d i)) R) (U : ∀ i, Matrix (Fin (d i)) ι R) :
    byColumns C * byRows U = ∑ i, C i * U i := by
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_sigma,Matrix.sum_apply]
  rfl

omit [DecidableEq ι] in
theorem compare_blocks {I : Type v} [DecidableEq I] {d : I → ℕ}
    (C : ∀ i, Matrix ι (Fin (d i)) R) (U : ∀ i, Matrix (Fin (d i)) ι R)
    (h : ∀ i, U i * C i = 1) (hg : ∀ i j, i ≠ j → U i * C j = 0) :
    byRows U * byColumns C = 1 := by
  ext ⟨i,a⟩ ⟨j,b⟩
  change (U i * C j) a b = _
  by_cases hij : i = j
  · subst j
    simp [h,Matrix.one_apply]
  · rw [hg i j hij,Matrix.one_apply,Matrix.zero_apply,if_neg]
    exact fun e ↦ hij (congrArg Sigma.fst e)

omit [DecidableEq ι] in
theorem assemble {I : Type v} [Fintype I] [DecidableEq I] {d : I → ℕ}
    (C : ∀ i, Matrix ι (Fin (d i)) R)
    (J : Matrix ι ι R) (B : ∀ i, Matrix (Fin (d i)) (Fin (d i)) R)
    (h : ∀ i, J * C i = C i * B i) :
    J * byColumns C = byColumns C * blockDiagonal' B := by
  ext a ⟨i,b⟩
  change (J * C i) a b = _
  rw [h,Matrix.mul_apply, Matrix.mul_apply,Fintype.sum_sigma,Finset.sum_eq_single i]
  · simp [byColumns,blockDiagonal'_apply]
  · intro j _ hji
    simp [blockDiagonal'_apply_ne _ _ _ hji]
  · simp
end BUFM.TameGeometry.Cyclic

end
end


-- Positive.IntegralJordanBasisOnTheCyclicLocus
section




/-! # An integral Jordan basis on the cyclic locus -/
noncomputable section
namespace BUFM.TameGeometry.Cyclic
open Matrix Polynomial IsLocalRing
universe u v w
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 360000
variable {R : Type u} [CommRing R]
    {ι κ γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype γ] [DecidableEq γ]
variable [IsLocalRing R] {I : Type v} [Fintype I] {d : I → ℕ}
    {Φ J : Matrix ι ι R} {q : ℕ}
theorem conjugate_sum [DecidableEq I] (D : Decomposition Φ d)
    (V B : ∀ i, Matrix (Fin (d i)) (Fin (d i)) R)
    (hu : ∀ i, IsUnit (V i).det)
    (h : ∀ i, J * (D.col i * V i) = (D.col i * V i) * B i) :
    ∃ (C : Matrix ι (Σ i, Fin (d i)) R) (U : Matrix (Σ i, Fin (d i)) ι R),
      C * U = 1 ∧ U * C = 1 ∧ J * C = C * blockDiagonal' B := by
  let C := fun i ↦ D.col i * V i
  let U := fun i ↦ (V i)⁻¹ * D.row i
  refine ⟨byColumns C,byRows U,?_,?_,assemble C _ B h⟩
  · rw [compose_blocks,← D.total]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [C,U]
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (V i),Matrix.mul_nonsing_inv _ (hu i),Matrix.one_mul]
  · apply compare_blocks C U
    · intro i
      dsimp only [C,U]
      rw [Matrix.mul_assoc,← Matrix.mul_assoc (D.row i),D.left,Matrix.one_mul,
        Matrix.nonsing_inv_mul _ (hu i)]
    · intro i j hij
      dsimp only [C,U]
      rw [Matrix.mul_assoc,← Matrix.mul_assoc (D.row i),disjoint D hij,Matrix.zero_mul,Matrix.mul_zero]

theorem jordan_over_the_base [IsReduced R] [DecidableEq I] (D : Decomposition Φ d)
    (hn : IsNilpotent J) (ht : Φ * (1+J) = (1+J)^q * Φ) (hq : (q : ResidueField R) = 1)
    (hc : ∀ i, ∃ x : Fin (d i) → ResidueField R,
      (cyclicMatrix ((residue R).mapMatrix (D.part J i)) x).det ≠ 0) :
    ∃ (C : Matrix ι (Σ i, Fin (d i)) R) (U : Matrix (Σ i, Fin (d i)) ι R),
      C * U = 1 ∧ U * C = 1 ∧ J * C = C * blockDiagonal' (fun i ↦ shift R (d i)) := by
  choose x hx using hc
  choose f hf using (residue_surjective (R := R))
  let y := fun i ↦ f ∘ x i
  let V := fun i ↦ cyclicMatrix (D.part J i) (y i)
  refine conjugate_sum D V _ ?_ ?_
  · intro i
    apply cyclic_unit
    rw [show residue R ∘ y i = x i by funext k; exact hf _]
    exact hx i
  · intro i
    dsimp only [V]
    rw [← Matrix.mul_assoc,preserved D hn ht hq, Matrix.mul_assoc,
      cyclic_shift (nilpart D hn ht hq i),Matrix.mul_assoc]
end BUFM.TameGeometry.Cyclic

end
end


-- Positive.JordanSpecializationOfTheTamePair
section


/-! # The Jordan blocks at every specialization of a tame pair on the cyclic locus -/
noncomputable section
namespace BUFM.TameGeometry.Cyclic
open Matrix Polynomial IsLocalRing
universe u v w
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 360000
variable {R : Type u} [CommRing R]
    {ι κ γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype γ] [DecidableEq γ]
theorem map_jordan {S : Type*} [CommRing S] (f : R →+* S)
    {I : Type v} [DecidableEq I] (d : I → ℕ) :
    (blockDiagonal' (fun i ↦ shift R (d i))).map f =
      blockDiagonal' (fun i ↦ shift S (d i)) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases h : i = j
  · subst j
    simp [blockDiagonal'_apply,shift,apply_ite f]
  · rw [Matrix.map_apply, blockDiagonal'_apply_ne _ _ _ h,blockDiagonal'_apply_ne _ _ _ h,map_zero]

variable [IsLocalRing R] {I : Type v} [Fintype I] {d : I → ℕ}
    {Φ J : Matrix ι ι R} {q : ℕ}

theorem jordan_specialization [IsReduced R] [DecidableEq I] (D : Decomposition Φ d)
    (hn : IsNilpotent J) (ht : Φ * (1+J) = (1+J)^q * Φ) (hq : (q : ResidueField R) = 1)
    (hc : ∀ i, ∃ x : Fin (d i) → ResidueField R,
      (cyclicMatrix ((residue R).mapMatrix (D.part J i)) x).det ≠ 0)
    {S : Type w} [CommRing S] (f : R →+* S) :
    ∃ (C : Matrix ι (Σ i, Fin (d i)) S) (U : Matrix (Σ i, Fin (d i)) ι S),
      C * U = 1 ∧ U * C = 1 ∧ J.map f * C = C * blockDiagonal' (fun i ↦ shift S (d i)) := by
  obtain ⟨C,U,h₁,h₂,h₃⟩ := jordan_over_the_base D hn ht hq hc
  refine ⟨C.map f,U.map f,?_,?_,?_⟩
  · rw [← Matrix.map_mul,h₁]
    exact map_one f.mapMatrix
  · rw [← Matrix.map_mul,h₂]
    exact map_one f.mapMatrix
  · rw [← Matrix.map_mul,h₃,Matrix.map_mul,map_jordan]
end BUFM.TameGeometry.Cyclic

end
end


-- Positive.ContractionsAndComponentsOverAGivenLabel
section


/-! # Contraction of a flag point and selection of the horizontal component -/
noncomputable section
namespace BUFM.Incidence
open Matrix Pattern Ordinary IsLocalRing
universe u
variable {R S T A B Λ ι J σ : Type u} [CommRing R] [CommRing S] [CommRing T]
    [CommRing A] [CommRing B] [CommRing Λ] {p : ℕ}
    [Fintype ι] [DecidableEq ι] {o : J → Index ι}

variable {K : Type u} [CommRing K] {u : R →+* Λ} {a : S →+* Λ}
    {l : K →+* R} {s : K →+* S}

open Topology
variable {Y : Type u} [TopologicalSpace Y] {x : Y} {P : Projection R Y} {F : FlagFamily R o}
namespace FlagFamily

open TopologicalSpace
variable {E : Type u} [Field E] {b : K →+* B} {s' : K →+* A}

variable {X : Display p F l s} {Z : Display p F l s'} {v : S →+* A}
    {U V : Frames J ι E} {t : R →+* E} {a : S →+* E}

variable [IsLocalRing K] [IsLocalRing R]

variable {G : Frames J ι (ResidueField K)} {Ω : Ideal R → Prop} {d : ℕ}
    {I I' : Ideal K} {D : System p F l}

variable [Finite (ResidueField K)] {d' : ℕ} {w₀ w₁ : Ideal R}


variable {L : Type u} [Finite L] {I₁ I₀ : L → Ideal K} {Iχ : Ideal K}
    (M₁ : ∀ k, Selected (D.branch (I₁ k)) (I₁ k) G Ω d)
    (M₀ : ∀ k, Selected (D.branch (I₀ k)) (I₀ k) G Ω d')
    (Mχ : Selected (D.branch Iχ) Iχ G Ω d)

namespace System

set_option maxHeartbeats 2100000

omit [IsLocalRing K] [IsLocalRing R] [Finite (ResidueField K)] in
theorem branch_contraction (D : System p F l) (I : Ideal K) (y : (D.branch I).Y) :
    I ≤ Ideal.comap l ((D.branch I).P.atPoint y) := by
  obtain ⟨E,hE,_,u,a,_,U,_,hu,_,hy,_⟩ := (D.branch I).pair y y rfl
  subst y
  rw [(D.branch I).over hu,RingHom.comap_ker,← hu.comp]
  intro r hr
  rw [RingHom.mem_ker,RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem.mpr hr,map_zero]

theorem all_lift_components (M : Selected (D.branch I) I G Ω d)
    (N : Selected (D.branch I') I' G Ω d')
    (hl : Function.Surjective ((residue R).comp l))
    (h : I ≤ I') (hr : F.Rigid N.prime)
    (x : (D.branch I).Y) (hx : Generic x) (hx' : (D.branch I).P.atPoint x ≤ N.prime) :
    (D.branch I).P.atPoint x = M.prime := by
  exact congrArg (D.branch I).P.atPoint
    (N.ch.over_generic M.ch _ _ (D.inclusion h).continuous (M.center_under N hl h)
      (Selected.only D N h hr) hx hx')

end System
end FlagFamily
end BUFM.Incidence

end

noncomputable section
namespace BUFM.Incidence
open Matrix Pattern Ordinary IsLocalRing
universe u
variable {R S T A B Λ ι J σ : Type u} [CommRing R] [CommRing S] [CommRing T]
    [CommRing A] [CommRing B] [CommRing Λ] {p : ℕ}
    [Fintype ι] [DecidableEq ι] {o : J → Index ι}

variable {K : Type u} [CommRing K] {u : R →+* Λ} {a : S →+* Λ}
    {l : K →+* R} {s : K →+* S}

open Topology
variable {Y : Type u} [TopologicalSpace Y] {x : Y} {P : Projection R Y} {F : FlagFamily R o}
namespace FlagFamily

open TopologicalSpace
variable {E : Type u} [Field E] {b : K →+* B} {s' : K →+* A}

variable {X : Display p F l s} {Z : Display p F l s'} {v : S →+* A}
    {U V : Frames J ι E} {t : R →+* E} {a : S →+* E}

variable [IsLocalRing K] [IsLocalRing R]

variable {G : Frames J ι (ResidueField K)} {Ω : Ideal R → Prop} {d : ℕ}
    {I I' : Ideal K} {D : System p F l}

variable [Finite (ResidueField K)] {d' : ℕ} {w₀ w₁ : Ideal R}


variable {L : Type u} [Finite L] {I₁ I₀ : L → Ideal K} {Iχ : Ideal K}
    (M₁ : ∀ k, Selected (D.branch (I₁ k)) (I₁ k) G Ω d)
    (M₀ : ∀ k, Selected (D.branch (I₀ k)) (I₀ k) G Ω d')
    (Mχ : Selected (D.branch Iχ) Iχ G Ω d)

namespace System

set_option maxHeartbeats 2100000

/-- The statement for the full images, including every component of
the special fibre which meets the indicated open. -/
structure AllBranches (D : System p F l) (I₁ I₀ : L → Ideal K) (Iχ : Ideal K)
    (C₁ C₀ : L → Ideal R) (Cχ : Ideal R) (Ω : Ideal R → Prop) (d d' : ℕ) : Prop where
  pure₁ : PureOn (D.image I₁) Ω d
  pureχ : PureOn (D.single Iχ) Ω d
  pure₀ : PureOn (D.image I₀) Ω d'
  whole : ∀ i, C₁ i ∈ (D.image I₁).minimalPrimes ∧ Ω (C₁ i) ∧
    ringKrullDim (R ⧸ C₁ i) = d
  twist : Cχ ∈ (D.single Iχ).minimalPrimes ∧ Ω Cχ ∧ ringKrullDim (R ⧸ Cχ) = d
  special : ∀ i, C₀ i ∈ (D.image I₀).minimalPrimes ∧ Ω (C₀ i) ∧
    ringKrullDim (R ⧸ C₀ i) = d'
  contained : ∀ i, C₁ i ≤ C₀ i ∧ Cχ ≤ C₀ i
  unique₁ : ∀ i, ∀ P ∈ (D.image I₁).minimalPrimes, P ≤ C₀ i → P = C₁ i
  uniqueχ : ∀ i, ∀ P ∈ (D.single Iχ).minimalPrimes, P ≤ C₀ i → P = Cχ

end System
end FlagFamily
end BUFM.Incidence

end
end


-- Positive.TheFullTwoSidedComparisonOnEverySpecialComponent
section


/-! # Both containments and both uniqueness assertions at every special label -/
noncomputable section
namespace BUFM.Incidence
open Matrix Pattern Ordinary IsLocalRing
universe u
variable {R S T A B Λ ι J σ : Type u} [CommRing R] [CommRing S] [CommRing T]
    [CommRing A] [CommRing B] [CommRing Λ] {p : ℕ}
    [Fintype ι] [DecidableEq ι] {o : J → Index ι}

variable {K : Type u} [CommRing K] {u : R →+* Λ} {a : S →+* Λ}
    {l : K →+* R} {s : K →+* S}

open Topology
variable {Y : Type u} [TopologicalSpace Y] {x : Y} {P : Projection R Y} {F : FlagFamily R o}
namespace FlagFamily

open TopologicalSpace
variable {E : Type u} [Field E] {b : K →+* B} {s' : K →+* A}

variable {X : Display p F l s} {Z : Display p F l s'} {v : S →+* A}
    {U V : Frames J ι E} {t : R →+* E} {a : S →+* E}

variable [IsLocalRing K] [IsLocalRing R]

variable {G : Frames J ι (ResidueField K)} {Ω : Ideal R → Prop} {d : ℕ}
    {I I' : Ideal K} {D : System p F l}

variable [Finite (ResidueField K)] {d' : ℕ} {w₀ w₁ : Ideal R}


variable {L : Type u} [Finite L] {I₁ I₀ : L → Ideal K} {Iχ : Ideal K}
    (M₁ : ∀ k, Selected (D.branch (I₁ k)) (I₁ k) G Ω d)
    (M₀ : ∀ k, Selected (D.branch (I₀ k)) (I₀ k) G Ω d')
    (Mχ : Selected (D.branch Iχ) Iχ G Ω d)

namespace System

set_option maxHeartbeats 2100000

theorem all_branches
    (hl : Function.Surjective ((residue R).comp l))
    (up : ∀ ⦃P Q : Ideal R⦄, P.IsPrime → P ≤ Q → Ω Q → Ω P)
    (rigid : ∀ P, Ω P → F.Rigid P)
    (le₁ : ∀ k, I₁ k ≤ I₀ k) (leχ : ∀ k, Iχ ≤ I₀ k)
    (match_label : ∀ i j, I₁ j ≤ I₀ i → j = i) :
    AllBranches D I₁ I₀ Iχ (fun i ↦ (M₁ i).prime)
      (fun i ↦ (M₀ i).prime) Mχ.prime Ω d d' := by
  let A i := (D.branch (I₁ i)).P
  let B i := (D.branch (I₀ i)).P
  let C (_ : Unit) := (D.branch Iχ).P
  have ha (i) : (A i).Dimension Ω d := (M₁ i).dimension
  have hb (i) : (B i).Dimension Ω d' := (M₀ i).dimension
  have hc (i) : (C i).Dimension Ω d := Mχ.dimension
  refine ⟨image_pure A ha,image_pure C hc,image_pure B hb,
    fun i ↦ ⟨image_component A up ha i _ (M₁ i).ch.component (M₁ i).onOpen,
      (M₁ i).onOpen,(M₁ i).prime_dim⟩,
    ⟨image_component C up hc () _ Mχ.ch.component Mχ.onOpen,Mχ.onOpen,Mχ.prime_dim⟩,
    fun i ↦ ⟨image_component B up hb i _ (M₀ i).ch.component (M₀ i).onOpen,
      (M₀ i).onOpen,(M₀ i).prime_dim⟩,
    fun i ↦ ⟨(M₁ i).contained (M₀ i) hl (le₁ i),Mχ.contained (M₀ i) hl (leχ i)⟩,?_,?_⟩
  · intro i P hP hle
    obtain ⟨j,x,hx,rfl⟩ := lift_component A hP
    have h : I₁ j ≤ I₀ i := by
      rw [← (M₀ i).contracts]
      exact (branch_contraction D _ x).trans (Ideal.comap_mono hle)
    have he := match_label i j h
    subst j
    exact all_lift_components (M₁ i) (M₀ i) hl (le₁ i) (rigid _ (M₀ i).onOpen) x hx hle
  · intro i P hP hle
    obtain ⟨_,x,hx,rfl⟩ := lift_component C hP
    exact all_lift_components Mχ (M₀ i) hl (leχ i) (rigid _ (M₀ i).onOpen) x hx hle

end System
end FlagFamily
end BUFM.Incidence

end
end


-- Positive.TheAllLabelComparisonForTheActualTameBranches
section



/-! # Specialization to the labels of the actual tame product -/
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {F₂ : FixedBase d p} {f : GK K →* F₂.Γ}
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {z : J → Frobenius K} {H₀ : Subgroup F₂.Γ}
variable {R : Type u} [Field R] {ν : Z →* Rˣ}

open Pattern IsLocalRing

variable [Fintype ι] [DecidableEq ι] {L : Catalogue S T}
    {ρ : GK K →* Point d ν}
variable [NumberField K] [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {s : ι → ℤ}

open Ordinary Matrix TameGeometry Series Curves
variable {N : Marking L p ρ C hS A} {b a : ℕ}
open Catalogue Catalogue.FullSpace Flags Geometry Conormal
variable {O Λ : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CommRing Λ] [IsLocalRing Λ]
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
variable (H : N.FullHypotheses X e χ G gap)
    {D : N.Ambient e χ H.j i} {S₀ : X.Directions} {W : D.Projection V}
    {u : Space N X →+* Λ}
    {q : MvPowerSeries N.coords (ChartRing U) →+* Λ}
local notation "U₀" => MvPowerSeries N.coords O
local notation "C₀" => MvPowerSeries.C N.coords O
local notation "𝔸" => MvPowerSeries N.coords (ChartRing U)
local notation "j₀" => MvPowerSeries.C N.coords (ChartRing U)

namespace Projection

open Incidence

variable {Y₀ A₀ : Type u} [TopologicalSpace Y₀] [CommRing A₀] {x₀ : Y₀}
    {s₀ : V.R →+* A₀} {P₀ : Incidence.Projection (Space N X) Y₀}
    [Finite Z] [Nonempty ι] [Fintype (Polar.Cells Q)]
    (DP : DepthCriteria.{u}) (CA : CommutativeAlgebra.{u}) (norm : Normalize.{u} p)
    (QF : QuasiFinite.{u}) (EL : EtaleLifts.{u})

variable [Finite R] [CharP R p] (LD : LocalDimensions.{u})
    (Δ₀ : FlagFamily.System p (W.family S₀) W.old)
open Incidence.FlagFamily

variable (D₀ : N.FullSystem e χ G V i H.j)

variable (L₀ : Choices H Δ₀ D₀) {w₀ w₁ : Ideal (Space N X)}

omit [Finite Z] [Nonempty ι] [Finite R] [CharP R p] in
include CA in
set_option maxHeartbeats 2500000 in
theorem every_label (hO : Coefficient p O) :
    FlagFamily.System.AllBranches Δ₀ V.left (fun k : V.Label ↦ k.val) V.right
      (fun k ↦ (L₀.whole k).below.prime) (fun k ↦ (L₀.special k).below.prime)
      L₀.twist.below.prime W.omega (N.fullDim 1) (N.fullDim 0) := by
  haveI := V.over.finite
  apply FlagFamily.System.all_branches (I₀ := fun k : V.Label ↦ k.val)
    (fun k ↦ (L₀.whole k).below) (fun k ↦ (L₀.special k).below) L₀.twist.below
    (W.old_onto hO CA) (fun _ _ _ hl h ↦ omega_up h hl)
    (fun _ h ↦ rigid h.1.2) (fun k ↦ (V.left_spec k).2) (fun k ↦ (V.right_spec k).2)
  intro i j h
  exact V.enumeration.injective (Subtype.ext ((V.left_iff i (V.left_spec j).1).mp h))

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- Positive.RememberingTheProjectionInTheCommonGraphAction
section


/-! # A simultaneous graph with its original quotient map -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Patch
open Matrix Diagonal RegularAction
universe u
variable {α ι κ A B C T W U : Type u} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [CommRing A] [CommRing B] [CommRing C] [Algebra B C] [CommRing T]
    [Group W] [Fintype W] [Ring U]
    {p j n N m : ℕ}


variable {L : Type u} [CommRing L] [NeZero (p^(2*j))]
    {q : B →+* A} {δ : GroupOf α (p^(2*j)) →* Mat (GroupOf α (p^(2*j))) ι B}
    {w : W →* Mat (GroupOf α (p^(2*j))) ι B}
    {a : L →+* Mat (GroupOf α (p^(2*j))) ι B}
    {φ : C →+* Mat (GroupOf α (p^(2*j))) ι B}
    {x : α → C} {b : α → Fin N → B} {g : B →+* T}
    {s : SplitImage (augment q (Weyl.norm w)) κ}


local notation "Δ" => GroupOf α (p^(2*j))
set_option maxHeartbeats 2700000

/-- Retain the original projection as well as the action after the
Weyl image. This strengthens the comparison of power sums. -/
structure GraphProjection {H : PolynomialData q δ w a φ x b} (D : GraphMatrices H s g) where
  ζ : Δ →* Mat Δ ι B
  hc : ∀ k h, Commute (ζ k) (δ h)
  Q : RegularAction.Quotient (twist δ ζ hc)
  generators : ∀ i, ζ (generator _ i) = φ (value (b i) (x i))
  comm : ∀ i h, Commute (ζ h) (φ (x i))
  respect : ∀ y z, Q.π * JointRing.act a y = Q.π * JointRing.act a z →
    D.action y = D.action z

theorem full_graph [Fact p.Prime]
    [Module (ZMod (p^j)) B] [Module.Free (ZMod (p^j)) B]
    (hn : 0 < n) (hs : n + (n-1)*padicValNat p (Fintype.card W) ≤ j)
    (hB : (p:B)^j = 0) (hq : Function.Surjective q) (hl : RingHom.ker q ^ n = ⊥)
    (hg : (p:T)^n = 0) (H : PolynomialData q δ w a φ x b)
    (s : SplitImage (augment q (Weyl.norm w)) κ) (g : B →+* T) :
    ∃ D : GraphMatrices H s g, Nonempty (GraphProjection D) := by
  have h := joint_data H
  have hx (i : α) : (value (b i) (x i))^(p^(2*j)) = 1 :=
    value_power hB (by omega : n ≤ j) hl (H.parameters i) _
  let z := polyAction φ x b hx
  have hc : ∀ k j, Commute (z k) (δ j) :=
    fun k j ↦ (poly_commute φ H.base x b hx (δ j) (fun i ↦ H.comm i j) k).symm
  have hw (σ : W) : Normalizes (twist δ z hc) (w σ) := by
    obtain ⟨τ,he,hδ,hx'⟩ := H.perm σ
    exact twist_normalizes δ z hc (permute τ) hδ
      (fun i ↦ poly_semiconj φ H.base x b hx (w σ) τ he hx' i)
  have ha (v : JointRing B L) : Normalizes (twist δ z hc) (JointRing.act a v) :=
    twist_commutes δ z hc (h.sph_diag v)
      (poly_commute φ H.base x b hx (JointRing.act a v) (h.sph_trans v))
  obtain ⟨P⟩ := realize (hc := hc) hn hs q hq hl g hg w (JointRing.act a) s h.regular
    (poly_reduce φ H.base x b hx q H.parameters) hw ha h.sph_weyl
  let l₀ := P.L * P.Q.π
  let r₀ := sec Δ ι B * P.P
  have he (X) : l₀ * X * r₀ = P.L * P.Q.onQuotient X * P.P := by
    simp only [l₀,r₀,RegularAction.Quotient.onQuotient,Matrix.mul_assoc]
  refine ⟨⟨P.act,l₀,r₀,⟨P.scalar,?_,?_⟩,?_,?_⟩,⟨⟨z,hc,P.Q,?_,?_,?_⟩⟩⟩
  · intro u v huv
    rw [P.formula,P.formula,huv]
  · intro i Z v v' hv hv'
    apply P.mixed (fun r ↦ generator _ (i r)) Z hv
    simp only [z,poly_generator,hv']
  · intro v
    rw [he,P.formula]
  · intro v
    rw [he,P.original]
  · exact poly_generator φ x b hx
  · intro i h'
    exact (Commute.all _ (x i)).map φ
  · intro u v huv
    apply P.respect
    rw [RegularAction.Quotient.onQuotient,RegularAction.Quotient.onQuotient,huv]

end BUFM.Patch

end
end


-- Positive.SplittingTheCyclotomicImageByTheRealSign
section


/-! # The kernel of the signed coordinates and the two factors of the quotient -/

noncomputable section
namespace BUFM.PositiveBG.SignedCyclotomic
open Polar Reduction Primes Induction PadicInt
universe u
set_option maxHeartbeats 2000000
variable {G : Type u} [Group G] {p : ℕ} [Fact p.Prime] {c : G}
    (δ : G →* ℤ) (ε : G →* ℤ_[p]ˣ)
def adjusted : G →* ℤ_[p]ˣ :=
  ε * ((Units.map (Int.castRingHom ℤ_[p]).toMonoidHom).comp δ.toHomUnits)

theorem on_kernel {x : G} (hx : x ∈ δ.ker) : adjusted δ ε x = ε x := by
  apply Units.ext
  change (ε x).val * ((δ x : ℤ) : ℤ_[p]) = (ε x).val
  rw [show δ x = 1 from hx, Int.cast_one,mul_one]

variable (hd : δ c = -1) (he : (ε c).val = -1)
include hd he

theorem adjusted_conjugation : adjusted δ ε c = 1 := by
  apply Units.ext
  change (ε c).val * ((δ c : ℤ) : ℤ_[p]) = 1
  rw [hd,he,Int.cast_neg,Int.cast_one,neg_mul_neg,one_mul]

theorem adjusted_mem (g : G) : adjusted δ ε g ∈ δ.ker.map ε := by
  rcases Int.units_eq_one_or (δ.toHomUnits g) with h|h
  · have hx : g ∈ δ.ker := congrArg Units.val h
    exact ⟨g,hx,(on_kernel δ ε hx).symm⟩
  have hx : g * c ∈ δ.ker := by
    have h' : δ g = -1 := congrArg Units.val h
    rw [MonoidHom.mem_ker,map_mul,hd,h',neg_mul_neg,one_mul]
  exact ⟨g*c,hx,by rw [← on_kernel δ ε hx,map_mul,adjusted_conjugation δ ε hd he,mul_one]⟩
end BUFM.PositiveBG.SignedCyclotomic
end


noncomputable section
namespace BUFM.PositiveBG.SignedCyclotomic
open Polar Reduction Primes Induction PadicInt
universe u
set_option maxHeartbeats 2000000
variable {G : Type u} [Group G] {p : ℕ} [Fact p.Prime] {c : G}
    (δ : G →* ℤ) (ε : G →* ℤ_[p]ˣ)
variable (hd : δ c = -1) (he : (ε c).val = -1)

def coordinates (hd : δ c = -1) (he : (ε c).val = -1) :
    G →* (δ.ker.map ε) × ℤˣ :=
  ((adjusted δ ε).codRestrict _ (adjusted_mem δ ε hd he)).prod δ.toHomUnits

theorem conj_coordinate : coordinates δ ε hd he c = (1,-1) :=
  Prod.ext (Subtype.ext (adjusted_conjugation δ ε hd he)) (Units.ext hd)

theorem cm_coordinate {g : G} (hg : g ∈ δ.ker) :
    coordinates δ ε hd he g = (⟨ε g,g,hg,rfl⟩,1) :=
  Prod.ext (Subtype.ext (on_kernel δ ε hg)) (Units.ext hg)

theorem onto : Function.Surjective (coordinates δ ε hd he) := by
  rintro ⟨⟨_,x,hx,rfl⟩,s⟩
  rcases Int.units_eq_one_or s with rfl|rfl
  · exact ⟨x,cm_coordinate δ ε hd he hx⟩
  exact ⟨x*c,by rw [map_mul,cm_coordinate δ ε hd he hx,conj_coordinate]
                simp⟩

theorem kernel : (coordinates δ ε hd he).ker = δ.ker ⊓ ε.ker := by
  ext x
  constructor
  · intro hx
    have heq : coordinates δ ε hd he x = 1 := hx
    have hs : x ∈ δ.ker := congrArg Units.val (congrArg Prod.snd heq)
    rw [cm_coordinate δ ε hd he hs] at heq
    exact ⟨hs,congrArg Subtype.val (congrArg Prod.fst heq)⟩
  rintro ⟨ha,hb⟩
  rw [MonoidHom.mem_ker,cm_coordinate δ ε hd he ha]
  exact Prod.ext (Subtype.ext hb) rfl

def quotient (hd : δ c = -1) (he : (ε c).val = -1) :
    G ⧸ (δ.ker ⊓ ε.ker) ≃* (δ.ker.map ε) × ℤˣ :=
  (QuotientGroup.quotientMulEquivOfEq (kernel δ ε hd he).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (onto δ ε hd he))
end BUFM.PositiveBG.SignedCyclotomic

end
end


-- Positive.TopologyOfTheSignedProduct
section


/-! # The two-factor decomposition as a topological group isomorphism -/

noncomputable section
namespace BUFM.PositiveBG.SignedCyclotomic
open Polar Reduction Primes Induction PadicInt
universe u
set_option maxHeartbeats 2000000
variable {G : Type u} [Group G] {p : ℕ} [Fact p.Prime] {c : G}
    (δ : G →* ℤ) (ε : G →* ℤ_[p]ˣ)
variable (hd : δ c = -1) (he : (ε c).val = -1)

theorem quotient_mk (g : G) :
    quotient δ ε hd he (QuotientGroup.mk g) = coordinates δ ε hd he g := rfl

variable [TopologicalSpace G] [CompactSpace G]
omit [CompactSpace G] in
theorem quotient_continuous (hδ : IsLocallyConstant δ) (hε : Continuous ε) :
    Continuous (quotient δ ε hd he) := by
  rw [(QuotientGroup.isQuotientMap_mk _).continuous_iff]
  have hs : Continuous δ.toHomUnits := by
    have hl : IsLocallyConstant δ.toHomUnits := by
      intro s
      have eq : δ.toHomUnits ⁻¹' s = δ ⁻¹' (Units.val '' s) := by
        ext x
        constructor
        · intro hx
          exact ⟨δ.toHomUnits x,hx,rfl⟩
        rintro ⟨v,hv,h⟩
        change δ.toHomUnits x ∈ s
        exact (show v = δ.toHomUnits x from Units.ext h) ▸ hv
      rw [eq]
      exact hδ _
    exact hl.continuous
  have hι := Continuous.units_map (Int.castRingHom ℤ_[p]).toMonoidHom
    (continuous_of_discreteTopology)
  have ha : Continuous (adjusted δ ε) := hε.mul (hι.comp hs)
  exact (ha.subtype_mk _).prodMk hs

def homeomorphism (hd : δ c = -1) (he : (ε c).val = -1)
    (hδ : IsLocallyConstant δ) (hε : Continuous ε) :
    G ⧸ (δ.ker ⊓ ε.ker) ≃ₜ* (δ.ker.map ε) × ℤˣ := by
  let f := quotient δ ε hd he
  have hf : Continuous f.toEquiv := quotient_continuous δ ε hd he hδ hε
  exact ⟨f,hf,hf.continuous_symm_of_equiv_compact_to_t2⟩
end BUFM.PositiveBG.SignedCyclotomic

end
end


-- Positive.TheBorderedDeterminantIdentityWithoutADomainHypothesis
section



/-! # The bordered determinant identity over a commutative ring -/

noncomputable section
namespace BUFM.Patch
open Matrix
universe u v w
variable {B : Type u} [CommRing B] {ι : Type w} [Fintype ι] [DecidableEq ι]
theorem border_regular (A : Matrix ι ι B) (b : Matrix ι Unit B)
    (c : Matrix Unit ι B) (d : Matrix Unit Unit B) (ha : IsLeftRegular A.det) :
    (fromBlocks A b c d).det = A.det * d () () - (c * (A.adjugate * b)) () () := by
  let N : Matrix Unit Unit B := A.det • (1 : Matrix Unit Unit B)
  have he : A * (-(A.adjugate * b)) + b * N = 0 := by
    rw [Matrix.mul_neg,← Matrix.mul_assoc,Matrix.mul_adjugate,Matrix.smul_mul,Matrix.one_mul,
      show N = A.det • (1 : Matrix Unit Unit B) from rfl,Matrix.mul_smul,Matrix.mul_one,neg_add_cancel]
  have hh := Matrix.det_mul (fromBlocks A b c d)
    (fromBlocks (1 : Matrix ι ι B) (-(A.adjugate * b)) (0 : Matrix Unit ι B) N)
  rw [Matrix.fromBlocks_multiply,he,Matrix.mul_one,Matrix.mul_zero,add_zero,
    Matrix.mul_one,Matrix.mul_zero,add_zero,Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul,Matrix.det_unique N,
    Matrix.det_unique (c * -(A.adjugate * b) + d * N)] at hh
  simp only [N,Matrix.mul_neg,Matrix.mul_smul,Matrix.mul_one,Matrix.add_apply,Matrix.neg_apply,
    Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one] at hh
  apply ha
  dsimp only
  rw [mul_comm A.det (fromBlocks A b c d).det,← hh,sub_eq_neg_add]

end BUFM.Patch

end


noncomputable section
namespace BUFM.Patch
open Matrix
universe u v w
variable {B : Type u} [CommRing B] {ι : Type w} [Fintype ι] [DecidableEq ι]
/-- The bordered determinant identity holds over every commutative
ring. The intermediate determinant is monic in an auxiliary
variable, so cancellation survives zero divisors in the base. -/
theorem border_det (A : Matrix ι ι B) (b : Matrix ι Unit B)
    (c : Matrix Unit ι B) (d : Matrix Unit Unit B) :
    (fromBlocks A b c d).det = A.det * d () () - (c * (A.adjugate * b)) () () := by
  let t := (-A).charmatrix
  let e : Polynomial B →+* B := Polynomial.constantCoeff
  have he : e.mapMatrix t = A := by
    ext i j
    by_cases hi : i = j <;> simp [e,t,charmatrix_apply,diagonal_apply,hi]
  have hm : e.mapMatrix (fromBlocks t (b.map Polynomial.C)
      (c.map Polynomial.C) (d.map Polynomial.C)) = fromBlocks A b c d := by
    ext (i|i) (j|j)
    · exact Matrix.ext_iff.mpr he i j
    all_goals simp [e,RingHom.mapMatrix_apply]
  have ht := congrArg e (border_regular t (b.map Polynomial.C)
    (c.map Polynomial.C) (d.map Polynomial.C) (Matrix.charpoly_monic (-A)).isRegular.1)
  rw [RingHom.map_det,hm,map_sub,map_mul,RingHom.map_det,he] at ht
  have hb : (b.map Polynomial.C).map e = b := by
    ext i j
    simp [e]
  have hc : (c.map Polynomial.C).map e = c := by
    ext i j
    simp [e]
  have hd : (d.map Polynomial.C).map e = d := by
    ext i j
    simp [e]
  have hj : (adjugate t).map e = adjugate A := by
    rw [← RingHom.mapMatrix_apply,RingHom.map_adjugate,he]
  change (fromBlocks A b c d).det = A.det * (d.map Polynomial.C).map e () () -
    ((c.map Polynomial.C * (t.adjugate * b.map Polynomial.C)).map e) () () at ht
  rw [Matrix.map_mul, Matrix.map_mul,hb,hc,hd,hj] at ht
  exact ht

end BUFM.Patch

end
end


-- Positive.TheTraceRankConditionIsVanishingOfTheStatedMinors
section


/-! # The trace identity and the minors of order one more than the square -/

noncomputable section
namespace BUFM.Patch
open Matrix
universe u v w
variable {B : Type u} [CommRing B] {ι : Type w} [Fintype ι] [DecidableEq ι]

variable {G : Type v} [Monoid G] {t : G → B}
/-- These square matrices have one more row and column than
the dimension of the full matrix algebra on the index set. -/
def MinorZero (t : G → B) (ι : Type w) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ X Y : (ι × ι) ⊕ Unit → G, (Matrix.of fun i j ↦ t (X i * Y j)).det = 0

theorem one_more_row (ι : Type w) [Fintype ι] :
    Fintype.card ((ι × ι) ⊕ Unit) = Fintype.card ι ^ 2 + 1 := by
  simp [sq]

theorem border_gram (X Y : (ι × ι) ⊕ Unit → G) :
    (Matrix.of fun i j ↦ t (X i * Y j)).det =
      (gram t (X ∘ Sum.inl) (Y ∘ Sum.inl)).det * t (X (.inr ()) * Y (.inr ())) -
        (fun j ↦ t (X (.inr ()) * Y (.inl j))) ⬝ᵥ
          ((gram t (X ∘ Sum.inl) (Y ∘ Sum.inl)).adjugate *ᵥ
            (fun i ↦ t (X (.inl i) * Y (.inr ())))) := by
  let b := Matrix.of fun i (_ : Unit) ↦ t (X (.inl i) * Y (.inr ()))
  let c := Matrix.of fun (_ : Unit) j ↦ t (X (.inr ()) * Y (.inl j))
  let d := Matrix.of fun (_ _ : Unit) ↦ t (X (.inr ()) * Y (.inr ()))
  have h : Matrix.of (fun i j ↦ t (X i * Y j)) =
      fromBlocks (gram t (X ∘ Sum.inl) (Y ∘ Sum.inl)) b c d := by
    ext (i|i) (j|j) <;> rfl
  rw [h,border_det]
  rfl

theorem minorZero_iff_rankBound : MinorZero t ι ↔ RankBound t ι := by
  constructor
  · intro h X Y x y
    have a := h (Sum.elim X fun _ ↦ x) (Sum.elim Y fun _ ↦ y)
    rw [border_gram,sub_eq_zero] at a
    exact a
  · intro h X Y
    rw [border_gram,sub_eq_zero]
    exact h (X ∘ Sum.inl) (Y ∘ Sum.inl) (X (.inr ())) (Y (.inr ()))

end BUFM.Patch

end
end
