module

public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Detecting kernels over complete local rings

For a fixed topological group the only characteristic-zero assumption is
finiteness of its continuous rational p-adic representations. The arithmetic
application assumes the positive-characteristic theorem separately.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace BUFM
open IsLocalRing Matrix NumberField
universe u v

/-- All continuous finite-dimensional Q_p-valued representations have finite image. -/
def RationalTest (G : Type u) [Group G] [TopologicalSpace G] (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (r : G →* GL ι ℚ_[p]),
    Continuous r → (Set.range r).Finite

/-- Finite primes are nonzero prime ideals of the ring of integers.
Infinite primes are the absolute values associated to complex embeddings. -/
abbrev Prime (K : Type u) [Field K] :=
  {v : Ideal (𝓞 K) // v.IsPrime ∧ v ≠ ⊥} ⊕ InfinitePlace K

/-- No prime in S divides p. There is no restriction on the infinite part of S. -/
def Away {K : Type u} [Field K] (S : Set (Prime K)) (p : ℕ) : Prop :=
  ∀ v, Sum.inl v ∈ S → (p : 𝓞 K) ∉ v.val

/-- A finite Galois layer with ramification index one outside S, and with
all extensions of real embeddings outside S still real. -/
def Admissible {K : Type u} [Field K] [NumberField K] (S : Set (Prime K))
    (E : IntermediateField K (AlgebraicClosure K)) : Prop :=
  FiniteDimensional K E ∧ IsGalois K E ∧
  (∀ v, Sum.inl v ∉ S → ∀ w : Ideal (𝓞 E),
    w.IsPrime → w.under (𝓞 K) = v.val → w.ramificationIdx (𝓞 K) = 1) ∧
  (∀ σ : AlgebraicClosure K →+* ℂ,
    ComplexEmbedding.IsReal (σ.comp (algebraMap K (AlgebraicClosure K))) →
    Sum.inr (InfinitePlace.mk (σ.comp (algebraMap K (AlgebraicClosure K)))) ∉ S →
    ∀ x ∈ E, ComplexEmbedding.conjugate σ x = σ x)

/-- The compositum of all admissible layers in a fixed algebraic closure. -/
def MaximalExtension {K : Type u} [Field K] [NumberField K] (S : Set (Prime K)) :
    IntermediateField K (AlgebraicClosure K) :=
  ⨆ E : {E : IntermediateField K (AlgebraicClosure K) // Admissible S E}, E.val

/-- The Galois group of the maximal extension unramified outside S,
with the Krull topology. -/
abbrev GKS {K : Type u} [Field K] [NumberField K] (S : Set (Prime K)) :=
  MaximalExtension S ≃ₐ[K] MaximalExtension S

/-- Theorem 1.3 of the manuscript. Positive characteristic includes prime
powers, and the coefficient ring may have nilpotent elements. -/
def PositiveCase : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] (S : Set (Prime K)),
    S.Finite → Away S p →
  ∀ (A : Type v) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [IsAdicComplete (maximalIdeal A) A] [Finite (ResidueField A)] [CharP (ResidueField A) p],
    ringChar A ≠ 0 →
    letI := (maximalIdeal A).adicTopology
    ∀ n : ℕ, 1 ≤ n → ∀ r : GKS S →* GL (Fin n) A, Continuous r → (Set.range r).Finite

/-- The rational p-adic subcase of the unramified Fontaine–Mazur conjecture. -/
def RationalCase : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] (S : Set (Prime K)),
    S.Finite → Away S p → RationalTest (GKS S) p

/-- Boston's unramified Fontaine–Mazur conjecture for arbitrary pro-p rings. -/
def Boston : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] (S : Set (Prime K)),
    S.Finite → Away S p →
  ∀ (A : Type v) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [IsAdicComplete (maximalIdeal A) A] [Finite (ResidueField A)] [CharP (ResidueField A) p],
    letI := (maximalIdeal A).adicTopology
    ∀ n : ℕ, 1 ≤ n → ∀ r : GKS S →* GL (Fin n) A, Continuous r → (Set.range r).Finite

/-- For a fixed ring, reduction modulo a single power of p detects the
kernel of every representation of every rank. No compactness condition
on the topological group is needed. -/
theorem uniform_kernel {p : ℕ} [Fact p.Prime]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (hQ : RationalTest G p) (A : Type v) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [IsAdicComplete (maximalIdeal A) A] [Finite (ResidueField A)] [CharP (ResidueField A) p] :
    letI := (maximalIdeal A).adicTopology
    ∃ a : ℕ, 2 ≤ a ∧ ∀ (n : ℕ) (ρ : G →* GL (Fin n) A), Continuous ρ →
      ((GeneralLinearGroup.map (Ideal.Quotient.mk (Ideal.span {(p:A)^a}))).comp ρ).ker = ρ.ker := by
  sorry

/-- Assuming the positive-characteristic result and the rational p-adic
case, Boston's conjecture follows in every characteristic. -/
theorem of_tests (hP : PositiveCase.{u,v}) (hQ : RationalCase.{u}) : Boston.{u,v} := by
  sorry

end BUFM
end

