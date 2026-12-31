import Packed743.B0040
import CoreBatch00104


-- Extended755.E067
section



/-! # The diagonal coset and its repeated coordinate -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {A : Generators pr} {hz : IsPrimitiveRoot ζ D.m}

open Coefficient Crystalline
variable {Φ : RationalTheory.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

open Integral Integral.Diagonal RealCohomology.Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open scoped Classical

open CyclicCover

open Dwork.Hypergeometric


variable {O : Operators e hz} {R : RootLoops pr D.m}
namespace Operators


variable {T₂ : CircleComparison O R δ p} {ι' : Type u}


/-- The repetition test on every representative modulo the diagonal. -/
def oneRepeatedValue {I : Type u} {m : ℕ} (a : I → ZMod m) : Prop :=
  ∀ t : ZMod m, ∃ b : ZMod m, ∀ i j, i ≠ j →
    a i + t = a j + t → a i + t = b

omit [DecidableEq ι] in
theorem OddTable.Ready.repetition (h : OddTable.Ready D e) :
    oneRepeatedValue (Fermat.exponentAt (labels D e)) := by
  intro t
  refine ⟨t,?_⟩
  intro i j hne hx
  have he := add_right_cancel hx
  by_cases hz : Fermat.exponentAt (labels D e) i = 0
  · rw [hz,zero_add]
  have hi := (h.entries i).resolve_left hz
  obtain ⟨z,_,hu⟩ := (h.once _ hz).mpr hi
  exact False.elim (hne ((hu i rfl).trans (hu j he.symm).symm))

omit [DecidableEq ι] in
theorem balanced_character (D : Numbers) (e : ι ≃ Index D.r) :
    (∑ i, Fermat.exponentAt (labels D e) i) = 0 := by
  simpa only [add_zero] using Fermat.character_sum
    (admissible D e).injective D.odd (sum_labels e) 0
end Operators
end CharacterPair
end BUFM.PositiveBG
end
end


-- Extended755.E068
section


/-! # An ordered boundary product for the original parameter line -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {A : Generators pr} {hz : IsPrimitiveRoot ζ D.m}

open Coefficient Crystalline
variable {Φ : RationalTheory.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

open Integral Integral.Diagonal RealCohomology.Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open scoped Classical

open CyclicCover

open Dwork.Hypergeometric


variable {O : Operators e hz} {R : RootLoops pr D.m}
namespace Operators


variable {T₂ : CircleComparison O R δ p} {ι' : Type u}


/-- The successive inverse puncture loops based using the deck transform. -/
def punctureProduct {G : Type u} [Group G] (B C : G) : ℕ → G
  | 0 => 1
  | k+1 => punctureProduct B C k * (B ^ k * C⁻¹ * (B ^ k)⁻¹)

theorem punctureProduct_mul {G : Type u} [Group G] (B C : G) (k : ℕ) :
    punctureProduct B C k * B ^ k = (C⁻¹ * B) ^ k := by
  induction k with
  | zero => simp [punctureProduct]
  | succ k ih =>
    rw [punctureProduct,pow_succ,pow_succ,← ih]
    simp only [mul_assoc,inv_mul_cancel_left]

omit [NumberField N] in
theorem boundary_product (O : Operators e hz) :
    (punctureProduct O.B O.C D.m).val = O.integral (infinity ^ D.m) := by
  have h : O.B ^ D.m = 1 := Units.ext O.period
  have he := punctureProduct_mul O.B O.C D.m
  rw [h,mul_one] at he
  rw [he]
  change _ = (read O.B O.C (infinity ^ D.m)).val
  simp only [map_pow,infinity,map_mul,map_inv,read_one,read_zero]
end Operators
end CharacterPair
end BUFM.PositiveBG
end
end
