import CoreBatch10259
import Positive.JointConstruction
import CoreBatch00154
import Mathlib.NumberTheory.PrimesCongruentOne
import CoreBatch00748
import CoreBatch00737


-- Positive.JointPoints
section



/-! # Conditional reduction to the initial automorphic points and the unprojected spaces -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 1200000

/-- These are outstanding existence statements, not declarations of published results. -/
def OddPoints (E : Arithmetic.{u}) : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime], p ≠ 2 → 2 ≤ n →
    ∀ (F : Type u) [Field F] [NumberField F], Module.finrank ℚ F = 1 →
    SinglePrime.FullInertia F p → ∀ (φ : F →+* ℂ) (c : GK F), RealLift φ c →
    ∀ (U : Witness.{u,u} p n) [Algebra F U.K] (V : FieldView F U.K)
      (P : IsolatingPrime U V)
      (Y : (InductionDomain.full V p).LaunchAny P (FieldView.identity F) c
        (oddFactorAny V) PEmpty.{u+1}), Y.Supplied E

def DyadicPoints (E : Arithmetic.{u}) : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime], p = 2 → 2 ≤ n →
    ∀ (F : Type u) [Field F] [NumberField F], Module.finrank ℚ F = 1 →
    SinglePrime.FullInertia F p → ∀ (φ : F →+* ℂ) (c : GK F), RealLift φ c →
    ∀ (U : Witness.{u,u} p n) [Algebra F U.K] (V : FieldView F U.K)
      (P : IsolatingPrime U V)
      (Z : Extension (InductionDomain.cyclotomic V p).baseGroup),
      Nonreal Z.E → (∃ z : Z.E, IsPrimitiveRoot z (p^2)) →
      ∀ Y : (InductionDomain.cyclotomic V p).LaunchAny P Z.view c 1 PUnit.{u+1},
        Y.Supplied E


theorem torsion_of_points (E : Arithmetic.{u}) (L : AtCoefficient.LocalLaws.{u})
    (T : Completions.SolubleLaws.{u}) (A : OddPoints E) (B : DyadicPoints E) : Torsion.{u,u} := by
  apply torsion_of_cm E
  · intro p n _ hp hn F _ _ hF hf φ c hc U _ V P Y
    exact (A p n hp hn F hF hf φ c hc U V P Y).construct Y L T hn hc hf
  intro p n _ hp hn F _ _ hF hf φ c hc U _ V P Z hi hr Y
  exact (B p n hp hn F hF hf φ c hc U V P Z hi hr Y).construct Y L T hn hc hf

theorem away_of_points (E : Arithmetic.{u}) (L : AtCoefficient.LocalLaws.{u})
    (T : Completions.SolubleLaws.{u}) (A : OddPoints E) (B : DyadicPoints E) : Unramified.{u,u} :=
  away (torsion_of_points E L T A B)

end BUFM.PositiveBG

end
end


-- Positive.DegreeForRows
section




/-! # The conductor and Fermat rank for the paired induced representation -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction.InductionDomain.LaunchAny
open BUFM.PositiveBG
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
open Polar HalfAction Avoidance IsolatingPrime
universe u
open scoped Classical
set_option maxHeartbeats 4500000

variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {c : GK F} {O : Type u} [Fintype O] [DecidableEq O]
    {D : InductionDomain V p} {P : IsolatingPrime U V}
    {M : Type u} [Field M] [NumberField M] [Algebra F M]
    {J : FieldView F M} (Y : D.LaunchAny P J c 1 O)

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
variable {N : Type u} [Field N] [NumberField N]
set_option synthInstance.maxHeartbeats 240000

variable {Y} {s : AuxiliaryCM Y N}
    {L : Type u} [Field L] [NumberField L] [Algebra F L] [Algebra L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
namespace AuxiliaryCM

open Completions SinglePlace Requirements
set_option synthInstance.maxHeartbeats 520000
variable {r : GK N →* GL (Rows (D.JAny × Fin n) O) U.D.D}
    {j : GK N →* D.A} {σ : GK N →* GK N}

variable {D' : Dwork.Numbers} {s₀ : ℕ} {ζ₀ : N} {φ : F →+* ℂ}

omit [Fact p.Prime] in
theorem residue_exponent (U : Witness.{u,u} p n) (hp : p = 2) :
    ∃ s : ℕ, 0 < s ∧ Nat.card (ResidueField U.D.D) = 2^s := by
  letI := Fintype.ofFinite (ResidueField U.D.D)
  obtain ⟨s,_,hs⟩ := FiniteField.card (ResidueField U.D.D) p
  rw [Nat.card_eq_fintype_card,hs,hp]
  exact ⟨s.val,s.2,rfl⟩

omit [DecidableEq O] in
theorem paired_rank [Unique O] (D : InductionDomain V p) (hn : 2 ≤ n) :
    ∃ r, Fintype.card (Rows (D.JAny × Fin n) O) = 2*r+5 := by
  haveI : Nonempty D.JAny := ⟨QuotientGroup.mk 1⟩
  have ha := Nat.le_mul_of_pos_left n (Fintype.card_pos (α := D.JAny))
  simp only [Rows,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_unique]
  exact ⟨Fintype.card D.JAny * n - 2, by omega⟩

theorem select_degree (D : InductionDomain V p) (O : Type u) [Fintype O]
    [Unique O] (B : ℕ) (hn : 2 ≤ n) (hs : 0 < s₀) :
    ∃ D' : Dwork.Numbers, Nonempty (Rows (D.JAny × Fin n) O ≃ Dwork.Index D'.r) ∧
      B < D'.q ∧ B < D'.t ∧ D'.q ≠ D'.t ∧ s₀ ∣ D'.d ∧
      D'.n*(2^s₀-1) ∣ 2^D'.d-1 := by
  obtain ⟨r,hr⟩ := paired_rank (O := O) D hn
  obtain ⟨V,hV,_,hs,hq,ht,he,hc⟩ := Dwork.choose_degree r s₀ B hs
  exact ⟨V,⟨Fintype.equivOfCardEq (hr.trans (by rw [Dwork.rank,hV]))⟩,hq,ht,he,hs,hc⟩

theorem select_ell (D' : Dwork.Numbers) (b : ℕ) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ b < ℓ ∧ 2*(D'.n+1) < ℓ ∧ D'.m ∣ ℓ-1 := by
  obtain ⟨ℓ,hℓ,hl,he⟩ := Nat.exists_prime_gt_modEq_one (max b (2*(D'.n+1))) D'.positive.ne'
  exact ⟨ℓ,hℓ,by omega,by omega,(Nat.modEq_iff_dvd' hℓ.one_lt.le).mp he.symm⟩

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.CyclotomicFirstField
section




/-! # Choosing the first CM field with its avoidance and its specified real conjugation -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction.InductionDomain.LaunchAny
open BUFM.PositiveBG
open Matrix Pattern Primes Marked Transversal IsLocalRing PairedModel
open Polar HalfAction Avoidance IsolatingPrime
universe u
open scoped Classical
set_option maxHeartbeats 4500000

variable {p n : ℕ} [Fact p.Prime] {F : Type u} [Field F] [NumberField F]
    {U : Witness.{u,u} p n} [Algebra F U.K] {V : FieldView F U.K}
    {c : GK F} {O : Type u} [Fintype O] [DecidableEq O]
    {D : InductionDomain V p} {P : IsolatingPrime U V}
    {M : Type u} [Field M] [NumberField M] [Algebra F M]
    {J : FieldView F M} (Y : D.LaunchAny P J c 1 O)

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
variable {N : Type u} [Field N] [NumberField N]
set_option synthInstance.maxHeartbeats 240000

variable {Y} {s : AuxiliaryCM Y N}
    {L : Type u} [Field L] [NumberField L] [Algebra F L] [Algebra L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
namespace AuxiliaryCM

open Completions SinglePlace Requirements
set_option synthInstance.maxHeartbeats 520000
variable {r : GK N →* GL (Rows (D.JAny × Fin n) O) U.D.D}
    {j : GK N →* D.A} {σ : GK N →* GK N}

open Dwork.Binary
variable {D' : Dwork.Numbers} {s₀ : ℕ} {ζ₀ : N} {φ : F →+* ℂ}

inductive CyclotomicStart (Y : D.LaunchAny P J c 1 O) : Prop
  | beginAt {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N]
    [Algebra F L] [Algebra L N] [Algebra F N] [IsScalarTower F L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
    (a : Realization Y I Q W₀)
    (x : GK L) (ψ : L →+* ℂ) (hx : RealLift ψ x) (he : W₀.emb x = c)
    (D' : Dwork.Numbers) (e₀ : Rows (D.JAny × Fin n) O ≃ Dwork.Index D'.r)
    (ζ₀ : N) (hz : IsPrimitiveRoot ζ₀ D'.m)
    (s₀ : ℕ) (hpos : 0 < s₀) (hs : Nat.card (ResidueField U.D.D) = 2^s₀)
    (hd : s₀ ∣ D'.d) (hc : D'.n*(2^s₀-1) ∣ 2^D'.d-1)

theorem cyclotomic_start [Unique O] (Y : D.LaunchAny P J c 1 O) (hp : p = 2)
    (hn : 2 ≤ n) (hF : Module.finrank ℚ F = 1) (hφ : RealLift φ c)
    (hK : Nonreal M) (hfour : ∃ z : M, IsPrimitiveRoot z (p^2))
    (hj : J.emb.range ≤ D.j.range) (hu : (epsilon F p).ker ≤ J.emb.range)
    (a : RationalInertia.{u}) : CyclotomicStart Y := by
  obtain ⟨s₀,hpos,hs⟩ := residue_exponent U hp
  obtain ⟨B,hB⟩ := J.quiet_bound Y.prior.finite
  obtain ⟨D',⟨e₀⟩,hq,ht,hne,hd,hc⟩ := select_degree D O B hn hpos
  letI : Fact D'.q.Prime := ⟨D'.q_prime⟩
  letI : Fact D'.t.Prime := ⟨D'.t_prime⟩
  have ho : IsOpen ((FieldView.pairedKernel M D'.q D'.t) : Set (GK M)) :=
    (FieldView.open_residual M D'.q).inter (FieldView.open_residual M D'.t)
  obtain ⟨Y₁⟩ := realization ho
  let I := Y₁.view
  letI : Algebra F Y₁.E := ((algebraMap M Y₁.E).comp (algebraMap F M)).toAlgebra
  letI : IsScalarTower F M Y₁.E := IsScalarTower.of_algebraMap_eq' rfl
  have hi := J.pair_disjoint I hF a hB hq ht hne Y₁.image
  obtain ⟨ζ,hζ⟩ := I.product_root Y₁.image.le hne
  have hnr : Nonreal Y₁.E := hK.over
  obtain ⟨L,_,_,_,_,_,W₀,Q,hr,h₂,hg⟩ := (J.tower I).abelian_cm hF hφ hnr
    (J.composite_abelian I hu Y₁.image)
  have a₀ : Realization Y I Q W₀ :=
    ⟨hr,hnr,h₂,hi,fun _ ↦ hfour,fun g ↦ (J.tower_emb I g).trans (hg g).symm,hj,
      fun e ↦ False.elim (e hp)⟩
  obtain ⟨x,ψ,hx,he⟩ := W₀.choose_lift hφ hr
  exact .beginAt a₀ x ψ hx he D' e₀ ζ hζ s₀ hpos hs hd hc

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end
