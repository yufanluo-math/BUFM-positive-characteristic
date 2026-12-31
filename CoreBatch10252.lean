import CoreBatch10240
import CoreBatch00743
import CoreBatch00296


-- Positive.TheDecompositionGroupsInThePrescribedCommonKernel
section



/-! # Control at every prolongation and at the coefficient places in the same field -/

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
    {J : FieldView F M} {η : D.A →* U.D.Dˣ} (Y : D.LaunchAny P J c η O)

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
variable {N : Type u} [Field N] [NumberField N]
set_option synthInstance.maxHeartbeats 240000

variable {Y} {s : AuxiliaryCM Y N}
    {L : Type u} [Field L] [NumberField L] [Algebra F L] [Algebra L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
namespace AuxiliaryCM

variable {A K : Type u} [Field A] [NumberField A] [Field K] [NumberField K]
    [Algebra L A] [Algebra F A] [IsScalarTower F L A] [Algebra A K] [Algebra F K]
    [IsScalarTower F A K] [Algebra M K] [Algebra N K] [IsScalarTower M N K]
    {R : FieldView L A} {V' : FieldView A K} {Z : FieldView N K}
    {S : Set (Place A)} {T : Type u} {X : Catalogue S T}

open CutAt RationalSet
variable {C : s.Control} {a : s.Prescriptions I Q W₀ C}
set_option synthInstance.maxHeartbeats 520000

namespace Selected
variable {X₁ : Catalogue (atField A a.d) T} (e : Selected a R V' Z X₁)

open SinglePlace
omit [NumberField A] [NumberField M] [NumberField N] [NumberField L] [NumberField K] [Algebra M K]
    [IsScalarTower M N K] [Algebra F K] [IsScalarTower F A K] in
include e in
theorem local_image {rnk : ℕ} {T₀ : WeilInertia N rnk}
    {H₀ : OpenNormalSubgroup (GK N)} {U₀ : OpenNormalSubgroup (GK L)}
    (hU : ∀ x, Q.emb x ∈ U₀.toSubgroup → x ∈ H₀.toSubgroup ∧ T₀.clean x)
    (hs : LocallySplit R U₀ a.d) {v : Place A} (hv : v ∈ atField A a.d)
    {w : RootIdeal A} (hw : Above w v) {y : GK K} (hy : V'.emb y ∈ decomp w) :
    Z.emb y ∈ H₀.toSubgroup ∧ T₀.clean (Z.emb y) := by
  apply hU
  rw [e.commutes]
  exact hs v hv w hw _ hy
end Selected
end AuxiliaryCM
end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.NilpotentDifferenceOnTheActualLatticeAtTheOldPlaces
section



/-! # Unipotent inertia at the old places from the inertial trace formula in the initial field -/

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
    {J : FieldView F M} {η : D.A →* U.D.Dˣ} (Y : D.LaunchAny P J c η O)

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
variable {N : Type u} [Field N] [NumberField N]
set_option synthInstance.maxHeartbeats 240000

variable {Y} {s : AuxiliaryCM Y N}
    {L : Type u} [Field L] [NumberField L] [Algebra F L] [Algebra L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
namespace AuxiliaryCM

variable {A K : Type u} [Field A] [NumberField A] [Field K] [NumberField K]
    [Algebra L A] [Algebra F A] [IsScalarTower F L A] [Algebra A K] [Algebra F K]
    [IsScalarTower F A K] [Algebra M K] [Algebra N K] [IsScalarTower M N K]
    {R : FieldView L A} {V' : FieldView A K} {Z : FieldView N K}
    {S : Set (Place A)} {T : Type u} {X : Catalogue S T}

open CutAt RationalSet
variable {C : s.Control} {a : s.Prescriptions I Q W₀ C}
set_option synthInstance.maxHeartbeats 520000

namespace Selected
variable {X₁ : Catalogue (atField A a.d) T} (e : Selected a R V' Z X₁)

open SinglePlace
omit [NumberField M] [NumberField L] [Algebra M K] [IsScalarTower M N K]
    [Algebra F K] [IsScalarTower F A K] in
include e in
theorem old_unipotent
    {T₀ : WeilInertia N (Fintype.card (Rows (D.JAny × Fin n) O))}
    {H₀ : OpenNormalSubgroup (GK N)} {U₀ : OpenNormalSubgroup (GK L)}
    (hU : ∀ x, Q.emb x ∈ U₀.toSubgroup → x ∈ H₀.toSubgroup ∧ T₀.clean x)
    (hs : LocallySplit R U₀ a.d)
    {j : s.R.D →+* ℂ} (hj : Function.Injective j)
    (hc : ∀ y : Place N, Primes.below y ≠ p → ∀ w hw (g : inertia w),
      j (s.r g.val).val.trace = (T₀.act y w hw g).val.trace)
    {v : Place A} (hv : v ∈ atField A a.d) (hp : Primes.below v ≠ p)
    {w : RootIdeal A} (hw : Above w v) {y : GK K} (hy : InertiaAt w (V'.emb y)) :
    ((s.r (Z.emb y)).val - 1) ^ Fintype.card (Rows (D.JAny × Fin n) O) = 0 := by
  haveI : Nonempty (Rows (D.JAny × Fin n) O) :=
    Fintype.card_pos_iff.mp (lt_of_lt_of_le (by have := U.pos; omega) (D.lowerAny O))
  obtain ⟨z,hz⟩ := V'.transfer_above hw
  have hN : Primes.below (Reduction.below N z) ≠ p := by
    apply below_ne.mpr
    intro h
    have hi := (FieldView.residue_below (F := N) z p).mp h
    have hi' := (FieldView.residue_below (F := A) z p).mpr hi
    rw [V'.below_eq hw hz] at hi'
    exact below_ne.mp hp hi'
  apply TracePairing.integral_unipotent hj
  intro m _
  have hu : InertiaAt w (V'.emb (y^m)) := by
    rw [map_pow]
    exact (inertia w).pow_mem hy m
  have hi := Z.inert_down (V'.inert.mp hu)
  have h := (e.local_image hU hs hv hw (inertia_le w hu)).2
  have he := Z.above_below hz
  rw [← Units.val_pow_eq_pow_val,← map_pow,← map_pow,
    hc _ hN _ he ⟨_,hi⟩,h _ _ he hi]
  simp
end Selected
end AuxiliaryCM
end BUFM.Reduction.InductionDomain.LaunchAny

end
end
