import CoreBatch10255
import CoreBatch00738
import CoreBatch00737
import CoreBatch10256
import CoreBatch00227
import Positive.HodgeFiniteness


-- Positive.PotentialCMData
section


/-! # Separating potential ordinarity and the construction of automorphic spaces -/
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
    {J : FieldView F M} {η : D.A →* U.D.Dˣ} (Y : D.LaunchAny P J c η O)

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
variable {N : Type u} [Field N] [NumberField N]
set_option synthInstance.maxHeartbeats 240000

variable {Y} {s : AuxiliaryCM Y N}
    {L : Type u} [Field L] [NumberField L] [Algebra F L] [Algebra L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
namespace AuxiliaryCM

open CutAt RationalSet
variable {C : s.Control}
set_option synthInstance.maxHeartbeats 520000

open AtCoefficient Completions SectionTen Flags Requirements OrderedFlag
variable (E : Arithmetic.{u}) {l : ℕ} {a : s.Prescriptions I Q W₀ C}
    {κ : ℤ_[p] →+* s.R.D} {H₀ : OpenNormalSubgroup (GK N)}
    {U₀ : OpenNormalSubgroup (GK L)}

structure PotentialCMData (s : AuxiliaryCM Y N)
    (I : FieldView M N) (Q : FieldView L N) (W₀ : FieldView F L) where
  first : s.PriorCM I Q W₀
  real : RealBase L
  finite : letI := matrixOrder (Rows (D.JAny × Fin n) O)
           FiniteRamification s.r
  ring : ℤ_[p] →+* s.R.D
  potential : PotentialOrdinary ring s.r
  l : ℕ
  roots : RootList p l (Rows (D.JAny × Fin n) O) s.R.D

/-- The ordinary unprojected spaces at the chosen field. This is
a separate mathematical obligation and is not a literature input.
Further local conditions can be imposed by shrinking the open normal
subgroup after the ordinary flags have been obtained. -/
def SuppliesLevels (E : Arithmetic.{u}) (b : PotentialCMData s I Q W₀) : Prop :=
  ∀ (C : s.Control) (a : s.Prescriptions I Q W₀ C) (H : OpenNormalSubgroup (GK N)),
    ∃ V : OpenNormalSubgroup (GK N), V.toSubgroup ≤ H.toSubgroup ∧
      LevelsAfterChange E a V b.l b.ring

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.ConstructFromPotential
section



/-! # From the auxiliary automorphic point to a complete system over the final field -/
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
    {J : FieldView F M} {η : D.A →* U.D.Dˣ} (Y : D.LaunchAny P J c η O)

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
variable {N : Type u} [Field N] [NumberField N]
set_option synthInstance.maxHeartbeats 240000

variable {Y} {s : AuxiliaryCM Y N}
    {L : Type u} [Field L] [NumberField L] [Algebra F L] [Algebra L N] [Algebra M N]
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
namespace AuxiliaryCM

open CutAt RationalSet
variable {C : s.Control}
set_option synthInstance.maxHeartbeats 520000

open AtCoefficient Completions SectionTen Flags Requirements OrderedFlag
variable (E : Arithmetic.{u}) {l : ℕ} {a : s.Prescriptions I Q W₀ C}
    {κ : ℤ_[p] →+* s.R.D} {H₀ : OpenNormalSubgroup (GK N)}
    {U₀ : OpenNormalSubgroup (GK L)}

theorem PotentialCMData.construct (b : PotentialCMData s I Q W₀)
    (B : AtCoefficient.LocalLaws.{u}) (Z₀ : SolubleLaws.{u})
    (hn : 2 ≤ n) {φ : F →+* ℂ} (hc : RealLift φ c) (hf : SinglePrime.FullInertia F p)
    (h : SuppliesLevels E b) : Constructed E Y := by
  obtain ⟨C,b₀,hb⟩ := s.precision E hn
  obtain ⟨a⟩ := b.first.prescribe C b.finite
  obtain ⟨H₁,h₁⟩ := b.potential.uniform (E.fields.conjugate N)
  obtain ⟨V₀,hl,hv⟩ := h C a H₁
  exact a.finish E B Z₀ b.real hc hf (Coefficient.injective b.ring)
    (fun v w hw ↦ (h₁ v w hw).mono hl) b.roots b₀ hb hv

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.SuppliedPoint
section


/-! # The original CM point with the adelic realization still to be constructed -/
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
    {J : FieldView F M} {η : D.A →* U.D.Dˣ} (Y : D.LaunchAny P J c η O)

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
variable {N : Type u} [Field N] [NumberField N]
set_option synthInstance.maxHeartbeats 240000

open AuxiliaryCM AtCoefficient Completions

inductive Supplied (E : Arithmetic.{u}) (Y : D.LaunchAny P J c η O) : Prop
  | point {N L : Type u} [Field N] [NumberField N] [Field L] [NumberField L]
      [Algebra F L] [Algebra L N] [Algebra M N] {s : AuxiliaryCM Y N}
      {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
      (a : PotentialCMData s I Q W₀) (h : SuppliesLevels E a)

theorem Supplied.construct {E : Arithmetic.{u}} (B : AtCoefficient.LocalLaws.{u})
    (Z₀ : SolubleLaws.{u}) (hn : 2 ≤ n) {φ : F →+* ℂ}
    (hc : RealLift φ c) (hf : SinglePrime.FullInertia F p) (u : Supplied E Y) :
    Constructed E Y := by
  cases u with
  | point a h => exact a.construct E B Z₀ hn hc hf h

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.InitialCMFields
section






/-! # The CM field and restriction maps before the initial polarization -/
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
    {J : FieldView F M} {η : D.A →* U.D.Dˣ} (Y : D.LaunchAny P J c η O)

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

structure Fields (Y : D.LaunchAny P J c η O)
    (I : FieldView M N) (Q : FieldView L N) (W₀ : FieldView F L)
    (j : GK N →* D.A) (σ : GK N →* GK N) : Prop where
  real : RealBase L
  nonreal : Nonreal N
  degree : Module.finrank L N = 2
  first : I.subfield.fieldRange ⊓ Y.prior.avoid = ⊥
  four : p = 2 → ∃ z : M, IsPrimitiveRoot z (p^2)
  left : ∀ x, D.j (j x) = J.emb (I.emb x)
  right : ∀ x, D.j (j x) = W₀.emb (Q.emb x)
  action : ∀ x, j (σ x) = D.conjugate c (j x)
  cyclo : p ≠ 2 → ∃ x, Primes.cyclotomic N p x = -1

omit [NumberField M] [NumberField L] [NumberField N] in
theorem Fields.faithful (a : Fields Y I Q W₀ j σ) : Function.Injective j := by
  intro x y h
  apply I.injective
  apply J.injective
  rw [← a.left,← a.left,h]

structure CoefficientsAt (Y : D.LaunchAny P J c η O) (R : Curves.Valuation.{u} p) where
  f : ResidueField U.D.D →+* ResidueField R.D
  large : 2 * Fintype.card (Rows (D.JAny × Fin n) O) + 1 < Nat.card (ResidueField R.D)
  κ : ℤ_[p] →+* R.D
  l : ℕ
  roots : RootList p l (Rows (D.JAny × Fin n) O) R.D

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.FromInitialCM
section


/-! # The initial automorphic point after the Galois corrections -/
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
    {J : FieldView F M} {η : D.A →* U.D.Dˣ} (Y : D.LaunchAny P J c η O)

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

variable {R : Curves.Valuation.{u} p} [CharZero R.D]
    (a : Fields Y I Q W₀ j σ) (b : CoefficientsAt Y R)
    {r₀ : GK N →* GL (Rows (D.JAny × Fin n) O) R.D}
    {B : GL (Rows (D.JAny × Fin n) O) R.D}
    (hr : OriginLattice (D.modelAny P) (D.conjugate c) η b.f j σ r₀ B)
    (ht : letI := matrixOrder (Rows (D.JAny × Fin n) O)
          SeedConditions b.κ r₀)

def Fields.auxiliary (a : Fields Y I Q W₀ j σ) (b : CoefficientsAt Y R)
    (hr : OriginLattice (D.modelAny P) (D.conjugate c) η b.f j σ r₀ B)
    (ht : letI := matrixOrder (Rows (D.JAny × Fin n) O)
          SeedConditions b.κ r₀) : AuxiliaryCM Y N where
  j := j
  σ := σ
  faithful := a.faithful
  action := a.action
  R := R
  f := b.f
  large := b.large
  r := r₀
  q := B
  match_at_origin := hr
  steinberg := by
    letI := matrixOrder (Rows (D.JAny × Fin n) O)
    exact ht.model
  cyclo := a.cyclo

def Fields.input (a : Fields Y I Q W₀ j σ) (b : CoefficientsAt Y R)
    (hr : OriginLattice (D.modelAny P) (D.conjugate c) η b.f j σ r₀ B)
    (ht : letI := matrixOrder (Rows (D.JAny × Fin n) O)
          SeedConditions b.κ r₀) : PotentialCMData (a.auxiliary b hr ht) I Q W₀ where
  first := ⟨a.first,a.left,a.right,a.degree,a.nonreal,a.four⟩
  real := a.real
  finite := by
    letI := matrixOrder (Rows (D.JAny × Fin n) O)
    exact ht.finite
  ring := b.κ
  potential := by
    letI := matrixOrder (Rows (D.JAny × Fin n) O)
    exact ht.ord
  l := b.l
  roots := b.roots

omit [NumberField M] in
theorem Fields.supply (E : Arithmetic.{u}) (h : SuppliesLevels E (a.input b hr ht)) :
    Supplied E Y := .point _ h

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.IntermediateReal
section


/-! # The action of the original residual representation on a larger totally real field -/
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
    {J : FieldView F M} {η : D.A →* U.D.Dˣ} (Y : D.LaunchAny P J c η O)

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

variable {x : GK L} {ψ : L →+* ℂ}

structure Realization (Y : D.LaunchAny P J c η O)
    (I : FieldView M N) (Q : FieldView L N) (W₀ : FieldView F L) : Prop where
  real : RealBase L
  nonreal : Nonreal N
  degree : Module.finrank L N = 2
  first : I.subfield.fieldRange ⊓ Y.prior.avoid = ⊥
  four : p = 2 → ∃ z : M, IsPrimitiveRoot z (p^2)
  commute : ∀ y, J.emb (I.emb y) = W₀.emb (Q.emb y)
  into : J.emb.range ≤ D.j.range
  cyclo : p ≠ 2 → ∃ y, Primes.cyclotomic N p y = -1

namespace Realization
variable (a : Realization Y I Q W₀)

omit [NumberField M] [NumberField L] [NumberField N] in
include a in
theorem range (x : GK N) : W₀.emb (Q.emb x) ∈ D.j.range := by
  rw [← a.commute]
  exact a.into ⟨_,rfl⟩

def enter (a : Realization Y I Q W₀) : GK N →* D.A :=
  (W₀.emb.comp Q.emb).codRestrict D.A (fun x ↦ by
    obtain ⟨z,hz⟩ := a.range x
    exact (show z.val = W₀.emb (Q.emb x) from hz) ▸ z.property)

omit [NumberField M] [NumberField L] [NumberField N] in
theorem entered (x : GK N) : D.j (a.enter x) = W₀.emb (Q.emb x) := rfl

omit [NumberField M] [NumberField N] [NumberField L] in
theorem fields (he : W₀.emb x = c)
    (hs : ∀ y, Q.emb (σ y) * x = x * Q.emb y) : Fields Y I Q W₀ a.enter σ := by
  refine ⟨a.real,a.nonreal,a.degree,a.first,a.four,fun y ↦ (a.entered _).trans (a.commute y).symm,
    a.entered,?_,a.cyclo⟩
  intro y
  apply Subtype.ext
  change D.j (a.enter (σ y)) = D.j (D.conjugate c (a.enter y))
  rw [D.conj,a.entered,a.entered,← he,eq_mul_inv_iff_mul_eq,← map_mul,hs,map_mul]

end Realization

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.IntermediateSign
section


/-! # A signed source preserving the distinguished real involution -/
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
    {J : FieldView F M} {η : D.A →* U.D.Dˣ} (Y : D.LaunchAny P J c η O)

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

variable {x : GK L} {ψ : L →+* ℂ}
namespace Realization
variable (a : Realization Y I Q W₀)

omit [NumberField M] [NumberField N] in
theorem split (hx : RealLift ψ x) (he : W₀.emb x = c) :
    SplitOver D.j (D.conjugate c) W₀.emb (Q.quadratic a.degree) x := by
  refine ⟨fun _ _ h ↦ Subtype.ext h,FieldView.negative a.degree a.nonreal hx,hx.square,?_,?_⟩
  · intro g
    rw [he,D.conj]
  rw [FieldView.quadratic_kernel]
  rintro _ ⟨g,rfl⟩
  exact a.range g

abbrev source (a : Realization Y I Q W₀) (hx : RealLift ψ x) (he : W₀.emb x = c) :=
  (a.split hx he).source

omit [NumberField M] [NumberField N] in
theorem signed (hx : RealLift ψ x) (he : W₀.emb x = c) :
    let t := a.source hx he
    (∀ y, t.sign (Q.emb y) = 1) ∧ t.sign x = -1 ∧ t.part x = 1 ∧
      ∀ y, t.part (Q.emb y) = a.enter y := by
  have hp (y) : Q.quadratic a.degree (Q.emb y) = 1 := by
    apply MonoidHom.mem_ker.mp
    rw [FieldView.quadratic_kernel]
    exact ⟨y,rfl⟩
  let b := a.split hx he
  refine ⟨hp,b.negative,?_,?_⟩
  · apply b.faithful
    change D.j (b.part x) = _
    rw [b.neg b.negative,b.square,map_one,map_one]
  intro y
  exact b.faithful ((b.pos (hp y)).trans (a.entered y).symm)

omit [NumberField M] in
theorem continuous (hx : RealLift ψ x) (he : W₀.emb x = c) :
    Continuous (a.source hx he).part ∧ IsLocallyConstant (a.source hx he).sign := by
  haveI := top_group (K := F)
  have h := FieldView.quadratic_lc (V' := Q) a.degree
  exact ⟨(a.split hx he).continuous_part D.open_subgroup.isEmbedding W₀.continuous h,h⟩

end Realization

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.FinalRealization
section



/-! # The CM square at the last stage of potential automorphy -/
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
    {J : FieldView F M} {η : D.A →* U.D.Dˣ} (Y : D.LaunchAny P J c η O)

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

variable {x : GK L} {ψ : L →+* ℂ}
namespace Realization
variable (a : Realization Y I Q W₀)

variable {H K : Type u} [Field H] [Field K] [NumberField H] [NumberField K]
  [Algebra L H] [Algebra N K] [Algebra H K] [Algebra F H] [Algebra M K]
  {w : FieldView L H} {z : FieldView N K} {Q' : FieldView H K}
  {I' : FieldView M K} {W' : FieldView F H} {x' : GK H}
  {Γ : Type u} [Group Γ] {pr : Γ →* GK L} {d : GK H →* Γ}
  {σ' : GK K →* GK K}

include a in
omit [NumberField M] [NumberField L] [NumberField N] [NumberField H] [NumberField K] in
theorem dyadic_square (hp : p = 2) (hH : RealBase H) (hK : Nonreal K)
    (hd : Module.finrank H K = 2) (hI : I'.subfield.fieldRange ⊓ Y.prior.avoid = ⊥)
    (hi : ∀ y, I'.emb y = I.emb (z.emb y))
    (hw : ∀ y, W'.emb y = W₀.emb (w.emb y))
    (hq : ∀ y, Q.emb (z.emb y) = w.emb (Q'.emb y)) : Realization Y I' Q' W' := by
  refine ⟨hH,hK,hd,hI,a.four,?_,a.into,fun hn ↦ False.elim (hn hp)⟩
  intro y
  rw [hi,a.commute,hw,hq]

omit [NumberField M] [NumberField L] [NumberField N] [NumberField H] [NumberField K] [Algebra L H] in
theorem enter_tower (b : Realization Y I' Q' W')
    (hi : ∀ y, I'.emb y = I.emb (z.emb y)) (y : GK K) :
    a.enter (z.emb y) = b.enter y := by
  apply Subtype.ext
  change D.j (a.enter (z.emb y)) = D.j (b.enter y)
  rw [a.entered,b.entered,← a.commute,← b.commute,hi]


end Realization

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.SectionSigns
section


/-! # Identification of the specialized signed coordinates with the final CM action -/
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
    {J : FieldView F M} {η : D.A →* U.D.Dˣ} (Y : D.LaunchAny P J c η O)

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

variable {x : GK L} {ψ : L →+* ℂ}
namespace Realization
variable (a : Realization Y I Q W₀)

variable {H K : Type u} [Field H] [Field K] [NumberField H] [NumberField K]
  [Algebra L H] [Algebra N K] [Algebra H K] [Algebra F H] [Algebra M K]
  {w : FieldView L H} {z : FieldView N K} {Q' : FieldView H K}
  {I' : FieldView M K} {W' : FieldView F H} {x' : GK H}
  {Γ : Type u} [Group Γ] {pr : Γ →* GK L} {d : GK H →* Γ}
  {σ' : GK K →* GK K}

omit [NumberField M] [NumberField N] [NumberField H] [NumberField K] in
theorem section_signs (b : Realization Y I' Q' W')
    (hx : RealLift ψ x) (he : W₀.emb x = c) (hx' : w.emb x' = x)
    (hi : ∀ y, I'.emb y = I.emb (z.emb y))
    (hq : ∀ y, Q.emb (z.emb y) = w.emb (Q'.emb y))
    (hs : ∀ y, Q'.emb (σ' y) * x' = x' * Q'.emb y)
    (hd : ∀ y, pr (d y) = w.emb y) :
    let t := (a.source hx he).pull pr
    let i := d.comp Q'.emb
    (∀ y, t.sign (i y) = 1) ∧ t.sign (d x') = -1 ∧ t.part (d x') = 1 ∧
      (∀ y, t.part (i y) = b.enter y) ∧ ∀ y, d x' * i y = i (σ' y) * d x' := by
  obtain ⟨hp,hn,hc,hg⟩ := a.signed hx he
  let t := a.source hx he
  refine ⟨fun y ↦ ?_,?_,?_,fun y ↦ ?_,fun y ↦ ?_⟩
  · change t.sign (pr (d (Q'.emb y))) = 1
    rw [hd,← hq]
    exact hp _
  · change t.sign (pr (d x')) = -1
    rw [hd,hx']
    exact hn
  · change t.part (pr (d x')) = 1
    rw [hd,hx']
    exact hc
  · change t.part (pr (d (Q'.emb y))) = b.enter y
    rw [hd,← hq]
    exact (hg _).trans (a.enter_tower b hi y)
  · change d x' * d (Q'.emb y) = d (Q'.emb (σ' y)) * d x'
    rw [← map_mul,← map_mul,hs]


end Realization

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.DyadicOnTower
section




/-! # Normalized dyadic lattice after the final change of field and coefficients -/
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

variable {x : GK L} {ψ : L →+* ℂ}
namespace Realization
variable (a : Realization Y I Q W₀)

variable {H K : Type u} [Field H] [Field K] [NumberField H] [NumberField K]
  [Algebra L H] [Algebra N K] [Algebra H K] [Algebra F H] [Algebra M K]
  {w : FieldView L H} {z : FieldView N K} {Q' : FieldView H K}
  {I' : FieldView M K} {W' : FieldView F H} {x' : GK H}
  {Γ : Type u} [Group Γ] {pr : Γ →* GK L} {d : GK H →* Γ}
  {σ' : GK K →* GK K}

open Dwork.Matching Dwork.Correction AtCoefficient
variable {k : Type u} [CommRing k] [IsLocalRing k]
    {f : ResidueField U.D.D →+* ResidueField k}
    {R : Curves.Valuation.{u} p} [CharP (ResidueField R.D) 2]
    {b : CoefficientsAt Y R} {i : ResidueField k →+* ResidueField R.D}
    {r₀ : GK K →* GL (Rows (D.JAny × Fin n) O) R.D}
    {q : GL (Rows (D.JAny × Fin n) O) R.D} {ν μ θ : GK K →* R.Dˣ}
set_option synthInstance.maxHeartbeats 800000

omit [NumberField M] [NumberField N] [NumberField H] in
theorem normalized [Unique O] (a' : Realization Y I' Q' W')
    (hx : RealLift ψ x) (he : W₀.emb x = c) (hx' : w.emb x' = x)
    (hw' : ∀ g, W'.emb g = W₀.emb (w.emb g))
    (hi : ∀ y, I'.emb y = I.emb (z.emb y))
    (hq : ∀ y, Q.emb (z.emb y) = w.emb (Q'.emb y))
    (hs : ∀ y, Q'.emb (σ' y) * x' = x' * Q'.emb y)
    (hd : ∀ y, pr (d y) = w.emb y)
    {D₀ : System (component ((a.source hx he).pull pr)) (Rows (D.JAny × Fin n) O) (ResidueField k)}
    (m : Lift D₀ (Y.want ((a.source hx he).pull pr) f) (d.comp Q'.emb) (d x'))
    (hb : b.f = i.comp f)
    (hW : ∀ g, GeneralLinearGroup.map (residue R.D) (r₀ g) =
      GeneralLinearGroup.map i (D₀.mat (d (Q'.emb g))))
    (hJ : GeneralLinearGroup.map (residue R.D) q = GeneralLinearGroup.map i (D₀.mat (d x')))
    (hJ' : q.valᵀ = q.val) (h : Equation σ' r₀ q ν)
    (hw : ∀ g, μ (σ' g) * μ g * ν g = θ g)
    (hf : (Set.range θ).Finite)
    (hdet : (Set.range (GeneralLinearGroup.det.comp (Dwork.Correction.twist r₀ μ))).Finite)
    (hm : IntegralChar μ)
    (h₀ : letI := matrixOrder (Rows (D.JAny × Fin n) O)
          SeedConditions b.κ (Dwork.Correction.twist r₀ μ)) :
    letI := matrixOrder (Rows (D.JAny × Fin n) O)
    Fields Y I' Q' W' a'.enter σ' ∧
      ∃ (v : GK K →* GL (Rows (D.JAny × Fin n) O) R.D)
      (B : GL (Rows (D.JAny × Fin n) O) R.D),
      OriginLattice (D.modelAny P) (D.conjugate c) 1 b.f a'.enter σ' v B ∧
      SeedConditions b.κ v ∧ FiniteChange (Dwork.Correction.twist r₀ μ) v := by
  letI := matrixOrder (Rows (D.JAny × Fin n) O)
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := a.section_signs a' hx he hx' hi hq hs hd
  have hx₀ : W'.emb x' = c := by
    rw [hw',hx',he]
  refine ⟨a'.fields hx₀ hs,?_⟩
  rw [hb]
  exact Y.dyadic_normalized _ _ (Y.extendDyadic _ f pr m i) h₁ h₂ h₃ h₄ h₅
    hW hJ hJ' h hw hf hdet hm h₀

end Realization

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.OddFirstField
section


/-! # Choosing the conjugation and the field maps in the odd construction -/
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

    {c : GK F} {P : IsolatingPrime U V} {φ : F →+* ℂ}



open SinglePlace Dwork.Correction AtCoefficient
variable {L N : Type u} [Field L] [Field N] [NumberField L] [NumberField N]
    [Algebra F L] [Algebra L N] {W : FieldView F L} {Q : FieldView L N}
    {σ : GK N →* GK N} {x : GK L} {ψ : L →+* ℂ}
    {R : Curves.Valuation.{u} p} {κ : ℤ_[p] →+* R.D}
    {f : ResidueField U.D.D →+* ResidueField R.D}

set_option synthInstance.maxHeartbeats 400000

open AuxiliaryCM Completions
variable (Y : (full V p).LaunchAny P (FieldView.identity F) c (oddFactorAny V) PEmpty.{u+1})
    [Algebra F N] [IsScalarTower F L N]

abbrev fromCM (V : FieldView F U.K) (W : FieldView F L) (Q : FieldView L N) :=
  ((fullMap V).comp W.emb).comp Q.emb

omit [NumberField N] in
theorem odd_first_field (hp : p ≠ 2) (hc : RealLift φ c)
    (hr : RealBase L) (hn : Nonreal N) (hd : Module.finrank L N = 2)
    (ha : (W.tower Q).subfield.fieldRange ⊓ Y.prior.avoid = ⊥)
    (ht : ∀ x : GK F, ∃ y, epsilon N p y = epsilon F p x) :
    ∃ (x : GK L) (ψ : L →+* ℂ) (σ : GK N →* GK N), RealLift ψ x ∧
      W.emb x = c ∧ (∀ y, Q.emb (σ y) * x = x * Q.emb y) ∧
      Fields Y (W.tower Q) Q W (fromCM V W Q) σ := by
  obtain ⟨x,ψ,hx,he⟩ := W.choose_lift hc hr
  obtain ⟨σ,hσ⟩ := Q.induced_action hd x
  refine ⟨x,ψ,σ,hx,he,hσ,hr,hn,hd,ha,fun h ↦ (hp h).elim,?_,fun _ ↦ rfl,?_,?_⟩
  · intro g
    rw [FieldView.id_point,← W.tower_emb]
    rfl
  · intro y
    apply Subtype.ext
    change W.emb (Q.emb (σ y)) = c * W.emb (Q.emb y) * c⁻¹
    apply (eq_mul_inv_iff_mul_eq).mpr
    rw [← he,← map_mul,hσ,map_mul]
  intro _
  obtain ⟨y,hy⟩ := ht c
  exact ⟨y,(congrArg Units.val hy).trans (hc.cyclo p)⟩

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.DyadicFromWeights
section




/-! # Final CM input from the two algebraic infinity types and the integral Dwork fibre -/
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

variable {x : GK L} {ψ : L →+* ℂ}
namespace Realization
variable (a : Realization Y I Q W₀)

variable {H K : Type u} [Field H] [Field K] [NumberField H] [NumberField K]
  [Algebra L H] [Algebra N K] [Algebra H K] [Algebra F H] [Algebra M K]
  {w : FieldView L H} {z : FieldView N K} {Q' : FieldView H K}
  {I' : FieldView M K} {W' : FieldView F H} {x' : GK H}
  {Γ : Type u} [Group Γ] {pr : Γ →* GK L} {d : GK H →* Γ}
  {σ' : GK K →* GK K}

open Dwork.Matching Dwork.Correction AtCoefficient
variable {k : Type u} [CommRing k] [IsLocalRing k]
    {f : ResidueField U.D.D →+* ResidueField k}
    {R : Curves.Valuation.{u} p} [CharP (ResidueField R.D) 2]
    {b : CoefficientsAt Y R} {i : ResidueField k →+* ResidueField R.D}
    {r₀ : GK K →* GL (Rows (D.JAny × Fin n) O) R.D}
    {q : GL (Rows (D.JAny × Fin n) O) R.D} {ν μ θ : GK K →* R.Dˣ}
set_option synthInstance.maxHeartbeats 800000

omit [NumberField M] [NumberField N] [NumberField H] in
theorem of_infinity_types [Unique O] (a' : Realization Y I' Q' W')
    (hx : RealLift ψ x) (he : W₀.emb x = c) (hx' : w.emb x' = x)
    (hw' : ∀ g, W'.emb g = W₀.emb (w.emb g))
    (hi : ∀ y, I'.emb y = I.emb (z.emb y))
    (hq : ∀ y, Q.emb (z.emb y) = w.emb (Q'.emb y))
    (hs : ∀ y, Q'.emb (σ' y) * x' = x' * Q'.emb y)
    (hd : ∀ y, pr (d y) = w.emb y)
    {D₀ : System (component ((a.source hx he).pull pr)) (Rows (D.JAny × Fin n) O) (ResidueField k)}
    (m : Lift D₀ (Y.want ((a.source hx he).pull pr) f) (d.comp Q'.emb) (d x'))
    (hb : b.f = i.comp f)
    (hW : ∀ g, GeneralLinearGroup.map (residue R.D) (r₀ g) =
      GeneralLinearGroup.map i (D₀.mat (d (Q'.emb g))))
    (hJ : GeneralLinearGroup.map (residue R.D) q = GeneralLinearGroup.map i (D₀.mat (d x')))
    (hJ' : q.valᵀ = q.val) (h : Equation σ' r₀ q ν)
    {Ω : Type u} [Field Ω] [CharZero Ω] {n₀ m₀ : ℕ} [NeZero n₀]
    {S : Rows (D.JAny × Fin n) O → ZMod n₀}
    {u : (K →ₐ[ℚ] Ω) → (ZMod n₀)ˣ}
    {X : Dwork.Hecke.Frobenius K (GK K) R.D Ω}
    (hz : ∑ i, S i = 0) (hin : Function.Injective S) (ho : Odd n₀)
    (hc : Fintype.card (Rows (D.JAny × Fin n) O) = 2*m₀+1)
    (ht : Dwork.Hecke.Label X (GeneralLinearGroup.det.comp r₀)
      (fun φ ↦ ∑ a, Dwork.Fermat.hodgeAt (u φ) S a))
    (hu : Dwork.Hecke.Label X μ (fun φ ↦ Dwork.Fermat.center (u φ) S m₀))
    (hm : IntegralChar μ)
    (h₀ : letI := matrixOrder (Rows (D.JAny × Fin n) O)
          SeedConditions b.κ (Dwork.Correction.twist r₀ μ)) :
    letI := matrixOrder (Rows (D.JAny × Fin n) O)
    Fields Y I' Q' W' a'.enter σ' ∧
      ∃ (v : GK K →* GL (Rows (D.JAny × Fin n) O) R.D)
      (B : GL (Rows (D.JAny × Fin n) O) R.D),
      OriginLattice (D.modelAny P) (D.conjugate c) 1 b.f a'.enter σ' v B ∧
      SeedConditions b.κ v ∧ FiniteChange (Dwork.Correction.twist r₀ μ) v := by
  letI := matrixOrder (Rows (D.JAny × Fin n) O)
  let θ₀ := (μ.comp σ' * μ) * ν
  have hw (g : GK K) : μ (σ' g)*μ g*ν g = θ₀ g := rfl
  have hp := SinglePlace.det_precision h₀.model.reductions
  obtain ⟨hf,hdet⟩ := Dwork.Hecke.centered_finiteness hz hin ho hc ht hu hp h hw
  exact a.normalized a' hx he hx' hw' hi hq hs hd m hb hW hJ hJ' h hw hf hdet hm h₀

end Realization

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end
