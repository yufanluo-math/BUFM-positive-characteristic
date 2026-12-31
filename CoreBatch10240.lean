import CoreBatch10212
import CoreBatch00739
import CoreBatch00101
import CoreBatch00200
import CoreBatch00209
import CoreBatch00201
import CoreBatch00202
import CoreBatch00726


-- Positive.CMConstruction
section




/-! # The remaining CM construction and its specialization -/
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

inductive Constructed (E : Arithmetic.{u}) (Y : D.LaunchAny P J c η O) : Prop
  | over {A : Type u} [Field A] [NumberField A] [Algebra F A] {W : FieldView F A}
      {S : Set (Place A)} {T : Type u} [Fintype T] {X : Catalogue S T}
      {K : Type u} [Field K] [NumberField K] [Algebra A K] [Algebra F K]
      [IsScalarTower F A K] [Algebra M K] {V' : FieldView A K}
      (B : CMStep D.j (D.conjugate c) W V' X) (L : Compatible Y B)
      {M' : Type u} [Field M'] [NumberField M'] [Algebra M' K] (Z : FieldView M' K)
      (supply : ∀ H : Primes.Ground X p (result Y B),
        ∃ a : CMChoice H (Y.positive_field B) Z, a.level.Forms E)

omit [NumberField M] in
theorem Constructed.realize [Subsingleton O] {E : Arithmetic.{u}}
    (hn : 2 ≤ n) (ho : Nonempty O ↔ p = 2) (hI : FullInertia F p)
    (a : Constructed E Y) : Realized E Y := by
  cases a with
  | over B L Z h =>
    apply Y.of_field_level B E hn ho hI L
    intro H
    obtain ⟨a,ha⟩ := h H
    exact ⟨a.level,ha⟩

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.SourceEmbedding
section



/-! # Restriction of the first paired system to a tower of CM fields -/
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
    {A : Type u} [Field A] [NumberField A] [Algebra F A] {W : FieldView F A}
    {S : Set (Place A)} {T : Type u} {X : Catalogue S T}
    {K : Type u} [Field K] [NumberField K] [Algebra A K] [Algebra F K]
    [IsScalarTower F A K] [Algebra M K] {V' : FieldView A K}
    (B : CMStep D.j (D.conjugate c) W V' X)

open Patch
variable {N : Type u} [Field N] [NumberField N] [Algebra N K]
    {Z : FieldView N K} {j : GK N →* D.A} {σ : GK N → GK N}
    {R : Type u} [CommRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    {f : ResidueField U.D.D →+* ResidueField R}
    {r : GK N →* GL (Rows (D.JAny × Fin n) O) R}
    {q : GL (Rows (D.JAny × Fin n) O) R} {θ : GK N →* Rˣ}
set_option synthInstance.maxHeartbeats 270000

structure SourceEmbedding (B : CMStep D.j (D.conjugate c) W V' X)
    (Z : FieldView N K) (j : GK N →* D.A) (σ : GK N → GK N) : Prop where
  faithful : Function.Injective j
  action : ∀ g, j (σ g) = D.conjugate c (j g)
  agrees : ∀ x, D.j (j (Z.emb x)) = (W.tower V').emb x

variable {B} (a : SourceEmbedding B Z j σ)

omit [NumberField F] [NumberField K] [NumberField N] in
include a in
theorem SourceEmbedding.part (x : GK K) :
    B.source.part (V'.emb x) = j (Z.emb x) :=
  B.faithful ((B.value x).2.trans (a.agrees x).symm)

omit [NumberField M] [NumberField N] [NumberField K] [Algebra M K] in
include a in
theorem SourceEmbedding.conj (g : cmGroup (result Y B)) :
    Z.emb ((Y.positive_field B).atCM.symm (overConjugation (result Y B) X g)) =
    σ (Z.emb ((Y.positive_field B).atCM.symm g)) := by
  apply a.faithful
  apply B.faithful
  rw [a.agrees,a.action,B.conj,a.agrees,← W.tower_emb,← W.tower_emb,
    PositiveField.inverse,PositiveField.inverse]
  change W.emb (arch X * g.val * (arch X)⁻¹) = _
  rw [map_mul,map_mul,map_inv]


end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.SourceMultiplier
section


/-! # The common multiplier on the real and the CM subgroup -/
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
    {A : Type u} [Field A] [NumberField A] [Algebra F A] {W : FieldView F A}
    {S : Set (Place A)} {T : Type u} {X : Catalogue S T}
    {K : Type u} [Field K] [NumberField K] [Algebra A K] [Algebra F K]
    [IsScalarTower F A K] [Algebra M K] {V' : FieldView A K}
    (B : CMStep D.j (D.conjugate c) W V' X)

open Patch
variable {N : Type u} [Field N] [NumberField N] [Algebra N K]
    {Z : FieldView N K} {j : GK N →* D.A} {σ : GK N → GK N}
    {R : Type u} [CommRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    {f : ResidueField U.D.D →+* ResidueField R}
    {r : GK N →* GL (Rows (D.JAny × Fin n) O) R}
    {q : GL (Rows (D.JAny × Fin n) O) R} {θ : GK N →* Rˣ}
set_option synthInstance.maxHeartbeats 270000

variable {B} (a : SourceEmbedding B Z j σ)

abbrev common (Y : D.LaunchAny P J c η O) (B : CMStep D.j (D.conjugate c) W V' X) :=
  (Whole.over Y.dual η (residue U.D.D)).comp
    (tag (Whole.reduced Y.dual Y.factor B.source)).range.subtype

omit [NumberField M] [NumberField K] [Algebra M K] in
theorem common_real : Y.common B (tag (result Y B) (arch X)) = 1 :=
  (Whole.at_involution Y.dual Y.factor B.source
    (c := arch X) B.split.negative B.split.real).2.2.2

omit [NumberField M] [NumberField N] [NumberField K] [Algebra M K] in
include a in
theorem SourceEmbedding.common_at (x : GK K) :
    (Y.common B (tag (result Y B) (V'.emb x))).val =
    residue U.D.D (η (j (Z.emb x))).val := by
  change (Whole.over Y.dual η (residue U.D.D)
    (Whole.reduced Y.dual Y.factor B.source (V'.emb x)).tag).val = _
  rw [Whole.tag_of,a.part]
  rfl

omit [NumberField M] [NumberField N] [NumberField K] [Algebra M K] in
include a in
theorem SourceEmbedding.multiplier
    (ht : ∀ y, θ y ^ Nat.card (ResidueField U.D.D)ˣ = 1)
    (hm : ∀ y, residue R (θ y).val = f (residue U.D.D (η (j y)).val))
    (g : cmGroup (result Y B)) :
    θ (Z.emb ((Y.positive_field B).atCM.symm g)) =
    multiplierAt (result Y B) (tameCharacter f (Y.common B)) g := by
  apply tame_same (unit_number f) (ht _)
    ((lift_tame f (Y.common B)).choose_spec.1 (tag (result Y B) g.val))
  rw [hm,← a.common_at Y,PositiveField.inverse]
  exact tameCharacter.scalar f (Y.common B) _

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.SourceCompatibility
section



/-! # Compatibility and reduction after the final field extension -/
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
    {A : Type u} [Field A] [NumberField A] [Algebra F A] {W : FieldView F A}
    {S : Set (Place A)} {T : Type u} {X : Catalogue S T}
    {K : Type u} [Field K] [NumberField K] [Algebra A K] [Algebra F K]
    [IsScalarTower F A K] [Algebra M K] {V' : FieldView A K}
    (B : CMStep D.j (D.conjugate c) W V' X)

open Patch
variable {N : Type u} [Field N] [NumberField N] [Algebra N K]
    {Z : FieldView N K} {j : GK N →* D.A} {σ : GK N → GK N}
    {R : Type u} [CommRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    {f : ResidueField U.D.D →+* ResidueField R}
    {r : GK N →* GL (Rows (D.JAny × Fin n) O) R}
    {q : GL (Rows (D.JAny × Fin n) O) R} {θ : GK N →* Rˣ}
set_option synthInstance.maxHeartbeats 270000

variable {B} (a : SourceEmbedding B Z j σ)

variable (d : OriginLattice (D.modelAny P) (D.conjugate c) η f j σ r q)

omit [NumberField M] [NumberField N] [NumberField K] [Algebra M K] in
include a d in
theorem SourceEmbedding.compatible :
    CMCompatible X (result Y B) (tameCharacter f (Y.common B))
      ((Y.positive_field B).restrict Z r) q := by
  refine ⟨d.symmetric,tameCharacter.trivial f (Y.common B) (Y.common_real (B := B)),?_⟩
  intro g
  have hm := a.multiplier Y (θ := seedFactor f η j) (f := f)
    (lift_tame f (reducedFactor η j)).choose_spec.1
    (fun y ↦ (tameCharacter.scalar f (reducedFactor η j) y).symm) g
  change (r (Z.emb ((Y.positive_field B).atCM.symm
    (overConjugation (result Y B) X g)))).val * q.val *
    (r (Z.emb ((Y.positive_field B).atCM.symm g))).valᵀ = _
  rw [a.conj Y,d.pairing,hm]

omit [NumberField M] [NumberField N] [NumberField K] [Algebra M K] in
include a d in
theorem SourceEmbedding.reduction :
    CMReduction X (result Y B) f ((Y.positive_field B).restrict Z r) q := by
  refine ⟨?_,?_⟩
  · intro g
    obtain ⟨x,rfl⟩ := (Y.positive_field B).atCM.surjective g
    rw [PositiveField.restrict_apply,d.pass,PositiveField.value]
    change _ = f.mapMatrix (Whole.reduced Y.dual Y.factor B.source (V'.emb x)).mat.val
    rw [Whole.reduction_at _ _ _ (B.value x).1,a.part]
  change _ = f.mapMatrix (Whole.reduced Y.dual Y.factor B.source (arch X)).mat.val
  rw [(Whole.at_involution Y.dual Y.factor B.source
    (c := arch X) B.split.negative B.split.real).2.2.1]
  exact d.form

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.AuxiliaryCM
section




/-! # The polarized representation at the auxiliary Steinberg place -/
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

structure AuxiliaryCM (Y : D.LaunchAny P J c η O) (N : Type u) [Field N] where
  j : GK N →* D.A
  σ : GK N →* GK N
  faithful : Function.Injective j
  action : ∀ g, j (σ g) = D.conjugate c (j g)
  R : Curves.Valuation.{u} p
  [zero : CharZero R.D]
  f : ResidueField U.D.D →+* ResidueField R.D
  large : 2 * Fintype.card (Rows (D.JAny × Fin n) O) + 1 < Nat.card (ResidueField R.D)
  r : GK N →* GL (Rows (D.JAny × Fin n) O) R.D
  q : GL (Rows (D.JAny × Fin n) O) R.D
  match_at_origin : OriginLattice (D.modelAny P) (D.conjugate c) η f j σ r q
  steinberg : letI := matrixOrder (Rows (D.JAny × Fin n) O)
              SteinbergModel p r
  cyclo : p ≠ 2 → ∃ x, Primes.cyclotomic N p x = -1

attribute [instance] AuxiliaryCM.zero

namespace AuxiliaryCM
variable {Y} (s : AuxiliaryCM Y N)

abbrev Control := letI := matrixOrder (Rows (D.JAny × Fin n) O)
                  Reservation p s.r

omit [NumberField M] in
theorem precision (E : Arithmetic.{u}) (hn : 2 ≤ n) :
    ∃ (_ : s.Control) (b₀ : ℕ), ∀ b ≥ b₀, CharacterBounds N p b := by
  haveI : NeZero n := ⟨by omega⟩
  haveI : Nonempty D.JAny := ⟨QuotientGroup.mk 1⟩
  letI := matrixOrder (Rows (D.JAny × Fin n) O)
  exact choose_bounds s.steinberg E s.cyclo

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.PriorCM
section




/-! # The first CM field, the common real subfield and the two restrictions -/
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

/-- The two composites into the absolute group of the initial base
are specified before adjoining the final totally real extension. -/
structure PriorCM (s : AuxiliaryCM Y N) (I : FieldView M N) (Q : FieldView L N)
    (W₀ : FieldView F L) : Prop where
  first : I.subfield.fieldRange ⊓ Y.prior.avoid = ⊥
  left : ∀ y, D.j (s.j y) = J.emb (I.emb y)
  right : ∀ y, D.j (s.j y) = W₀.emb (Q.emb y)
  degree : Module.finrank L N = 2
  nonreal : Nonreal N
  four : p = 2 → ∃ z : M, IsPrimitiveRoot z (p^2)

namespace PriorCM
variable (e : s.PriorCM I Q W₀)

theorem reserve (C : s.Control) (e : s.PriorCM I Q W₀) :
    letI := matrixOrder (Rows (D.JAny × Fin n) O)
    ∃ B : AlgebraicField L, FiniteDimensional L B ∧ IsGalois L B ∧
    ∀ (A K : Type u) [Field A] [NumberField A] [Field K] [Algebra L A] [Algebra A K]
      [Algebra M K] [Algebra N K] [IsScalarTower M N K]
      (Z : FieldView N K) (R : FieldView L A) (T : FieldView A K) {x : GK A} {φ : L →+* ℂ},
      (∀ g, Q.emb (Z.emb g) = R.emb (T.emb g)) → Module.finrank A K = 2 →
      RealLift φ (R.emb x) → R.subfield.fieldRange ⊓ B = ⊥ →
      Z.subfield.fieldRange ⊓ C.avoid = ⊥ ∧ (I.tower Z).subfield.fieldRange ⊓ Y.prior.avoid = ⊥ := by
  letI := matrixOrder (Rows (D.JAny × Fin n) O)
  exact I.both_avoid Q e.first Y.prior.finite C.finite e.degree e.nonreal

end PriorCM

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.CMFieldSquare
section



/-! # Recovering the CM step from the two towers of fields -/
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

variable {A K : Type u} [Field A] [NumberField A] [Field K] [NumberField K]
    [Algebra L A] [Algebra F A] [IsScalarTower F L A] [Algebra A K] [Algebra F K]
    [IsScalarTower F A K] [Algebra M K] [Algebra N K] [IsScalarTower M N K]
    {R : FieldView L A} {V' : FieldView A K} {Z : FieldView N K}
    {S : Set (Place A)} {T : Type u} {X : Catalogue S T}

structure FinalView (s : AuxiliaryCM Y N) (I : FieldView M N) (Q : FieldView L N)
    (W₀ : FieldView F L) (R : FieldView L A) (V' : FieldView A K) (Z : FieldView N K)
    (X : Catalogue S T) : Prop extends s.PriorCM I Q W₀ where
  commutes : ∀ x, Q.emb (Z.emb x) = R.emb (V'.emb x)
  quadratic : Module.finrank A K = 2
  fixed : (W₀.tower R).emb (arch X) = c

namespace FinalView
variable (e : s.FinalView I Q W₀ R V' Z X)

omit [NumberField L] [NumberField M] [NumberField A] [NumberField K] [NumberField N]
  [Algebra M K] [IsScalarTower M N K] in
include e in
theorem agrees (x) : D.j (s.j (Z.emb x)) = ((W₀.tower R).tower V').emb x := by
  rw [e.right,e.commutes,W₀.tower_emb,(W₀.tower R).tower_emb]

omit [NumberField L] [NumberField M] [NumberField A] [NumberField K] [NumberField N]
  [Algebra M K] [IsScalarTower M N K] in
include e in
theorem base : CMStep D.j (D.conjugate c) (W₀.tower R) V' X := by
  refine ⟨e.quadratic,e.nonreal.over,fun _ _ h ↦ Subtype.ext h,?_,?_⟩
  · intro g
    rw [e.fixed,D.conj]
  rintro _ ⟨x,rfl⟩
  exact ⟨_,e.agrees x⟩

end FinalView

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.PrescribedCMPrimes
section





/-! # Choosing a level, a finite Galois extension and all old primes before base change -/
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

structure Prescriptions (s : AuxiliaryCM Y N) (I : FieldView M N) (Q : FieldView L N)
    (W₀ : FieldView F L) (C : s.Control) where
  first : s.PriorCM I Q W₀
  d : Set ℕ
  D₀ : OpenNormalSubgroup (GK L)
  deep : letI := matrixOrder (Rows (D.JAny × Fin n) O)
         Controls W₀ Q Y.prior.N s.r C.n D₀
  support : letI := matrixOrder (Rows (D.JAny × Fin n) O)
            CutAt.Prepared D₀ Y.prior.bad s.r d
  B : AlgebraicField L
  finite : FiniteDimensional L B
  normal : IsGalois L B
  retained : letI := matrixOrder (Rows (D.JAny × Fin n) O)
             ∀ (A K : Type u) [Field A] [NumberField A] [Field K] [Algebra L A] [Algebra A K]
              [Algebra M K] [Algebra N K] [IsScalarTower M N K]
              (Z : FieldView N K) (R : FieldView L A) (T : FieldView A K) {x : GK A} {φ : L →+* ℂ},
              (∀ g, Q.emb (Z.emb g) = R.emb (T.emb g)) → Module.finrank A K = 2 →
              RealLift φ (R.emb x) → R.subfield.fieldRange ⊓ B = ⊥ →
              Z.subfield.fieldRange ⊓ C.avoid = ⊥ ∧ (I.tower Z).subfield.fieldRange ⊓ Y.prior.avoid = ⊥

theorem PriorCM.prescribe (a : s.PriorCM I Q W₀) (C : s.Control)
    (hf : letI := matrixOrder (Rows (D.JAny × Fin n) O)
          FiniteRamification s.r) : Nonempty (s.Prescriptions I Q W₀ C) := by
  letI := matrixOrder (Rows (D.JAny × Fin n) O)
  obtain ⟨B,hf',hn,hg⟩ := a.reserve C
  obtain ⟨D₀,hd⟩ := exists_controls W₀ Q Y.prior.N (s.steinberg.reductions C.n)
  obtain ⟨d,hs⟩ := CutAt.prepare D₀ Y.prior.places.finite hf
  exact ⟨⟨a,d,D₀,hd,hs,B,hf',hn,hg⟩⟩

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.CompatibleTower
section


/-! # The two prescribed intersections imply compatibility with the original field -/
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

variable {A K : Type u} [Field A] [NumberField A] [Field K] [NumberField K]
    [Algebra L A] [Algebra F A] [IsScalarTower F L A] [Algebra A K] [Algebra F K]
    [IsScalarTower F A K] [Algebra M K] [Algebra N K] [IsScalarTower M N K]
    {R : FieldView L A} {V' : FieldView A K} {Z : FieldView N K}
    {S : Set (Place A)} {T : Type u} {X : Catalogue S T}

namespace FinalView
variable (e : s.FinalView I Q W₀ R V' Z X)
set_option synthInstance.maxHeartbeats 520000

def compatible (h : (I.tower Z).subfield.fieldRange ⊓ Y.prior.avoid = ⊥)
    (a : LocalChoice (W₀.tower R) e.base.sign Y.prior.N Y.prior.bad S) :
    Compatible Y e.base where
  priorView := I.tower Z
  disjoint := h
  tower y := by rw [← I.tower_emb,← e.left,e.agrees]
  localChoice := a
  four h₂ := by
    obtain ⟨z,hz⟩ := e.four h₂
    exact ⟨_,hz.map_of_injective (algebraMap M K).injective⟩

end FinalView

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.SelectedCMField
section




/-! # Specialization to the prescribed real extension and its CM compositum -/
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

variable {A K : Type u} [Field A] [NumberField A] [Field K] [NumberField K]
    [Algebra L A] [Algebra F A] [IsScalarTower F L A] [Algebra A K] [Algebra F K]
    [IsScalarTower F A K] [Algebra M K] [Algebra N K] [IsScalarTower M N K]
    {R : FieldView L A} {V' : FieldView A K} {Z : FieldView N K}
    {S : Set (Place A)} {T : Type u} {X : Catalogue S T}

open CutAt RationalSet
variable {C : s.Control} {a : s.Prescriptions I Q W₀ C}
set_option synthInstance.maxHeartbeats 520000

structure Selected (a : s.Prescriptions I Q W₀ C) (R : FieldView L A) (V' : FieldView A K)
    (Z : FieldView N K) (X : Catalogue (atField A a.d) T) : Prop extends s.FinalView I Q W₀ R V' Z X where
  free : R.subfield.fieldRange ⊓ a.B = ⊥
  small : LocallySplit R a.D₀ a.d

omit [NumberField M] [NumberField L] [NumberField N] [NumberField K] [Algebra M K]
    [IsScalarTower M N K] [Algebra F K] [IsScalarTower F A K] in
theorem Prescriptions.select (a : s.Prescriptions I Q W₀ C) {φ : F →+* ℂ}
    (hc : RealLift φ c) (ht : ∀ (ψ : A →+* ℂ) (x : A), star (ψ x) = ψ x)
    (ha : R.subfield.fieldRange ⊓ a.B = ⊥) (hb : LocallySplit R a.D₀ a.d)
    (hq : Module.finrank A K = 2) (htower : ∀ x, Q.emb (Z.emb x) = R.emb (V'.emb x)) :
    ∃ X : Catalogue (atField A a.d) (atField A a.d), Selected a R V' Z X := by
  obtain ⟨X,hX⟩ := (W₀.tower R).preferred hc ht (atField A a.d)
  exact ⟨X,⟨⟨a.first,htower,hq,hX⟩,ha,hb⟩⟩

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.SelectedAvoidance
section


/-! # Simultaneous disjointness and the local conditions for the fixed source -/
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

omit [NumberField M] [NumberField L] [NumberField N] [NumberField K]
    [Algebra F K] [IsScalarTower F A K] in
include e in
theorem disjoint : letI := matrixOrder (Rows (D.JAny × Fin n) O)
    Z.subfield.fieldRange ⊓ C.avoid = ⊥ ∧
      (I.tower Z).subfield.fieldRange ⊓ Y.prior.avoid = ⊥ := by
  letI := matrixOrder (Rows (D.JAny × Fin n) O)
  exact a.retained A K Z R V' e.commutes e.quadratic
    (R.descends_real (X₁.real.lift X₁.real.arch)) e.free

def prior : Compatible Y e.base := by
  letI := matrixOrder (Rows (D.JAny × Fin n) O)
  refine e.compatible e.disjoint.2 ?_
  exact local_conditions a.deep a.support e.small e.quadratic e.commutes
    (Q.real_control R e.degree e.nonreal (R.descends_real (X₁.real.lift X₁.real.arch)))

end Selected

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.FinalCMPlaces
section


/-! # The final local requirements with a predetermined field of avoidance -/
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
    {A : Type u} [Field A] [NumberField A] [Algebra F A] {W : FieldView F A}
    {S : Set (Place A)} {T : Type u} {X : Catalogue S T}
    {K : Type u} [Field K] [NumberField K] [Algebra A K] [Algebra F K]
    [IsScalarTower F A K] [Algebra M K] {V' : FieldView A K}
    (B : CMStep D.j (D.conjugate c) W V' X)

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
open SectionTen Flags
variable {N : Type u} [Field N] [NumberField N] [Algebra N K] {Z : FieldView N K}
    [Fintype T] {Y B} {H : Primes.Ground X p (result Y B)}
set_option synthInstance.maxHeartbeats 300000
namespace AuxiliaryCM
variable {s : AuxiliaryCM Y N} {C : s.Control} {b : ℕ}

structure Places (s : AuxiliaryCM Y N) (C : s.Control) (b : ℕ)
    (H : Primes.Ground X p (result Y B)) (Z : FieldView N K) where
  agrees : ∀ x, D.j (s.j (Z.emb x)) = (W.tower V').emb x
  disjoint : letI := matrixOrder (Rows (D.JAny × Fin n) O)
             Z.subfield.fieldRange ⊓ C.avoid = ⊥
  close : letI := matrixOrder (Rows (D.JAny × Fin n) O)
          ∀ (i : T) (x : X.oldGroup i) j k,
            ((atPositive H ((Y.positive_field B).restrict Z s.r) i x).val - 1) j k ∈
              maximalIdeal s.R.D ^ C.n
  good : CMUnramified S ((Y.positive_field B).restrict Z s.r)
  space : FullSpace X p b (Rows (D.JAny × Fin n) O) s.R.D
  positions : Positioned space
  degrees : DegreeArrangement space
  S₀ : space.Directions
  bases : space.Frames s.R.D
  flags : CMFlags H space ((Y.positive_field B).restrict Z s.r) bases

variable (v : s.Places C b H Z)

omit [NumberField M] [NumberField K] [Algebra M K] [NumberField N] in
include v in
theorem Places.embed : SourceEmbedding B Z s.j s.σ :=
  ⟨s.faithful,s.action,v.agrees⟩

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.SelectedRamification
section



/-! # The actual CM representation on the local decomposition and inertia groups -/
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

omit [NumberField M] [NumberField N] [NumberField L] [NumberField K]
    [Algebra M K] [IsScalarTower M N K] in
theorem close (H : Primes.Ground X₁ p (result Y e.base)) :
    letI := matrixOrder (Rows (D.JAny × Fin n) O)
    ∀ (i : T) (x : X₁.oldGroup i) j k,
      ((atPositive H ((Y.positive_field e.base).restrict Z s.r) i x).val - 1) j k ∈
        maximalIdeal s.R.D ^ C.n := by
  letI := matrixOrder (Rows (D.JAny × Fin n) O)
  intro i x j k
  let g := (Y.positive_field e.base).atCM.symm (positivePlaces H i x)
  refine CutAt.close a.deep e.commutes g ?_ j k
  have he : V'.emb g = x.val := (Y.positive_field e.base).inverse _
  rw [he]
  exact e.small _ (X₁.primes i).property _ (X₁.above i) _ x.property

omit [NumberField M] [NumberField L] [Algebra M K] [IsScalarTower M N K] in
theorem good : CMUnramified (atField A a.d) ((Y.positive_field e.base).restrict Z s.r) := by
  letI := matrixOrder (Rows (D.JAny × Fin n) O)
  intro v hv l hl g hg
  refine CutAt.good a.support V' Z v hv l hl ((Y.positive_field e.base).atCM.symm g) ?_
  rw [(Y.positive_field e.base).inverse]
  exact hg

end Selected

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.OriginTransfer
section


/-! # The exact characteristic-zero point after both field choices -/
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
    {A : Type u} [Field A] [NumberField A] [Algebra F A] {W : FieldView F A}
    {S : Set (Place A)} {T : Type u} {X : Catalogue S T}
    {K : Type u} [Field K] [NumberField K] [Algebra A K] [Algebra F K]
    [IsScalarTower F A K] [Algebra M K] {V' : FieldView A K}
    (B : CMStep D.j (D.conjugate c) W V' X)

open Primes.Catalogue Primes.Catalogue.FullSpace Primes.Marking Ordinary
open SectionTen Flags
variable {N : Type u} [Field N] [NumberField N] [Algebra N K] {Z : FieldView N K}
    [Fintype T] {Y B} {H : Primes.Ground X p (result Y B)}
set_option synthInstance.maxHeartbeats 300000
namespace AuxiliaryCM
variable {s : AuxiliaryCM Y N} {C : s.Control} {b : ℕ}

def Places.choice (v : s.Places C b H Z) (h : CharacterBounds N p b) :
    CMChoice H (Y.positive_field B) Z where
  O := s.R
  f := s.f
  large := s.large
  b := b
  X := v.space
  positions := v.positions
  degrees := v.degrees
  S₀ := v.S₀
  W := s.r
  J := s.q
  before := ⟨s.steinberg,h,C,v.disjoint,v.close⟩
  pairing := v.embed.compatible Y s.match_at_origin
  exact := v.embed.reduction Y s.match_at_origin
  good := v.good
  B := v.bases
  flags := v.flags

omit [NumberField M] in
theorem Places.complete {E : Arithmetic.{u}} (v : s.Places C b H Z)
    (h : CharacterBounds N p b) (L : Compatible Y B) (a : (v.choice h).level.Forms E) :
    Constructed E Y := by
  refine Constructed.over B L Z ?_
  intro H'
  exact ⟨v.choice h,a⟩

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end
