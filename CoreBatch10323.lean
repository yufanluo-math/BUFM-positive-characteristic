import CoreBatch10321
import CoreBatch00755
import CoreBatch10259
import CoreBatch10250
import Positive.SelectedDescent
import CoreBatch10275
import CoreBatch10257
import CoreBatch10242
import CoreBatch00743
import CoreBatch10261


-- Positive.RecoverCentered
section




/-! # Recovering the self-dual representation and its local comparison before descent -/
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

open SinglePlace Dwork.Correction
variable {A₀ : Spectra.{u}} {φ : F →+* ℂ}

structure Centered (A₀ : Spectra.{u}) (b : PotentialCMData s I Q W₀) where
  ξ : GK N →* s.R.Dˣ
  central : Centering b.ring s.σ (Fintype.card (Rows (D.JAny × Fin n) O)) (seedFactor s.f η s.j) ξ
  auto : letI := matrixOrder (Rows (D.JAny × Fin n) O)
         A₀.selfDual.models.realizes Q b.ring (twist s.r ξ⁻¹)
  E₁ : Type u
  [field : Field E₁]
  j : FractionRing s.R.D →+* E₁
  localAt : ∀ v : atPrime N p, ∀ w, Above w v.val →
    Nonempty (SteinbergInput j b.ring (twist s.r ξ⁻¹) w 1)

attribute [instance] Centered.field

omit [NumberField M] in
theorem PotentialCMData.centered (b : PotentialCMData s I Q W₀) (hn : 2 ≤ n)
    (hc : RealLift φ c) (ha : Correspondence A₀)
    (h : letI := matrixOrder (Rows (D.JAny × Fin n) O)
         A₀.polarized.models.related Q b.ring s.σ (seedFactor s.f η s.j) s.r s.q) :
    Nonempty (Centered A₀ b) := by
  letI := matrixOrder (Rows (D.JAny × Fin n) O)
  obtain ⟨w,ξ,hw,hd,hf,hq⟩ := h
  obtain ⟨x,ψ,hx,he⟩ := W₀.choose_lift hc b.real
  have ht (g : GK N) : Q.emb (s.σ g) * x = x * Q.emb g := by
    apply W₀.injective
    rw [map_mul,map_mul,he,← b.first.right,s.action,← b.first.right]
    change c * D.j (s.j g) * c⁻¹ * c = _
    rw [inv_mul_cancel_right]
  have h₁ := ha.twist Q b.ring w _ hw hf
  have h₂ := ha.descent Q b.ring _ s.σ x ψ s.q b.real b.first.nonreal b.first.degree
    hx ht h₁ hq
  have hn' : 2 ≤ Fintype.card (Rows (D.JAny × Fin n) O) :=
    le_trans (by omega) (D.lowerAny O)
  obtain ⟨E₁,_,j,hj⟩ := ha.comparison Q b.ring _ hn' h₂
  exact ⟨ξ,hd,h₂,E₁,j,hj⟩

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.FirstInertia
section



/-! # Inertia at a split place and the original multiplier -/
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

open SectionTen Flags Requirements OrderedFlag
variable [Fintype T] {b l : ℕ} (E : Arithmetic.{u})
    (H : Primes.Ground X₁ p (result Y e.base))

open AtCoefficient Completions
variable {κ : ℤ_[p] →+* s.R.D} {H₀ : OpenNormalSubgroup (GK N)}
    {U₀ : OpenNormalSubgroup (GK L)}


set_option maxHeartbeats 7500000
variable (i : overPrime X₁ p)

def firstLocal : X₁.oldGroup i →* GK N :=
  Z.emb.comp ((Y.positive_field e.base).atCM.symm.toMonoidHom.comp (positivePlaces H i))

def firstInertia : inertia (X₁.w i) →* GK N := (e.firstLocal H i).comp (incl _)

omit [NumberField M] [NumberField L] [NumberField N] [NumberField K]
    [Algebra M K] [IsScalarTower M N K] in
theorem trivial_at_old (x : X₁.oldGroup i) :
    seedFactor s.f η s.j (e.firstLocal H i x) = 1 := by
  have a' : SourceEmbedding e.base Z s.j s.σ := ⟨s.faithful,s.action,e.agrees⟩
  let y := (Y.positive_field e.base).atCM.symm (positivePlaces H i x)
  have he : V'.emb y = x.val := (Y.positive_field e.base).inverse _
  apply tameCharacter.trivial
  apply Units.ext
  change residue _ (η (s.j (Z.emb y))).val = _
  rw [← a'.common_at Y,he]
  change (Y.common e.base (result Y e.base x.val).tag).val = _
  rw [H.old i x,Point.tag_one,map_one]

omit [NumberField M] [NumberField L] [Algebra M K] [IsScalarTower M N K] in
theorem weight_at_old (z : inertia (X₁.w i)) :
    weight κ (e.firstInertia H i z) = inverseWeight κ (X₁.w i) z := by
  let y := (Y.positive_field e.base).atCM.symm (positivePlaces H i (incl _ z))
  have he : V'.emb y = z.val := (Y.positive_field e.base).inverse _
  change Units.map _ (epsilon N p (Z.emb y))⁻¹ = _
  rw [Z.cyclotomic,← V'.cyclotomic,he]
  rfl

omit [NumberField M] [NumberField L] [Algebra M K] [IsScalarTower M N K] in
theorem first_above :
    ∃ v : atPrime N p, ∃ w₀, Above w₀ v.val ∧
      ∀ z, InertiaAt w₀ (e.firstInertia H i z) := by
  obtain ⟨y,hy⟩ := V'.transfer_above (X₁.above i)
  have hp : Reduction.below N y ∈ atPrime N p := by
    apply (FieldView.residue_below (F := N) y p).mpr
    apply (FieldView.residue_below (F := A) y p).mp
    rw [V'.below_eq (X₁.above i) hy]
    exact is_over_prime i
  refine ⟨⟨_,hp⟩,_,Z.above_below hy,?_⟩
  intro z
  let g := (Y.positive_field e.base).atCM.symm (positivePlaces H i (incl _ z))
  have he : V'.emb g = z.val := (Y.positive_field e.base).inverse _
  change InertiaAt _ (Z.emb g)
  exact Z.inert_down (V'.inert.mp (by rw [he]; exact z.property))


end Selected

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.SelectedCuspidal
section




/-! # A conjugate self-dual cuspidal representation over the actual final CM field -/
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

open SectionTen Flags Requirements OrderedFlag
variable [Fintype T] {b l : ℕ} (E : Arithmetic.{u})
    (H : Primes.Ground X₁ p (result Y e.base))

namespace LocalData
variable {e H} (w : e.LocalData H b l)


open DescentPrime CyclicTower SinglePlace
variable {A₀ : Spectra.{u}} {b₁ : PotentialCMData s I Q W₀}
    {j : ℕ} {U₀ : OpenNormalSubgroup (GK L)}

omit [NumberField M] [Algebra M K] [IsScalarTower M N K] in
include w E in
theorem cuspidal (ac : A₀.primeChange) (r : Centered A₀ b₁)
    (ho : Completions.Outcome a.B U₀ a.d p a.threshold
      (Requirements.copies (D.JAny × Fin n) O) j b l R) :
    letI := matrixOrder (Rows (D.JAny × Fin n) O)
    ∃ u : Auxiliary (result Y e.base) (atField A a.d) p,
      Admissible V' (atField A a.d) u.ℓ ∧
      A₀.selfDual.models.realizes V' b₁.ring
        ((Dwork.Correction.twist s.r r.ξ⁻¹).comp Z.emb) := by
  letI := matrixOrder (Rows (D.JAny × Fin n) O)
  haveI : Nonempty (Rows (D.JAny × Fin n) O) :=
    Fintype.card_pos_iff.mp (lt_of_lt_of_le (by have := U.pos; omega) (D.lowerAny O))
  obtain ⟨u,hu⟩ := w.admissible E
  exact ⟨u,hu,soluble_change E ac s.steinberg
    ⟨b₁.real,b₁.first.nonreal,b₁.first.degree⟩ ⟨hu.real,hu.complex,hu.degree⟩
    ho.steps e.commutes r.auto⟩

end LocalData

end Selected

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.FirstShift
section


/-! # The same centering character at every prime above p -/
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

open SectionTen Flags Requirements OrderedFlag
variable [Fintype T] {b l : ℕ} (E : Arithmetic.{u})
    (H : Primes.Ground X₁ p (result Y e.base))

open AtCoefficient Completions
variable {κ : ℤ_[p] →+* s.R.D} {H₀ : OpenNormalSubgroup (GK N)}
    {U₀ : OpenNormalSubgroup (GK L)}


set_option maxHeartbeats 7500000
variable (i : overPrime X₁ p)

open SinglePlace
variable {A₀ : Spectra.{u}} {b₁ : PotentialCMData s I Q W₀} (B₀ : Centered A₀ b₁)

omit [NumberField M] [Algebra M K] [IsScalarTower M N K] in
theorem inherited_shift : Shift b₁.ring (X₁.w i)
    (fun z ↦ B₀.ξ (e.firstInertia H i z)) := by
  by_cases hp : p = 2
  · obtain ⟨m,_,he⟩ := B₀.central.dyadic hp
    refine Or.inl ⟨-(m:ℤ),fun z ↦ ?_⟩
    rw [he,← e.weight_at_old H i z]
    rfl
  refine Or.inr ⟨hp,fun z ↦ B₀.central.odd hp _,1-(Fintype.card (Rows (D.JAny × Fin n) O):ℤ),?_⟩
  intro z
  rw [B₀.central.square,← e.weight_at_old H i z]
  have hu : seedFactor s.f η s.j (e.firstInertia H i z) = 1 :=
    e.trivial_at_old H i (incl _ z)
  rw [hu,one_div,← neg_sub (Fintype.card (Rows (D.JAny × Fin n) O):ℤ) 1,zpow_neg]
  rfl


end Selected

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.CalibratedFrames
section




/-! # Identifying the twists on all the local flags -/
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

open SectionTen Flags Requirements OrderedFlag
variable [Fintype T] {b l : ℕ} (E : Arithmetic.{u})
    (H : Primes.Ground X₁ p (result Y e.base))

namespace LocalData
variable {e H} (w : e.LocalData H b l)

open AtCoefficient Completions
variable {κ : ℤ_[p] →+* s.R.D}


set_option maxHeartbeats 8500000
open SinglePlace
variable {A₀ : Spectra.{u}} {b₁ : PotentialCMData s I Q W₀} (B₀ : Centered A₀ b₁)

def Calibrated (f : w.FramesAt b₁.ring) : Prop :=
  ∀ (i : overPrime X₁ p) z, (f i).c z = B₀.ξ (e.firstInertia H i z)

omit [NumberField M] [Algebra M K] [IsScalarTower M N K] in
theorem calibrated (hn : 2 ≤ n) (hf : SinglePrime.FullInertia F p)
    (f : w.FramesAt b₁.ring) : w.Calibrated B₀ f := by
  have hn' : 0 < Fintype.card (Rows (D.JAny × Fin n) O) :=
    lt_of_lt_of_le (by omega) (D.lowerAny O)
  letI : Nonempty (Rows (D.JAny × Fin n) O) := Fintype.card_pos_iff.mp hn'
  intro i
  obtain ⟨v,w₀,hw₀,hi⟩ := e.first_above H i
  obtain ⟨hh⟩ := B₀.localAt v w₀ hw₀
  exact (f i).toFrame.compare_periods (φ := e.firstInertia H i) hh hi (fun _ ↦ rfl)
    (e.weight_at_old H i) (e.inherited_shift H i B₀)
    (unit_weight (w.site.place i) _)
    (unbounded (W₀.tower R) hf (Coefficient.injective b₁.ring)
      (is_over_prime i) (X₁.above i))


omit [NumberField M] in
theorem central_evaluation {f : w.FramesAt b₁.ring} (h : w.Calibrated B₀ f)
    (hc : CharacterBounds N p b) (i : overPrime X₁ p)
    (j : Fin (Fintype.card (Rows (D.JAny × Fin n) O))) (k : Fin (w.site.place i).A.D) :
    (w.atSystem E f hc).θ ⟨i,j,k⟩ =
      B₀.ξ (e.firstInertia H i ((f i).u k)) * inverseWeight b₁.ring (X₁.w i) ((f i).u k) ^ j.val := by
  rw [w.evaluated E f hc,h i]

end LocalData

end Selected

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.CentralPacketWeights
section



/-! # The scalar on a free unit from the central twist of the first automorphic representation -/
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

open SectionTen Flags Requirements OrderedFlag
variable [Fintype T] {b l : ℕ} (E : Arithmetic.{u})
    (H : Primes.Ground X₁ p (result Y e.base))

namespace LocalData
variable {e H} (w : e.LocalData H b l)

open AtCoefficient Completions
variable {κ : ℤ_[p] →+* s.R.D}


set_option maxHeartbeats 8500000
open SinglePlace
variable {A₀ : Spectra.{u}} {b₁ : PotentialCMData s I Q W₀} (B₀ : Centered A₀ b₁)

def central_weights (f : w.FramesAt b₁.ring) (hc : CharacterBounds N p b) :
    (w.atSystem E f hc).X.WeightIndex → (w.atSystem E f hc).O.Dˣ :=
  fun t ↦ B₀.ξ (e.firstInertia H t.1 ((f t.1).u t.2.2)) *
    inverseWeight b₁.ring (X₁.w t.1) ((f t.1).u t.2.2) ^ t.2.1.val

def packets (f : w.FramesAt b₁.ring) (hc : CharacterBounds N p b) : Prop :=
  (w.atSystem E f hc).AtWeights E (w.central_weights E B₀ f hc)

omit [NumberField M] in
theorem markings {f : w.FramesAt b₁.ring} (h : w.Calibrated B₀ f)
    (hc : CharacterBounds N p b) (ha : w.packets E B₀ f hc) :
    (w.atSystem E f hc).AllMarkings E := by
  apply FieldLevel.AtWeights.markings _ ha
  funext t
  exact w.central_evaluation E B₀ h hc t.1 t.2.1 t.2.2

end LocalData

end Selected

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.ActualScalars
section




/-! # The two scalar systems on actual decomposition and inertia groups -/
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

open SectionTen Flags Requirements OrderedFlag
variable [Fintype T] {b l : ℕ} (E : Arithmetic.{u})
    (H : Primes.Ground X₁ p (result Y e.base))

namespace LocalData
variable {e H} (w : e.LocalData H b l)

open AtCoefficient Completions
variable {κ : ℤ_[p] →+* s.R.D}


set_option maxHeartbeats 1500000
open SinglePlace
variable {A₀ : Spectra.{u}} {b₁ : PotentialCMData s I Q W₀} (B₀ : Centered A₀ b₁)

open Primes.Marking.Ambient.Projection
variable (f : w.FramesAt b₁.ring) (hc : CharacterBounds N p b)
    (i : overPrime X₁ p) (a₁ : Abelian (X₁.w i) p)

def local_scalars (he : ∀ x ∈ decomp (X₁.w i), PadicInt.toZModPow 2 (Primes.cyclotomic A p x) = 1)
    (a₁ : Abelian (X₁.w i) p) :
    UnitScalars (w.atSystem E f hc).S₀ (w.central_weights E B₀ f hc) i where
  A := a₁
  u := (f i).u
  lift := (f i).lift
  ξ := fun x ↦ B₀.ξ (e.firstLocal H i x)
  ε := inverseWeight b₁.ring (X₁.w i)
  cycl := fun t ↦ (a₁.root_center (e.inherited_shift H i B₀) he t).1
  fixed := fun t ↦ (a₁.root_center (e.inherited_shift H i B₀) he t).2
  values := fun _ _ ↦ rfl

variable {U₀ : OpenNormalSubgroup (GK L)} {j t : ℕ}

def all_scalars (L₀ : LocalLaws.{u}) (h : Specification R U₀ a.d p t j b l) :
    ∀ i : (w.atSystem E f hc).X.t,
      UnitScalars (w.atSystem E f hc).S₀ (w.central_weights E B₀ f hc) i := by
  intro i
  let i₀ : overPrime X₁ p := i
  have ha := (L₀ A p _ _ (X₁.above i₀) (is_over_prime i₀)
    (h.mu _ (X₁.primes i₀).property (X₁.above i₀) (k := 2) (by decide) le_rfl)).2
  exact w.local_scalars E B₀ f hc i₀
    (h.roots _ (X₁.primes i₀).property _ (X₁.above i₀)) ha.some

end LocalData

end Selected

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.CenteredLevels
section


/-! # The level problem for a centered cuspidal representation -/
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

open SinglePlace Dwork.Correction
variable {A₀ : Spectra.{u}} {φ : F →+* ℂ}

set_option maxHeartbeats 8000000

def Centered.AtLevels {b₁ : PotentialCMData s I Q W₀} (r : Centered A₀ b₁)
    (E : Arithmetic.{u}) (a : s.Prescriptions I Q W₀ C)
    (H₀ : OpenNormalSubgroup (GK N)) : Prop :=
  ∀ (A : Type u) [Field A] [NumberField A] [Algebra L A]
    [Algebra F A] [IsScalarTower F L A] (R : FieldView L A)
    (K : Type u) [Field K] [NumberField K] [Algebra A K] [Algebra F K]
    [IsScalarTower F A K] [Algebra M K] [Algebra N K] [IsScalarTower M N K]
    (V' : FieldView A K) (Z : FieldView N K) {T : Type u} [Fintype T]
    (X : Catalogue (atField A a.d) T) (e : Selected a R V' Z X)
    {b j : ℕ} {U₀ : OpenNormalSubgroup (GK L)},
    (∀ x, Q.emb x ∈ U₀.toSubgroup → x ∈ H₀.toSubgroup) →
    Outcome a.B U₀ a.d p a.threshold (Requirements.copies (D.JAny × Fin n) O) j b b₁.l R →
    BUFM.Control.sizeBound p j (Fintype.card (Rows (D.JAny × Fin n) O)) ≤ b →
    ∀ (hc : CharacterBounds N p b) (H : Primes.Ground X p (result Y e.base))
      (w : e.LocalData H b b₁.l) (f : w.FramesAt b₁.ring),
      w.Calibrated r f → (w.atSystem E f hc).AllMarkings E

def Centered.Levels {b₁ : PotentialCMData s I Q W₀}
    (r : Centered A₀ b₁) (E : Arithmetic.{u}) : Prop :=
  ∀ (C : s.Control) (a : s.Prescriptions I Q W₀ C) (H : OpenNormalSubgroup (GK N)),
    ∃ V : OpenNormalSubgroup (GK N), V.toSubgroup ≤ H.toSubgroup ∧ r.AtLevels E a V

omit [NumberField M] in
theorem Centered.supplies {b₁ : PotentialCMData s I Q W₀} (r : Centered A₀ b₁)
    (hn : 2 ≤ n) (hf : SinglePrime.FullInertia F p) (h : r.Levels E) :
    SuppliesLevels E b₁ := by
  intro C a H
  obtain ⟨V,hV,hr⟩ := h C a H
  refine ⟨V,hV,?_⟩
  intro A _ _ _ _ _ R K _ _ _ _ _ _ _ _ V' Z T _ X e b j U₀ hu hd hs hc H₁ w f
  exact hr A R K V' Z X e hu hd hs hc H₁ w f (w.calibrated r hn hf f)

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.CenteredObligation
section



/-! # Reduction to the weight zero conjugate self-dual source -/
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

open SinglePlace Dwork.Correction
variable {A₀ : Spectra.{u}} {φ : F →+* ℂ}

variable (A₀ : Spectra.{u}) (E₀ : Arithmetic.{u})
def CenteredObligation (Y : D.LaunchAny P J c η O) : Prop :=
  ∀ {L N : Type u} [Field L] [Field N] [NumberField L] [NumberField N]
    [Algebra F L] [Algebra L N] [Algebra M N] {s : AuxiliaryCM Y N}
    {I : FieldView M N} {Q : FieldView L N} {W₀ : FieldView F L}
    (b : PotentialCMData s I Q W₀)
    (r : Centered A₀ b), r.Levels E₀

omit [NumberField M] in
theorem centered_obligation (hn : 2 ≤ n) (hc : RealLift φ c)
    (hf : SinglePrime.FullInertia F p) (h : Correspondence A₀)
    (G : CenteredObligation A₀ E₀ Y) : LevelObligation A₀.polarized.models E₀ Y := by
  intro L N _ _ _ _ _ _ _ s I Q W₀ b h₀
  obtain ⟨r⟩ := b.centered hn hc h h₀
  exact r.supplies E₀ hn hf (G b r)

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.CenteredPackets
section



/-! # Central weights and the spectra on the selected fields -/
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

open SinglePlace Dwork.Correction
variable {A₀ : Spectra.{u}} {φ : F →+* ℂ}

set_option maxHeartbeats 8000000

def Centered.AtPackets {b₁ : PotentialCMData s I Q W₀} (r : Centered A₀ b₁)
    (E : Arithmetic.{u}) (a : s.Prescriptions I Q W₀ C)
    (H₀ : OpenNormalSubgroup (GK N)) : Prop :=
  ∀ (A : Type u) [Field A] [NumberField A] [Algebra L A]
    [Algebra F A] [IsScalarTower F L A] (R : FieldView L A)
    (K : Type u) [Field K] [NumberField K] [Algebra A K] [Algebra F K]
    [IsScalarTower F A K] [Algebra M K] [Algebra N K] [IsScalarTower M N K]
    (V' : FieldView A K) (Z : FieldView N K) {T : Type u} [Fintype T]
    (X : Catalogue (atField A a.d) T) (e : Selected a R V' Z X)
    {b j : ℕ} {U₀ : OpenNormalSubgroup (GK L)},
    (∀ x, Q.emb x ∈ U₀.toSubgroup → x ∈ H₀.toSubgroup) →
    Outcome a.B U₀ a.d p a.threshold (Requirements.copies (D.JAny × Fin n) O) j b b₁.l R →
    BUFM.Control.sizeBound p j (Fintype.card (Rows (D.JAny × Fin n) O)) ≤ b →
    ∀ (hc : CharacterBounds N p b) (H : Primes.Ground X p (result Y e.base))
      (w : e.LocalData H b b₁.l) (f : w.FramesAt b₁.ring),
      w.packets E r f hc

def Centered.Packets {b₁ : PotentialCMData s I Q W₀}
    (r : Centered A₀ b₁) (E : Arithmetic.{u}) : Prop :=
  ∀ (C : s.Control) (a : s.Prescriptions I Q W₀ C) (H : OpenNormalSubgroup (GK N)),
    ∃ V : OpenNormalSubgroup (GK N), V.toSubgroup ≤ H.toSubgroup ∧ r.AtPackets E a V


omit [NumberField M] in
theorem Centered.Packets.levels {b₁ : PotentialCMData s I Q W₀} {r : Centered A₀ b₁}
    (h : r.Packets E) : r.Levels E := by
  intro C a H
  obtain ⟨V,hV,hp⟩ := h C a H
  refine ⟨V,hV,?_⟩
  intro A _ _ _ _ _ R K _ _ _ _ _ _ _ _ V' Z T _ X e b j U₀ hu hd hs hc H₁ w f hf
  exact w.markings E r hf hc (hp A R K V' Z X e hu hd hs hc H₁ w f)

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.CompareInertiaAt
section



/-! # The two local presentations on every selected arithmetic level -/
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

open SectionTen Flags Requirements OrderedFlag
variable [Fintype T] {b l : ℕ} (E : Arithmetic.{u})
    (H : Primes.Ground X₁ p (result Y e.base))

namespace LocalData
variable {e H} (w : e.LocalData H b l)

open AtCoefficient Completions
variable {κ : ℤ_[p] →+* s.R.D}


set_option maxHeartbeats 1500000
open SinglePlace
variable {A₀ : Spectra.{u}} {b₁ : PotentialCMData s I Q W₀} (B₀ : Centered A₀ b₁)

open Primes.Marking.Ambient.Projection
variable (f : w.FramesAt b₁.ring) (hc : CharacterBounds N p b)
    (i : overPrime X₁ p) (a₁ : Abelian (X₁.w i) p)


variable {U₀ : OpenNormalSubgroup (GK L)} {j t : ℕ}

omit [NumberField M] [NumberField L] in
theorem compared (L₀ : LocalLaws.{u}) (h : Specification R U₀ a.d p t j b l) :
    ∀ k, UnitScalars.Compared (w.atSystem E f hc).X k := by
  intro k
  let i₀ : overPrime X₁ p := k
  obtain ⟨m⟩ := (L₀ A p _ _ (X₁.above i₀) (is_over_prime i₀)
    (h.mu _ (X₁.primes i₀).property (X₁.above i₀) (k := 2) (by decide) le_rfl)).1
  let d := w.site.place i₀
  refine ⟨d.tor,m.model,⟨m.units⟩,?_,d.identified.torsion,m.maps⟩
  intro y hy
  obtain ⟨x,hx,he⟩ := d.identified.lift y hy
  exact ⟨⟨x.val,hx⟩,he⟩


end LocalData

end Selected

end AuxiliaryCM

end BUFM.Reduction.InductionDomain.LaunchAny

end
end
