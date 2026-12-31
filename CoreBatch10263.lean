import CoreBatch00757
import CoreBatch10250
import CoreBatch10255
import CoreBatch00737
import CoreBatch00743


-- Positive.PrescribingTheRatioAndTheOldDepthInTheSelectedCMExtension
section





/-! # Choosing the real tower and the CM field with all lower bounds fixed in advance -/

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

open CutAt RationalSet Completions
variable {C : s.Control}
set_option synthInstance.maxHeartbeats 520000
omit [NumberField M] in
theorem Prescriptions.quantified (a : s.Prescriptions I Q W₀ C)
    (E : Arithmetic.{u}) (Z₀ : SolubleLaws.{u}) (hr : RealBase L)
    {φ : F →+* ℂ} (hc : RealLift φ c) (H₀ : OpenNormalSubgroup (GK N))
    (k t b₀ h m : ℕ) (hm : 2 ≤ m) :
    ∃ (U₀ : OpenNormalSubgroup (GK L)) (A : Type u) (_ : Field A)
      (_ : NumberField A) (_ : Algebra L A) (R : FieldView L A) (j b : ℕ),
      (∀ x, Q.emb x ∈ U₀.toSubgroup → x ∈ H₀.toSubgroup) ∧ b₀ ≤ b ∧
      Outcome a.B U₀ a.d p (max t ((active a.finitely).card * k)) (2^m) j b h R ∧
      4 ∣ Module.finrank ℚ A ∧ k * Nat.card (atField A a.d) ≤ Module.finrank ℚ A ∧
      (∀ v : Place A, Primes.below v = p →
        t ≤ Sites.degree v ∧
        Nat.card (Matrix (Rows (D.JAny × Fin n) O) (Rows (D.JAny × Fin n) O)
          (PlaceRing.O v ⧸ Control.modulus p (PlaceRing.O v)^2)) ≤ b) ∧
      (∀ v ∈ atField A a.d, Primes.below v ≠ p →
        Primes.norm v ≡ 1 [MOD p^(b+h)]) ∧
      ∃ (_ : Algebra F A) (_ : IsScalarTower F L A)
        (K : Type u) (_ : Field K) (_ : NumberField K) (_ : Algebra A K)
        (_ : Algebra F K) (_ : IsScalarTower F A K)
        (_ : Algebra N K) (_ : Algebra M K) (_ : IsScalarTower M N K)
        (V' : FieldView A K) (Z : FieldView N K)
        (X : Catalogue (atField A a.d) (atField A a.d)), Selected a R V' Z X := by
  obtain ⟨d,ψ,hc',_⟩ := W₀.choose_lift hc hr
  obtain ⟨V₀,hl,hu⟩ := shrink Q a.D₀ H₀
  obtain ⟨A,_,_,_,R,j,b,hb,w,h₄,hd,hp,hq,_⟩ :=
    Z₀.simultaneous E hr hc' a.finite a.normal V₀ a.finitely
      (mem_active.mp a.contains).1 (Rows (D.JAny × Fin n) O) k t b₀ h m hm
  have hs : LocallySplit R a.D₀ a.d := fun y hy u hv g hg ↦ hl (w.small y hy u hv g hg)
  exact ⟨V₀,A,inferInstance,inferInstance,inferInstance,R,j,b,hu,hb,w,h₄,hd,hp,hq,
    a.over_real hc w.totally w.avoid hs⟩
end AuxiliaryCM
end BUFM.Reduction.InductionDomain.LaunchAny

end
end


-- Positive.TheSelectedFieldsWithOneKernelForAllWeilActions
section



/-! # All bounds and avoidance conditions after imposing the uniform Weil kernel -/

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

open CutAt RationalSet Completions
variable {C : s.Control}
set_option synthInstance.maxHeartbeats 520000
open SinglePlace
omit [NumberField M] in
theorem Prescriptions.quantified_clean (a : s.Prescriptions I Q W₀ C)
    (E : Arithmetic.{u}) (Z₀ : SolubleLaws.{u}) (hr : RealBase L)
    {φ : F →+* ℂ} (hc : RealLift φ c) (H₀ : OpenNormalSubgroup (GK N))
    {rnk : ℕ} (T₀ : WeilInertia N rnk)
    (k t b₀ h m : ℕ) (hm : 2 ≤ m) :
    ∃ (U₀ : OpenNormalSubgroup (GK L)) (A : Type u) (_ : Field A)
      (_ : NumberField A) (_ : Algebra L A) (R : FieldView L A) (j b : ℕ),
      (∀ x, Q.emb x ∈ U₀.toSubgroup → x ∈ H₀.toSubgroup ∧ T₀.clean x) ∧ b₀ ≤ b ∧
      Outcome a.B U₀ a.d p (max t ((active a.finitely).card * k)) (2^m) j b h R ∧
      4 ∣ Module.finrank ℚ A ∧ k * Nat.card (atField A a.d) ≤ Module.finrank ℚ A ∧
      (∀ v : Place A, Primes.below v = p →
        t ≤ Sites.degree v ∧
        Nat.card (Matrix (Rows (D.JAny × Fin n) O) (Rows (D.JAny × Fin n) O)
          (PlaceRing.O v ⧸ Control.modulus p (PlaceRing.O v)^2)) ≤ b) ∧
      (∀ v ∈ atField A a.d, Primes.below v ≠ p →
        Primes.norm v ≡ 1 [MOD p^(b+h)]) ∧
      ∃ (_ : Algebra F A) (_ : IsScalarTower F L A)
        (K : Type u) (_ : Field K) (_ : NumberField K) (_ : Algebra A K)
        (_ : Algebra F K) (_ : IsScalarTower F A K)
        (_ : Algebra N K) (_ : Algebra M K) (_ : IsScalarTower M N K)
        (V' : FieldView A K) (Z : FieldView N K)
        (X : Catalogue (atField A a.d) (atField A a.d)), Selected a R V' Z X := by
  obtain ⟨W,hw,h'⟩ := T₀.uniform (E.fields.conjugate N) H₀
  obtain ⟨U₀,A,_,_,_,R,j,b,hU,hh⟩ := a.quantified E Z₀ hr hc W k t b₀ h m hm
  exact ⟨U₀,A,inferInstance,inferInstance,inferInstance,R,j,b,
    fun x hx ↦ ⟨hw (hU x hx),h' x (hU x hx)⟩,hh⟩
end AuxiliaryCM
end BUFM.Reduction.InductionDomain.LaunchAny

end
end
