import CoreBatch10338
import CoreBatch10308
import BUFM.ViewBelow
import CoreBatch10297
import CoreBatch00296
import CoreBatch00295
import CoreBatch10302
import BUFM.ViewConjugates


-- Positive.IsomorphismClassTests
section


/-! # Real and CM predicates in terms of the same cuspidal spectrum -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock Specialization
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Dwork.Hecke Conjugation
namespace Satake
namespace Cuspidal


open Completions


variable {G : Spectrum N n} {π σ : G.Rep} {R : Data N n}

theorem unique (h : StrongMultiplicityOne G) (p : Records G π R) (q : Records G σ R) :
    π = σ := by
  obtain ⟨A,hA,ha⟩ := p
  obtain ⟨B,hB,hb⟩ := q
  exact h _ _ ⟨_,hA.union hB,fun v hv ↦ (ha _ (fun e ↦ hv (.inl e))).trans
    (hb _ (fun e ↦ hv (.inr e))).symm⟩

structure Spaces.{a} where
  classes : ∀ (N : Type a) [Field N] [NumberField N], ∀ n : ℕ, Spectrum N n
  regular : ∀ {N : Type a} [Field N] [NumberField N] {n : ℕ}, (classes N n).Rep → Prop
  level : ∀ {N : Type a} [Field N] [NumberField N] {n : ℕ}, ℕ → (classes N n).Rep → Prop

structure Theorems (X : Spaces.{u}) : Prop where
  strong : ∀ (N : Type u) [Field N] [NumberField N] (n : ℕ),
    StrongMultiplicityOne (X.classes N n)
  localSatake : ∀ (N : Type u) [Field N] [NumberField N] (n : ℕ),
    AtUnramified (X.classes N n)

structure Identification (X : Spaces.{u}) (S : Catalogue.{u}) : Prop where
  real : ∀ {N : Type u} [Field N] [NumberField N] {n : ℕ} (R : Data N n),
    RealBase N → S.real R → ∃ π, Records (X.classes N n) π R ∧
      π = (X.classes N n).dual π
  polarized : ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N]
    [Algebra L N] {n : ℕ} (Q : FieldView L N) (R : Data N n), CM Q → S.polarized Q R →
      ∃ π, Records (X.classes N n) π R
  conjugate : ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N]
    [Algebra L N] {n : ℕ} (Q : FieldView L N) (R : Data N n) (s : N ≃ₐ[ℚ] N),
    CM Q → ActsAsConjugation s → S.polarized Q R →
    (S.csd Q R ↔ ∃ π, Records (X.classes N n) π R ∧
       (X.classes N n).move s π = (X.classes N n).dual π)

variable {S : Catalogue.{u}} {X : Spaces.{u}}

theorem duality (a : Theorems X) (h : Identification X S) : S.DualityLaws where
  real R hr hp := by
    obtain ⟨π,hπ,e⟩ := h.real R hr hp
    exact (real_by_polynomials (a.strong _ _) (a.localSatake _ _) hπ).mp e
  test Q R s hc hs hp := by
    obtain ⟨π,hπ⟩ := h.polarized Q R hc hp
    rw [h.conjugate Q R s hc hs hp,← dual_by_polynomials (a.strong _ _) (a.localSatake _ _) hπ s]
    exact ⟨fun ⟨_,hσ,e⟩ ↦ unique (a.strong _ _) hσ hπ ▸ e,fun e ↦ ⟨π,hπ,e⟩⟩

end Cuspidal
end Satake
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.ClassesWithParameters
section



/-! # Local parameters on a single set of cuspidal isomorphism classes -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes SingleBlock Specialization
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Dwork.Hecke Conjugation
namespace Satake
namespace Cuspidal


open Completions



open LocalComparison.Common Form.Normalized


/-- Complex cuspidal representations with one choice of local data at
every finite place, including the finite part of inertia. -/
structure LocalClasses (N : Type u) [Field N] [NumberField N] (n : ℕ) where
  Rep : Type u
  dual : Rep → Rep
  move : (N ≃ₐ[ℚ] N) → Rep → Rep
  fixed : ∀ π, move AlgEquiv.refl π = π
  parameter : Rep → Data N n
  weightZero : Rep → Prop
  unramifiedAt : ℕ → Rep → Prop

def LocalClasses.spectrum (Y : LocalClasses N n) : Spectrum N n where
  Rep := Y.Rep
  good := fun π v ↦ ((Y.parameter π).good v).val.charpoly
  dual := Y.dual
  move := Y.move
  fixed := Y.fixed

theorem LocalClasses.records (Y : LocalClasses N n) (π : Y.Rep) :
    Records Y.spectrum π (Y.parameter π) :=
  ⟨∅,Set.finite_empty,fun _ _ ↦ rfl⟩

/-- Polarizability and labelled weights are properties of a class.
The ambient field is a copy of the complex numbers. -/
structure Classes.{a} where
  C : Type a
  [field : Field C]
  [zero : CharZero C]
  [closed : IsAlgClosed C]
  complex : C ≃+* ℂ
  classes : ∀ (N : Type a) [Field N] [NumberField N] (n : ℕ), LocalClasses N n
  polar : ∀ {L N : Type a} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    {n : ℕ}, FieldView L N → (classes N n).Rep → Prop
  labels : ∀ {N ι : Type a} [Field N] [NumberField N] [Fintype ι] [LinearOrder ι],
    (classes N (Fintype.card ι)).Rep → ((N →ₐ[ℚ] C) → ι → ℤ) → Prop

attribute [instance] Classes.field Classes.zero Classes.closed

end Cuspidal
end Satake
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.ClassParameterCatalogues
section


/-! # The two descriptions of the same cuspidal spectrum -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes SingleBlock Specialization
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Dwork.Hecke Conjugation
namespace Satake
namespace Cuspidal


open Completions



open LocalComparison.Common Form.Normalized

namespace Classes
variable (Y : Classes.{u})


def space : Spaces.{u} where
  classes N _ _ n := (Y.classes N n).spectrum
  regular := fun {N} _ _ {n} ↦ (Y.classes N n).weightZero
  level := fun {N} _ _ {n} ↦ (Y.classes N n).unramifiedAt

def packets : Catalogue.{u} where
  real := fun {N} _ _ {n} R ↦ RealBase N ∧ ∃ π : (Y.classes N n).Rep,
    (Y.classes N n).weightZero π ∧ π = (Y.classes N n).dual π ∧ (Y.classes N n).parameter π = R
  polarized := fun {_ N} _ _ _ _ _ {n} Q R ↦ CM Q ∧ ∃ π : (Y.classes N n).Rep,
    Y.polar Q π ∧ (Y.classes N n).weightZero π ∧ (Y.classes N n).parameter π = R
  csd := fun {_ N} _ _ _ _ _ {n} _ R ↦ ∃ π : (Y.classes N n).Rep,
    (Y.classes N n).parameter π = R ∧ ∀ s, ActsAsConjugation s →
      (Y.classes N n).move s π = (Y.classes N n).dual π

def forms : Form.Catalogue.{u} where
  C := Y.C
  complex := Y.complex
  real := fun {N ι} _ _ _ _ P ↦ RealBase N ∧ ∃ π : (Y.classes N (Fintype.card ι)).Rep,
    (Y.classes N _).weightZero π ∧ π = (Y.classes N _).dual π ∧
    Describes Y.complex ((Y.classes N _).parameter π) P
  cm := fun {_ N ι} _ _ _ _ _ _ _ Q P a ↦ CM Q ∧ ∃ π : (Y.classes N (Fintype.card ι)).Rep,
    Y.polar Q π ∧ Y.labels π a ∧ Describes Y.complex ((Y.classes N _).parameter π) P

end Classes
end Cuspidal
end Satake
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.RealClassMatrices
section


/-! # Reading the real Satake data in arbitrary complex coordinates -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock Specialization
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Dwork.Hecke Conjugation
namespace Satake
namespace Cuspidal


open Completions

open LocalComparison.Common GoodMatrices
variable {B : Form.Catalogue.{u}} {S : Seed.Space B} {X : Spaces.{u}}
    {ℓ : ℕ} [Fact ℓ.Prime] {F : Place N → ℕ → B.C}
    {Ω : Type u} [Field Ω] (e : Ω ≃+* ℂ) (R : Data N (Fintype.card ι))


omit [NumberField N]

def seedMatrix (v : Place N) : GL ι Ω :=
  GeneralLinearGroup.map e.symm.toRingHom (R.indexed v)

theorem seed_val (v : Place N) : (seedMatrix e R v).val = matrix e R v := rfl

theorem recorded (v : Place N) : e.toRingHom.mapMatrix (seedMatrix e R v).val =
    (R.indexed v).val := by
  ext i j
  exact e.apply_symm_apply _

theorem recorded_inv (v : Place N) : e.toRingHom.mapMatrix (seedMatrix e R v)⁻¹.val =
    (R.indexed v)⁻¹.val := by
  unfold seedMatrix
  rw [← map_inv]
  ext i j
  exact e.apply_symm_apply _

theorem dual_charpoly (v : Place N) (h : (seedMatrix e R v).val.charpoly =
    ((Primes.norm v : Ω) ^ (Fintype.card ι - 1) • (seedMatrix e R v)⁻¹.val).charpoly) :
    (R.indexed v).val.charpoly =
      ((Primes.norm v : ℂ) ^ (Fintype.card ι - 1) • (R.indexed v)⁻¹.val).charpoly := by
  have a := congrArg (Polynomial.map e.toRingHom) h
  rw [← Matrix.charpoly_map,← Matrix.charpoly_map, ← RingHom.mapMatrix_apply,
    ← RingHom.mapMatrix_apply,recorded] at a
  have b : e.toRingHom.mapMatrix ((Primes.norm v : Ω) ^ (Fintype.card ι - 1) •
      (seedMatrix e R v)⁻¹.val) =
      (Primes.norm v : ℂ) ^ (Fintype.card ι - 1) • (R.indexed v)⁻¹.val := by
    rw [← recorded_inv e R]
    ext i j
    simp only [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,
      map_mul,map_pow,map_natCast]
  rw [b] at a
  exact a

end Cuspidal
end Satake
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.ReadCuspidalClass
section



/-! # The matrix presentation attached to a class in a fixed ordering -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes SingleBlock Specialization
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Dwork.Hecke Conjugation
namespace Satake
namespace Cuspidal


open Completions



open LocalComparison.Common Form.Normalized

namespace Classes
variable (Y : Classes.{u})

open Induction Induction.CyclicTransfer Dwork.Binary AuxiliaryPrime ScalarTransport
variable {ℓ : ℕ} [Fact ℓ.Prime] {H : Subgroup (GK K)}
    {a : Labelling K ℓ n}


def read (ι : Type u) [Fintype ι] [LinearOrder ι]
    (π : (Y.classes K (Fintype.card ι)).Rep) : ParameterData K ι Y.C where
  value v := Y.complex.symm (((Y.classes K _).parameter π).good v).val.trace
  N v := (raw Y.complex).symm (((Y.classes K _).parameter π).monodromy v)

theorem read_ok (ι : Type u) [Fintype ι] [LinearOrder ι]
    (π : (Y.classes K (Fintype.card ι)).Rep) :
    Describes Y.complex ((Y.classes K _).parameter π) (Y.read ι π) := by
  refine ⟨⟨∅,Set.finite_empty,fun z _ ↦ (Y.complex.apply_symm_apply _).symm⟩,?_⟩
  intro v
  refine ⟨1,1,?_⟩
  simp only [read,RingEquiv.apply_symm_apply,inv_one,Units.val_one,one_mul,mul_one,one_smul]

def unramified (ℓ : ℕ) (P : ParameterData K ι Y.C) : Prop :=
  ∃ π : (Y.classes K (Fintype.card ι)).Rep, (Y.classes K _).unramifiedAt ℓ π ∧
    (Y.classes K _).weightZero π ∧ π = (Y.classes K _).dual π ∧ Y.read ι π = P

end Classes
end Cuspidal
end Satake
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.RealClassPolynomials
section


/-! # Reciprocity and first trace under reindexing and coefficient transport -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock Specialization
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Dwork.Hecke Conjugation
namespace Satake
namespace Cuspidal


open Completions

open LocalComparison.Common GoodMatrices
variable {B : Form.Catalogue.{u}} {S : Seed.Space B} {X : Spaces.{u}}
    {ℓ : ℕ} [Fact ℓ.Prime] {F : Place N → ℕ → B.C}
    {Ω : Type u} [Field Ω] (e : Ω ≃+* ℂ) (R : Data N (Fintype.card ι))


theorem real_reciprocal (A : Arithmetic.{u}) (h : Duality (seedMatrix e R) id) :
    R.dual AlgEquiv.refl := by
  apply R.from_indexed A
  obtain ⟨D,hD,hd⟩ := h
  refine ⟨D,hD,fun z hz ↦ ?_⟩
  simp only [place_id]
  exact dual_charpoly e R _ (hd z hz)

omit [NumberField N] in
theorem seed_sums {H : Place N → ℕ → Ω}
    (h : ∃ D : Set (Place N), D.Finite ∧ ∀ v, v ∉ D → ∀ m : ℕ, 0 < m →
      e (H v m) = R.packet.powerSum v m) : Presents H (seedMatrix e R) := by
  obtain ⟨D,hD,hd⟩ := h
  exact ⟨D,hD,fun v hv m hm ↦ e.injective ((hd v hv m hm).trans (trace_at R v m).symm)⟩

theorem compare_traces {G : Spectrum N (Fintype.card ι)} {π : G.Rep}
    {R' : Data N (Fintype.card ι)} {P : ParameterData N ι Ω}
    (a : Records G π R) (b : Records G π R') (h : Describes e R' P) :
    AtGood fun z : Frobenius N ↦ P.value z.v = (seedMatrix e R z.v).val.trace := by
  obtain ⟨U,hU,hu⟩ := a
  obtain ⟨V,hV,hv⟩ := b
  obtain ⟨D,hD,hd⟩ := h.values
  refine ⟨_,hD.union (hU.union hV),fun z hz ↦ e.injective ?_⟩
  have hh := (hv z.v (fun q ↦ hz (.inr (.inr q)))).symm.trans
    (hu z.v (fun q ↦ hz (.inr (.inl q))))
  haveI : Nonempty (Fin (Fintype.card ι)) := ⟨⟨0,R.positive⟩⟩
  have ht := trace_at (f:=e) R z.v 1
  rw [pow_one,pow_one] at ht
  rw [seed_val,ht,← hd z (fun q ↦ hz (.inl q)),Matrix.trace_eq_neg_charpoly_coeff,
    Matrix.trace_eq_neg_charpoly_coeff,hh]

end Cuspidal
end Satake
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.ClassesAtIntermediateFields
section




/-! # Cuspidal forms on the intermediate fields in the induction tower -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes SingleBlock Specialization
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Dwork.Hecke Conjugation
namespace Satake
namespace Cuspidal


open Completions



open LocalComparison.Common Form.Normalized

namespace Classes
variable (Y : Classes.{u})

open Induction Induction.CyclicTransfer Dwork.Binary AuxiliaryPrime ScalarTransport
variable {ℓ : ℕ} [Fact ℓ.Prime] {H : Subgroup (GK K)}
    {a : Labelling K ℓ n}


variable {D : Type u} [Field D] [NumberField D] [Algebra K D]

def along (V : FieldView K D) (f : AlgebraicClosure K →+* Y.C) (s : GK K) : D →ₐ[ℚ] Y.C :=
  (f.comp ((actOn s).toRingEquiv.toRingHom.comp V.subfield.toRingHom)).toRatAlgHom

/-- Every embedding must be covered. A bijection records multiplicities. -/
def labelled (V : FieldView K D) (a : Labelling K ℓ n) (b : (D →ₐ[ℚ] Y.C) → ι → ℤ) :=
  ∀ f : AlgebraicClosure K →+* Y.C, ∃ v : PointAt K ℓ, ∀ g,
    ∃ e : ι ≃ ↥(a v g), ∀ i, b (Y.along V f g) i = ((e i).val.val : ℤ)

/-- The arithmetic shift on an intermediate class of rank r is the
one for rank n. Thus one records the twist by |det|^((r-n)/2) in the
rank-r catalogue. The new exponent is read off from residue norms. -/
def readsOver (V : FieldView K D) (P : Data D n) (A : Values Y.forms H) :=
  AtGood fun z : Frobenius K ↦ ∀ m : ℕ, 0 < m → z.φ⁻¹ ^ m ∈ H →
    ∃ (w : Place D) (d : ℕ), Above (V.transfer z.w) w ∧ 0 < d ∧
      Primes.norm w ^ d = Primes.norm z.v ^ m ∧
      Y.complex (A.atPrime z m) = P.packet.powerSum w d

def overField (H : Subgroup (GK K)) (a : Labelling K ℓ n) (A : Values Y.forms H) : Prop :=
  ∃ (D : Type u) (_ : Field D) (_ : NumberField D) (_ : Algebra K D)
    (V : FieldView K D) (ι : Type u) (_ : Fintype ι) (_ : LinearOrder ι)
    (π : (Y.classes D (Fintype.card ι)).Rep) (b : (D →ₐ[ℚ] Y.C) → ι → ℤ),
    V.emb.range = H ∧ (Y.classes D _).unramifiedAt ℓ π ∧
    Y.labels π b ∧ Y.labelled V a b ∧
    Y.readsOver V ((Y.classes D _).parameter π) A

end Classes
end Cuspidal
end Satake
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.RegularCuspidalModels
section


/-! # The weight-zero and prime-to-coefficient descriptions of the real cuspidal space -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock Specialization
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Dwork.Hecke Conjugation
namespace Satake
namespace Cuspidal


open Completions

open LocalComparison.Common GoodMatrices
variable {B : Form.Catalogue.{u}} {S : Seed.Space B} {X : Spaces.{u}}
    {ℓ : ℕ} [Fact ℓ.Prime] {F : Place N → ℕ → B.C}
    {Ω : Type u} [Field Ω] (e : Ω ≃+* ℂ) (R : Data N (Fintype.card ι))


/-- The first description uses positive power sums. The second uses
traces and local monodromy. Both use the intrinsic unramified level
predicate on the isomorphism class. -/
structure RealModels (X : Spaces.{u}) (B : Form.Catalogue.{u}) (S : Seed.Space B) : Prop where
  regular : ∀ {N : Type u} [Field N] [NumberField N] {ℓ n : ℕ} [Fact ℓ.Prime]
    {F : Place N → ℕ → B.C}, RealBase N → 0 < n → S.regular ℓ n F →
    ∃ (π : (X.classes N n).Rep) (R : Data N n),
      X.regular π ∧ X.level ℓ π ∧ Records (X.classes N n) π R ∧
      ∃ D : Set (Place N), D.Finite ∧ ∀ v, v ∉ D → ∀ m : ℕ, 0 < m →
        B.complex (F v m) = R.packet.powerSum v m
  selfDual : ∀ {N ι : Type u} [Field N] [NumberField N] [Fintype ι] [LinearOrder ι]
    {ℓ : ℕ} [Fact ℓ.Prime] {π : (X.classes N (Fintype.card ι)).Rep},
    RealBase N → X.regular π → X.level ℓ π → π = (X.classes N _).dual π →
    ∃ (P : ParameterData N ι B.C) (R : Data N (Fintype.card ι)), B.real P ∧ S.level ℓ P ∧
      Records (X.classes N _) π R ∧ Describes B.complex R P

theorem seed (A : Arithmetic.{u}) (a : Theorems X) (h : RealModels X B S) :
    S.realCriterion := by
  intro N ι _ _ _ _ ℓ _ F hr hn hf
  obtain ⟨π,R,hπ,hl,hR,hF⟩ := h.regular hr hn hf
  refine ⟨seedMatrix B.complex R,seed_sums B.complex R hF,fun hd ↦ ?_⟩
  have he := (real_by_polynomials (a.strong _ _) (a.localSatake _ _) hR).mpr
    (real_reciprocal B.complex R A hd)
  obtain ⟨P,T,hP,hT,ht,hp⟩ := h.selfDual (ι:=ι) hr hπ hl he
  exact ⟨P,hP,hT,compare_traces B.complex R hR ht hp⟩

end Cuspidal
end Satake
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.InductionOnActualClasses
section



/-! # The final induced representation in the original class space -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes SingleBlock Specialization
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Dwork.Hecke Conjugation
namespace Satake
namespace Cuspidal


open Completions



open LocalComparison.Common Form.Normalized

namespace Classes
variable (Y : Classes.{u})

open Induction Induction.CyclicTransfer Dwork.Binary AuxiliaryPrime ScalarTransport
variable {ℓ : ℕ} [Fact ℓ.Prime] {H : Subgroup (GK K)}
    {a : Labelling K ℓ n}


def terminal (H : Subgroup (GK K)) (a : Labelling K ℓ n) :=
  H = ⊤ ∧ ∀ v g, a v g = Set.univ

def original (n ℓ : ℕ) (A : Values Y.forms H) :=
  ∃ π : (Y.classes K n).Rep, (Y.classes K _).weightZero π ∧
    (Y.classes K _).unramifiedAt ℓ π ∧
    AtGood fun z : Frobenius K ↦ ∀ m, 0 < m →
      Y.complex (A.atPrime z m) = ((Y.classes K _).parameter π).packet.powerSum z.v m

open scoped Classical in
def tower : Induction.CyclicTransfer.Catalogue Y.forms where
  cusp := fun {_} _ _ {ℓ n} _ _ H a A ↦ if terminal H a then Y.original n ℓ A
    else Y.overField H a A
  level := fun {_ _} _ _ _ _ ↦ Y.unramified

theorem proper {j : ℤ_[ℓ] →+* Y.forms.C} (hne : H ≠ ⊤) (A : Values Y.forms H) :
    Y.tower.cusp j H a A ↔ Y.overField H a A := by
  classical
  exact if_neg (show ¬ terminal H a from fun h ↦ hne h.1) |>.to_iff

theorem final_level {j : ℤ_[ℓ] →+* Y.forms.C} (h : terminal H a) (A : Values Y.forms H) :
    Y.tower.cusp j H a A ↔ Y.original n ℓ A := by
  classical
  exact (if_pos h).to_iff

end Classes
end Cuspidal
end Satake
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.PowerAtProlongation
section



/-! # Computing all return powers at one local Satake matrix -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes SingleBlock Specialization
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Dwork.Hecke Conjugation
namespace Satake
namespace Cuspidal


open Completions



open LocalComparison.Common Form.Normalized

namespace Classes
variable (Y : Classes.{u})

open Induction Induction.CyclicTransfer Dwork.Binary AuxiliaryPrime ScalarTransport
variable {ℓ : ℕ} [Fact ℓ.Prime] {H : Subgroup (GK K)}
    {a : Labelling K ℓ n}

variable {D : Type u} [Field D] [NumberField D] [Algebra K D]
    {z : Frobenius K} {m : ℕ} {A : Values Y.forms H}
set_option maxHeartbeats 3400000


def AtPower (z : Frobenius K) (m : ℕ) (A : Values Y.forms H) (R : Matrix (Fin n) (Fin n) ℂ) :=
  ∀ r : ℕ, 0 < r → Y.complex (A.atPrime z (m*r)) = (R ^ r).trace

def HasMatrices (A : Values Y.forms H) : Prop :=
  AtGood fun z : Frobenius K ↦ ∀ m : ℕ, 0 < m → z.φ⁻¹ ^ m ∈ H →
    ∃ n : ℕ, 0 < n ∧ ∃ R : GL (Fin n) ℂ, Y.AtPower z m A R.val

omit [NumberField D] in
theorem same_place {l : RootIdeal D} {x y : Place D} (hx : Above l x) (hy : Above l y) :
    x = y := Subtype.ext (Ideal.ext fun a ↦ (hx.2 a).trans (hy.2 a).symm)

omit [NumberField K] in
theorem from_field {V : FieldView K D} {R : Data D n} (h : Y.readsOver V R A) :
    Y.HasMatrices A := by
  obtain ⟨S,hS,hs⟩ := h
  refine ⟨S,hS,fun z hz m hm h₀ ↦ ?_⟩
  obtain ⟨w,d,hw,hd,he,_⟩ := hs z hz m hm h₀
  refine ⟨n,R.positive,(R.good w)^d,fun r hr ↦ ?_⟩
  have hi : z.φ⁻¹ ^ (m*r) ∈ H := by rw [pow_mul]; exact H.pow_mem h₀ _
  obtain ⟨w',d',hw',_,he',hv⟩ := hs z hz (m*r) (Nat.mul_pos hm hr) hi
  obtain rfl := same_place hw hw'
  have hpow : d' = d*r := by
    apply Nat.pow_right_injective (positive_norm w)
    dsimp only
    rw [he',pow_mul,pow_mul,he]
  rw [hv,hpow,Units.val_pow_eq_pow_val,← pow_mul]
  rfl

end Classes
end Cuspidal
end Satake
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.MatricesInTower
section


/-! # Power traces of actual classes at every stage of the tower -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes SingleBlock Specialization
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Dwork.Hecke Conjugation
namespace Satake
namespace Cuspidal


open Completions



open LocalComparison.Common Form.Normalized

namespace Classes
variable (Y : Classes.{u})

open Induction Induction.CyclicTransfer Dwork.Binary AuxiliaryPrime ScalarTransport
variable {ℓ : ℕ} [Fact ℓ.Prime] {H : Subgroup (GK K)}
    {a : Labelling K ℓ n}

variable {D : Type u} [Field D] [NumberField D] [Algebra K D]
    {z : Frobenius K} {m : ℕ} {A : Values Y.forms H}
set_option maxHeartbeats 3400000



theorem has_matrices {j : ℤ_[ℓ] →+* Y.forms.C} (h : Y.tower.cusp j H a A) :
    Y.HasMatrices A := by
  classical
  by_cases hc : terminal H a
  · obtain ⟨π,_,_,S,hS,hs⟩ := (Y.final_level hc A).mp h
    refine ⟨S,hS,fun z hz m hm _ ↦ ⟨n,((Y.classes K n).parameter π).positive,
      (((Y.classes K n).parameter π).good z.v)^m,fun r hr ↦ ?_⟩⟩
    rw [hs z hz (m*r) (Nat.mul_pos hm hr),Units.val_pow_eq_pow_val,← pow_mul]
    rfl
  · simp only [tower, if_neg hc] at h
    obtain ⟨D,_,_,_,V,ι,_,_,π,b,_,_,_,_,hm⟩ := h
    exact Y.from_field hm

end Classes
end Cuspidal
end Satake
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.LocalReturnPower
section



/-! # The local Satake matrix at a prescribed return -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes SingleBlock Specialization
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Dwork.Hecke Conjugation
namespace Satake
namespace Cuspidal


open Completions



open LocalComparison.Common Form.Normalized

namespace Classes
variable (Y : Classes.{u})

open Induction Induction.CyclicTransfer Dwork.Binary AuxiliaryPrime ScalarTransport
variable {ℓ : ℕ} [Fact ℓ.Prime] {H : Subgroup (GK K)}
    {a : Labelling K ℓ n}

variable {D : Type u} [Field D] [NumberField D] [Algebra K D]
    {z : Frobenius K} {m : ℕ} {A : Values Y.forms H}
set_option maxHeartbeats 3400000



variable {V₁ : FieldView K D} {R : Data D n}

def AtReturnPrime (V₁ : FieldView K D) (z : Frobenius K) (m : ℕ)
    (w : Place D) (d : ℕ) :=
  Above (V₁.transfer z.w) w ∧ 0 < d ∧ Primes.norm w ^ d = Primes.norm z.v ^ m

omit [NumberField K] in
theorem actual_power {S : Set (Place K)}
    (h : ∀ z : Frobenius K, z.v ∉ S → ∀ m : ℕ, 0 < m → z.φ⁻¹ ^ m ∈ H →
      ∃ (w : Place D) (d : ℕ), Above (V₁.transfer z.w) w ∧ 0 < d ∧
        Primes.norm w ^ d = Primes.norm z.v ^ m ∧
        Y.complex (A.atPrime z m) = R.packet.powerSum w d)
    (hz : z.v ∉ S) (hm : 0 < m) (hh : z.φ⁻¹ ^ m ∈ H) :
    ∃ (w : Place D) (d : ℕ), AtReturnPrime V₁ z m w d ∧
      Y.AtPower z m A ((R.good w)^d).val := by
  obtain ⟨w,d,hw,hd,he,_⟩ := h z hz m hm hh
  refine ⟨w,d,⟨hw,hd,he⟩,fun r hr ↦ ?_⟩
  have hi : z.φ⁻¹ ^ (m*r) ∈ H := by rw [pow_mul]; exact H.pow_mem hh _
  obtain ⟨w',d',hw',_,he',hv⟩ := h z hz (m*r) (Nat.mul_pos hm hr) hi
  obtain rfl := same_place hw hw'
  have hpow : d' = d*r := by
    apply Nat.pow_right_injective (positive_norm w)
    dsimp only
    rw [he',pow_mul,pow_mul,he]
  rw [hv,hpow,Units.val_pow_eq_pow_val,← pow_mul]
  rfl

end Classes
end Cuspidal
end Satake
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.PlaceOfAnArchimedeanLabel
section




/-! # The coefficient prime beneath a conjugate label -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes SingleBlock Specialization
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Dwork.Hecke Conjugation
namespace Satake
namespace Cuspidal


open Completions



open LocalComparison.Common Form.Normalized

namespace Classes
variable (Y : Classes.{u})

open Induction Induction.CyclicTransfer Dwork.Binary AuxiliaryPrime ScalarTransport
variable {ℓ : ℕ} [Fact ℓ.Prime] {H : Subgroup (GK K)}
    {a : Labelling K ℓ n}

variable {D : Type u} [Field D] [NumberField D] [Algebra K D]
    {z : Frobenius K} {m : ℕ} {A : Values Y.forms H}
set_option maxHeartbeats 3400000



variable [Algebra ℤ_[ℓ] Y.C] (P : AdicPlace ℓ Y.C)

omit [NumberField K] in
theorem conjugate_place (V : FieldView K D) (f : AlgebraicClosure K →+* Y.C)
    (g : GK K) :
    Above (V.transfer ((P.under f).comap (ringAt g)))
      (P.atField (Y.along V f g).toRingHom) := by
  refine (FieldView.above_contract_iff (((P.prime.comap (AdicPlace.integers f)).comap
    (ringAt g)).comap V.integers.symm.toRingHom)).mpr ?_
  exact Ideal.ext fun _ ↦ Iff.rfl

end Classes
end Cuspidal
end Satake
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.PowerValuesExist
section


/-! # Local values from the actual intermediate class -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes SingleBlock Specialization
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Dwork.Hecke Conjugation
namespace Satake
namespace Cuspidal


open Completions



open LocalComparison.Common Form.Normalized

namespace Classes
variable (Y : Classes.{u})

open Induction Induction.CyclicTransfer Dwork.Binary AuxiliaryPrime ScalarTransport
variable {ℓ : ℕ} [Fact ℓ.Prime] {H : Subgroup (GK K)}
    {a : Labelling K ℓ n}

variable {D : Type u} [Field D] [NumberField D] [Algebra K D]
    {z : Frobenius K} {m : ℕ} {A : Values Y.forms H}
set_option maxHeartbeats 3400000



variable {V₁ : FieldView K D} {R : Data D n}

theorem values_proper (hh : H ≠ ⊤) (he : V₁.emb.range = H) (R : Data D n) :
    ∃ A : Values Y.forms H, Y.readsOver V₁ R A := by
  classical
  have hi (z : Frobenius K) (m : ℕ) (h : 0 < m ∧ z.φ⁻¹ ^ m ∈ H) :=
    RelativeFrobenius.over_return V₁ z m h.1 (by rw [he]; exact h.2)
  choose w d hw hd hp using hi
  let J : Frobenius K → ℕ → Y.forms.C := fun z m ↦
    if h : 0 < m ∧ z.φ⁻¹ ^ m ∈ H then Y.complex.symm (R.packet.powerSum (w z m h) (d z m h)) else 0
  refine ⟨⟨J,fun h ↦ (hh h).elim⟩,∅,Set.finite_empty,fun z _ m hm h ↦ ?_⟩
  let h₀ := And.intro hm h
  refine ⟨_,_,hw z m h₀,hd z m h₀,hp z m h₀,?_⟩
  change Y.complex (J z m) = _
  rw [show J z m = _ from dif_pos h₀,Y.complex.apply_symm_apply]

omit [NumberField K] in
theorem values_original (R : Data K n) :
    ∃ A : Values Y.forms H, Y.readsOver (FieldView.identity K) R A := by
  let J : Place K → ℕ → Y.forms.C := fun v m ↦ Y.complex.symm (R.packet.powerSum v m)
  refine ⟨⟨fun z ↦ J z.v,fun _ ↦ ⟨J,∅,Set.finite_empty,fun _ _ _ _ ↦ rfl⟩⟩,
    ∅,Set.finite_empty,fun z _ m hm _ ↦ ⟨z.v,m,?_,hm,rfl,Y.complex.apply_symm_apply _⟩⟩
  have hv : (FieldView.identity K).transfer z.w = z.w := Ideal.ext fun _ ↦ Iff.rfl
  exact hv.symm ▸ z.frob.1

end Classes
end Cuspidal
end Satake
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end
