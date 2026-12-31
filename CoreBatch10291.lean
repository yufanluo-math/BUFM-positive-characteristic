import CoreBatch10283
import CoreBatch00726
import CoreBatch00286
import CoreBatch00288
import CoreBatch00743
import CoreBatch10288
import CoreBatch00257


-- Positive.ReindexGoodMatrices
section



/-! # Testing normalized duality independently of the index set -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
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

namespace Data
variable {R : Data N n} {T : Data K n}
    {s : N ≃ₐ[ℚ] N} {t : K ≃ₐ[ℚ] K}

variable (R₀ : Data N (Fintype.card ι))

def changeBasis (M : GL (Fin (Fintype.card ι)) ℂ) : GL ι ℂ :=
  Units.map (reindexAlgEquiv ℂ ℂ (Fintype.equivFin ι).symm).toAlgHom.toRingHom.toMonoidHom M

def indexed (v : Place N) : GL ι ℂ := changeBasis (R₀.good v)

theorem reindex_char (M : GL (Fin (Fintype.card ι)) ℂ) :
    (changeBasis M).val.charpoly = M.val.charpoly :=
  charpoly_reindex (Fintype.equivFin ι).symm M.val

theorem reindex_dual (M : GL (Fin (Fintype.card ι)) ℂ) (a : ℂ) :
    (a • (changeBasis M)⁻¹.val).charpoly = (a • M⁻¹.val).charpoly := by
  let e := reindexAlgEquiv ℂ ℂ (Fintype.equivFin ι).symm
  change (a • e M⁻¹.val).charpoly = _
  rw [← map_smul,reindexAlgEquiv_apply,charpoly_reindex]

omit [NumberField N] in
theorem index_presents [Nonempty ι] : GoodMatrices.Presents R₀.packet.powerSum R₀.indexed := by
  haveI : Nonempty (Fin (Fintype.card ι)) := ⟨⟨0,R₀.positive⟩⟩
  refine ⟨∅,Set.finite_empty,fun v _ m _ ↦ ?_⟩
  let e := reindexAlgEquiv ℂ ℂ (Fintype.equivFin ι).symm
  change ((R₀.good v).val ^ m).trace = ((e (R₀.good v).val) ^ m).trace
  rw [← map_pow,reindexAlgEquiv_apply,trace_eq_neg_charpoly_coeff,trace_eq_neg_charpoly_coeff,
    charpoly_reindex,Fintype.card_fin]

theorem from_indexed (E : Arithmetic.{u}) (h : GoodMatrices.Duality R₀.indexed
    (moved s.toRingEquiv)) : R₀.dual s := by
  obtain ⟨S,hS,hs⟩ := h
  refine ⟨S,hS,fun v hv ↦ ?_⟩
  obtain ⟨w,hw⟩ := prime_above v
  obtain ⟨g,hg⟩ := E.fields.frobenius N v w hw
  have he := hs ⟨v,w,g,hg⟩ hv
  simp only [indexed,reindex_char,reindex_dual] at he
  exact he

end Data

end Satake

end BaseChange

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.ReciprocalAfterPower
section


/-! # Preserving the reciprocal polynomial after change of residue degree -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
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

theorem inherits {ι : Type u} [DecidableEq ι] [Fintype ι] [Nonempty ι]
    {M L U V : GL ι ℂ} {d : ℕ} {q : ℂ}
    (h : L.val.charpoly = (q • M⁻¹.val).charpoly)
    (hu : U.val.charpoly = (M.val ^ d).charpoly)
    (hv : V.val.charpoly = (L.val ^ d).charpoly) :
    V.val.charpoly = (q ^ d • U⁻¹.val).charpoly := by
  rw [hv,Patch.spectral_powers h,smul_pow]
  have he : U.val.charpoly = (M ^ d).val.charpoly := by
    rw [Units.val_pow_eq_pow_val,hu]
  have hi := TracePairing.inverse_characteristic he
  rw [← inv_pow,Units.val_pow_eq_pow_val] at hi
  apply TracePairing.charpoly
  intro m _
  rw [TracePairing.scalar_trace,TracePairing.scalar_trace,TracePairing.powers_of_characteristic hi]

end Satake

end BaseChange

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.DualityUnderChange
section



/-! # Conjugate self-duality under base change at all good places -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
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

namespace Data
variable {R : Data N n} {T : Data K n}
    {s : N ≃ₐ[ℚ] N} {t : K ≃ₐ[ℚ] K}

theorem change_dual (hs : ActsAsConjugation s) (ht : ActsAsConjugation t)
    (hr : R.dual s) (h : R.transfer T) : T.dual t := by
  haveI : Nonempty (Fin n) := ⟨⟨0,R.positive⟩⟩
  obtain ⟨S,hS,hs'⟩ := hr
  obtain ⟨D,hD,hd⟩ := h
  have he := hD.preimage (moved_injective t.toRingEquiv).injOn
  refine ⟨_,(hD.union he).union (Reduction.above_finite (L := K) hS),fun v hv ↦ ?_⟩
  obtain ⟨d,hp,hq⟩ := RelativeFrobenius.power N v
  have ha := hd v (fun e ↦ hv (.inl (.inl e))) d hp hq
  have hb := hd (moved t.toRingEquiv v) (fun e ↦ hv (.inl (.inr e))) d hp
  rw [below_moved hs ht,Conjugation.norm_eq,Conjugation.norm_eq] at hb
  have hc := inherits (hs' (Reduction.below N v) (fun e ↦ hv (.inr e))) ha (hb hq)
  rw [hq,Nat.cast_pow,← pow_mul,Nat.mul_comm d, pow_mul]
  exact hc

omit [NumberField K] in
theorem powers (h : R.transfer T) :
    AtGood fun z : Frobenius K ↦ ∀ d, 0 < d →
      Primes.norm z.v = Primes.norm (Reduction.below N z.v) ^ d →
      ∀ m, 0 < m → T.packet.powerSum z.v m =
        R.packet.powerSum (Reduction.below N z.v) (d * m) := by
  haveI : Nonempty (Fin n) := ⟨⟨0,R.positive⟩⟩
  obtain ⟨D,hD,hd⟩ := h
  refine ⟨D,hD,fun z hz d hd' he m _ ↦ ?_⟩
  dsimp only [packet]
  rw [pow_mul,TracePairing.powers_of_characteristic (hd z.v hz d hd' he)]

end Data

end Satake

end BaseChange

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.FilteredSteinberg
section




/-! # Local filtered data of a twist of Steinberg in weight zero -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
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

open Coefficient
variable {r : GK N →* GL ι V.D} {P : Packet N (Fintype.card ι)}
    {T : Packet K (Fintype.card ι)} {c : Coefficient.Comparison V.D}

open OrderedFlag Avoidance
variable {E : Type u} [Field E] [TopologicalSpace E] {i : ℤ_[p] →+* E}
    {j : FractionRing V.D →+* E} {s : GK N →* GL ι E} {B : GL ι E}

variable {C : AdicField i}

open Periods Jacquet
namespace Steinberg
variable {v : Place N} {w : RootIdeal N}

abbrev inertial (i : ℤ_[p] →+* E) (w : RootIdeal N) (g : inertia w) :=
  i ((epsilon N p g.val)⁻¹).val

/-- Data in a basis of the Frobenius semisimplification. The filtration
and exact period comparison are supplied on the actual Weil module. -/
structure Data (i : ℤ_[p] →+* E) (s : GK N →* GL ι E) (v : Place N) (w : RootIdeal N) where
  x : Eˣ
  δ : inertia w →* Eˣ
  finite : IsLocallyConstant δ
  ν : Slope E (Primes.norm v)
  Y : Weil.Model (localMatrix w s) (Subgroup.inclusion (inertia_le w))
    (inertial i w) ν (Weil.progression (Primes.norm v) x.val)
    (fun (_ : Fin (Fintype.card ι)) t ↦ (δ t).val)

omit [CharZero V.D] [NumberField N] [TopologicalSpace E] in
def Data.localParameters (a : Data (j.comp ((inc V).comp κ)) s v w) :
    AtCoefficient.LocalParameters j κ s w := by
  let h := a.Y
  have he := Weil.diagonal_of_simple_roots (Weil.distinct a.ν a.x.ne_zero) h.comm h.nil
  have hn : ∀ t : Fin (Fintype.card ι),
      Weil.progression (Primes.norm v) a.x.val t.val ≠ 0 :=
    fun t ↦ Weil.nonzero a.ν a.x.ne_zero _
  have hw := h.monodromy
  rw [he] at hw
  exact {
    S := h.S
    Q := Primes.norm v
    ν := a.ν
    a := Weil.progression (Primes.norm v) a.x.val
    start := Weil.nonzero a.ν a.x.ne_zero 0
    step := fun i _ ↦ by rw [Weil.progression,Weil.progression,pow_succ',mul_assoc]
    sum := h.D.total he hn
    B := h.B
    M := h.M
    weil := hw
    θ := fun _ t ↦ (a.δ t).val
    lines := h.L
    periods := Weil.at_diagonal hn he h.D h.realize
    classField := h.laws.rank_one
    finite := fun _ ↦ a.finite.comp Units.val
    identity := fun _ ↦ by rw [map_one,Units.val_one] }

end Steinberg

end BaseChange

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.SteinbergAmbient
section



/-! # A comparison at the coefficient prime on the ambient filtered module -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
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

open Coefficient
variable {r : GK N →* GL ι V.D} {P : Packet N (Fintype.card ι)}
    {T : Packet K (Fintype.card ι)} {c : Coefficient.Comparison V.D}

open OrderedFlag Avoidance
variable {t : GK N →* GL ι (Coefficient.Closure V.D)}


open Periods Jacquet Periods.Weil.Splitting.Spectral
namespace Steinberg
variable {E : Type u} [Field E] [TopologicalSpace E] {s : GK N →* GL ι E}
    {j : ℤ_[p] →+* E} {v : Place N} {w : RootIdeal N}


/-- The semisimplified Weil parameter gives the scalar inertia
character and the Frobenius eigenvalues. The matrix M is the actual
monodromy of the filtered module. It can have arbitrary rank. -/
structure AtPrime (j : ℤ_[p] →+* E) (s : GK N →* GL ι E) (v : Place N) (w : RootIdeal N) where
  x : Eˣ
  δ : inertia w →* Eˣ
  finite : IsLocallyConstant δ
  ν : Slope E (Primes.norm v)
  Φ : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) E
  M : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) E
  comm : Commute Φ (diag (Fintype.card ι) (Weil.progression (Primes.norm v) x.val))
  nil : IsNilpotent (Φ - diag (Fintype.card ι) (Weil.progression (Primes.norm v) x.val))
  monodromy : M * Φ = (Primes.norm v:E) • (Φ * M)
  S : Type u
  [labels : Fintype S]
  B : S → Filtration E (Fintype.card ι)
  Y : Ambient j B ν Φ
  inBasis : Aligned Y.coord.X Y.P.monodromy M
  L : Lines (decomp w) (inertia w) E
  realize : Y.Inverse M (fun _ t ↦ (δ t).val) (localMatrix w s) L
  laws : Weil.CharacterLaws (Subgroup.inclusion (inertia_le w)) (inertial j w) L

attribute [instance] AtPrime.labels

end Steinberg
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.SteinbergFromAmbient
section


/-! # Filtered subobjects from the semisimplified Weil parameter -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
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

open Coefficient
variable {r : GK N →* GL ι V.D} {P : Packet N (Fintype.card ι)}
    {T : Packet K (Fintype.card ι)} {c : Coefficient.Comparison V.D}

open OrderedFlag Avoidance
variable {t : GK N →* GL ι (Coefficient.Closure V.D)}


open Periods Jacquet Periods.Weil.Splitting.Spectral
namespace Steinberg
variable {E : Type u} [Field E] [TopologicalSpace E] {s : GK N →* GL ι E}
    {j : ℤ_[p] →+* E} {v : Place N} {w : RootIdeal N}


namespace AtPrime
variable (D : AtPrime j s v w)

variable [IsAlgClosed E]

def recover : Data j s v w := by
  have he := Weil.diagonal_of_simple_roots (Weil.distinct D.ν D.x.ne_zero) D.comm.eq D.nil
  exact {
    x := D.x
    δ := D.δ
    finite := D.finite
    ν := D.ν
    Y := {
      Φ := D.Φ
      M := D.M
      comm := D.comm.eq
      nil := D.nil
      monodromy := D.monodromy
      S := D.S
      positive := D.Y.P.labels
      B := D.B
      D := D.Y.slope_spaces _ (of_progression D.ν D.x.ne_zero) he D.inBasis
      L := D.L
      realize := D.Y.slope_periods (of_progression D.ν D.x.ne_zero) he D.inBasis D.realize
      laws := D.laws } }

end AtPrime
end Steinberg
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.FrobeniusAndDescent
section



/-! # Descent operators and powers of absolute Frobenius on a period module -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet Polynomial
universe u v w
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000
open scoped TensorProduct
variable {K V F I : Type u} [Field K] [Field F] [Algebra K F] [AddCommGroup V] [Module K V]
    [Fintype I] {n q k : ℕ} {τ : I → F ≃+* F} {U : Submodule F (Fin n → F)}
    {ν : Slope F q} {Φ : Matrix (Fin n) (Fin n) F} {t : V →ₗ[K] V}
    {x : F} {E : Type v} [Field E] {A : Finset (Fin n)}
attribute [local instance] RingHomInvPair.of_ringEquiv
namespace Spectral

open BUFM.PositiveBG.SinglePlace.Hodge
variable {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F}
    {S : Type u} [Fintype S] {B : S → Filtration F n}

variable {M : Matrix (Fin n) (Fin n) F} {θ : Fin n → I → F}
    {R : Type u} {G ι : Type u} [Group G] [Fintype ι] [DecidableEq ι]
    {r : G →* Matrix ι ι F} {L : Lines G I F}
variable {P : Period B ν} {D : Rational κ P}

/-- The properties of a descent operator used by base change. -/
structure Descent (P : Period B ν) where
  op : P.V →+ P.V
  frob : Function.Commute P.φ op
  mon : Function.Commute P.monodromy op

namespace Descent
omit [Fintype S]
variable (d : Descent P)

def move (b : ℕ) : P.V → P.V := P.φ^[b] ∘ d.op

theorem along (b : ℕ) (z : P.V) : d.move b (P.t z) = P.t (d.move b z) := by
  rw [P.power,P.power,move,Function.comp_apply,Function.comp_apply]
  rw [d.frob.symm.iterate_right]
  exact ((show Function.Commute P.φ P.φ from fun _ ↦ rfl).iterate_iterate b _ (d.op z))

theorem power (hk : d.op^[P.k] = id) :
    (d.move P.f)^[P.k] = P.t := by
  rw [move,(d.frob.iterate_left _).comp_iterate,hk,Function.comp_id,← Function.iterate_mul]
  exact funext fun z ↦ (P.power z).symm

theorem monodromy (D : Rational κ P) (b : ℕ) (z : P.V) :
    P.monodromy (d.move b z) = (p^b : ℕ) • d.move b (P.monodromy z) := by
  let A : P.V →+ P.V := AddMonoidHom.mk' P.φ D.add
  induction b with
  | zero =>
    rw [pow_zero,one_smul]
    exact d.mon z
  | succ b ih =>
    have he (x : P.V) : d.move (b+1) x = P.φ (d.move b x) :=
      Function.iterate_succ_apply' _ _ _
    rw [he,he,D.relation,ih,Nat.cast_smul_eq_nsmul,pow_succ',MulAction.mul_smul]
    exact congrArg (p • ·) (map_nsmul A _ _)

end Descent

end Spectral
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.OnePeriodComponent
section


/-! # The Weil action on one coefficient component of the period module -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet Polynomial
universe u v w
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000
open scoped TensorProduct
variable {K V F I : Type u} [Field K] [Field F] [Algebra K F] [AddCommGroup V] [Module K V]
    [Fintype I] {n q k : ℕ} {τ : I → F ≃+* F} {U : Submodule F (Fin n → F)}
    {ν : Slope F q} {Φ : Matrix (Fin n) (Fin n) F} {t : V →ₗ[K] V}
    {x : F} {E : Type v} [Field E] {A : Finset (Fin n)}
attribute [local instance] RingHomInvPair.of_ringEquiv
namespace Spectral

open BUFM.PositiveBG.SinglePlace.Hodge
variable {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F}
    {S : Type u} [Fintype S] {B : S → Filtration F n}

variable {M : Matrix (Fin n) (Fin n) F} {θ : Fin n → I → F}
    {R : Type u} {G ι : Type u} [Group G] [Fintype ι] [DecidableEq ι]
    {r : G →* Matrix ι ι F} {L : Lines G I F}
variable {P : Period B ν} {D : Rational κ P}

/-- The geometric Frobenius operator is the commuting product of an
absolute Frobenius power and a finite descent operator. The decomposition
of the filtered space uses its conjugate coefficient embeddings. -/
structure OneComponent (D : Rational κ P) (Φ M : Matrix (Fin n) (Fin n) F) where
  tower : IsScalarTower P.K P.L F
  fixes : ∀ i x, P.H.τ i (j D.field x) = j D.field x
  read : P.V →+ (Fin n → F)
  lift : Descent P
  finite : lift.op^[P.k] = id
  geometric : ∀ z, read (lift.move P.f z) = Φ *ᵥ read z
  nil : ∀ z, read (P.monodromy z) = M *ᵥ read z
  factor : ∀ i, ∃ (d : Descent P) (m : ℕ), ∀ z,
    onEntries (P.H.τ i).symm (P.H.split (1 ⊗ₜ[P.L] (1 ⊗ₜ[P.K] z)) i) = read (d.move m z)

namespace OneComponent
variable (C : OneComponent D Φ M)
omit [Fintype S]

theorem read_linear_power (z : P.V) :
    C.read (P.t z) = (Matrix.toLin' Φ ^ P.k) (C.read z) := by
  have h : Function.Semiconj C.read (C.lift.move P.f) (Matrix.toLin' Φ) :=
    fun x ↦ C.geometric x
  have e := h.iterate_right P.k z
  rw [C.lift.power C.finite] at e
  rw [Module.End.pow_apply]
  exact e

theorem read_mon (z : P.V) :
    (M * Φ) *ᵥ C.read z = ((q:F) • (Φ * M)) *ᵥ C.read z := by
  rw [← Matrix.mulVec_mulVec,← C.geometric,← C.nil,C.lift.monodromy D,
    map_nsmul,C.geometric,C.nil,← D.degree]
  rw [Matrix.smul_mulVec_assoc,← Matrix.mulVec_mulVec,Nat.cast_smul_eq_nsmul]

include C in
theorem embedding_isometric (i : S × P.J) (x : F) : ν.val (P.H.τ i x) = ν.val x := by
  letI := scalars D.field
  let σ : F ≃ₐ[ℚ_[p]] F := { P.H.τ i with commutes' := C.fixes i }
  exact D.invariant σ x

end OneComponent
end Spectral
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.RecoverCoefficientCoordinates
section


/-! # The scalar comparison obtained by cancelling the intermediate field -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet Polynomial
universe u v w
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000
open scoped TensorProduct
variable {K V F I : Type u} [Field K] [Field F] [Algebra K F] [AddCommGroup V] [Module K V]
    [Fintype I] {n q k : ℕ} {τ : I → F ≃+* F} {U : Submodule F (Fin n → F)}
    {ν : Slope F q} {Φ : Matrix (Fin n) (Fin n) F} {t : V →ₗ[K] V}
    {x : F} {E : Type v} [Field E] {A : Finset (Fin n)}
attribute [local instance] RingHomInvPair.of_ringEquiv
namespace Spectral

open BUFM.PositiveBG.SinglePlace.Hodge
variable {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F}
    {S : Type u} [Fintype S] {B : S → Filtration F n}

variable {M : Matrix (Fin n) (Fin n) F} {θ : Fin n → I → F}
    {R : Type u} {G ι : Type u} [Group G] [Fintype ι] [DecidableEq ι]
    {r : G →* Matrix ι ι F} {L : Lines G I F}
variable {P : Period B ν} {D : Rational κ P}
namespace OneComponent
variable (C : OneComponent D Φ M)
omit [Fintype S]

open TensorProduct.AlgebraTensorModule

def coordinates : (F ⊗[P.K] P.V) ≃ₗ[F] (S × P.J) → Fin n → F :=
  letI := C.tower
  (cancelBaseChange P.K P.L F F P.V).symm.trans P.H.split

theorem original (z : P.V) :
    C.coordinates (1 ⊗ₜ[P.K] z) = P.H.split (1 ⊗ₜ[P.L] (1 ⊗ₜ[P.K] z)) := by
  letI := C.tower
  rw [coordinates,LinearEquiv.trans_apply,cancelBaseChange_symm_tmul]

def component (i : S × P.J) (z : F ⊗[P.K] P.V) :=
  onEntries (P.H.τ i).symm (C.coordinates z i)

theorem factor_on (i : S × P.J) :
    ∃ (d : Descent P) (m : ℕ), ∀ z, C.component i (1 ⊗ₜ[P.K] z) = C.read (d.move m z) := by
  simpa only [component,C.original] using C.factor i

theorem pure (i : S × P.J) (u : F) (z : P.V) :
    C.component i (u ⊗ₜ[P.K] z) = (P.H.τ i).symm u • C.component i (1 ⊗ₜ[P.K] z) := by
  have he : u ⊗ₜ[P.K] z = u • ((1:F) ⊗ₜ[P.K] z) := by
    rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
  rw [he,component,map_smul,Pi.smul_apply,map_smulₛₗ]
  rfl

theorem add (i : S × P.J) (z y : F ⊗[P.K] P.V) :
    C.component i (z+y) = C.component i z + C.component i y := by
  simp only [component,map_add,Pi.add_apply]

theorem action (i : S × P.J) (z : F ⊗[P.K] P.V) :
    C.component i (P.t.baseChange F z) = (Matrix.toLin' Φ ^ P.k) (C.component i z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp [component]
  | add x y hx hy => rw [map_add,C.add,C.add,hx,hy,map_add]
  | tmul u z =>
    obtain ⟨d,m,hd⟩ := C.factor_on i
    rw [LinearMap.baseChange_tmul,C.pure,C.pure i u z,map_smul,hd,hd,d.along,C.read_linear_power]

end OneComponent
end Spectral
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.MonodromyOnEveryComponent
section


/-! # Monodromy in the conjugate components is determined up to a known scalar -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet Polynomial
universe u v w
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000
open scoped TensorProduct
variable {K V F I : Type u} [Field K] [Field F] [Algebra K F] [AddCommGroup V] [Module K V]
    [Fintype I] {n q k : ℕ} {τ : I → F ≃+* F} {U : Submodule F (Fin n → F)}
    {ν : Slope F q} {Φ : Matrix (Fin n) (Fin n) F} {t : V →ₗ[K] V}
    {x : F} {E : Type v} [Field E] {A : Finset (Fin n)}
attribute [local instance] RingHomInvPair.of_ringEquiv
namespace Spectral

open BUFM.PositiveBG.SinglePlace.Hodge
variable {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F}
    {S : Type u} [Fintype S] {B : S → Filtration F n}

variable {M : Matrix (Fin n) (Fin n) F} {θ : Fin n → I → F}
    {R : Type u} {G ι : Type u} [Group G] [Fintype ι] [DecidableEq ι]
    {r : G →* Matrix ι ι F} {L : Lines G I F}
variable {P : Period B ν} {D : Rational κ P}
namespace OneComponent
variable (C : OneComponent D Φ M)
omit [Fintype S]

theorem onto (i : S × P.J) : Function.Surjective (C.component i) := by
  intro v
  obtain ⟨z,hz⟩ := C.coordinates.surjective (fun _ ↦ onEntries (P.H.τ i) v)
  refine ⟨z,?_⟩
  rw [component,hz]
  exact funext fun l ↦ (P.H.τ i).symm_apply_apply _

theorem matrix_on (i : S × P.J) (z : F ⊗[P.K] P.V) :
    (M * Φ) *ᵥ C.component i z = ((q:F) • (Φ * M)) *ᵥ C.component i z := by
  induction z using TensorProduct.induction_on with
  | zero => simp [component]
  | add _ _ hx hy => rw [C.add,Matrix.mulVec_add,Matrix.mulVec_add,hx,hy]
  | tmul u z =>
    obtain ⟨d,m,he⟩ := C.factor_on i
    rw [C.pure,Matrix.mulVec_smul,Matrix.mulVec_smul,he,C.read_mon]

include C in
theorem relation : M * Φ = (q:F) • (Φ * M) := by
  let i : S × P.J := (Classical.choice P.labels,Classical.choice P.mult)
  apply Matrix.ext_of_mulVec_single
  intro k
  obtain ⟨z,hz⟩ := C.onto i (Pi.single k 1)
  rw [← hz,C.matrix_on]

def compatible : P.Compatible Φ where
  X := ⟨P.H.τ,C.embedding_isometric,C.coordinates,fun z i ↦ C.action i z⟩
  same := rfl
  basis z := (C.original z).symm

theorem proportional (i : S × P.J) :
    ∃ m : ℕ, ∀ z, M *ᵥ C.component i (1 ⊗ₜ[P.K] z) =
        (p^m : ℕ) • C.component i (1 ⊗ₜ[P.K] P.monodromy z) := by
  obtain ⟨d,m,he⟩ := C.factor_on i
  refine ⟨m,fun z ↦ ?_⟩
  rw [he,he,← C.nil,d.monodromy D,map_nsmul]

theorem aligned : Aligned C.compatible.X P.monodromy M := by
  intro i
  obtain ⟨m,he⟩ := C.proportional i
  haveI : CharZero F := charZero_of_injective_ringHom (f := j D.field) (j D.field).injective
  have hn : (↑(p^m) : F) ≠ 0 := by exact_mod_cast (pow_ne_zero m (Fact.out (p:=p.Prime)).ne_zero)
  refine ⟨(Units.mk0 _ hn)⁻¹,fun z ↦ ?_⟩
  change C.component i (1 ⊗ₜ[P.K] P.monodromy z) =
    (↑(p^m):F)⁻¹ • (M *ᵥ C.component i (1 ⊗ₜ[P.K] z))
  rw [he,← Nat.cast_smul_eq_nsmul F,inv_smul_smul₀ hn]

end OneComponent
end Spectral
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.OneFilteredSplitting
section


/-! # A single filtered splitting suffices for the ordinary period comparison -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet Polynomial
universe u v w
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000
open scoped TensorProduct
variable {K V F I : Type u} [Field K] [Field F] [Algebra K F] [AddCommGroup V] [Module K V]
    [Fintype I] {n q k : ℕ} {τ : I → F ≃+* F} {U : Submodule F (Fin n → F)}
    {ν : Slope F q} {Φ : Matrix (Fin n) (Fin n) F} {t : V →ₗ[K] V}
    {x : F} {E : Type v} [Field E] {A : Finset (Fin n)}
attribute [local instance] RingHomInvPair.of_ringEquiv
namespace Spectral

open BUFM.PositiveBG.SinglePlace.Hodge
variable {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F}
    {S : Type u} [Fintype S] {B : S → Filtration F n}

variable {M : Matrix (Fin n) (Fin n) F} {θ : Fin n → I → F}
    {R : Type u} {G ι : Type u} [Group G] [Fintype ι] [DecidableEq ι]
    {r : G →* Matrix ι ι F} {L : Lines G I F}
variable {P : Period B ν} {D : Rational κ P}
variable [Group I] {u : I →* G} {ε : I → F} {a : ℕ → F}

theorem simple_on_indices (h : ∀ i j : Fin n, a i.val = a j.val → i = j)
    (hc : Φ * diag n a = diag n a * Φ) (hu : IsNilpotent (Φ - diag n a)) :
    Φ = diag n a := by
  have he : Φ = diagonal (fun i ↦ Φ i i) := by
    ext i j
    by_cases e : i = j
    · subst j
      rw [diagonal_apply_eq]
    rw [diagonal_apply_ne _ e]
    have ht := congrArg (fun X : Matrix (Fin n) (Fin n) F ↦ X i j) hc
    dsimp only [diag] at ht
    rw [mul_diagonal,diagonal_mul,mul_comm] at ht
    exact Classical.byContradiction fun hn ↦ e
      (h i j (mul_right_cancel₀ hn ht.symm))
  obtain ⟨d,hd⟩ := hu
  unfold diag at hd
  rw [he,diagonal_sub,diagonal_pow] at hd
  rw [he]
  apply congrArg diagonal
  funext i
  have e := congrArg (fun X : Matrix (Fin n) (Fin n) F ↦ X i i) hd
  dsimp only at e
  rw [diagonal_apply_eq,Matrix.zero_apply,Pi.pow_apply] at e
  exact sub_eq_zero.mp (Classical.byContradiction fun h₀ ↦ pow_ne_zero d h₀ e)

def OneComponent.ambient (C : OneComponent D Φ M) (h : P.forget.WeaklyAdmissible ⊤) :
    Ambient κ B ν Φ := ⟨P,h,D,C.compatible⟩

/-- The data of the inverse period functor and one component of the
Weil module. The comparison only uses the splitting of the filtration. -/
structure FilteredComponent (κ : ℤ_[p] →+* F) (r : G →* Matrix ι ι F)
    (u : I →* G) (ε : I → F) (ν : Slope F q)
    (Φ : Matrix (Fin n) (Fin n) F) (θ : Fin n → I → F) where
  S : Type u
  [labels : Fintype S]
  B : S → Filtration F n
  P : Period B ν
  D : Rational κ P
  weak : P.forget.WeaklyAdmissible ⊤
  M : Matrix (Fin n) (Fin n) F
  C : OneComponent D Φ M
  L : Lines G I F
  realize : (C.ambient weak).Inverse M θ r L
  laws : CharacterLaws u ε L

attribute [instance] FilteredComponent.labels

omit [Fintype I] in
def FilteredComponent.inBasis (C : FilteredComponent κ r u ε ν (diag n a) θ) :
    InOneBasis κ r u ε ν a θ where
  M := C.M
  monodromy := C.C.relation
  S := C.S
  B := C.B
  Y := C.C.ambient C.weak
  inBasis := C.C.aligned
  L := C.L
  realize := C.realize
  laws := C.laws

end Spectral
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.SemilinearPeriodModule
section



/-! # The period module in terms of semilinear data and Hodge numbers -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet Polynomial
universe u v w
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000
open scoped TensorProduct
variable {K V F I : Type u} [Field K] [Field F] [Algebra K F] [AddCommGroup V] [Module K V]
    [Fintype I] {n q k : ℕ} {τ : I → F ≃+* F} {U : Submodule F (Fin n → F)}
    {ν : Slope F q} {Φ : Matrix (Fin n) (Fin n) F} {t : V →ₗ[K] V}
    {x : F} {E : Type v} [Field E] {A : Finset (Fin n)}
attribute [local instance] RingHomInvPair.of_ringEquiv
namespace Spectral

open BUFM.PositiveBG.SinglePlace.Hodge
variable {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F}
    {S : Type u} [Fintype S] {B : S → Filtration F n}

variable {M : Matrix (Fin n) (Fin n) F} {θ : Fin n → I → F}
    {R : Type u} {G ι : Type u} [Group G] [Fintype ι] [DecidableEq ι]
    {r : G →* Matrix ι ι F} {L : Lines G I F}
variable {P : Period B ν} {D : Rational κ P}

open scoped Classical
variable [Algebra ℚ_[p] F] [Normal ℚ_[p] F]

/-- The filtered module with descent and one chosen realization of its
Weil parameter. The remaining embeddings are constructed from the
action of the Galois group on the coefficient field. -/
structure Description (κ : ℤ_[p] →+* F) (ν : Slope F q)
    (Φ M : Matrix (Fin n) (Fin n) F) where
  field : CompletionData κ
  agrees : ∀ x, algebraMap ℚ_[p] F x = j field x
  unit : ∀ z, ‖field.i z‖ = 1 → ν.val z = 0
  X : Coefficient.Source ℚ_[p] F n
  regular : X.regular
  degree : q = p ^ X.f
  relation : ∀ z, X.monodromy (X.φ z) = (p:X.K) • X.φ (X.monodromy z)
  geometric : ∀ z, X.read (X.op X.lift (X.φ^[X.f] z)) = Φ *ᵥ X.read z
  nil : ∀ z, X.read (X.monodromy z) = M *ᵥ X.read z

namespace Description
variable (A : Description κ ν Φ M)

def period : Period (A.X.flags A.regular) ν where
  labels := inferInstance
  K := A.X.K
  L := A.X.L
  V := A.X.V
  φ := A.X.φ
  inj := A.X.φ.injective
  monodromy := A.X.monodromy
  f := A.X.f
  residue := A.X.residue
  k := A.X.k
  positive := A.X.pos
  t := A.X.linearPower
  power _ := rfl
  J := A.X.H
  H := (A.X.decompose A.regular).filtered

def rational : Rational κ A.period where
  field := A.field
  unit := A.unit
  ι := algebraMap ℚ_[p] A.X.K
  tower x := (IsScalarTower.algebraMap_apply ℚ_[p] A.X.K F x).symm.trans (A.agrees x)
  degree := A.degree
  add := map_add A.X.φ
  lin a z := (A.X.semi _ z).trans (congrArg (fun u : A.X.K ↦ u • A.X.φ z) (A.X.σ.commutes a))
  relation := A.relation

def operator (b : A.X.H) : Descent A.period where
  op := (A.X.op b).toAddMonoidHom
  frob := A.X.frob b
  mon := A.X.mon b

def component : OneComponent A.rational Φ M where
  tower := A.X.incl
  fixes i x := by
    change Coefficient.twist F A.X.H i (j A.field x) = j A.field x
    rw [← A.agrees,Coefficient.over_base]
  read := A.X.read.toAddMonoidHom
  lift := A.operator A.X.lift
  finite := A.X.kills
  geometric z := by
    change A.X.read (A.X.φ^[A.X.f] (A.X.op A.X.lift z)) = Φ *ᵥ A.X.read z
    rw [(A.X.frob A.X.lift).iterate_left,A.geometric]
  nil := A.nil
  factor i := ⟨A.operator i.2,A.X.height i.1.out,A.X.factor A.regular i⟩

end Description
end Spectral
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.GaloisLabelComparison
section


/-! # Semilinear comparison prior to the splitting of either period space -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet Polynomial
universe u v w
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000
open scoped TensorProduct
variable {K V F I : Type u} [Field K] [Field F] [Algebra K F] [AddCommGroup V] [Module K V]
    [Fintype I] {n q k : ℕ} {τ : I → F ≃+* F} {U : Submodule F (Fin n → F)}
    {ν : Slope F q} {Φ : Matrix (Fin n) (Fin n) F} {t : V →ₗ[K] V}
    {x : F} {E : Type v} [Field E] {A : Finset (Fin n)}
attribute [local instance] RingHomInvPair.of_ringEquiv
namespace Spectral

open BUFM.PositiveBG.SinglePlace.Hodge
variable {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F}
    {S : Type u} [Fintype S] {B : S → Filtration F n}

variable {M : Matrix (Fin n) (Fin n) F} {θ : Fin n → I → F}
    {R : Type u} {G ι : Type u} [Group G] [Fintype ι] [DecidableEq ι]
    {r : G →* Matrix ι ι F} {L : Lines G I F}
variable {P : Period B ν} {D : Rational κ P}
variable [Group I] {u : I →* G} {ε : I → F} {a : ℕ → F}

open scoped Classical

structure LabelledComparison (κ : ℤ_[p] →+* F) (r : G →* Matrix ι ι F)
    (u : I →* G) (ε : I → F) (ν : Slope F q)
    (Φ : Matrix (Fin n) (Fin n) F) (θ : Fin n → I → F) where
  [scalar : Algebra ℚ_[p] F]
  [normal : Normal ℚ_[p] F]
  M : Matrix (Fin n) (Fin n) F
  A : Description κ ν Φ M
  weak : A.period.forget.WeaklyAdmissible ⊤
  L : Lines G I F
  realize : (A.component.ambient weak).Inverse M θ r L
  laws : CharacterLaws u ε L

def LabelledComparison.filtered (C : LabelledComparison κ r u ε ν Φ θ) :
    FilteredComponent κ r u ε ν Φ θ := by
  letI := C.scalar
  letI := C.normal
  exact {
    S := C.A.X.Label
    B := C.A.X.flags C.A.regular
    P := C.A.period
    D := C.A.rational
    weak := C.weak
    M := C.M
    C := C.A.component
    L := C.L
    realize := C.realize
    laws := C.laws }

end Spectral
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.IntrinsicTransport
section



/-! # Intrinsic subobjects are preserved in both directions by each transport -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet Polynomial
universe u v w
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000
open scoped TensorProduct
variable {K V F I : Type u} [Field K] [Field F] [Algebra K F] [AddCommGroup V] [Module K V]
    [Fintype I] {n q k : ℕ} {τ : I → F ≃+* F} {U : Submodule F (Fin n → F)}
    {ν : Slope F q} {Φ : Matrix (Fin n) (Fin n) F} {t : V →ₗ[K] V}
    {x : F} {E : Type v} [Field E] {A : Finset (Fin n)}
attribute [local instance] RingHomInvPair.of_ringEquiv
namespace Spectral

open BUFM.PositiveBG.SinglePlace.Hodge
variable {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* F}
    {S : Type u} [Fintype S] {B : S → Filtration F n}

variable {M : Matrix (Fin n) (Fin n) F} {θ : Fin n → I → F}
    {R : Type u} {G ι : Type u} [Group G] [Fintype ι] [DecidableEq ι]
    {r : G →* Matrix ι ι F} {L : Lines G I F}
variable {P : Period B ν} {D : Rational κ P}

open scoped Classical
variable [Algebra ℚ_[p] F] [Normal ℚ_[p] F]

namespace Description
variable (Y : Description κ ν Φ M) {C C' : Submodule Y.X.K Y.X.V}

theorem admissible_actions (a : Y.rational.Intrinsic C) : Y.X.invariant C := by
  constructor
  · intro b
    exact a (Y.X.act b) (map_add _) (fun r (z : Y.X.V) ↦ map_smul (Y.X.act b) (algebraMap ℚ_[p] Y.X.K r) z)
      ((Y.X.coeff_frob b).symm.iterate_right (Y.X.f * Y.X.k))
  · intro j
    exact a (Y.X.op j) (map_add _) (Y.X.op_linear j)
      ((Y.X.frob j).symm.iterate_right (Y.X.f * Y.X.k))

theorem image_equal (a : Y.rational.Intrinsic C) (g : Y.X.V ≃+ Y.X.V)
    (lin : ∀ r : ℚ_[p], ∀ z, g (algebraMap ℚ_[p] Y.X.K r • z) = algebraMap ℚ_[p] Y.X.K r • g z)
    (comm : Function.Commute g Y.X.φ) :
    g '' (C : Set Y.X.V) = (C : Set Y.X.V) := by
  have fixed : Function.Commute g Y.X.linearPower := comm.iterate_right (Y.X.f * Y.X.k)
  have inverse : Function.Commute g.symm Y.X.linearPower := by
    intro z
    apply g.injective
    rw [g.apply_symm_apply,fixed,g.apply_symm_apply]
  have back (r : ℚ_[p]) (z : Y.X.V) :
      g.symm (algebraMap ℚ_[p] Y.X.K r • z) = algebraMap ℚ_[p] Y.X.K r • g.symm z := by
    rw [g.symm_apply_eq,lin,g.apply_symm_apply]
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact a g (map_add _) lin fixed z hz
  · intro hx
    exact ⟨_,a g.symm (map_add _) back inverse x hx,g.apply_symm_apply x⟩

theorem transport (a : Y.rational.Intrinsic C) (j : Y.X.H) (m : ℕ) :
    (fun x ↦ Y.X.φ^[m] (Y.X.op j x)) '' (C : Set Y.X.V) = (C : Set Y.X.V) := by
  induction m with
  | zero => exact Y.image_equal a _ (Y.X.op_linear j) (Y.X.frob j).symm
  | succ m ih =>
    simp only [Function.iterate_succ_apply']
    rw [← Set.image_image,ih]
    exact Y.image_equal a _ Y.X.phi_linear (fun _ ↦ rfl)

end Description
end Spectral
end BUFM.Periods.Weil.Splitting

end
end
