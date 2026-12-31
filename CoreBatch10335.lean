import CoreBatch10329
import CoreBatch00743
import CoreBatch00198
import CoreBatch10291
import CoreBatch00742
import CoreBatch10308


-- Positive.MonodromyFromInertia
section


/-! # Scalar transport of the monodromy comparison -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock
namespace SinglePlace
open BaseChange.LocalComparison
namespace ScalarTransport
variable {k Ω : Type u} [Field k] [Field Ω] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {n : ℕ} (e : k ≃+* ℂ) (B : GL (Fin (Fintype.card ι)) ℂ)

open BaseChange.Satake

theorem related (f : Ω ≃+* ℂ) (i : k ≃+* Ω) (he : ∀ x, f (i x) = e x)
    (N : Matrix ι ι Ω) (X : Square (Fintype.card ι))
    (h : Transport (raw f N) X) :
    MonodromyAt i.toRingHom (operator e B X) N := by
  let M := Matrix.toLinAlgEquiv'.symm (operator e B X)
  have hm : B.val * raw e M * B⁻¹.val = X :=
    (coordinates e B).apply_symm_apply X
  obtain ⟨a,P,hP⟩ := semiconjugate _ _ _ B hm h
  let d := (raw f : Matrix ι ι Ω ≃+* Square (Fintype.card ι))
  let l := Units.map f.symm.toMonoidHom a
  let Q := Units.map d.symm.toMonoidHom P
  have hl : f l.val = a.val := f.apply_symm_apply _
  have hq : raw f Q.val = P.val := d.apply_symm_apply _
  refine ⟨l,Q,?_⟩
  apply d.injective
  change raw f (Q.val * i.toRingHom.mapMatrix M) = raw f ((l.val • N) * Q.val)
  rw [map_mul,map_mul,raw_smul,scalar_agreement e f i M he,hq,hl]
  exact hP

end ScalarTransport
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.OpenTameCoordinate
section



/-! # Restriction of the tame character to a subgroup killing finite inertia -/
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

open DescentPrime Primes.Marking.Ambient.Projection
variable {D : Definite Q (Fintype.card ι)} {M : SplitComponents ι D} {π : D.linear}

namespace LocalComparison
variable {y : Place N} {w : RootIdeal N}

open ScalarTransport
namespace TamePart
variable {z : Frobenius N} {α : inertia w →* GL (Fin (Fintype.card ι)) ℂ}
    {X : Square (Fintype.card ι)}

/-- Arithmetic Frobenius acts on the tame coordinate by the residue
cardinality. -/
def Scaled (z : Frobenius N) (l : inertia z.w →* Multiplicative ℂ) : Prop :=
  ∀ u, ∃ v, v.val = z.φ * u.val * z.φ⁻¹ ∧
    (l v).toAdd = (Primes.norm z.v : ℂ) * (l u).toAdd

def part (H : OpenNormalSubgroup (GK N)) (w : RootIdeal N) :=
  inertia w ⊓ H.toSubgroup

theorem nonzero (H : OpenNormalSubgroup (GK N)) (w : RootIdeal N) :
    ((part H w).subgroupOf (inertia w)).index ≠ 0 := by
  haveI := compact_inertia w
  have ho : IsOpen (((part H w).subgroupOf (inertia w)) : Set (inertia w)) := by
    have he : (((part H w).subgroupOf (inertia w)) : Set (inertia w)) =
        Subtype.val ⁻¹' (H.toSubgroup : Set (GK N)) := by
      ext x
      exact ⟨fun h ↦ h.2,fun h ↦ ⟨x.prop,h⟩⟩
    rw [he]
    exact H.isOpen'.preimage continuous_subtype_val
  haveI := Subgroup.quotient_finite_of_isOpen _ ho
  exact Subgroup.index_ne_zero_of_finite

omit [NumberField N] in
theorem power (l : inertia w →* Multiplicative ℂ) (u) (m : ℕ) :
    (l (u ^ m)).toAdd = (m : ℂ) * (l u).toAdd := by
  induction m with
  | zero =>
    rw [pow_zero,map_one,Nat.cast_zero,zero_mul]
    rfl
  | succ m ih =>
    rw [pow_succ,map_mul,Nat.cast_succ,add_mul,one_mul,← ih]
    rfl

def restrict (H : OpenNormalSubgroup (GK N)) (w : RootIdeal N) :
    part H w →* inertia w := Subgroup.inclusion inf_le_left

theorem moves (H : OpenNormalSubgroup (GK N))
    {l : inertia w →* Multiplicative ℂ} (h : l ≠ 1) :
    ∃ u, (l (restrict H w u)).toAdd ≠ 0 := by
  obtain ⟨u,hu⟩ : ∃ u, (l u).toAdd ≠ 0 := by
    by_contra! h₀
    exact h (MonoidHom.ext fun u ↦ congrArg Multiplicative.ofAdd (h₀ u))
  obtain ⟨m,hm,_,he⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (nonzero H w) u
  refine ⟨⟨(u^m).val,he⟩,?_⟩
  change (l (u ^ m)).toAdd ≠ 0
  rw [power]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') hu

end TamePart

end LocalComparison

end BaseChange

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.TameFormulaOnKernel
section


/-! # Tame exponential on a Frobenius-stable open subgroup -/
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

open DescentPrime Primes.Marking.Ambient.Projection
variable {D : Definite Q (Fintype.card ι)} {M : SplitComponents ι D} {π : D.linear}

namespace LocalComparison
variable {y : Place N} {w : RootIdeal N}

open ScalarTransport
namespace TamePart
variable {z : Frobenius N} {α : inertia w →* GL (Fin (Fintype.card ι)) ℂ}
    {X : Square (Fintype.card ι)}

omit [NumberField N] in
theorem stable (H : OpenNormalSubgroup (GK N)) {l : inertia z.w →* Multiplicative ℂ}
    (h : Scaled z l) (u : part H z.w) :
    ∃ v : part H z.w, v.val = z.φ * u.val * z.φ⁻¹ ∧
      (l (restrict H z.w v)).toAdd =
        (Primes.norm z.v : ℂ) * (l (restrict H z.w u)).toAdd := by
  obtain ⟨a,ha,he⟩ := h (restrict H z.w u)
  have hb : a.val ∈ H.toSubgroup := by
    rw [ha]
    exact H.isNormal'.conj_mem u.val u.prop.2 z.φ
  exact ⟨⟨a.val,a.prop,hb⟩,ha,he⟩

omit [CharZero V.D] [Fact p.Prime] [NumberField N]
variable (h : InertiaFormula c t α X) (H : OpenNormalSubgroup (GK N))
    (hH : ∀ g, g.val ∈ H.toSubgroup → α g = 1)

include hH in
theorem small (u : part H w) :
    h.basis.val * raw c.j.symm (t u.val).val * h.basis⁻¹.val =
      series ((h.tame (restrict H w u)).toAdd • X) := by
  have he := h.comparison (restrict H w u)
  rw [hH _ u.prop.2,Units.val_one,one_mul] at he
  exact he

include hH in
theorem factors (a b : part H w)
    (he : c.j (h.tame (restrict H w a)).toAdd = c.j (h.tame (restrict H w b)).toAdd) :
    t a.val = t b.val := by
  have h₁ := small h H hH a
  rw [c.j.injective he,← small h H hH b] at h₁
  apply Units.ext
  apply (raw c.j.symm).injective
  exact (conjugation h.basis).injective h₁

end TamePart

end LocalComparison

end BaseChange

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.TameComparisonFromWeil
section


/-! # Obtaining the smaller inertia comparison from a full local parameter -/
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

open DescentPrime Primes.Marking.Ambient.Projection
variable {D : Definite Q (Fintype.card ι)} {M : SplitComponents ι D} {π : D.linear}

namespace LocalComparison
variable {y : Place N} {w : RootIdeal N}

open ScalarTransport
namespace TamePart
variable {z : Frobenius N} {α : inertia w →* GL (Fin (Fintype.card ι)) ℂ}
    {X : Square (Fintype.card ι)}

variable {Ω : Type u} [Field Ω]

omit [Fact p.Prime] in
theorem comparison (P : Packet N (Fintype.card ι)) (z : Frobenius N)
    (h : InertiaFormula c t (P.finitePart.act z.v z.w z.frob.1) X) (hl : Scaled z h.tame)
    (hn : X ^ Fintype.card ι = 0)
    (i : Coefficient.Closure V.D ≃+* Ω) (f : Ω ≃+* ℂ)
    (he : ∀ a, f (i a) = c.j.symm a) (A : Matrix ι ι Ω)
    (ha : Satake.Transport (raw f A) X) :
    Nonempty (SinglePlace.LocalComparison i.toRingHom t z A) := by
  obtain ⟨H,hH⟩ := P.finitePart.onePlace z.v z.w z.frob.1
  refine ⟨{
    U := part H z.w
    inside := inf_le_left
    t := fun u ↦ c.j (h.tame (restrict H z.w u)).toAdd
    add := ?_
    moves := ?_
    stable := ?_
    factors := factors h H hH
    M := operator c.j.symm h.basis X
    expansion := ?_
    index := nonzero H z.w
    nil := ScalarTransport.nil _ _ _ hn
    related := related _ _ f i he A X ha }⟩
  · intro x y
    rw [map_mul,map_mul,← map_add]
    rfl
  · obtain ⟨u,hu⟩ := moves H h.nontrivial
    exact ⟨u,fun hh ↦ hu (c.j.injective (hh.trans (map_zero _).symm))⟩
  · intro u
    obtain ⟨v,hv,hv'⟩ := stable H hl u
    exact ⟨v,hv,by rw [hv',map_mul,map_natCast]⟩
  intro u
  exact ⟨_,_,pull c.j.symm h.basis X _ _ (small h H hH u)⟩

end TamePart

end LocalComparison

end BaseChange

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.PacketWeilParameters
section


/-! # Weil operators, monodromy and the Galois comparison away from the coefficient prime -/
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

open DescentPrime Primes.Marking.Ambient.Projection
variable {D : Definite Q (Fintype.card ι)} {M : SplitComponents ι D} {π : D.linear}

namespace LocalComparison
variable {y : Place N} {w : RootIdeal N}

/-- The twist by the absolute value to the power (1-n)/2 is included in Φ.
The Weil action on inertia is stored in the underlying packet. -/
structure Operators (P : Packet N n) where
  Φ : Frobenius N → Square n
  mon : ∀ (y : Place N) (w : RootIdeal N), Above w y → Square n
  nil : ∀ y w hw, IsNilpotent (mon y w hw)
  values : AtGood fun z : Frobenius N ↦ ∀ a : ℕ, 0 < a →
    P.powerSum z.v a = ((Φ z)^a).trace

namespace Operators
variable {B : Operators P}

/-- This is the unramified criterion for a Weil--Deligne parameter.
Both the monodromy and the finite inertia part are tested. -/
def spherical (B : Operators P) (y : Place N) :=
  ∀ w hw, B.mon y w hw = 0 ∧ P.finitePart.act y w hw = 1

/-- The local-global theorem at all primes away from the coefficient prime,
projected to the inertia formula and the polynomial of geometric Frobenius. -/
structure Galois (B : Operators P) (c : Coefficient.Comparison V.D)
    (t : GK N →* GL ι (Coefficient.Closure V.D)) : Prop where
  semi : Semisimple t.range
  continuous : letI := Valued.mk' c.A.valuation
               Continuous fun g ↦ (t g).val
  inertial : ∀ y : Place N, Primes.below y ≠ p → ∀ w hw,
    Nonempty (InertiaFormula c t (P.finitePart.act y w hw) (B.mon y w hw))
  frobenius : ∀ z : Frobenius N, Primes.below z.v ≠ p →
    (t z.φ⁻¹).val.charpoly = Polynomial.map c.j.toRingHom (B.Φ z).charpoly

omit [CharZero V.D] [Fact p.Prime] in
theorem Galois.spherical (a : B.Galois c t) (hy : Primes.below y ≠ p)
    (hu : Primes.Unramified t y) : B.spherical y := by
  intro w hw
  obtain ⟨d⟩ := a.inertial y hy w hw
  exact d.trivial hw (P.finitePart.lc _ _ _) (B.nil _ _ _) hu

end Operators

end LocalComparison

end BaseChange

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.PacketFromFrobenius
section



/-! # The Frobenius polynomials give all required good traces -/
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

open DescentPrime Primes.Marking.Ambient.Projection
variable {D : Definite Q (Fintype.card ι)} {M : SplitComponents ι D} {π : D.linear}

namespace LocalComparison
variable {y : Place N} {w : RootIdeal N}

omit [LinearOrder ι] in
theorem trace_polynomial {E : Type u} [Field E] [IsAlgClosed E] [DecidableEq ι]
    {A : Matrix ι ι E} {B : Square n} (j : ℂ →+* E)
    (h : A.charpoly = Polynomial.map j B.charpoly) : A.trace = j B.trace := by
  have ht : j B.trace = (B.map j).trace := by
    simp [Matrix.trace]
  rw [ht,Matrix.trace_eq_sum_roots_charpoly,Matrix.trace_eq_sum_roots_charpoly (B.map j),
    Matrix.charpoly_map,h]

namespace Operators
variable {B : Operators P}

omit [CharZero V.D] [Fact p.Prime] in
theorem Galois.attached (a : B.Galois c t) : BaseChange.Attached c P t := by
  refine ⟨a.semi,?_,?_⟩
  · letI := Valued.mk' c.A.valuation
    exact a.continuous.matrix_trace
  obtain ⟨S,hS,h⟩ := B.values
  refine ⟨_,hS.union (RationalSet.finite N (Set.finite_singleton p)),?_⟩
  intro z hz
  have hm : Primes.below z.v ≠ p := fun he ↦ hz (Or.inr he)
  rw [h z (fun he ↦ hz (Or.inl he)) 1 Nat.one_pos,pow_one]
  exact trace_polynomial _ (a.frobenius z hm)

end Operators

end LocalComparison

end BaseChange

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.TransportSatakeRoots
section


/-! # Transport of the positive square-root normalization at a degree-one place -/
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

open DescentPrime Primes.Marking.Ambient.Projection
variable {D : Definite Q (Fintype.card ι)} {M : SplitComponents ι D} {π : D.linear}

namespace LocalComparison
variable {y : Place N} {w : RootIdeal N}

/-- The unramified local Langlands normalization on the complex side. -/
def normalized (f : Frobenius N) (a : ι → ℂ) : Matrix ι ι ℂ :=
  ((Real.sqrt (Primes.norm f.v) : ℝ) : ℂ) ^ (Fintype.card ι - 1) • diagonal a

omit [NumberField N] [Algebra L N] in
theorem normalized_map {E : Type u} [Field E] (j : ℂ →+* E)
    (z : Frobenius L) (f : Frobenius N) (a : ι → ℂ)
    (hn : Primes.norm f.v = Primes.norm z.v) :
    (normalized f a).map j =
      (ComplexRoots.root j z.v).val ^ (Fintype.card ι - 1) •
        diagonal (fun k ↦ j (a k)) := by
  ext x y
  by_cases h : x = y
  · subst y
    simp [normalized,ComplexRoots.root,hn]
  simp [normalized,h]

omit [NumberField N] [Algebra L N] in
theorem normalized_polynomial {E : Type u} [Field E] (j : ℂ ≃+* E)
    {A : Matrix ι ι E} {R : Square (Fintype.card ι)}
    (z : Frobenius L) (f : Frobenius N) (a : ι → ℂ)
    (hn : Primes.norm f.v = Primes.norm z.v)
    (h : A.charpoly = Polynomial.map j.toRingHom R.charpoly)
    (hc : R.charpoly = (normalized f a).charpoly) :
    A.charpoly = ((ComplexRoots.root j.toRingHom z.v).val ^ (Fintype.card ι - 1) •
      diagonal (fun k ↦ j (a k))).charpoly := by
  rw [h,hc,← Matrix.charpoly_map,normalized_map _ z _ _ hn]
  rfl

end LocalComparison

end BaseChange

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.LocalLanglandsTests
section


/-! # Local Langlands tests on the complex side, independent of the coefficient field -/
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

open DescentPrime Primes.Marking.Ambient.Projection
variable {D : Definite Q (Fintype.card ι)} {M : SplitComponents ι D} {π : D.linear}

namespace LocalComparison
variable {y : Place N} {w : RootIdeal N}

namespace Operators
variable {B : Operators P}

/-- A single Jordan block has nilpotence index equal to the dimension. -/
def full (B : Operators P) (y : Place N) :=
  ∀ w hw, (B.mon y w hw) ^ (Fintype.card ι - 1) ≠ 0

def over (a : Place N → Prop) (L : Type u) [Field L] [NumberField L] [Algebra L N] (v : Place L) : Prop :=
  ∀ y : Place N, Reduction.below L y = v → a y

/-- These tests only concern the complex representation and its local
Langlands parameters. Both predicates and the Satake multiset on the
linear group are independent of any p-adic comparison. -/
structure LocalLanglands (B : Operators P) (M : SplitComponents ι D) (π : D.linear) : Prop where
  spherical : ∀ v, D.unramified v (D.atPlace π v) ↔ over B.spherical L v
  iwahori : ∀ v, M.iwahori v (D.atPlace π v) ↔ TrivialOver Q P.finitePart v
  steinberg : ∀ v, M.steinberg v (D.atPlace π v) ↔
    TrivialOver Q P.finitePart v ∧ over B.full L v
  satake : ∀ (z : Frobenius L) (f : Frobenius N), B.spherical f.v →
    f.w = Q.transfer z.w → Reduction.below L f.v = z.v → Primes.norm f.v = Primes.norm z.v →
    (B.Φ f).charpoly = (normalized f (M.roots z (D.atPlace π z.v))).charpoly

omit [CharZero V.D] [Fact p.Prime] in
theorem Galois.unramified (a : B.Galois c t) (h : B.LocalLanglands M π) (v : Place L)
    (hv : Primes.below v ≠ p)
    (hu : ∀ y : Place N, Reduction.below L y = v → Primes.Unramified t y) :
    D.unramified v (D.atPlace π v) := by
  apply (h.spherical v).mpr
  intro y hy
  apply a.spherical _ (hu y hy)
  rwa [← RationalSet.same L y,hy]

omit [Fact p.Prime] in
theorem LocalLanglands.special (h : B.LocalLanglands M π)
    (hp : ∀ y : Place N, Primes.below y = p → B.full y)
    (v : Place L) (hv : Primes.below v = p) (ht : TrivialOver Q P.finitePart v) :
    M.steinberg v (D.atPlace π v) := by
  apply (h.steinberg v).mpr
  refine ⟨ht,?_⟩
  intro y hy
  exact hp y (by rw [← RationalSet.same L y,hy,hv])

end Operators

end LocalComparison

end BaseChange

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.WeilFamilyAtAllPlaces
section




/-! # One system of local Weil parameters before fixing a Galois comparison -/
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

open DescentPrime Primes.Marking.Ambient.Projection
variable {D : Definite Q (Fintype.card ι)} {M : SplitComponents ι D} {π : D.linear}

namespace LocalComparison
variable {y : Place N} {w : RootIdeal N}

open ScalarTransport
namespace Common
variable {R : Satake.Data N (Fintype.card ι)} {Ω : Type u} [Field Ω]
    {f : Ω ≃+* ℂ} {a : ParameterData N ι Ω} {z : Frobenius N}

/-- The normalized local Weil parameters give a polynomial on every choice
of geometric Frobenius. Their inertia actions and nilpotent operators are
fixed before choosing a coefficient prime. -/
structure Weil (R : Satake.Data N n) where
  Φ : Frobenius N → Square n
  nil : ∀ v, R.monodromy v ^ n = 0
  good : AtGood fun z : Frobenius N ↦ (Φ z).charpoly = (R.good z.v).val.charpoly ∧
    R.monodromy z.v = 0 ∧ ∀ w hw, R.finitePart.act z.v w hw = 1

def ops {R : Satake.Data N n} (W : Weil R) : Operators R.packet where
  Φ := W.Φ
  mon y _ _ := R.monodromy y
  nil y _ _ := ⟨n,W.nil y⟩
  values := by
    haveI : Nonempty (Fin n) := ⟨⟨0,R.positive⟩⟩
    obtain ⟨D,hD,hd⟩ := W.good
    exact ⟨D,hD,fun z hz m _ ↦ TracePairing.powers_of_characteristic (hd z hz).1.symm m⟩

omit [NumberField N] [LinearOrder ι] in
theorem index (W : Weil R) (h : R.full p) (hy : Primes.below y = p) :
    (ops W).full y := by
  intro w hw
  exact (h y ((not_iff_not.mp below_ne).mp hy)).2 _ (Nat.sub_lt R.positive Nat.one_pos)

end Common

end LocalComparison

end BaseChange

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.AtOneComparison
section


/-! # A single Galois realization with its full inertia expansion away from the coefficient prime -/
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

open DescentPrime Primes.Marking.Ambient.Projection
variable {D : Definite Q (Fintype.card ι)} {M : SplitComponents ι D} {π : D.linear}

namespace LocalComparison
variable {y : Place N} {w : RootIdeal N}

open ScalarTransport
namespace Common
variable {R : Satake.Data N (Fintype.card ι)} {Ω : Type u} [Field Ω]
    {f : Ω ≃+* ℂ} {a : ParameterData N ι Ω} {z : Frobenius N}

variable {W : Weil R}

/-- The homogeneous tame coordinate at each prime has the usual Frobenius
action. In particular the comparison is made before restriction to the
kernel of the finite part of the local parameter. -/
structure Realization (W : Weil R) (c : Coefficient.Comparison V.D)
    (t : GK N →* GL ι (Coefficient.Closure V.D)) : Prop where
  semi : Semisimple t.range
  continuous : letI := Valued.mk' c.A.valuation
               Continuous fun g ↦ (t g).val
  inertial : ∀ z : Frobenius N, Primes.below z.v ≠ p →
    ∃ h : InertiaFormula c t (R.finitePart.act z.v z.w z.frob.1) (R.monodromy z.v),
      TamePart.Scaled z h.tame
  frobenius : ∀ z : Frobenius N, Primes.below z.v ≠ p →
    (t z.φ⁻¹).val.charpoly = Polynomial.map c.j.toRingHom (W.Φ z).charpoly

omit [Fact p.Prime] [CharZero V.D] in
theorem Realization.galois (E : Arithmetic.{u}) (h : Realization W c t) :
    (ops W).Galois c t := by
  refine ⟨h.semi,h.continuous,fun y hy w hw ↦ ?_,h.frobenius⟩
  obtain ⟨g,hg⟩ := E.fields.frobenius N y w hw
  obtain ⟨h',_⟩ := h.inertial ⟨y,w,g,hg⟩ hy
  exact ⟨h'⟩

omit [Fact p.Prime] in
theorem Realization.comparison (h : Realization W c t)
    (i : Closure V.D ≃+* Ω) (he : ∀ x, f (i x) = c.j.symm x)
    (A : Matrix ι ι Ω) (ha : Satake.Transport (raw f A) (R.monodromy z.v))
    (hz : Primes.below z.v ≠ p) :
    Nonempty (SinglePlace.LocalComparison i.toRingHom t z A) := by
  obtain ⟨hh,hl⟩ := h.inertial z hz
  exact TamePart.comparison R.packet z hh hl (W.nil z.v) i f he A ha

end Common

end LocalComparison

end BaseChange

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.GoodInertiaEquation
section


/-! # Unramified Galois action at the good local parameters -/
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

open DescentPrime Primes.Marking.Ambient.Projection
variable {D : Definite Q (Fintype.card ι)} {M : SplitComponents ι D} {π : D.linear}

namespace LocalComparison
variable {y : Place N} {w : RootIdeal N}

open ScalarTransport
namespace Common
variable {R : Satake.Data N (Fintype.card ι)} {Ω : Type u} [Field Ω]
    {f : Ω ≃+* ℂ} {a : ParameterData N ι Ω} {z : Frobenius N}

variable {W : Weil R}

omit [Fact p.Prime] [CharZero V.D] [NumberField N] in
theorem inertial_one {hw : Above w y} (h : InertiaFormula c t (R.finitePart.act y w hw)
    (R.monodromy y)) (hy : (ops W).spherical y)
    (g : inertia w) : t g.val = 1 := by
  have hx := h.comparison g
  obtain ⟨h₁,h₂⟩ := hy w hw
  change R.monodromy y = 0 at h₁
  change R.finitePart.act y w _ = 1 at h₂
  have ht : (h.tame g).toAdd • R.monodromy y = 0 :=
    (congrArg ((h.tame g).toAdd • ·) h₁).trans (smul_zero _)
  have ha : R.finitePart.act y w hw g = 1 := DFunLike.congr_fun h₂ g
  rw [ht,series_zero,ha,Units.val_one,mul_one] at hx
  apply Units.ext
  apply (raw c.j.symm).injective
  apply (conjugation h.basis).injective
  rw [Units.val_one,map_one,map_one]
  exact hx

omit [Fact p.Prime] [CharZero V.D] [NumberField N] in
theorem unramified (h : (ops W).Galois c t)
    (hv : Primes.below y ≠ p) (hy : (ops W).spherical y) :
    Primes.Unramified t y := by
  intro w hw g hg
  obtain ⟨D⟩ := h.inertial y hv w hw
  exact inertial_one (hw := hw) D hy ⟨g,hg⟩

end Common

end LocalComparison

end BaseChange

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.PacketLocalGlobal
section



/-! # From local-global compatibility to the local conditions on the selected lattice -/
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

open DescentPrime Primes.Marking.Ambient.Projection
variable {D : Definite Q (Fintype.card ι)} {M : SplitComponents ι D} {π : D.linear}

namespace LocalComparison
variable {y : Place N} {w : RootIdeal N}

namespace Operators
variable {B : Operators P}

omit [CharZero V.D] [Fact p.Prime] in
theorem Galois.data (a : B.Galois c t) (h : B.LocalLanglands M π)
    (hπ : D.RACSDC π) (hw : D.weightAt π = D.unit)
    (hp : ∀ y : Place N, Primes.below y = p → B.full y) : LocalData M π c P t := by
  refine ⟨a.attached,hπ,hw,a.unramified h,h.special hp,?_,?_⟩
  · exact fun v _ ↦ (h.iwahori v).mpr
  intro z f hz hu hl hy hn
  have hf : Primes.below f.v ≠ p := by rwa [← RationalSet.same L f.v,hy]
  have hs := (h.spherical _).mp hu f.v hy
  exact normalized_polynomial c.j z f _ hn (a.frobenius f hf) (h.satake z f hs hl hy hn)

end Operators
end LocalComparison
open LocalComparison

/-- A weight-zero cuspidal packet comes with complex local Langlands
parameters. The Galois representations are required for these same
parameters at every comparison. No level, lattice or marking is involved. -/
def Packets.langlands (Ψ : Packets.{u}) (U : DefiniteCatalogue.{u}) : Prop :=
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (Q : FieldView L N) (p : ℕ) [Fact p.Prime], CM Q →
    ∀ P : Packet N (Fintype.card ι), Ψ.cusp Q p P →
    let D := U.group Q (Fintype.card ι)
    ∃ (π : D.linear) (B : Operators P), D.RACSDC π ∧ D.weightAt π = D.unit ∧
      B.LocalLanglands (U.components Q ι) π ∧
      (∀ y : Place N, Primes.below y = p → B.full y) ∧
      ∀ (V : Curves.Valuation.{u} p) [CharZero V.D] (c : Coefficient.Comparison V.D),
        ∃ t, B.Galois c t

theorem Packets.langlands.compatibility {Ψ : Packets.{u}} {U : DefiniteCatalogue.{u}}
    (h : Ψ.langlands U) : Ψ.compatibility U := by
  intro L N _ _ _ _ _ ι _ _ _ p _ V _ Q S d ha c P hP
  obtain ⟨π,B,hπ,hw,hs,hp,hg⟩ :=
    h (ι := ι) Q p ⟨ha.real,ha.complex,ha.degree⟩ P hP
  obtain ⟨t,ht⟩ := hg V c
  exact ⟨π,t,ht.data hs hπ hw hp⟩

end BaseChange

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.ReadLocalParameters
section



/-! # Reading trace and nilpotent data on the complex parameter of a cusp form -/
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

open DescentPrime Primes.Marking.Ambient.Projection
variable {D : Definite Q (Fintype.card ι)} {M : SplitComponents ι D} {π : D.linear}

namespace LocalComparison
variable {y : Place N} {w : RootIdeal N}

open ScalarTransport
namespace Common
variable {R : Satake.Data N (Fintype.card ι)} {Ω : Type u} [Field Ω]
    {f : Ω ≃+* ℂ} {a : ParameterData N ι Ω} {z : Frobenius N}

open Form.Normalized Specialization

structure Describes (f : Ω ≃+* ℂ) (R : Satake.Data N (Fintype.card ι))
    (a : ParameterData N ι Ω) : Prop where
  values : AtGood fun z : Frobenius N ↦ (R.good z.v).val.trace = f (a.value z.v)
  monodromy : ∀ v, Satake.Transport (raw f (a.N v)) (R.monodromy v)

def matrix (f : Ω ≃+* ℂ) (R : Satake.Data N (Fintype.card ι)) (v : Place N) :
    Matrix ι ι Ω := f.symm.mapMatrix (R.indexed v).val

omit [NumberField N]
theorem trace_at (R : Satake.Data N (Fintype.card ι)) (v : Place N) (m : ℕ) :
    f ((matrix f R v) ^ m).trace = ((R.good v).val ^ m).trace := by
  haveI : Nonempty ι := Fintype.card_pos_iff.mp R.positive
  haveI : Nonempty (Fin (Fintype.card ι)) := ⟨⟨0,R.positive⟩⟩
  have he : f.mapMatrix (matrix f R v) = (R.indexed v).val := by
    ext
    exact f.apply_symm_apply _
  have ht : ∀ X : Matrix ι ι Ω, f X.trace = (f.mapMatrix X).trace := by
    intro X
    simp [Matrix.trace,RingEquiv.mapMatrix_apply]
  rw [ht,map_pow,he,Matrix.trace_eq_neg_charpoly_coeff,
    Matrix.trace_eq_neg_charpoly_coeff,Fintype.card_fin]
  have hm := Satake.Data.reindex_char ((R.good v)^m)
  change (Satake.Data.changeBasis _).val.charpoly = _ at hm
  unfold Satake.Data.changeBasis at hm
  rw [map_pow,Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val] at hm
  rw [show ((R.indexed v).val ^ m).charpoly = ((R.good v).val ^ m).charpoly from hm]

theorem Describes.traces (h : Describes f R a) : Values (matrix f R) a := by
  obtain ⟨S,hS,hs⟩ := h.values
  refine ⟨S,hS,fun z hz ↦ f.injective ?_⟩
  simpa only [pow_one] using (trace_at (f := f) R z.v 1).trans
    (by rw [pow_one]; exact hs z hz)

theorem powers (f : Ω ≃+* ℂ) (R : Satake.Data N (Fintype.card ι)) :
    PowerSums f (matrix f R) R.packet :=
  ⟨∅,Set.finite_empty,fun z _ m _ ↦ (trace_at R z.v m).symm⟩

theorem Describes.full (h : Describes f R a) (h₀ : RegularAt a p) : R.full p := by
  intro v hv
  obtain ⟨hn,hn'⟩ := h₀ v ((not_iff_not.mp below_ne).mpr hv)
  apply (h.monodromy v).full
  refine ⟨by rw [← map_pow,hn,map_zero],fun j hj hh ↦ hn' j hj ?_⟩
  exact (raw f).injective (by rw [map_pow,hh,map_zero])

end Common

end LocalComparison

end BaseChange

end SinglePlace

end BUFM.PositiveBG

end
end
