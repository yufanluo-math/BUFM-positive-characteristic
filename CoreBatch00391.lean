import Mathlib.LinearAlgebra.JordanChevalley
import CoreBatch00299
import CoreBatch00243
import CoreBatch00190
import BUFM.FrobeniusTrace
import CoreBatch00327
import CoreBatch00282
import Mathlib.RingTheory.Finiteness.Nakayama
import Positive.SimultaneousLine
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.FiniteType
import CoreBatch00369


-- Positive.CentralizingAPowerOfAUnipotentOperator
section



/-! # Commuting with a nonzero power of a unipotent endomorphism -/
noncomputable section
namespace BUFM.Isobaric.FrobeniusPart
open Matrix Module
open scoped Classical
universe u v
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 460000
variable {F V : Type u} [Field F] [CharZero F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {B : Type v} [Ring B] [Algebra F B]
    {m : ℕ} {U X : B}

theorem commutator_power (hl : Commute U ((U-1) * X)) (hr : Commute U (X * (U-1)))
    (n : ℕ) : U^n * X - X * U^n = n • (U*X-X*U) := by
  have hc : Commute U (U-1) := (Commute.refl U).sub_right (Commute.one_right _)
  have ha : U * (U*X-X*U) = U*X-X*U := by
    apply sub_eq_zero.mp
    change U * (U*X-X*U) - (U*X-X*U) = 0
    rw [← sub_one_mul,mul_sub,← mul_assoc,← hc.eq,mul_assoc,
      ← mul_assoc (U-1),hl.eq,sub_self]
  have hb : (U*X-X*U) * U = U*X-X*U := by
    apply sub_eq_zero.mp
    rw [← mul_sub_one,sub_mul,mul_assoc,mul_assoc X,hc.eq,← mul_assoc X,hr.eq,sub_self]
  have hp (d : ℕ) : (U*X-X*U) * U^d = U*X-X*U := by
    induction d with
    | zero => simp
    | succ d ih => rw [pow_succ,← mul_assoc,ih,hb]
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = U * (U^n * X - X * U^n) + (U*X-X*U) * U^n := by
        rw [pow_succ',mul_sub,sub_mul,← mul_assoc,← mul_assoc U X,add_sub,
          sub_add_cancel,mul_assoc X,mul_assoc U]
      _ = _ := by rw [ih,mul_smul_comm,ha,hp,add_smul,one_smul]

include F in
theorem centralizes_aux (hm : m ≠ 0) (a b : ℕ) (ha : (U-1)^a * X = 0) (hb : X * (U-1)^b = 0)
    (hc : Commute (U^m) X) : Commute U X := by
  induction a generalizing X b with
  | zero => simp only [pow_zero,one_mul] at ha; rw [ha]; exact Commute.zero_right _
  | succ a ih =>
    induction b generalizing X with
    | zero => simp only [pow_zero,mul_one] at hb; rw [hb]; exact Commute.zero_right _
    | succ b hj =>
      have ht : Commute (U^m) (U-1) :=
        ((Commute.refl U).pow_left _).sub_right (Commute.one_right _)
      have hl : Commute U ((U-1)*X) :=
        ih _ (by rw [← mul_assoc,← pow_succ,ha]) (by rw [mul_assoc,hb,mul_zero]) (ht.mul_right hc)
      have hr : Commute U (X*(U-1)) :=
        hj (by rw [← mul_assoc,ha,zero_mul]) (by rw [mul_assoc,← pow_succ',hb]) (hc.mul_right ht)
      have hs : (m:F) • (U*X-X*U) = 0 := by
        rw [Nat.cast_smul_eq_nsmul,← commutator_power hl hr,hc.eq,sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hs).resolve_left (Nat.cast_ne_zero.mpr hm))

include F in
theorem centralizes (hu : IsNilpotent (U-1)) (hm : m ≠ 0)
    (hc : Commute (U^m) X) : Commute U X := by
  obtain ⟨n,hn⟩ := hu
  exact centralizes_aux (F:=F) hm n n (by rw [hn,zero_mul]) (by rw [hn,mul_zero]) hc

end BUFM.Isobaric.FrobeniusPart

end
end


-- Positive.PolynomialityOfTheSemisimplePart
section


/-! # Every commuting decomposition gives the polynomial semisimple part -/
noncomputable section
namespace BUFM.Isobaric.FrobeniusPart
open Matrix Module
open scoped Classical
universe u v
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 460000
variable {F V : Type u} [Field F] [CharZero F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {B : Type v} [Ring B] [Algebra F B]
    {m : ℕ} {U X : B}

variable {A S T Y : Module.End F V}

structure Part (A S : Module.End F V) : Prop where
  commutes : Commute A S
  nil : IsNilpotent (A-S)
  semisimple : S.IsSemisimple

theorem polynomial_part (A : Module.End F V) :
    ∃ S ∈ Algebra.adjoin F {A}, Part A S := by
  obtain ⟨N,_,S,hS,hn,hs,h⟩ := Module.End.exists_isNilpotent_isSemisimple (f:=A)
  exact ⟨S,hS,Algebra.commute_of_mem_adjoin_singleton_of_commute hS (Commute.refl _),
    by rw [h,add_sub_cancel_right]; exact hn,hs⟩

theorem Part.unique_of_commute (h : Part A S) (k : Part A T) (hc : Commute S T) : S = T := by
  have hs : (S-T).IsSemisimple := by
    apply Module.End.IsSemisimple.of_mem_adjoin_pair hc h.semisimple k.semisimple
    exact sub_mem (Algebra.subset_adjoin (by simp)) (Algebra.subset_adjoin (by simp))
  have hn : IsNilpotent (S-T) := by
    have hm : Commute (A-T) (A-S) :=
      ((Commute.refl A).sub_right h.commutes).sub_left
        (k.commutes.symm.sub_right hc.symm)
    rw [show S-T = (A-T) - (A-S) by abel]
    exact hm.isNilpotent_sub k.nil h.nil
  exact sub_eq_zero.mp (Module.End.eq_zero_of_isNilpotent_isSemisimple hn hs)

theorem Part.polynomial (h : Part A S) : S ∈ Algebra.adjoin F {A} := by
  obtain ⟨T,ht,k⟩ := polynomial_part A
  rw [h.unique_of_commute k (Algebra.commute_of_mem_adjoin_singleton_of_commute ht
    h.commutes.symm)]
  exact ht

theorem Part.centralizer (h : Part A S) (hy : Commute A Y) : Commute S Y :=
  (Algebra.commute_of_mem_adjoin_singleton_of_commute h.polynomial hy.symm).symm

theorem Part.unique (h : Part A S) (k : Part A T) : S = T :=
  h.unique_of_commute k (h.centralizer k.commutes)

omit [CharZero F] in
theorem Part.power (h : Part A S) (d : ℕ) : Part (A^d) (S^d) := by
  refine ⟨(h.commutes.pow_left d).pow_right d,?_,h.semisimple.pow d⟩
  rw [← h.commutes.geom_sum₂_mul d]
  apply Commute.isNilpotent_mul_right _ h.nil
  apply Commute.sum_left
  intro i _
  exact (((Commute.refl A).sub_right h.commutes).pow_left i).mul_left
    ((h.commutes.symm.sub_right (Commute.refl _)).pow_left _)

end BUFM.Isobaric.FrobeniusPart

end
end


-- Positive.UnipotentCorrectionAndFiniteConjugacy
section


/-! # A unipotent correction centralizes every finite conjugacy orbit -/
noncomputable section
namespace BUFM.Isobaric.FrobeniusPart
open Matrix Module
open scoped Classical
universe u v
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 460000
variable {F V : Type u} [Field F] [CharZero F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {B : Type v} [Ring B] [Algebra F B]
    {m : ℕ} {U X : B}

variable {A : (Module.End F V)ˣ} {S Y : Module.End F V}

omit [CharZero F] [FiniteDimensional F V] in
theorem Part.unipotent (h : Part A.val S) : IsNilpotent (A⁻¹.val * S - 1) := by
  have hn := ((h.commutes.sub_right (Commute.refl A.val)).units_inv_left).isNilpotent_mul_right
    (show IsNilpotent (S - A.val) by rw [← neg_sub]; exact h.nil.neg)
  rwa [mul_sub,Units.inv_mul] at hn

theorem Part.finite_orbit (h : Part A.val S) (hm : m ≠ 0)
    (hc : Commute (A.val^m) Y) : Commute (A⁻¹.val * S) Y := by
  apply centralizes (F:=F) h.unipotent hm
  rw [h.commutes.units_inv_left.mul_pow]
  have hi : Commute (A^m).val Y := hc
  have hd : Commute ((A⁻¹.val)^m) Y := by
    rw [← Units.val_pow_eq_pow_val,inv_pow]
    exact hi.units_inv_left
  exact hd.mul_left ((h.power m).centralizer hc)

theorem correction (A : (Module.End F V)ˣ) :
    ∃ C : (Module.End F V)ˣ, IsNilpotent (C.val - 1) ∧ Part A.val (A.val * C.val) ∧
      ∀ (Y : Module.End F V) (m : ℕ), m ≠ 0 → Commute (A.val^m) Y → Commute C.val Y := by
  obtain ⟨S,_,h⟩ := polynomial_part A.val
  have hu := h.unipotent.isUnit_one_add
  rw [add_sub_cancel] at hu
  refine ⟨hu.unit,?_,?_,?_⟩
  · rw [hu.unit_spec]
    exact h.unipotent
  · rw [hu.unit_spec,← mul_assoc,Units.mul_inv,one_mul]
    exact h
  intro Y m hm hc
  rw [hu.unit_spec]
  exact h.finite_orbit hm hc

end BUFM.Isobaric.FrobeniusPart

end
end


-- Positive.TheMatrixCorrectionForAFrobeniusLift
section


/-! # The inverse unipotent factor of geometric Frobenius -/
noncomputable section
namespace BUFM.Isobaric.FrobeniusPart
open Matrix Module
open scoped Classical
universe u v
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 460000
variable {F G I : Type u} [Field F] [CharZero F] [Group G] [Group I]
    {n : ℕ} {ρ w : G →* Matrix (Fin n) (Fin n) F}
    {i : I →* G} {t : G} {C : GL (Fin n) F}

theorem matrix_correction (A : GL (Fin n) F) :
    ∃ C : GL (Fin n) F, IsNilpotent (C.val-1) ∧
      Module.End.IsSemisimple (toLin' (A.val*C.val)) ∧
      ∀ (Y : Matrix (Fin n) (Fin n) F) (m : ℕ), m ≠ 0 →
        Commute (A.val^m) Y → Commute C.val Y := by
  let e : Matrix (Fin n) (Fin n) F ≃ₐ[F] Module.End F (Fin n → F) := Matrix.toLinAlgEquiv'
  let a := Units.map e.toMonoidHom A
  obtain ⟨D,hn,hp,hf⟩ := correction a
  let C := Units.map e.symm.toMonoidHom D
  have he : e C.val = D.val := e.apply_symm_apply _
  refine ⟨C,?_,?_,?_⟩
  · change IsNilpotent (e.symm D.val-1)
    rw [← map_one e.symm,← map_sub]
    exact hn.map _
  · change (e (A.val*C.val)).IsSemisimple
    rw [map_mul,he]
    exact hp.semisimple
  intro Y m hm hc
  have h : Commute (a.val ^ m) (e Y) := by
    change Commute (e A.val ^ m) (e Y)
    rw [← map_pow]
    exact hc.map e
  apply e.injective
  rw [map_mul,map_mul,he,(hf _ m hm h).eq]

end BUFM.Isobaric.FrobeniusPart

end
end


-- Positive.FiniteInertiaAndTheFrobeniusCorrection
section


/-! # The unipotent factor centralizes the whole Weil representation -/
noncomputable section
namespace BUFM.Isobaric.FrobeniusPart
open Matrix Module
open scoped Classical
universe u v
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 460000
variable {F G I : Type u} [Field F] [CharZero F] [Group G] [Group I]
    {n : ℕ} {ρ w : G →* Matrix (Fin n) (Fin n) F}
    {i : I →* G} {t : G} {C : GL (Fin n) F}

omit [CharZero F] in
theorem central_power (hn : ∀ g x, ∃ y, i y = g * i x * g⁻¹)
    (hf : (Set.range (ρ.comp i)).Finite) (t : G) (x : I) :
    ∃ m : ℕ, m ≠ 0 ∧ Commute (ρ t ^ m) (ρ (i x)) := by
  have h (k : ℕ) : ρ (t^k * i x * (t^k)⁻¹) ∈ Set.range (ρ.comp i) := by
    obtain ⟨u,hu⟩ := hn (t^k) x
    exact ⟨u,congrArg ρ hu⟩
  obtain ⟨a,b,hab,he⟩ := hf.exists_lt_map_eq_of_forall_mem h
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hab.le
  refine ⟨m,by omega,?_⟩
  rw [← map_pow]
  apply (IsUnit.map ρ (Group.isUnit (t^a))).mul_left_cancel
  rw [← map_mul,← map_mul,← map_mul,← map_mul]
  apply (IsUnit.map ρ (Group.isUnit (t^(a+m))⁻¹)).mul_right_cancel
  rw [← map_mul,← map_mul]
  convert he.symm using 2 <;> group

omit [CharZero F] in
theorem central_subgroup (hg : ∀ H : Subgroup G, (∀ x, i x ∈ H) → t ∈ H → ∀ g, g ∈ H)
    (ht : Commute C.val (ρ t)) (hi : ∀ x, Commute C.val (ρ (i x))) :
    ∀ g, Commute C.val (ρ g) := by
  let H := (Subgroup.centralizer ({C} : Set (GL (Fin n) F))).comap ρ.toHomUnits
  have hm (g : G) : g ∈ H ↔ Commute C.val (ρ g) := by
    change (∀ D ∈ ({C} : Set (GL (Fin n) F)), D * ρ.toHomUnits g = ρ.toHomUnits g * D) ↔ _
    simp only [Set.mem_singleton_iff,forall_eq]
    exact ⟨fun h ↦ congrArg Units.val h,fun h ↦ Units.ext h⟩
  exact fun g ↦ (hm g).mp (hg H (fun x ↦ (hm _).mpr (hi x)) ((hm _).mpr ht) g)

theorem central_correction (hn : ∀ g x, ∃ y, i y = g * i x * g⁻¹)
    (hf : (Set.range (ρ.comp i)).Finite)
    (hg : ∀ H : Subgroup G, (∀ x, i x ∈ H) → t ∈ H → ∀ g, g ∈ H) :
    ∃ C : GL (Fin n) F, IsNilpotent (C.val-1) ∧
      Module.End.IsSemisimple (toLin' (ρ t * C.val)) ∧ ∀ g, Commute C.val (ρ g) := by
  obtain ⟨D,hd,hs,hy⟩ := matrix_correction (ρ.toHomUnits t)
  refine ⟨D,hd,hs,central_subgroup hg (hy _ 1 one_ne_zero ?_) ?_⟩
  · rw [pow_one]
    exact Commute.refl _
  intro x
  obtain ⟨m,hm,hc⟩ := central_power hn hf t x
  exact hy _ m hm hc

end BUFM.Isobaric.FrobeniusPart

end
end


-- Positive.ANilpotentDifferenceOnTheWholeWeilGroup
section


/-! # An integral power correction and the original Weil character -/
noncomputable section
namespace BUFM.Isobaric.FrobeniusPart
open Matrix Module
open scoped Classical
universe u v
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 460000
variable {F G I : Type u} [Field F] [CharZero F] [Group G] [Group I]
    {n : ℕ} {ρ w : G →* Matrix (Fin n) (Fin n) F}
    {i : I →* G} {t : G} {C : GL (Fin n) F}

section Powers
variable {R : Type v} [Ring R] {U : Rˣ}

theorem unipotent_nat (h : IsNilpotent (U.val-1)) (d : ℕ) :
    IsNilpotent ((U^d).val - 1) := by
  rw [Units.val_pow_eq_pow_val,← mul_geom_sum]
  exact (Commute.sum_right _ _ _ fun i _ ↦
    ((Commute.refl U.val).pow_right i).sub_left (Commute.one_left _)).isNilpotent_mul_left h

theorem unipotent_inv (h : IsNilpotent (U.val-1)) : IsNilpotent (U⁻¹.val-1) := by
  have he : U⁻¹.val-1 = -(U⁻¹.val * (U.val-1)) := by
    rw [mul_sub,Units.inv_mul,mul_one,neg_sub]
  rw [he]
  have hc : Commute U⁻¹.val U.val := (Commute.refl U.val).units_inv_left
  exact ((hc.sub_right (Commute.one_right _)).isNilpotent_mul_right h).neg

theorem unipotent_power (h : IsNilpotent (U.val-1)) (d : ℤ) :
    IsNilpotent ((U^d).val-1) := by
  cases d with
  | ofNat i => rw [Int.ofNat_eq_coe,zpow_natCast]; exact unipotent_nat h i
  | negSucc i => rw [zpow_negSucc]; exact unipotent_inv (unipotent_nat h _)

end Powers

/-- Every matrix changes by a commuting nilpotent and inertia stays fixed. -/
structure Related (i : I →* G) (ρ w : G →* Matrix (Fin n) (Fin n) F) : Prop where
  inertia : ∀ x, ρ (i x) = w (i x)
  commutes : ∀ g, Commute (ρ g) (w g)
  nil : ∀ g, IsNilpotent (ρ g - w g)

omit [CharZero F] in
theorem Related.trace (h : Related i ρ w) (g : G) : (ρ g).trace = (w g).trace := by
  have he := isNilpotent_iff_eq_zero.mp (Matrix.isNilpotent_trace_of_isNilpotent (h.nil g))
  rwa [Matrix.trace_sub,sub_eq_zero] at he

variable {δ : G → ℤ}

def correct (ρ : G →* Matrix (Fin n) (Fin n) F) (C : GL (Fin n) F)
    (δ : G → ℤ) (hd : ∀ x y, δ (x*y) = δ x + δ y) (hc : ∀ x, Commute C.val (ρ x)) :
    G →* Matrix (Fin n) (Fin n) F where
  toFun g := ρ g * (C^(δ g)).val
  map_one' := by
    have h := hd 1 1
    rw [one_mul] at h
    have hz : δ 1 = 0 := by omega
    rw [hz,zpow_zero,Units.val_one,map_one,mul_one]
  map_mul' x y := by
    rw [map_mul,hd,zpow_add,Units.val_mul,mul_assoc,← mul_assoc (ρ y),
      ((hc y).units_zpow_left (δ x)).symm.eq,mul_assoc,mul_assoc]

omit [CharZero F] in
theorem corrected (hd : ∀ x y, δ (x*y) = δ x + δ y) (hi : ∀ x, δ (i x) = 0)
    (hc : ∀ x, Commute C.val (ρ x)) (hu : IsNilpotent (C.val-1)) :
    Related i ρ (correct ρ C δ hd hc) := by
  constructor
  · intro x
    change ρ (i x) = ρ (i x) * (C^(δ (i x))).val
    rw [hi,zpow_zero,Units.val_one,mul_one]
  · intro g
    exact (Commute.refl _).mul_right ((hc g).units_zpow_left _).symm
  intro g
  change IsNilpotent (ρ g - ρ g * (C^(δ g)).val)
  rw [← mul_one_sub]
  have ht := ((hc g).units_zpow_left (δ g)).symm
  apply ((Commute.one_right _).sub_right ht).isNilpotent_mul_right
  rw [← neg_sub]
  exact (unipotent_power hu _).neg

end BUFM.Isobaric.FrobeniusPart

end
end


-- Positive.RankOneFromPrimes
section




/-! # Rank-one conjugate duality detected by polynomials at a dense set -/
noncomputable section
namespace BUFM.Isobaric
open Matrix
universe u v w
set_option maxHeartbeats 1200000

variable {G F : Type u} [Group G] [Field F]
    {ε : G →* Fˣ}

variable {a : ℕ}

theorem two_lines (x y : Fin a → F) (ha : a = 1) (h : ∀ i, x i * y i = 1)
    (s t : Fˣ) (ht : s * t = 1) {M N : Matrix (Fin a) (Fin a) F}
    (hM : M.charpoly = (s.val • diagonal x).charpoly)
    (hN : N.charpoly = (t.val • diagonal y).charpoly) :
    M * N = 1 := by
  subst a
  have h₀ : trace M = trace (s.val • diagonal x) := by
    rw [trace_eq_neg_charpoly_coeff,trace_eq_neg_charpoly_coeff,hM]
  have h₁ : trace N = trace (t.val • diagonal y) := by
    rw [trace_eq_neg_charpoly_coeff,trace_eq_neg_charpoly_coeff,hN]
  simp [trace,Fin.sum_univ_one] at h₀ h₁
  ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst i j
  rw [Matrix.mul_apply,Fin.sum_univ_one,h₀,h₁,mul_mul_mul_comm,← Units.val_mul,ht,
    h,Units.val_one,one_mul,Matrix.one_apply_eq]

variable [TopologicalSpace G] [TopologicalSpace F] [T2Space F]
    [IsTopologicalRing F] {σ : G →* G} {V : Set G}

theorem anticyclotomic (s : G →* Matrix (Fin a) (Fin a) F)
    (hd : Dense V) (hc : Continuous s) (he : Continuous σ)
    (ht : ∀ g ∈ V, s (σ g) * s g = 1) :
    ∀ g, s (σ g) = s g⁻¹ := by
  have e := Continuous.ext_on hd ((hc.comp he).mul hc) (continuous_const (y:=(1 : Matrix (Fin a) (Fin a) F)))
    (fun g h ↦ ht g h)
  intro g
  have h : s (σ g) * s g = 1 := congrFun e g
  rw [← mul_one (s (σ g)),← map_one s,← mul_inv_cancel g,map_mul,← mul_assoc,h,one_mul]

end BUFM.Isobaric

end
end


-- Positive.ChangeBasisInPeriods
section


/-! # Changes of basis in twists and orthogonal sums of period data -/
noncomputable section
namespace BUFM.Periods.LocalComparison
open Matrix Jacquet Isobaric Module
universe u v w
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 320000

variable {H I S F : Type u} {ι : Type v} {κ : Type w} [Group H] [Field F]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {q n : ℕ}
    {r : H →* Matrix ι ι F} {T : Theory H I S F}

namespace Theory

theorem change_twist (P : GL ι F) (χ : H →* F) :
    basis P (tensor χ r) = tensor χ (basis P r) := by
  apply MonoidHom.ext
  intro g
  change P.val * (χ g • r g) * P.inv = χ g • (P.val * r g * P.inv)
  rw [Matrix.mul_smul,Matrix.smul_mul]

theorem change_sum {A : Type u} [Fintype A] [DecidableEq A] {d : A → ℕ}
    (e : ι ≃ Index d) (s : ∀ i, H →* Matrix (Fin (d i)) (Fin (d i)) F)
    (P : ∀ i, GL (Fin (d i)) F) :
    ∃ U : GL ι F, basis U (orthogonal e s) = orthogonal e (fun i ↦ basis (P i) (s i)) := by
  let Q : (Blocks d F)ˣ :=
    ⟨fun i ↦ (P i).val,fun i ↦ (P i).inv,funext fun i ↦ (P i).val_inv,
      funext fun i ↦ (P i).inv_val⟩
  refine ⟨Units.map (sumMap F e) Q,MonoidHom.ext (fun g ↦ ?_)⟩
  change sumMap F e Q.val * sumMap F e (fun i ↦ s i g) * sumMap F e Q.inv = _
  rw [← map_mul,← map_mul]
  rfl

theorem change_change (P Q : GL ι F) : basis P (basis Q r) = basis (P*Q) r := by
  apply MonoidHom.ext
  intro g
  change P.val * (Q.val * r g * Q.inv) * P.inv =
    P.val * Q.val * r g * (Q.inv * P.inv)
  simp only [Matrix.mul_assoc]

end Theory
end BUFM.Periods.LocalComparison

end
end


-- Positive.IsomorphismClassesOfPeriods
section


/-! # Period data on the isomorphism class of a representation -/
noncomputable section
namespace BUFM.Periods.LocalComparison
open Matrix Jacquet Isobaric Module
universe u
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 320000

variable {H I S F ι κ : Type u} [Group H] [Field F]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {q n : ℕ}
    {r : H →* Matrix ι ι F} {T : Theory H I S F}

namespace Theory

def saturated (T : Theory H I S F) : Theory H I S F where
  character := T.character
  occurs r x := ∃ P, T.occurs (basis P r) x
  trivial := T.trivial
  mul := T.mul
  twist := by
    rintro n r ξ x y hξ ⟨P,hP⟩
    exact ⟨P,by rw [change_twist];exact T.twist hξ hP⟩
  sum := by
    intro A _ _ d n e s x h
    choose P hP using h
    obtain ⟨U,hU⟩ := change_sum e s P
    exact ⟨U,by rw [hU];exact T.sum e hP⟩

theorem original {r : H →* Matrix (Fin n) (Fin n) F} {x} (h : T.occurs r x) :
    T.saturated.occurs r x := by
  have he : basis 1 r = r := by
    apply MonoidHom.ext
    intro g
    change 1 * r g * 1 = r g
    rw [one_mul,mul_one]
  exact ⟨1,by rw [he];exact h⟩

theorem transport {r : H →* Matrix (Fin n) (Fin n) F} {x} (h : T.saturated.occurs r x)
    (P : GL (Fin n) F) : T.saturated.occurs (basis P r) x := by
  obtain ⟨U,hU⟩ := h
  refine ⟨U * P⁻¹,?_⟩
  rw [change_change,inv_mul_cancel_right]
  exact hU

end Theory
end BUFM.Periods.LocalComparison

end
end


-- Positive.TransportFilteredSubobjects
section



/-! # Intertwining images of subobjects and actions on lines -/
noncomputable section
namespace BUFM.Periods.LocalComparison
open Matrix Jacquet Isobaric Module
universe u v w
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 320000

variable {H I S F : Type u} {ι : Type u} {κ : Type w} [Group H] [Field F]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {q n : ℕ}
    {r : H →* Matrix ι ι F} {T : Theory H I S F}

namespace Theory

open Weil

theorem backward_injective (P : GL ι F) : Function.Injective P.inv.mulVecLin := by
  have he : Function.LeftInverse P.val.mulVecLin P.inv.mulVecLin := by
    intro x
    change P.val *ᵥ P.inv *ᵥ x = x
    rw [mulVec_mulVec,P.val_inv,one_mulVec]
  exact he.injective

theorem intertwines (P : GL ι F) (g : H) (x : ι → F) :
    P.inv.mulVecLin (basis P r g *ᵥ x) = r g *ᵥ P.inv.mulVecLin x := by
  change P.inv *ᵥ ((P.val * r g * P.inv) *ᵥ x) = r g *ᵥ P.inv *ᵥ x
  rw [mulVec_mulVec,mulVec_mulVec,← Matrix.mul_assoc,← Matrix.mul_assoc,P.inv_val,Matrix.one_mul]

theorem stable_pull (P : GL ι F) {U : Submodule F (ι → F)} (h : Weil.Stable (basis P r) U) :
    Weil.Stable r (U.map P.inv.mulVecLin) := by
  rintro g _ ⟨x,hx,rfl⟩
  exact ⟨_,h g x hx,intertwines P g x⟩

theorem scalar_pull (P : GL ι F) {U V : Submodule F (ι → F)} {δ : H →* F}
    (h : ByScalar r (U.map P.inv.mulVecLin) (V.map P.inv.mulVecLin) δ) :
    ByScalar (basis P r) U V δ := by
  intro g x hx
  obtain ⟨y,hy,he⟩ := h g _ ⟨x,hx,rfl⟩
  have eq : y = basis P r g *ᵥ x - δ g • x := by
    apply backward_injective P
    rw [map_sub,map_smul,intertwines,he]
  exact eq ▸ hy

end Theory
end BUFM.Periods.LocalComparison

end
end


-- Positive.DualFibreAtCharacter
section





/-! # Specialization of the dual of a finite module over an affine algebra -/
noncomputable section
namespace BUFM.Control.SpectralFibre
open Module LinearMap
universe u
set_option maxHeartbeats 1800000

variable {F R V : Type u} [Field F] [CommRing R] [Algebra F R]
    [AddCommGroup V] [Module F V] [Module R V] [IsScalarTower F R V]
    [Module.Finite R V]

def fibre (χ : R →ₐ[F] F) (V : Type u)
    [AddCommGroup V] [Module F V] [Module R V] : Submodule F (Dual F V) where
  carrier := {f | ∀ a v, f (a • v) = χ a * f v}
  zero_mem' := by intro a v; simp
  add_mem' := by
    intro f g h k a v
    simp only [add_apply,h a v,k a v,mul_add]
  smul_mem' := by
    intro b f h a v
    simp only [smul_apply,h a v,smul_eq_mul,mul_left_comm b]

omit [IsScalarTower F R V] in
theorem finite_fibre (χ : R →ₐ[F] F) : Module.Finite F (fibre χ V) := by
  obtain ⟨n,s,hs⟩ := Module.Finite.exists_fin (R:=R) (M:=V)
  let e : fibre χ V →ₗ[F] (Fin n → F) :=
    ⟨⟨fun f i ↦ f.val (s i), fun _ _ ↦ rfl⟩,fun _ _ ↦ rfl⟩
  apply Module.Finite.of_injective e
  intro f g h
  apply Subtype.ext
  ext v
  have hv : v ∈ Submodule.span R (Set.range s) := by rw [hs]; trivial
  induction hv using Submodule.span_induction with
  | mem x hx => obtain ⟨i,rfl⟩ := hx; exact congrFun h i
  | zero => simp
  | add x y _ _ hx hy => rw [map_add,map_add,hx,hy]
  | smul a x _ hx => rw [f.prop a x,g.prop a x,hx]

variable [IsAlgClosed F] [Algebra.FiniteType F R] [Nontrivial V]

theorem point (F R V : Type u) [Field F] [CommRing R] [Algebra F R]
    [AddCommGroup V] [Module R V] [Module.Finite R V] [IsAlgClosed F]
    [Algebra.FiniteType F R] [Nontrivial V] :
    ∃ χ : R →ₐ[F] F, Module.annihilator R V ≤ RingHom.ker χ := by
  obtain ⟨m,hm,h⟩ := Ideal.exists_le_maximal (Module.annihilator R V)
    (fun he ↦ (not_subsingleton V) (Module.annihilator_eq_top_iff.mp he))
  letI := Ideal.Quotient.field m
  haveI := finite_of_finite_type_of_isJacobsonRing F (R ⧸ m)
  let e := AlgEquiv.ofBijective (Algebra.ofId F (R ⧸ m))
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ F m),?_⟩
  intro a ha
  change e.symm (Ideal.Quotient.mk m a) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (h ha),map_zero]

omit [IsAlgClosed F] [Algebra.FiniteType F R] [Nontrivial V] in
theorem nonzero_fibre (χ : R →ₐ[F] F) (h : Module.annihilator R V ≤ RingHom.ker χ) :
    Nontrivial (fibre χ V) := by
  let I : Ideal R := RingHom.ker χ
  let M := I • (⊤ : Submodule R V)
  have hM : M.restrictScalars F < ⊤ := by
    rw [lt_top_iff_ne_top, Ne, Submodule.restrictScalars_eq_top_iff]
    intro he
    obtain ⟨r,hr,hr'⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
      I (⊤ : Submodule R V) Module.Finite.fg_top (le_of_eq he.symm)
    have ha : χ r = 0 := h (Module.mem_annihilator.mpr fun v ↦ hr' v trivial)
    have hb : χ (r - 1) = 0 := hr
    rw [map_sub,ha,map_one,zero_sub,neg_eq_zero] at hb
    exact one_ne_zero hb
  obtain ⟨f,hf,hk⟩ := Submodule.exists_le_ker_of_lt_top _ hM
  have hh : f ∈ fibre χ V := by
    intro a v
    have hu : a - algebraMap F R (χ a) ∈ I := by
      change χ (a - algebraMap F R (χ a)) = 0
      rw [map_sub,χ.commutes,sub_eq_zero]
      rfl
    have ht : f ((a - algebraMap F R (χ a)) • v) = 0 :=
      hk (show _ ∈ M from Submodule.smul_mem_smul hu (show v ∈ (⊤ : Submodule R V) from trivial))
    rwa [sub_smul,map_sub,IsScalarTower.algebraMap_smul,map_smul f (χ a),smul_eq_mul,sub_eq_zero] at ht
  exact ⟨⟨⟨f,hh⟩,0,fun he ↦ hf (congrArg Subtype.val he)⟩⟩

end BUFM.Control.SpectralFibre

end
end


-- Positive.FibreEigenfunctional
section


/-! # A torus character quotient over a finite type algebra -/
noncomputable section
namespace BUFM.Control.SpectralFibre
open Module LinearMap
universe u
set_option maxHeartbeats 1800000

variable {F R V T : Type u} [Field F] [CommRing R] [Algebra F R]
    [AddCommGroup V] [Module F V] [Module R V] [IsScalarTower F R V]
    [Module.Finite R V] [IsAlgClosed F] [Algebra.FiniteType F R]
    [Nontrivial V] [CommGroup T]

theorem functional (A : T →* Module.End F V) (hA : ∀ t (r : R) v, A t (r • v) = r • A t v) :
    ∃ f : V →ₗ[F] F, f ≠ 0 ∧ ∃ μ : T →* F, ∀ t v, f (A t v) = μ t * f v := by
  obtain ⟨χ,hχ⟩ := point F R V
  haveI := finite_fibre (V:=V) χ
  haveI := nonzero_fibre χ hχ
  let B (t : T) : Module.End F (fibre χ V) := {
    toFun g := ⟨g.val.comp (A t),fun a v ↦ by
      rw [comp_apply,comp_apply,hA,g.prop a]⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have comm (i j : T) (g : fibre χ V) : B i (B j g) = B j (B i g) := by
    apply Subtype.ext
    ext v
    change g.val ((A j * A i) v) = g.val ((A i * A j) v)
    rw [← map_mul,← map_mul,mul_comm]
  obtain ⟨f,hf,h⟩ := Adeles.simultaneous (K:=F) (I:=T) (V:=fibre χ V) (B:=B) comm
  have hn : f.val ≠ 0 := fun he ↦ hf (Subtype.ext he)
  obtain ⟨x,hx⟩ : ∃ x, f.val x ≠ 0 := by
    by_contra! hh
    exact hn (LinearMap.ext hh)
  choose μ hμ using h
  have hμ' (t : T) (v : V) : f.val (A t v) = μ t * f.val v :=
    congrArg (fun a : fibre χ V ↦ a.val v) (hμ t)
  have one : μ 1 = 1 := by
    apply mul_right_cancel₀ hx
    rw [← hμ',map_one,one_mul]; rfl
  have mul (i j : T) : μ (i*j) = μ i * μ j := by
    apply mul_right_cancel₀ hx
    rw [← hμ',map_mul,Module.End.mul_apply,hμ',hμ',mul_assoc]
  exact ⟨f.val,hn,⟨⟨μ,one⟩,mul⟩,hμ'⟩

end BUFM.Control.SpectralFibre

end
end


-- Positive.TorusLatticeDual
section



/-! # A finite spanning set modulo a lattice of translations suffices -/
noncomputable section
namespace BUFM.Control.SpectralFibre
open Module LinearMap
universe u
set_option maxHeartbeats 2000000

variable {F V T : Type u} [Field F] [AddCommGroup V] [Module F V]
    [IsAlgClosed F] [Nontrivial V] [CommGroup T]

theorem lattice {ι : Type u} [Fintype ι] (A : T →* Module.End F V)
    (j : Multiplicative (ι → ℤ) →* T) (S : Set V) (hS : S.Finite)
    (hg : ∀ U : Submodule F V, (∀ a, ∀ v ∈ S, A (j a) v ∈ U) → U = ⊤) :
    ∃ f : V →ₗ[F] F, f ≠ 0 ∧ ∃ μ : T →* F, ∀ t v, f (A t v) = μ t * f v := by
  letI : Monoid.FG (Multiplicative (ι → ℤ)) :=
    Group.fg_iff_monoid_fg.mp (AddGroup.fg_iff_mul_fg.mp
      (Module.Finite.iff_addGroup_fg.mp inferInstance))
  let R := MonoidAlgebra F (Multiplicative (ι → ℤ))
  let e : R →ₐ[F] Module.End F V :=
    MonoidAlgebra.lift F _ _ (A.comp j)
  letI : Module R V := Module.compHom V e.toRingHom
  haveI : IsScalarTower F R V := by
    apply IsScalarTower.of_algebraMap_smul
    intro a x
    change e (algebraMap F R a) x = _
    rw [e.commutes]; rfl
  haveI : Module.Finite R V := by
    have he : (Submodule.span R S).restrictScalars F = ⊤ := by
      apply hg
      intro a x hx
      have hv := (Submodule.span R S).smul_mem (MonoidAlgebra.of F _ a)
        (Submodule.subset_span hx)
      change e (MonoidAlgebra.of F _ a) x ∈ Submodule.span R S at hv
      rw [show e (MonoidAlgebra.of F _ a) = A (j a) from
        MonoidAlgebra.lift_of (A.comp j) a] at hv
      exact hv
    exact ⟨(Submodule.restrictScalars_eq_top_iff F R V).mp he ▸ Submodule.fg_span hS⟩
  apply functional (R:=R) A
  intro t a x
  change A t (e a x) = e a (A t x)
  induction a using MonoidAlgebra.induction_on with
  | hM a =>
    rw [show e (MonoidAlgebra.of F _ a) = A (j a) from
      MonoidAlgebra.lift_of (A.comp j) a,← Module.End.mul_apply,← Module.End.mul_apply,
      ← map_mul,← map_mul,mul_comm]
  | hadd a b ha hb => rw [map_add,add_apply,add_apply,map_add,ha,hb]
  | hsmul a b hb => rw [map_smul,smul_apply,smul_apply,map_smul,hb]

end BUFM.Control.SpectralFibre

end
end


-- Positive.JointWeilCoordinates
section


/-! # Reading diagonal values in the same basis under twists and sums -/
noncomputable section
namespace BUFM.Periods.LocalComparison
open Matrix Jacquet Isobaric
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 320000

variable {H G I S F : Type u} [Group H] [Group G] [Field F]
    {n : ℕ} {A : Type u} [Fintype A] [DecidableEq A] {d : A → ℕ}

namespace DeRhamData

def read (V : GL (Fin n) F) (m : Matrix (Fin n) (Fin n) F) (a : Fin n → F) : Prop :=
  m = V.val * diagonal a * V.inv

theorem read.scale {V : GL (Fin n) F} {m : Matrix (Fin n) (Fin n) F} {a : Fin n → F}
    (h : read V m a) (b : F) : read V (b • m) (fun i ↦ b * a i) := by
  unfold read at *
  change b • m = V.val * diagonal (b • a) * V.inv
  rw [h,diagonal_smul,Matrix.mul_smul,Matrix.smul_mul]

def sumBasis (e : Fin n ≃ Index d) (B : ∀ i, GL (Fin (d i)) F) : GL (Fin n) F :=
  Units.map (sumMap F e)
    (⟨fun i ↦ (B i).val,fun i ↦ (B i).inv,funext fun i ↦ (B i).val_inv,
      funext fun i ↦ (B i).inv_val⟩ : (Blocks d F)ˣ)

theorem read_sum (e : Fin n ≃ Index d) (B : ∀ i, GL (Fin (d i)) F)
    (m : Blocks d F) (a : ∀ i, Fin (d i) → F) (h : ∀ i, read (B i) (m i) (a i)) :
    read (sumBasis e B) (sumMap F e m) (fun k ↦ a (e k).1 (e k).2) := by
  have hd : diagonal (fun k ↦ a (e k).1 (e k).2) = sumMap F e (fun i ↦ diagonal (a i)) := by
    change _ = (blockDiagonal' (fun i ↦ diagonal (a i))).submatrix e e
    rw [blockDiagonal'_diagonal,submatrix_diagonal_equiv]
    rfl
  unfold read
  rw [hd]
  change sumMap F e m = sumMap F e (fun i ↦ (B i).val) * _ * sumMap F e (fun i ↦ (B i).inv)
  rw [← map_mul,← map_mul]
  exact congrArg (sumMap F e) (funext h)

end DeRhamData
end BUFM.Periods.LocalComparison

end
end


-- Positive.TheoryFromDeRham
section


/-! # Construction of the comparison theory from de Rham data -/
noncomputable section
namespace BUFM.Periods.LocalComparison
open Matrix Jacquet Isobaric
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 320000

variable {H G I S F : Type u} [Group H] [Group G] [Field F]
    {n : ℕ} {A : Type u} [Fintype A] [DecidableEq A] {d : A → ℕ}

namespace DeRhamData
variable (D : DeRhamData H G S F) (g : G) (u : I → G)

def observed (r : H →* Matrix (Fin n) (Fin n) F) (x : Fin n → Entry I S F) : Prop :=
  ∃ w, D.realizes r (weights x) w ∧ ∃ B,
    read B (w g) (fun i ↦ (x i).frob) ∧
      ∀ a, read B (w (u a)) (fun i ↦ (x i).inertia a)

def entry (ξ : H →* Fˣ) (x : Entry I S F) : Prop :=
  ∃ χ, D.line ξ x.weight χ ∧ χ g = x.frob ∧ ∀ a, χ (u a) = x.inertia a

def theory : Theory H I S F where
  character := D.entry g u
  occurs := D.observed g u
  trivial := ⟨1,D.unit,rfl,fun _ ↦ rfl⟩
  mul := by
    rintro ξ η x y ⟨α,ha,hf,hi⟩ ⟨β,hb,hf',hi'⟩
    exact ⟨α*β,D.mul ha hb,congrArg₂ (· * ·) hf hf',
      fun a ↦ congrArg₂ (· * ·) (hi a) (hi' a)⟩
  twist := by
    rintro n r ξ x y ⟨α,ha,hf,hi⟩ ⟨w,hw,B,hB,hb⟩
    refine ⟨tensor α w,?_,B,?_,?_⟩
    · rw [weights_twist]
      exact D.twist ha hw
    · change read B (α g • w g) (fun i ↦ x.frob * (y i).frob)
      rw [← hf]
      exact hB.scale _
    · intro a
      change read B (α (u a) • w (u a)) (fun i ↦ x.inertia a * (y i).inertia a)
      rw [← hi]
      exact (hb a).scale _
  sum := by
    intro A _ _ d n e r x h
    choose w hw B hB hb using h
    refine ⟨orthogonal e w,?_,sumBasis e B,?_,?_⟩
    · rw [weights_sum]
      exact D.sum e hw
    · exact read_sum e B (fun i ↦ w i g) (fun i k ↦ (x i k).frob) hB
    · intro a
      exact read_sum e B (fun i ↦ w i (u a)) (fun i k ↦ (x i k).inertia a) (fun i ↦ hb i a)

end DeRhamData
end BUFM.Periods.LocalComparison

end
end


-- Positive.IndependentWeightPermutations
section



/-! # Independent permutations of Hodge weights and joint permutations of Weil pairs -/
noncomputable section
namespace BUFM.Periods.LocalComparison
open Matrix Jacquet Isobaric
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 320000

variable {H G I S F : Type u} [Group H] [Group G] [Field F]
    {n : ℕ} {A : Type u} [Fintype A] [DecidableEq A] {d : A → ℕ}

open Patch.Monodromy.Expansion
namespace DeRhamData
variable {D : DeRhamData H G S F} {g : G} {u : I → G}

theorem reorder_labels {r : H →* Matrix (Fin n) (Fin n) F} {x : Fin n → Entry I S F}
    (h : (D.theory g u).occurs r x) (p : S → Equiv.Perm (Fin n)) (e : Equiv.Perm (Fin n)) :
    (D.theory g u).occurs r (fun i ↦ ⟨fun s ↦ (x (p s i)).weight s,
      (x (e i)).frob,(x (e i)).inertia⟩) := by
  obtain ⟨w,hw,B,hB,hb⟩ := h
  refine ⟨w,?_,permuteFrame B e,?_,?_⟩
  · have he : weights (fun i ↦ (⟨fun s ↦ (x (p s i)).weight s,
        (x (e i)).frob,(x (e i)).inertia⟩ : Entry I S F)) = weights x :=
      funext fun s ↦ counts_reindex (p s) (fun i ↦ (x i).weight s)
    rwa [he]
  · exact Eq.trans hB (permute_diagonal B e (fun i ↦ (x i).frob)).symm
  · intro a
    exact Eq.trans (hb a) (permute_diagonal B e (fun i ↦ (x i).inertia a)).symm

end DeRhamData
end BUFM.Periods.LocalComparison

end
end
