import CoreBatch10451
import CoreBatch00715
import CoreBatch10313
import CoreBatch10446
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Data.Finset.Max
import CoreBatch10032


-- LowDegrees
section


/-! # Recovering the nonmiddle cohomology and the action of words -/

noncomputable section
namespace BUFM.PositiveBG.Hypersurface.Geometric
open Matrix Module Finset
open scoped Classical
universe u v w
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 310000

variable {E : Type u} [Field E] {V : Type v} [Fintype V] [DecidableEq V]
    {G : Type w} {n q : ℕ}
    {R : Matrix V V E} {a : G → Matrix V V E}

/-- Generator pullbacks on the smooth hypersurface. Only weak Lefschetz
below the middle and Poincaré duality are needed for dimensions. -/
structure FibreClasses (n q : ℕ) (R : Matrix V V E) (a : G → Matrix V V E) where
  H : ℕ → Type v
  [add : ∀ i, AddCommGroup (H i)]
  [mod : ∀ i, Module E (H i)]
  [finite : ∀ i, FiniteDimensional E (H i)]
  letter : ∀ i, Option G → Module.End E (H i)
  beta : (V → E) ≃ₗ[E] H n
  frobenius : ∀ x, letter n none (beta x) = beta (R *ᵥ x)
  symmetry : ∀ g x, letter n (some g) (beta x) = beta (a g *ᵥ x)
  weak : ∀ i < n, finrank E (H i) = if Even i then 1 else 0
  duality : ∀ i < n, Nonempty (H (2*n-i) ≃ₗ[E] Module.Dual E (H i))
  one : H 0
  unit : ∀ b, letter 0 b one = one
  cup : ∀ j : ℕ, H (2*j) →ₗ[E] H (2*(j+1))
  degree : ∀ j < n, ∀ (b : Option G) x, letter (2*(j+1)) b (cup j x) =
    (if b.isSome then (1:E) else q) • cup j (letter (2*j) b x)

attribute [instance] FibreClasses.add FibreClasses.mod FibreClasses.finite

namespace FibreClasses
variable (C : FibreClasses n q R a)

def power : ∀ j : ℕ, C.H (2*j)
  | 0 => C.one
  | j+1 => C.cup j (power j)

/-- The degree of a hypersurface of degree n + 2. -/
def Degree : Prop :=
  ∃ vol : C.H (2*n) →ₗ[E] E, vol (C.power n) = ((n+2:ℕ) : E)

def pull (i : ℕ) : List (Option G) → Module.End E (C.H i)
  | [] => 1
  | b :: l => pull i l * C.letter i b

def alternating (l : List (Option G)) : E :=
  ∑ i ∈ range (2*n+1), (-1:E)^i * LinearMap.trace E (C.H i) (C.pull i l)

omit [DecidableEq V] in
theorem order (i : ℕ) (l k : List (Option G)) :
    C.pull i (l ++ k) = C.pull i k * C.pull i l := by
  induction l with
  | nil => rw [List.nil_append,pull,mul_one]
  | cons b l ih => rw [List.cons_append,pull,ih,pull,mul_assoc]

omit [DecidableEq V] in
theorem fixes (l : List (Option G)) : C.pull 0 l C.one = C.one := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [pull,Module.End.mul_apply,C.unit,ih]

omit [DecidableEq V] in
theorem outside (i : ℕ) (hi : i ≤ 2*n) (hne : i ≠ n) :
    finrank E (C.H i) = if Even i then 1 else 0 := by
  by_cases h : i < n
  · exact C.weak i h
  let j := 2*n-i
  have hj : j < n := by unfold j; omega
  obtain ⟨f⟩ := C.duality j hj
  have e : 2*n-j = i := by unfold j; omega
  have he : Even j ↔ Even i := by simp only [Nat.even_iff]; unfold j; omega
  have hr := f.finrank_eq
  rw [e,Subspace.dual_finrank_eq,C.weak j hj] at hr
  simpa only [he] using hr

variable {C}
omit [DecidableEq V] in
theorem Degree.nonzero [CharZero E] (hd : C.Degree) (j : ℕ) (hj : j ≤ n) :
    C.power j ≠ 0 := by
  obtain ⟨vol,hv⟩ := hd
  intro h
  have hz (k : ℕ) (hk : j ≤ k) : C.power k = 0 := by
    induction k, hk using Nat.le_induction with
    | base => exact h
    | succ k _ ih => rw [power,ih,map_zero]
  rw [hz n hj,map_zero] at hv
  exact (Nat.cast_ne_zero.mpr (by omega : n+2 ≠ 0)) hv.symm

def Degree.system [CharZero E] (hd : C.Degree) (hn : Odd n) : Pullbacks n q R a where
  H := C.H
  pull := C.pull
  identity _ := rfl
  comp := C.order
  beta := C.beta
  frobenius x := by rw [pull,pull,one_mul,C.frobenius]
  symmetry g x := by rw [pull,pull,one_mul,C.symmetry]
  power := C.power
  spans j hj := by
    have hp : Even (2*j) := even_two_mul _
    have he := C.outside (2*j) (by omega) (fun h ↦ (Nat.not_even_iff_odd.mpr hn) (h ▸ hp))
    rw [if_pos hp] at he
    exact ⟨hd.nonzero j hj,(finrank_eq_one_iff_of_nonzero' _ (hd.nonzero j hj)).mp he⟩
  odd i hi ho hne := by
    have he := C.outside i (by omega) hne
    rw [if_neg (Nat.not_even_iff_odd.mpr ho)] at he
    exact finrank_zero_iff.mp he
  hyperplane := C.cup
  step _ _ := rfl
  unit := C.fixes
  degree j hj b x := by simp only [pull,one_mul];exact C.degree j hj b x

omit [DecidableEq V] in
theorem Degree.trace [CharZero E] (hd : C.Degree) (hn : Odd n) (l : List (Option G)) :
    (hd.system hn).alternating l = C.alternating l := rfl

end FibreClasses
end BUFM.PositiveBG.Hypersurface.Geometric
end

end


-- ChartGradient
section



/-! # The Jacobian ideal on a dehomogenized chart -/

noncomputable section
namespace BUFM.PositiveBG.Hypersurface.Charts
open Finset
universe u v w
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000
variable {A : Type u} [CommRing A] {I : Type v} [Fintype I] [DecidableEq I]
    {F : Type w} [Field F] {m : ℕ}


theorem parameters {t : F} (hc : Fintype.card I = m) (hm : 0 < m)
    (h : Nonsingular I m t) : IsUnit (m:F) ∧ IsUnit (1-t^m) := by
  haveI : Nonempty I := Fintype.card_pos_iff.mp (hc ▸ hm)
  let k : I := Classical.choice inferInstance
  constructor
  · rw [isUnit_iff_ne_zero]
    intro he
    obtain ⟨j,hj⟩ := h (fun _ ↦ 1) (fun h₀ ↦ one_ne_zero (congrFun h₀ k))
    exact hj (by rw [he,zero_mul,zero_mul,zero_mul])
  · rw [isUnit_iff_ne_zero,sub_ne_zero,ne_comm]
    intro he
    have ht : t ≠ 0 := fun e ↦ zero_ne_one ((zero_pow (ne_of_gt hm)).symm.trans
      ((congrArg (fun y : F ↦ y^m) e).symm.trans he))
    let x : I → F := fun i ↦ if i = k then t⁻¹ else 1
    have hn (i : I) : x i ≠ 0 := by dsimp [x];split <;> simp [ht]
    have hx (i : I) : x i ^ m = 1 := by dsimp [x];split <;> simp [he]
    have ep : (∏ i, x i) = t⁻¹ := by simp [x]
    obtain ⟨j,hj⟩ := h x (fun e ↦ hn k (congrFun e k))
    apply hj
    apply mul_right_cancel₀ (hn j)
    rw [mul_assoc,← pow_succ,Nat.sub_add_cancel hm,hx,mul_one,mul_assoc,
      prod_erase_mul _ _ (mem_univ j),ep,mul_assoc,mul_inv_cancel₀ ht,mul_one]

theorem euler (m : ℕ) (t : A) (x : I → A) (hc : Fintype.card I = m) (hm : 0 < m) :
    (∑ i, x i * grad m t x i) = m * equation m t x := by
  have he (i : I) : x i * grad m t x i = m * x i ^ m - m * t * ∏ j, x j := by
    rw [grad,mul_sub,mul_left_comm,← pow_succ',Nat.sub_add_cancel hm,
      mul_left_comm (x i),mul_prod_erase _ _ (mem_univ i)]
  simp only [he,sum_sub_distrib,← mul_sum,sum_const,card_univ,hc,nsmul_eq_mul,equation,mul_sub]
  ring

theorem nonzero_derivative {t : F} {x : I → F} (hc : Fintype.card I = m)
    (hm : (m:F) ≠ 0) (ht : t^m ≠ 1) {k : I} (hk : x k = 1)
    (hf : equation m t x = 0) : ∃ j, j ≠ k ∧ grad m t x j ≠ 0 := by
  by_contra! ha
  have hz (j : I) : grad m t x j = 0 := by
    by_cases hj : j = k
    · subst j
      have e := euler m t x hc (Nat.pos_of_ne_zero fun h ↦ hm (by rw [h,Nat.cast_zero]))
      rw [hf,mul_zero,sum_eq_single k,hk,one_mul] at e
      · exact e
      · intro i _ hi;rw [ha i hi,mul_zero]
      · simp
    exact ha j hj
  obtain ⟨i,hi⟩ := jacobian hc hm ht x (fun e ↦ zero_ne_one ((congrFun e k).symm.trans hk))
  exact hi (sub_eq_zero.mp (hz i))

end BUFM.PositiveBG.Hypersurface.Charts
end

end


-- ChartCorrection
section


/-! # Lifting a point while keeping its normalized coordinate -/

noncomputable section
namespace BUFM.PositiveBG.Hypersurface.Charts
open Finset
universe u v w
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000
variable {A : Type u} [CommRing A] {I : Type v} [Fintype I] [DecidableEq I]
    {F : Type w} [Field F] {m : ℕ}


omit [DecidableEq I] in
theorem map_equation {B : Type w} [CommRing B] (φ : A →+* B) (m : ℕ) (t : A) (x : I → A) :
    φ (equation m t x) = equation m (φ t) (φ ∘ x) := by
  simp only [equation,map_sub,map_sum,map_prod,map_pow,map_mul,map_natCast,Function.comp_apply]

theorem map_grad {B : Type w} [CommRing B] (φ : A →+* B) (m : ℕ) (t : A) (x : I → A) (i : I) :
    φ (grad m t x i) = grad m (φ t) (φ ∘ x) i := by
  simp only [grad,map_sub,map_prod,map_pow,map_mul,map_natCast,Function.comp_apply]

theorem combination {t : A} {x : I → A} (hc : Fintype.card I = m)
    (hm : IsUnit (m:A)) (ht : IsUnit (1-t^m)) {k : I} (hk : x k = 1)
    (hf : equation m t x ^2 = 0) :
    ∃ c : I → A, c k = 0 ∧ ∑ i, c i * grad m t x i = 1 := by
  let v : I → A := fun i ↦ if i = k then 0 else grad m t x i
  have h : Ideal.span (Set.range v) = ⊤ := by
    by_contra h
    obtain ⟨N,hN,hv⟩ := Ideal.exists_le_maximal _ h
    letI := Ideal.Quotient.field N
    let φ := Ideal.Quotient.mk N
    have hm' : (m : A ⧸ N) ≠ 0 := by simpa using (hm.map φ).ne_zero
    have ht' : (φ t)^m ≠ 1 := by
      have ne := (ht.map φ).ne_zero
      rw [map_sub,map_one,map_pow,sub_ne_zero] at ne
      exact ne.symm
    have hf' : equation m (φ t) (φ ∘ x) = 0 := by
      rw [← map_equation]
      exact pow_eq_zero (n:=2) (by rw [← map_pow,hf,map_zero])
    have hk' : (φ ∘ x) k = 1 := by rw [Function.comp_apply,hk,map_one]
    obtain ⟨i,hi,he⟩ := nonzero_derivative hc hm' ht' hk' hf'
    apply he
    rw [← map_grad]
    have hn : v i ∈ N := hv (Ideal.subset_span (Set.mem_range_self i))
    rw [show v i = grad m t x i from if_neg hi] at hn
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hn
  obtain ⟨c,hc'⟩ := Ideal.mem_span_range_iff_exists_fun.mp
    (show (1:A) ∈ Ideal.span (Set.range v) by rw [h];trivial)
  refine ⟨fun i ↦ if i = k then 0 else c i,if_pos rfl,?_⟩
  rw [← hc']
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i = k <;> simp [v,hi]

theorem correct {t : A} {x : I → A} (hc : Fintype.card I = m)
    (hm : IsUnit (m:A)) (ht : IsUnit (1-t^m)) {k : I} (hk : x k = 1)
    {J : Ideal A} (hJ : J^2 = ⊥) (hf : equation m t x ∈ J) :
    ∃ y : I → A, y k = 1 ∧ equation m t y = 0 ∧
      ∀ i, Ideal.Quotient.mk J (y i) = Ideal.Quotient.mk J (x i) := by
  have hs : equation m t x ^ 2 = 0 := by
    have h := Ideal.mul_mem_mul hf hf
    rwa [← sq,← sq,hJ,Ideal.mem_bot] at h
  obtain ⟨c,hk',hc'⟩ := combination hc hm ht hk hs
  refine ⟨fun i ↦ x i + equation m t x * (-c i),by simp only [hk,hk',neg_zero,mul_zero,add_zero],?_,?_⟩
  · rw [variation _ _ _ _ hs]
    simp only [neg_mul,Finset.sum_neg_distrib,hc',mul_neg,mul_one,add_neg_cancel]
  intro i
  rw [map_add,map_mul,Ideal.Quotient.eq_zero_iff_mem.mpr hf,zero_mul,add_zero]

end BUFM.PositiveBG.Hypersurface.Charts
end

end


-- SmoothPencilCharts
section


/-! # The smooth algebra on each projective chart of the Dwork pencil -/

noncomputable section
namespace BUFM.PositiveBG.Hypersurface.Charts
open Finset
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 300000
variable {R B C : Type u} [CommRing R] [CommRing B] [CommRing C]
    [Algebra R B] [Algebra R C] {m : ℕ}

def relation (t : R) (k : Fin m) (x : Fin m → B) : Bool → B
  | false => x k - 1
  | true => equation m (algebraMap R B t) x

theorem natural (t : R) (k : Fin m) (x : Fin m → B) (φ : B →ₐ[R] C) (z : Bool) :
    φ (relation t k x z) = relation t k (φ ∘ x) z := by
  cases z <;> simp only [relation,equation,map_sub,map_one,map_sum,map_pow,map_mul,map_prod,
    map_natCast,AlgHom.commutes,Function.comp_apply]

abbrev Poly (R : Type u) [CommRing R] (m : ℕ) := MvPolynomial (Fin m) R

def relations (t : R) (k : Fin m) : Ideal (Poly R m) :=
  Ideal.span (Set.range (relation t k MvPolynomial.X))

abbrev CoordinateRing (t : R) (k : Fin m) := Poly R m ⧸ relations t k

variable {t : R} {k : Fin m}

def coords (f : CoordinateRing t k →ₐ[R] B) (i : Fin m) :=
  f (Ideal.Quotient.mk _ (MvPolynomial.X i))

theorem solution (f : CoordinateRing t k →ₐ[R] B) :
    coords f k = 1 ∧ equation m (algebraMap R B t) (coords f) = 0 := by
  let j := Ideal.Quotient.mkₐ R (relations t k)
  have hs (z : Bool) : relation t k (coords f) z = 0 := by
    have he : j (relation t k MvPolynomial.X z) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨z,rfl⟩)
    exact (natural t k MvPolynomial.X (f.comp j) z).symm.trans
      ((congrArg f he).trans (map_zero _))
  exact ⟨sub_eq_zero.mp (hs false),hs true⟩

theorem determines {f g : CoordinateRing t k →ₐ[R] B}
    (h : ∀ i, coords f i = coords g i) : f = g :=
  Ideal.Quotient.algHom_ext R (MvPolynomial.algHom_ext h)

theorem realize (x : Fin m → B) (hx : x k = 1) (he : equation m (algebraMap R B t) x = 0) :
    ∃ f : CoordinateRing t k →ₐ[R] B, coords f = x := by
  let a : Poly R m →ₐ[R] B := MvPolynomial.aeval x
  have ha : a ∘ MvPolynomial.X = x := funext fun i ↦ MvPolynomial.aeval_X x i
  have hk : relations t k ≤ RingHom.ker a := by
    apply Ideal.span_le.mpr
    rintro _ ⟨z,rfl⟩
    apply RingHom.mem_ker.mpr
    rw [natural,ha]
    cases z
    · exact sub_eq_zero.mpr hx
    · exact he
  exact ⟨Ideal.Quotient.liftₐ (relations t k) a hk,ha⟩

theorem lift_solution (hm : IsUnit (m:R)) (ht : IsUnit (1 - t^m)) (J : Ideal B)
    (hJ : J^2 = ⊥) (f : CoordinateRing t k →ₐ[R] B ⧸ J) :
    ∃ g : CoordinateRing t k →ₐ[R] B, (Ideal.Quotient.mkₐ R J).comp g = f := by
  obtain ⟨hk,hf⟩ := solution f
  let φ := Ideal.Quotient.mk J
  choose x hx using fun i ↦ Ideal.Quotient.mk_surjective (I:=J) (coords f i)
  let w : Fin m → B := fun i ↦ if i = k then 1 else x i
  have hw : w k = 1 := if_pos rfl
  have he : φ ∘ w = coords f := by
    funext i
    change φ (w i) = _
    by_cases e : i = k
    · rw [e,hw,map_one,hk]
    · rw [show w i = x i from if_neg e];exact hx i
  have h₀ : equation m (algebraMap R B t) w ∈ J := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_equation,he]
    exact hf
  have hm' : IsUnit (m:B) := by simpa using hm.map (algebraMap R B)
  have ht' : IsUnit (1 - algebraMap R B t ^ m) := by simpa using ht.map (algebraMap R B)
  obtain ⟨y,hy,he',hred⟩ := correct (Fintype.card_fin m) hm' ht' hw hJ h₀
  obtain ⟨g,hg⟩ := realize (R:=R) (t:=t) y hy he'
  refine ⟨g,determines fun i ↦ ?_⟩
  change φ (coords g i) = _
  rw [hg]
  exact (hred i).trans (congrFun he i)

theorem smooth (hm : IsUnit (m:R)) (ht : IsUnit (1 - t^m)) (k : Fin m) :
    Algebra.Smooth R (CoordinateRing t k) := by
  constructor
  · constructor
    intro B _ _ J hJ f
    exact lift_solution hm ht J hJ f
  · letI := Algebra.FinitePresentation.mvPolynomial R (Fin m)
    exact Algebra.FinitePresentation.quotient (I:=relations t k)
      (Submodule.fg_span (Set.finite_range _))

end BUFM.PositiveBG.Hypersurface.Charts
end

end


-- PencilAtlas
section



/-! # Representing the normalized points by smooth algebras -/

noncomputable section
namespace BUFM.PositiveBG.Hypersurface.Charts
open Finset
universe u v
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 370000

variable {F : Type u} [Field F] {I : Type v} [Fintype I]
    {B : Type u} [CommRing B] [Algebra F B] {m : ℕ} {t : F}

structure Model (I : Type v) (F : Type u) [Field F] where
  R : Type u
  [ring : CommRing R]
  [algebra : Algebra F R]
  z : I → R

attribute [instance] Model.ring Model.algebra

def Model.represents (X : Model I F)
    (P : ∀ {B : Type u} [CommRing B] [Algebra F B], (I → B) → Prop) : Prop :=
  ∀ {B : Type u} [CommRing B] [Algebra F B],
    (∀ f : X.R →ₐ[F] B, P (f ∘ X.z)) ∧
      ∀ y : I → B, P y → ∃! f : X.R →ₐ[F] B, f ∘ X.z = y

def chart (m : ℕ) (t : F) (k : I) (y : I → B) : Prop :=
  y k = 1 ∧ Twist.form m (algebraMap F B t) y = 0

def Atlas (I : Type v) [Fintype I] (m : ℕ) (t : F) : Prop :=
  ∀ k : I, ∃ X : Model I F, Algebra.Smooth F X.R ∧ X.represents (chart m t k)

def ordinary (t : F) (e : I ≃ Fin m) (k : I) : Model I F where
  R := CoordinateRing t (e k)
  z i := Ideal.Quotient.mk _ (MvPolynomial.X (e i))

theorem relabel (e : I ≃ Fin m) (a : B) (x : Fin m → B) :
    Twist.form m a (x ∘ e) = equation m a x := by
  simp only [Twist.form,equation,Function.comp_apply]
  rw [Equiv.sum_comp e (fun i ↦ x i ^ m),Equiv.prod_comp e x]

theorem represents (t : F) (e : I ≃ Fin m) (k : I) :
    (ordinary t e k).represents (chart m t k) := by
  intro B _ _
  constructor
  · intro f
    let g : CoordinateRing t (e k) →ₐ[F] B := f
    change coords g (e k) = 1 ∧ Twist.form m (algebraMap F B t) (coords g ∘ e) = 0
    rw [relabel]
    exact solution g
  intro y hy
  let x : Fin m → B := y ∘ e.symm
  have he : x ∘ e = y := funext fun i ↦ congrArg y (e.symm_apply_apply i)
  have hk := show x (e k) = 1 from (congrFun he k).trans hy.1
  have hf : equation m (algebraMap F B t) x = 0 := by rw [← relabel e,he];exact hy.2
  obtain ⟨f,hf⟩ := realize (R:=F) (t:=t) x hk hf
  refine ⟨f,?_,?_⟩
  · change coords f ∘ e = y
    rw [hf,he]
  intro g hg
  apply determines
  intro j
  obtain ⟨i,rfl⟩ := e.surjective j
  exact (congrFun hg i).trans (by rw [hf];exact (congrFun he i).symm)

theorem atlas [DecidableEq I] (hc : Fintype.card I = m) (hs : Nonsingular I m t) :
    Atlas I m t := by
  intro k
  let e := Fintype.equivFinOfCardEq hc
  obtain ⟨hm,ht⟩ := parameters hc (Fin.pos (e k)) hs
  exact ⟨ordinary t e k,smooth hm ht (e k),represents t e k⟩

end BUFM.PositiveBG.Hypersurface.Charts
end

end


-- ProjectiveValuation
section




/-! # Projective coordinates over a valuation subring -/
noncomputable section
namespace BUFM.PositiveBG.Hypersurface.Charts
open Finset
universe u v w
set_option maxHeartbeats 3100000
variable {I : Type u} [Fintype I] {A : Type v} [CommRing A]
    {F : Type w} [Field F] {m : ℕ}

theorem homogeneous (h : Fintype.card I = m) (t c : A) (x : I → A) :
    equation m t (fun i ↦ c * x i) = c^m * equation m t x := by
  simp only [equation,mul_pow, ← Finset.mul_sum, Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,h]
  ring

def primitive (x : I → A) := ∃ j, IsUnit (x j)

variable {V : ValuationSubring F}

theorem integralCoordinates (V : ValuationSubring F) {x : I → F} (hx : ∃ i, x i ≠ 0) :
    ∃ (i : I) (y : I → V), x i ≠ 0 ∧ y i = 1 ∧ ∀ j, V.subtype (y j) * x i = x j := by
  obtain ⟨k,hk⟩ := hx
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j ↦ V.valuation (x j))
    ⟨k,mem_univ _⟩
  choose y hy using fun j ↦ (V.valuation_le_iff (x j) (x i)).mp (hi j (mem_univ j))
  have hn : x i ≠ 0 := by
    intro e
    apply hk
    rw [← hy k,e,mul_zero]
  refine ⟨i,y,hn,V.subtype_injective ?_,hy⟩
  rw [map_one]
  exact mul_right_cancel₀ hn ((hy i).trans (one_mul _).symm)

theorem scalar_is_unit {x y : I → V} (hx : primitive x) (hy : primitive y)
    {c : F} (hc : ∀ j, c * V.subtype (x j) = V.subtype (y j)) :
    ∃ a : Vˣ, V.subtype a.val = c := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  have e : V.valuation c = 1 := by
    apply le_antisymm
    · have h := V.valuation_le_one (y i)
      rw [← ValuationSubring.subtype_apply,← hc,map_mul] at h
      change V.valuation c * V.valuation (x i) ≤ 1 at h
      rwa [(V.valuation_eq_one_iff _).mp hi,mul_one] at h
    have g : 1 = V.valuation c * V.valuation (x j) := by
      rw [← (V.valuation_eq_one_iff _).mp hj,← map_mul]
      exact congrArg V.valuation (hc j).symm
    exact g.le.trans (mul_le_of_le_one_right' (V.valuation_le_one (x j)))
  obtain ⟨a,ha⟩ := (V.valuation_eq_iff c 1).mp (e.trans V.valuation.map_one.symm)
  exact ⟨a,(mul_one _).symm.trans ha⟩

theorem unique_primitive {x y : I → V} (hx : primitive x) (hy : primitive y)
    {c : F} (hc : ∀ j, c * V.subtype (x j) = V.subtype (y j)) :
    ∃! a : Vˣ, ∀ j, a.val * x j = y j := by
  obtain ⟨a,ha⟩ := scalar_is_unit hx hy hc
  have e (j : I) : a.val * x j = y j := V.subtype_injective (by rw [map_mul,ha,hc])
  refine ⟨a,e,fun b hb ↦ ?_⟩
  obtain ⟨i,hi⟩ := hx
  exact Units.ext (hi.mul_left_inj.mp ((hb i).trans (e i).symm))

end BUFM.PositiveBG.Hypersurface.Charts
end

end


-- ValuativePencil
section


/-! # The valuative test for the projective pencil on actual points -/

noncomputable section
namespace BUFM.PositiveBG.Hypersurface.Charts
open Finset
universe u v w
set_option maxHeartbeats 3000000
variable {I : Type u} [Fintype I] {A : Type v} [CommRing A] {B : Type w} [CommRing B]
    {F : Type v} [Field F] {m : ℕ}

structure Representative (I : Type u) [Fintype I] (m : ℕ) (t : A) where
  x : I → A
  chart : primitive x
  onPencil : equation m t x = 0

variable {t : A}

def projectiveSetoid (I : Type u) [Fintype I] (m : ℕ) (t : A) :
    Setoid (Representative I m t) where
  r x y := ∃ a : Aˣ, ∀ j, a.val * x.x j = y.x j
  iseqv :=
    ⟨fun x ↦ ⟨1,fun j ↦ one_mul _⟩,
      fun {x y} ⟨a,h⟩ ↦ ⟨a⁻¹,fun j ↦ by rw [← h,← mul_assoc,Units.inv_mul,one_mul]⟩,
      fun {x y z} ⟨a,h⟩ ⟨b,g⟩ ↦ ⟨b*a,fun j ↦ by rw [Units.val_mul,mul_assoc,h,g]⟩⟩

abbrev ChartPoints (I : Type u) [Fintype I] (m : ℕ) (t : A) :=
  Quotient (projectiveSetoid I m t)

def Representative.image (φ : A →+* B) (x : Representative I m t) :
    Representative I m (φ t) where
  x := φ ∘ x.x
  chart := by
    obtain ⟨i,h⟩ := x.chart
    exact ⟨i,h.map φ⟩
  onPencil := by rw [← map_equation,x.onPencil,map_zero]

def extend (φ : A →+* B) : ChartPoints I m t → ChartPoints I m (φ t) :=
  Quotient.map (Representative.image φ) (by
    rintro x y ⟨a,h⟩
    exact ⟨Units.map φ.toMonoidHom a,fun i ↦
      (map_mul φ a.val (x.x i)).symm.trans (congrArg φ (h i))⟩)

variable (V : ValuationSubring F) {τ : V}

theorem extension_exists (hm : Fintype.card I = m)
    (x : Representative I m (V.subtype τ)) :
    ∃ y : Representative I m τ, (projectiveSetoid I m (V.subtype τ)).r
      (y.image V.subtype) x := by
  obtain ⟨k,hk⟩ := x.chart
  obtain ⟨i,y,hn,hy,h⟩ := integralCoordinates V (x:=x.x) ⟨k,hk.ne_zero⟩
  have he : (fun j ↦ x.x i * (V.subtype ∘ y) j) = x.x :=
    funext fun j ↦ (mul_comm _ _).trans (h j)
  have hP : equation m τ y = 0 := by
    apply V.subtype_injective
    rw [map_equation,map_zero]
    apply mul_left_cancel₀ (pow_ne_zero m hn)
    rw [mul_zero,← homogeneous hm,he,x.onPencil]
  exact ⟨⟨y,⟨i,hy ▸ isUnit_one⟩,hP⟩,Units.mk0 _ hn,fun j ↦ congrFun he j⟩

theorem extension_unique (x y : Representative I m τ)
    (h : (projectiveSetoid I m (V.subtype τ)).r (x.image V.subtype) (y.image V.subtype)) :
    (projectiveSetoid I m τ).r x y := by
  obtain ⟨a,h⟩ := h
  exact (unique_primitive x.chart y.chart (c:=a.val) h).exists

theorem valuative (hm : Fintype.card I = m) (τ : V) :
    Function.Bijective (extend (I:=I) (m:=m) (t:=τ) V.subtype) := by
  constructor
  · intro a b
    induction a using Quotient.inductionOn with
    | _ x =>
      induction b using Quotient.inductionOn with
      | _ y =>
        intro e
        exact Quotient.sound (extension_unique V x y (Quotient.exact e))
  intro b
  induction b using Quotient.inductionOn with
  | _ x =>
    obtain ⟨y,h⟩ := extension_exists V hm x
    exact ⟨Quotient.mk _ y,Quotient.sound h⟩

end BUFM.PositiveBG.Hypersurface.Charts
end

end


-- OpenPencilFamily
section




/-! # Affine charts and the valuative criterion over the integral base -/

noncomputable section
namespace BUFM.PositiveBG.Hypersurface.Charts
open Polynomial Specialization.RadicalCover.Generic.Splitting.OpenLine
open scoped Classical
universe u
set_option maxHeartbeats 3500000
variable {R : Type u} [CommRing R] {m p : ℕ}

def tBase (R : Type u) [CommRing R] (m p : ℕ) : Base R m p :=
  ofPoly m p X

theorem inverted (R : Type u) [CommRing R] (m p : ℕ) :
    IsUnit (m : Base R m p) ∧ IsUnit (p : Base R m p) ∧
    IsUnit (1 - tBase R m p ^ m) := by
  have h : IsUnit (ofPoly m p (denominator R m p)) :=
    IsLocalization.Away.algebraMap_isUnit (denominator R m p)
  unfold denominator at h
  simp only [map_mul,map_natCast,Nat.cast_mul,map_sub,map_pow,map_one] at h
  obtain ⟨hm,ht⟩ := IsUnit.mul_iff.mp h
  exact ⟨(IsUnit.mul_iff.mp hm).1,(IsUnit.mul_iff.mp hm).2,IsUnit.sub_iff.mp ht⟩

def ChartFunctors (t : R) (m : ℕ) :=
  ∀ (k : Fin m) (B : Type u) [CommRing B] [Algebra R B],
    Function.Bijective (fun f : CoordinateRing t k →ₐ[R] B ↦
      (⟨coords f,solution f⟩ : {y : Fin m → B // y k = 1 ∧ equation m (algebraMap R B t) y = 0}))

theorem functors (t : R) (m : ℕ) : ChartFunctors t m := by
  intro k B _ _
  constructor
  · intro f g he
    have hz : coords f = coords g := congrArg Subtype.val he
    exact determines (congrFun hz)
  rintro ⟨x,hx,he⟩
  obtain ⟨f,hf⟩ := realize (R:=R) (t:=t) x hx he
  exact ⟨f,Subtype.ext hf⟩

/-- The relative geometric tests required before taking a finite-coefficient
direct image. For valuation rings it suffices to use representatives with a
unit coordinate. No completeness or discreteness is imposed. -/
structure GeometricTests (R : Type u) [CommRing R] (m p : ℕ) : Prop where
  invertible : IsUnit (p : Base R m p)
  atlas : ChartFunctors (tBase R m p) m
  smooth : ∀ k : Fin m, Algebra.Smooth (Base R m p) (CoordinateRing (tBase R m p) k)
  extension : ∀ (F : Type u) [Field F] (V : ValuationSubring F) (φ : Base R m p →+* V),
    Function.Bijective (extend (I:=Fin m) (m:=m) (t:=φ (tBase R m p)) V.subtype)

theorem integral_open (R : Type u) [CommRing R] (m p : ℕ) : GeometricTests R m p := by
  obtain ⟨hm,hp,ht⟩ := inverted R m p
  exact ⟨hp,functors _ _,smooth hm ht,
    fun _ _ V φ ↦ valuative V (Fintype.card_fin m) (φ (tBase R m p))⟩

end BUFM.PositiveBG.Hypersurface.Charts
end

end


-- PencilOpenCover
section


/-! # Standard opens of the projective pencil and their intersections -/

noncomputable section
namespace BUFM.PositiveBG.Hypersurface.Charts
open Polynomial Specialization.RadicalCover.Generic.Splitting.OpenLine
open scoped Classical
universe u
set_option maxHeartbeats 3600000
variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {m p : ℕ} {k l : Fin m} {t : R}

def inChart (f : CoordinateRing t k →ₐ[R] B) : ChartPoints (Fin m) m (algebraMap R B t) :=
  Quotient.mk _ ⟨coords f,⟨k,by rw [(solution f).1];exact isUnit_one⟩,(solution f).2⟩

theorem on_overlap (f : CoordinateRing t k →ₐ[R] B) (g : CoordinateRing t l →ₐ[R] B) :
    inChart f = inChart g ↔ IsUnit (coords f l) ∧
      ∀ i, coords f l * coords g i = coords f i := by
  constructor
  · intro h
    have q := Quotient.exact h
    change ∃ b : Bˣ, ∀ j, b.val * coords f j = coords g j at q
    obtain ⟨b,hb⟩ := q
    have he : coords f l = b⁻¹.val := by
      rw [← one_mul (coords f l),← Units.inv_mul b,mul_assoc,hb,(solution g).1,mul_one]
    refine ⟨he.symm ▸ b⁻¹.isUnit, fun i ↦ ?_⟩
    rw [he,← hb,← mul_assoc,Units.inv_mul,one_mul]
  rintro ⟨hu,he⟩
  apply Quotient.sound
  refine ⟨hu.unit⁻¹,?_⟩
  intro i
  change hu.unit⁻¹.val * coords f i = coords g i
  rw [← he i]
  exact hu.unit.inv_mul_cancel_left _

theorem open_injective (k : Fin m) :
    Function.Injective (inChart (t:=t) (k:=k) (B:=B)) := by
  intro f g h
  apply determines
  intro i
  have e := ((on_overlap f g).mp h).2 i
  rw [(solution f).1,one_mul] at e
  exact e.symm

theorem covered (t : R) (y : ChartPoints (Fin m) m (algebraMap R B t)) :
    ∃ (k : Fin m) (f : CoordinateRing t k →ₐ[R] B), inChart f = y := by
  induction y using Quotient.inductionOn with
  | _ x =>
    obtain ⟨k,u,hu⟩ := x.chart
    let z (i : Fin m) := u⁻¹.val * x.x i
    have hk : z k = 1 := by simp only [z,← hu,Units.inv_mul]
    have h : equation m (algebraMap R B t) z = 0 := by
      unfold z
      rw [homogeneous (Fintype.card_fin m),x.onPencil,mul_zero]
    obtain ⟨f,hf⟩ := realize (t:=t) z hk h
    refine ⟨k,f,Quotient.sound ⟨u,?_⟩⟩
    intro i
    change u.val * coords f i = x.x i
    rw [hf]
    exact u.mul_inv_cancel_left _

structure RelativePencil (R : Type u) [CommRing R] (m p : ℕ) : Prop
    extends GeometricTests R m p where
  opens : ∀ (B : Type u) [CommRing B] [Algebra (Base R m p) B] (j : Fin m),
    Function.Injective (inChart (t:=tBase R m p) (k:=j) (B:=B))
  cover : ∀ (B : Type u) [CommRing B] [Algebra (Base R m p) B]
    (y : ChartPoints (Fin m) m (algebraMap (Base R m p) B (tBase R m p))),
    ∃ (j : Fin m) (f : CoordinateRing (tBase R m p) j →ₐ[Base R m p] B), inChart f = y
  overlaps : ∀ (B : Type u) [CommRing B] [Algebra (Base R m p) B] (i j : Fin m)
    (f : CoordinateRing (tBase R m p) i →ₐ[Base R m p] B)
    (g : CoordinateRing (tBase R m p) j →ₐ[Base R m p] B),
    inChart f = inChart g ↔ IsUnit (coords f j) ∧ ∀ l, coords f j * coords g l = coords f l

theorem family (R : Type u) [CommRing R] (m p : ℕ) : RelativePencil R m p :=
  ⟨integral_open R m p,fun _ _ _ j ↦ open_injective j,
    fun _ _ _ y ↦ covered _ y,fun _ _ _ _ _ f g ↦ on_overlap f g⟩

end BUFM.PositiveBG.Hypersurface.Charts
end

end
