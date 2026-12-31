import CoreBatch00683
import Mathlib.Algebra.GeomSum
import CoreBatch10563
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Analysis.Normed.Module.FiniteDimension


-- CFSeries
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical
open BUFM.Periods.SeriesRing Finset
universe u v
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000
variable {E : Type u} [Field E] [CharZero E] {W : Type v} [CommRing W]
    {k : W →+* E} {D : Subring E} {p n i m : ℕ} {q : W} {x y : E}

variable {A : Type u} [CommRing A] {B : Type v} [CommRing B] {a : ℕ → A} {z : A}

theorem map_limit (f : A →+* B) (h : Converges p a z) :
    Converges p (fun n ↦ f (a n)) (f z) := by
  intro d
  obtain ⟨n,hn⟩ := h d
  refine ⟨n,fun i hi ↦ ?_⟩
  have hh := map_dvd f (hn i hi)
  rwa [map_pow,map_natCast,map_sub,map_sum] at hh

theorem scale_limit (x : A) (h : Converges p a z) :
    Converges p (fun n ↦ x*a n) (x*z) := by
  intro d
  obtain ⟨n,hn⟩ := h d
  refine ⟨n,fun i hi ↦ ?_⟩
  rw [←mul_sum,←mul_sub]
  exact dvd_mul_of_dvd_right (hn i hi) x

theorem tail_limit (h : Converges p a z) :
    Converges p (fun n ↦ a (n+1)) (z-a 0) := by
  intro d
  obtain ⟨n,hn⟩ := h d
  refine ⟨n,fun i hi ↦ ?_⟩
  have hh := hn (i+1) (hi.trans (Nat.le_succ i))
  rwa [sum_range_succ',add_comm,←sub_sub] at hh

theorem limit_mod (h : Converges p a z) (d n : ℕ)
    (hd : ∀ i ≥ n, (p:A)^d ∣ a i) :
    (p:A)^d ∣ z - ∑ i ∈ range n, a i := by
  obtain ⟨m,hm⟩ := h d
  rw [←sub_add_sub_cancel z (∑ i ∈ range (max m n), a i)]
  exact dvd_add (hm _ (le_max_left _ _)) (prefix_diff hd (le_max_right _ _))

theorem limit_dvd (h : Converges p a z) (d : ℕ) (hd : ∀ i, (p:A)^d ∣ a i) :
    (p:A)^d ∣ z := by
  simpa only [range_zero,sum_empty,sub_zero] using limit_mod h d 0 (fun i _ ↦ hd i)

theorem upward (hs : Separated p A) (F : A →+* A)
    (h : Converges p a z) (he : ∀ n, F (a n) = (p:A)*a (n+1)) :
    F z = (p:A)*(z-a 0) := by
  have h₁ := map_limit F h
  simp only [he] at h₁
  exact h₁.unique hs (scale_limit _ (tail_limit h))

theorem downward (hs : Separated p A) (F : A →+* A)
    (h : Converges p a z) (he : ∀ n, F (a (n+1)) = (p:A)*a n) :
    F z = F (a 0)+(p:A)*z := by
  have h₁ := map_limit F (tail_limit h)
  simp only [he,map_sub] at h₁
  exact sub_eq_iff_eq_add'.mp (h₁.unique hs (scale_limit _ h))

#print axioms upward
end BUFM.Periods.FilteredDescent
end

end


-- CFPositiveSeries
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical
open BUFM.Periods.SeriesRing Finset
universe u v
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000
variable {E : Type u} [Field E] [CharZero E] {W : Type v} [CommRing W]
    {k : W →+* E} {D : Subring E} {p n i m : ℕ} {q : W} {x y : E}

variable {A : Type u} [CommRing A] {B : Type v} [CommRing B] {b z : A}
    {F : A →+* A} {θ : A →+* B}

def ray (p : ℕ) (b : A) (n : ℕ) := (p:A)^(p^(n+1)-n) * b^(p^(n+1))

theorem ray_bound (hp : 2≤p) (n : ℕ) : 2*(n+1) ≤ p^(n+1) := by
  have h := Nat.lt_two_pow_self (n:=n)
  have h₁ : n+1 ≤ p^n := Nat.le_trans h (Nat.pow_le_pow_left hp _)
  rw [pow_succ']
  exact Nat.mul_le_mul hp h₁

theorem ray_scaled (hp : 2≤p) (h : z^p=(p:A)*b) (n : ℕ) :
    (p:A)^n*ray p b n = z^(p^(n+2)) := by
  have hn := ray_bound hp n
  rw [ray,←mul_assoc,←pow_add,Nat.add_sub_of_le (by omega),←mul_pow,←h,←pow_mul,←pow_succ']

theorem ray_null (hp : 2≤p) (b : A) : Null p (ray p b) := by
  intro d
  refine ⟨d,fun n hn ↦ ?_⟩
  have h := ray_bound hp n
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ (show d≤p^(n+1)-n by omega)) _

theorem ray_action [IsDomain A] (hp : 2≤p) (hne : (p:A)≠0) (h : z^p=(p:A)*b)
    (hf : F z=z^p) (n : ℕ) : F (ray p b n)=(p:A)*ray p b (n+1) := by
  apply mul_left_cancel₀ (pow_ne_zero n hne)
  have he := congrArg F (ray_scaled hp h n)
  rw [map_mul,map_pow,map_natCast,map_pow,hf,←pow_mul,←pow_succ'] at he
  rw [he,←mul_assoc,←pow_succ,ray_scaled hp h]

theorem ray_weight [IsDomain B] (hp : 2≤p) (hne : (p:B)≠0)
    (h : z^p=(p:A)*b) (hz : (p:B) ∣ θ z) (n : ℕ) :
    (p:B)^4 ∣ θ (ray p b n) := by
  suffices (p:B)^n * (p:B)^4 ∣ (p:B)^n * θ (ray p b n) by
    obtain ⟨a,ha⟩ := this
    rw [mul_assoc] at ha
    exact ⟨a,mul_left_cancel₀ (pow_ne_zero n hne) ha⟩
  have he := congrArg θ (ray_scaled hp h n)
  rw [map_mul,map_pow,map_natCast,map_pow] at he
  rw [he,←pow_add]
  have hh : 2*(n+2) ≤ p^(n+2) := ray_bound hp (n+1)
  exact (pow_dvd_pow _ (show n+4 ≤ p^(n+2) by omega)).trans (pow_dvd_pow_of_dvd hz _)

#print axioms ray_action
#print axioms ray_weight
end BUFM.Periods.FilteredDescent
end

end


-- CFEigenSeries
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical
open BUFM.Periods.SeriesRing Finset
universe u v
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000
variable {E : Type u} [Field E] [CharZero E] {W : Type v} [CommRing W]
    {k : W →+* E} {D : Subring E} {p n i m : ℕ} {q : W} {x y : E}

variable {A : Type u} [CommRing A] {B : Type v} [CommRing B] {b z u : A}
    {F : A →+* A} {θ : A →+* B} {a : ℕ → A}

def OrbitSum (p : ℕ) (b : A) (a : ℕ → A) (u : A) : Prop :=
  ∃ x y, Converges p (ray p b) x ∧ Converges p (fun n ↦ (p:A)^n*a n) y ∧
    u = x + p * a 0 ^ p + (p:A)^2 * y

theorem orbit_exists (hp : 2≤p) (ht : Tails p A) (b : A) (a : ℕ → A) :
    ∃ u, OrbitSum p b a u := by
  obtain ⟨x,hx⟩ := (ray_null hp b).summable ht
  have h : Null p (fun n ↦ (p:A)^n*a n) :=
    fun d ↦ ⟨d,fun i hi ↦ dvd_mul_of_dvd_left (pow_dvd_pow _ hi) _⟩
  obtain ⟨y,hy⟩ := h.summable ht
  exact ⟨_,x,y,hx,hy,rfl⟩

theorem OrbitSum.eigen [IsDomain A] (hu : OrbitSum p b a u)
    (hs : Separated p A) (hp : 2≤p) (hne : (p:A)≠0) (h : (a 0)^p=(p:A)*b)
    (hf : F (a 0)=(a 0)^p) (ha : ∀ n, F (a (n+1))=a n) : F u = (p:A)*u := by
  obtain ⟨x,y,hx,hy,rfl⟩ := hu
  have hx' := upward hs F hx (ray_action hp hne h hf)
  have hy' := downward hs F hy (fun n ↦ by rw [map_mul,map_pow,map_natCast,ha,pow_succ',mul_assoc])
  rw [pow_zero,one_mul,hf] at hy'
  have h₀ := ray_scaled hp h 0
  rw [pow_zero,one_mul,zero_add,pow_succ p 1,pow_one,pow_mul] at h₀
  rw [map_add,map_add,map_mul,map_pow,map_natCast,hx',hf,map_mul,map_pow,map_natCast,hy',h₀]
  ring

def mainTerm (p : ℕ) (π x : B) :=
  x^p + π*x + if p=2 then x^4 else 0

theorem smallTerm (p : ℕ) (hp : 2≤p) (x : B) : (p:B)^4 ∣
    (p:B)*((p:B)*x^p)^p - (p:B)^3*(if p=2 then x^4 else 0) := by
  by_cases h : p=2
  · subst p
    rw [if_pos rfl,Nat.cast_ofNat,show (2:B)*((2:B)*x^2)^2 - (2:B)^3*x^4=0 by ring]
    exact dvd_zero _
  rw [if_neg h,mul_zero,sub_zero,mul_pow,←mul_assoc,←pow_succ']
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _

theorem OrbitSum.lead [IsDomain B] (hu : OrbitSum p b a u)
    (hp : 2≤p) (hne : (p:B)≠0) (h : (a 0)^p=(p:A)*b)
    {π r : B} (h₀ : θ (a 0)=(p:B)*r^p) (h₁ : θ (a 1)=π*r) :
    (p:B)^4 ∣ θ u - (p:B)^3 * mainTerm p π r := by
  obtain ⟨x,y,hx,hy,rfl⟩ := hu
  have hx' := limit_dvd (map_limit θ hx) 4 (ray_weight hp hne h ⟨_,h₀⟩)
  have hy' := limit_mod (map_limit θ hy) 2 2
    (fun i hi ↦ by rw [map_mul,map_pow,map_natCast];exact dvd_mul_of_dvd_left (pow_dvd_pow _ hi) _)
  rw [sum_range_succ,sum_range_one,pow_zero,one_mul,pow_one,map_mul,map_natCast,h₀,h₁] at hy'
  obtain ⟨d,hd⟩ := hx'
  obtain ⟨e,he⟩ := hy'
  obtain ⟨f,hf⟩ := smallTerm p hp r
  refine ⟨d+f+e,?_⟩
  rw [map_add,map_add,map_mul,map_pow,map_natCast,hd,map_mul,map_pow,map_natCast,h₀,
    sub_eq_iff_eq_add.mp he,sub_eq_iff_eq_add.mp hf,mainTerm]
  ring

#print axioms OrbitSum.eigen
#print axioms OrbitSum.lead
end BUFM.Periods.FilteredDescent
end

end


-- CFSeriesLift
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical
open BUFM.Periods.SeriesRing Finset
universe u v
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000
variable {E : Type u} [Field E] [CharZero E] {W : Type v} [CommRing W]
    {k : W →+* E} {D : Subring E} {p n i m : ℕ} {q : W} {x y : E}

variable {A : Type u} [CommRing A] {B : Type v} [CommRing B] {b z u : A}
    {F : A →+* A} {θ : A →+* B} {a : ℕ → A}

theorem geometric_series (ht : Tails p A) (a : ℕ → A) :
    ∃ x, Converges p (fun n ↦ (p:A)^n * a n) x := by
  apply Null.summable ht
  exact fun d ↦ ⟨d,fun i hi ↦ dvd_mul_of_dvd_left (pow_dvd_pow _ hi) _⟩

theorem geometric_recurrence {b : ℕ → B} (d : B)
    (h : ∀ n, θ (a n) = d*(b n-p*b (n+1))) :
    Converges p (fun n ↦ θ ((p:A)^n*a n)) (d*b 0) := by
  intro N
  refine ⟨N,fun n hn ↦ (pow_dvd_pow (p:B) hn).trans ?_⟩
  refine ⟨d*b n,?_⟩
  clear hn
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,←sub_sub,ih,map_mul,map_pow,map_natCast,h,pow_succ]
    ring

theorem geometric_eigen (hs : Separated p A)
    (ha : ∀ n, F (a n)=(p:A)*a n) (hu : Converges p (fun n ↦ (p:A)^n*a n) u) :
    F u=(p:A)*u := by
  have h := map_limit F hu
  simp only [map_mul,map_pow,map_natCast,ha,mul_left_comm ((p:A)^_)] at h
  exact h.unique hs (scale_limit _ hu)

theorem lift_eigen (hs : Separated p A) (ht : Tails p A) (hs' : Separated p B)
    (h : ∀ x, ∃ u, F u=(p:A)*u ∧ (p:B)^4 ∣ θ u - (p:B)^3*x)
    (x : B) : ∃ u, F u=(p:A)*u ∧ θ u=(p:B)^3*x := by
  choose f hf g hg using h
  let b (n : ℕ) := (fun y ↦ -g y)^[n] x
  let a (n : ℕ) := f (b n)
  have he (n : ℕ) : θ (a n) = (p:B)^3*(b n-p*b (n+1)) := by
    have h₀ : b (n+1) = -g (b n) := Function.iterate_succ_apply' _ _ _
    rw [h₀,show a n=f (b n) from rfl,sub_eq_iff_eq_add.mp (hg _)]
    ring
  obtain ⟨u,hu⟩ := geometric_series ht a
  exact ⟨u,geometric_eigen hs (fun n ↦ hf _) hu,
    (map_limit θ hu).unique hs' (geometric_recurrence _ he)⟩

theorem mainTerm_diff (p : ℕ) (π : B) {x y : B} (h : (p:B) ∣ x-y) :
    (p:B) ∣ mainTerm p π x - mainTerm p π y := by
  unfold mainTerm
  rw [add_sub_add_comm,add_sub_add_comm,←mul_sub]
  apply dvd_add (dvd_add (h.trans (sub_dvd_pow_sub_pow _ _ _)) (dvd_mul_of_dvd_right h _))
  split
  · exact h.trans (sub_dvd_pow_sub_pow _ _ _)
  rw [sub_self]
  exact dvd_zero _

#print axioms lift_eigen
end BUFM.Periods.FilteredDescent
end

end


-- GAdic
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.Specializations
open scoped Classical
open Polynomial IsLocalRing
universe u v w x y
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

open BUFM.Periods.FilteredDescent BUFM.Periods.SeriesRing Finset
variable {W : Type u} [CommRing W] {D : Type v} [CommRing D]
    {A : Type w} [CommRing A] {E : Type x} [CommRing E] {S : Type y}
    {p : ℕ} {θ : W →+* D} {j : W →+* A} {l : A →+* E} {q : W}

theorem small_separated (hs : Separated p D) (hθ : ∀ x, θ x=0 ↔ q∣x)
    {x : W} (h : ∀ n : ℕ, ∃ z : W, q ∣ x-(p:W)^n*z) : q∣x := by
  apply (hθ x).mp
  apply hs
  intro n
  obtain ⟨z,hz⟩ := h n
  have he := (hθ _).mpr hz
  rw [map_sub,map_mul,map_pow,map_natCast] at he
  exact ⟨θ z,sub_eq_zero.mp he⟩

theorem square_separated [IsDomain W] [IsDomain D]
    (hs : Separated p D) (hp : (p:D)≠0) (hq : q≠0) (hθ : ∀ x, θ x=0 ↔ q∣x)
    {x : W} (h : ∀ n : ℕ, ∃ z : W, q^2 ∣ x-(p:W)^n*z) : q^2∣x := by
  have hq' : q∣q^2 := dvd_pow_self _ (by decide)
  have he : q∣x := small_separated hs hθ (fun n ↦
    (h n).imp fun _ e ↦ hq'.trans e)
  have hx := (hθ _).mpr he
  obtain ⟨y,rfl⟩ := he
  rw [pow_two]
  apply mul_dvd_mul_left
  apply small_separated hs hθ
  intro n
  obtain ⟨z,hz⟩ := h n
  have e := (hθ _).mpr (hq'.trans hz)
  rw [map_sub,hx,zero_sub,neg_eq_zero,map_mul,map_pow,map_natCast] at e
  obtain ⟨r,rfl⟩ := (hθ z).mp ((mul_eq_zero.mp e).resolve_left (pow_ne_zero _ hp))
  rw [mul_left_comm _ q r,←mul_sub,pow_two,mul_dvd_mul_iff_left hq] at hz
  exact ⟨r,hz⟩

structure Reduction2 (p : ℕ) (l : A →+* E) (j : W →+* A) (q : W) : Prop where
  lift : ∀ a : A, ∃ w : W, l (j q)^2 ∣ l a - l (j w)
  separated : ∀ x : A, (∀ n : ℕ, ∃ y : A, l (j q)^2 ∣ l (x-(p:A)^n*y)) → l (j q)^2∣l x

theorem reduce_square [IsDomain W] [IsDomain D]
    (hs : Separated p D) (hp : (p:D)≠0) (hq : q≠0) (hθ : ∀ x, θ x=0 ↔ q∣x)
    (hr : ∀ w : W, l (j q)^2 ∣ l (j w) → q^2 ∣ w)
    (hl : ∀ a : A, ∃ w : W, l (j q)^2 ∣ l a - l (j w)) :
    Reduction2 p l j q := by
  refine ⟨hl,?_⟩
  intro x h
  obtain ⟨w,hw⟩ := hl x
  have h₀ : q^2∣w := by
    apply square_separated hs hp hq hθ
    intro n
    obtain ⟨y,hy⟩ := h n
    obtain ⟨v,hv⟩ := hl y
    refine ⟨v,hr _ ?_⟩
    rw [map_sub,map_mul,map_pow,map_natCast,map_sub,map_mul]
    rw [map_sub,map_mul] at hy
    have e := dvd_sub hy hw
    rw [sub_sub_sub_cancel_left] at e
    rw [←sub_add_sub_cancel _ (l ((p:A)^n)*l y),←mul_sub]
    exact dvd_add e (dvd_mul_of_dvd_right hv _)
  have h₁ := _root_.map_dvd l (_root_.map_dvd j h₀)
  rw [map_pow,map_pow] at h₁
  exact (dvd_sub_left h₁).mp hw

#print axioms reduce_square
end BUFM.Periods.Specializations
end

end


-- GProject
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.Specializations
open scoped Classical
open Polynomial IsLocalRing
universe u v w x y
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

open BUFM.Periods.FilteredDescent BUFM.Periods.SeriesRing Finset
variable {W : Type u} [CommRing W] {D : Type v} [CommRing D]
    {A : Type w} [CommRing A] {E : Type x} [CommRing E] {S : Type y}
    {p : ℕ} {θ : W →+* D} {j : W →+* A} {l : A →+* E} {q : W}

namespace Reduction2
variable (H : Reduction2 p l j q) (M : Families S W)

def families (H : Reduction2 p l j q) (M : Families S W) : Families S A where
  valid f := ∃ g : S → W, M.valid g ∧ ∀ w, l (j q)^2 ∣ l (f w) - l (j (g w))
  fixed a := by
    obtain ⟨x,hx⟩ := H.lift a
    exact ⟨_,M.fixed x,fun _ ↦ hx⟩
  sub := by
    rintro f g ⟨u,hu,hf⟩ ⟨v,hv,hg⟩
    refine ⟨_,M.sub hu hv,?_⟩
    intro w
    dsimp only
    rw [map_sub,map_sub,map_sub,sub_sub_sub_comm]
    exact dvd_sub (hf w) (hg w)
  mul := by
    rintro f g ⟨u,hu,hf⟩ ⟨v,hv,hg⟩
    refine ⟨_,M.mul hu hv,?_⟩
    intro w
    dsimp only
    rw [map_mul,map_mul,map_mul,←sub_add_sub_cancel _ (l (j (u w))*l (g w)),
      ←sub_mul,←mul_sub]
    exact dvd_add (dvd_mul_of_dvd_left (hf w) _) (dvd_mul_of_dvd_right (hg w) _)

theorem image {f : S → W} (h : M.valid f) :
    (H.families M).valid (fun w ↦ j (f w)) :=
  ⟨f,h,fun _ ↦ by dsimp only; rw [sub_self]; exact dvd_zero _⟩

include H in
theorem scaled_limit {n : ℕ → ℕ} (hn : ∀ k, k≤n k) {a : S → ℕ → A} {x : S → A}
    (hx : ∀ w : S, Converges p (fun k ↦ (p:A)^n k*a w k) (x w))
    {b : S → ℕ → W} {y : S → W}
    (hy : ∀ w : S, Converges p (fun k ↦ (p:W)^n k*b w k) (y w))
    (h : ∀ k w, l (j q)^2 ∣ l (a w k) - l (j (b w k))) (w : S) :
    l (j q)^2 ∣ l (x w) - l (j (y w)) := by
  rw [←map_sub]
  apply H.separated
  intro d
  have h₁ := limit_mod (hx w) d d (fun r hr ↦
    dvd_mul_of_dvd_left (pow_dvd_pow _ (hr.trans (hn _))) _)
  have h₂ := _root_.map_dvd j (limit_mod (hy w) d d (fun r hr ↦
    dvd_mul_of_dvd_left (pow_dvd_pow _ (hr.trans (hn _))) _))
  rw [map_sub,map_sum,map_pow,map_natCast] at h₂
  obtain ⟨u,hu⟩ := dvd_sub h₁ h₂
  rw [sub_sub_sub_comm] at hu
  refine ⟨u,?_⟩
  rw [sub_eq_iff_eq_add'.mp hu,add_sub_cancel_right,←sum_sub_distrib,map_sum]
  apply Finset.dvd_sum
  intro r _
  dsimp only
  rw [map_sub,map_mul,map_mul,map_mul,map_pow j,map_natCast j,←mul_sub]
  exact dvd_mul_of_dvd_right (h _ _) _

#print axioms scaled_limit
end Reduction2
end BUFM.Periods.Specializations
end

end


-- GProjectSum
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.Specializations
open scoped Classical
open Polynomial IsLocalRing
universe u v w x y
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

open BUFM.Periods.FilteredDescent BUFM.Periods.SeriesRing Finset
variable {W : Type u} [CommRing W] {D : Type v} [CommRing D]
    {A : Type w} [CommRing A] {E : Type x} [CommRing E] {S : Type y}
    {p : ℕ} {θ : W →+* D} {j : W →+* A} {l : A →+* E} {q : W}

namespace Reduction2
variable (H : Reduction2 p l j q) (M : Families S W)

theorem weighted (ht : Tails p W) (hm : M.Closed p)
    {n : ℕ → ℕ} (hn : ∀ k, k≤n k) {a : S → ℕ → A} {x : S → A}
    (ha : ∀ k, (H.families M).valid (fun w ↦ a w k))
    (hx : ∀ w : S, Converges p (fun k ↦ (p:A)^n k*a w k) (x w)) :
    (H.families M).valid x := by
  change ∀ k, ∃ g : S → W, M.valid g ∧ ∀ w, l (j q)^2 ∣ l (a w k) - l (j (g w)) at ha
  choose b hb hh using ha
  have hsum (w : S) : Null p (fun k ↦ (p:W)^n k*b k w) :=
    fun d ↦ ⟨d,fun r hr ↦ dvd_mul_of_dvd_left (pow_dvd_pow _ (hr.trans (hn _))) _⟩
  choose y hy using fun w ↦ (hsum w).summable ht
  refine ⟨y,?_,H.scaled_limit hn hx (b:=fun w k ↦ b k w) hy hh⟩
  apply hm
  intro d
  let f (w : S) (k : ℕ) := (p:W)^n k*b k w
  have hf : ∀ k, M.valid (fun w ↦ f w k) :=
    fun k ↦ M.mul (M.fixed _) (hb k)
  refine ⟨_,M.sum (range d) hf,?_⟩
  exact fun w ↦ limit_mod (hy w) d d (fun r hr ↦
    dvd_mul_of_dvd_left (pow_dvd_pow _ (hr.trans (hn _))) _)

theorem geometric (ht : Tails p W) (hm : M.Closed p)
    {a : S → ℕ → A} {x : S → A}
    (ha : ∀ k, (H.families M).valid (fun w ↦ a w k))
    (hx : ∀ w : S, Converges p (fun k ↦ (p:A)^k*a w k) (x w)) :
    (H.families M).valid x := H.weighted M ht hm (n:=id) (fun _ ↦ le_rfl) ha hx

theorem orbit (hp : 2≤p) (ht : Tails p W) (hm : M.Closed p)
    {b : S → A} {a : S → ℕ → A} {x : S → A}
    (hb : (H.families M).valid b) (ha : ∀ k, (H.families M).valid (fun w ↦ a w k))
    (hx : ∀ w : S, OrbitSum p (b w) (a w) (x w)) : (H.families M).valid x := by
  unfold OrbitSum at hx
  choose u v hu hv h using hx
  let n (k : ℕ) := p^(k+1)-k
  have hn (k : ℕ) : k≤n k := by
    have e := ray_bound hp k
    unfold n
    omega
  let C := H.families M
  have h₁ : C.valid u := H.weighted M ht hm hn
    (a:=fun w k ↦ b w^(p^(k+1))) (fun _ ↦ C.pow hb _) hu
  have h₂ : C.valid v := H.geometric M ht hm ha hv
  rw [funext h]
  exact C.add (C.add h₁ (C.mul (C.fixed _) (C.pow (ha 0) p))) (C.mul (C.fixed _) h₂)

#print axioms orbit
end Reduction2
end BUFM.Periods.Specializations
end

end


-- GGeometric
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.Specializations
open scoped Classical
open Polynomial IsLocalRing
universe u v w x y
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

open BUFM.Periods.FilteredDescent BUFM.Periods.SeriesRing Finset
variable {W : Type u} [CommRing W] {D : Type v} [CommRing D]
    {A : Type w} [CommRing A] {E : Type x} [CommRing E] {S : Type y}
    {p : ℕ} {θ : W →+* D} {j : W →+* A} {l : A →+* E} {q : W}

theorem geometric_family (N : Families S A) (M : Families S D)
    (F : A →+* A) (θ : A →+* D)
    (hs : Separated p A) (ht : Tails p A) (hs' : Separated p D)
    (hn : ∀ (a : S → ℕ → A) (x : S → A), (∀ k, N.valid (fun w ↦ a w k)) →
      (∀ w : S, Converges p (fun k ↦ (p:A)^k*a w k) (x w)) → N.valid x)
    (h : ∀ f : S → D, M.valid f → ∃ u : S → A, N.valid u ∧ ∃ y : S → D, M.valid y ∧
      ∀ w : S, F (u w)=(p:A)*u w ∧ θ (u w)=(p:D)^3*(f w-p*y w))
    {f : S → D} (hf : M.valid f) :
    ∃ u : S → A, N.valid u ∧ ∀ w : S, F (u w)=(p:A)*u w ∧ θ (u w)=(p:D)^3*f w := by
  let B := {g : S → D // M.valid g}
  choose u hu g hg he using fun z : B ↦ h z.val z.property
  let b (n : ℕ) : B := (fun z ↦ (⟨g z,hg z⟩:B))^[n] ⟨f,hf⟩
  let a (w : S) (n : ℕ) := u (b n) w
  have h₀ (n : ℕ) : (b (n+1)).val=g (b n) :=
    congrArg Subtype.val (Function.iterate_succ_apply' _ _ _)
  choose x hx using fun w ↦ geometric_series ht (a w)
  refine ⟨x,hn a x (fun n ↦ hu _) hx,?_⟩
  intro w
  have h₁ : ∀ n, θ (a w n)=(p:D)^3*((b n).val w-p*(b (n+1)).val w) := fun n ↦ by
    rw [h₀]
    exact (he (b n) w).2
  exact ⟨geometric_eigen hs (fun n ↦ (he (b n) w).1) (hx w),
    (map_limit θ (hx w)).unique hs' (geometric_recurrence _ (b:=fun n ↦ (b n).val w) h₁)⟩

variable {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] [ValuationRing R]
    {O : Type x} [CommRing O] [IsDomain O] [IsLocalRing O] [ValuationRing O] [Algebra R O]
    {j₀ : R →+* D} [IsDomain D]

theorem correct (H : Curve R O) (hj : Reflects j₀) (hp : (p:D)≠0)
    {f g : Sample R O → D} (hf : Controlled j₀ (p:R) f) (hg : Controlled j₀ (p:R) g)
    (h : ∀ w, (p:D)^4 ∣ g w-(p:D)^3*f w) :
    ∃ y : Sample R O → D, Controlled j₀ (p:R) y ∧
      ∀ w, g w=(p:D)^3*(f w-p*y w) := by
  choose y hy using fun w ↦ (dvd_neg.mpr (h w))
  have h₁ := ((Controlled.fixed (O:=O) (a:=(p:R)) (j:=j₀) ((p:R)^3)).mul hf).sub hg
  refine ⟨y,h₁.divide H hj (b:=(p:R)^4) ?_ (dvd_refl _) ?_,?_⟩
  · rw [map_pow,map_natCast]
    exact pow_ne_zero _ hp
  · apply Filter.Eventually.of_forall
    intro w
    simp only [map_pow,map_natCast]
    rw [←neg_sub]
    exact hy w
  intro w
  have h₂ := hy w
  rw [neg_sub,sub_eq_iff_eq_add'] at h₂
  rw [mul_sub,←mul_assoc,←pow_succ,h₂,show (3:ℕ)+1=4 from rfl,add_sub_cancel_right]

#print axioms geometric_family
#print axioms correct
end BUFM.Periods.Specializations
end

end


-- JJet
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.Specializations
open scoped Classical
open Polynomial IsLocalRing
universe u v w x y
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

open BUFM.Periods.FilteredDescent BUFM.Periods.SeriesRing Finset
variable {A : Type u} [CommRing A] {D : Type v} [CommRing D]
    {I : Type w} [Fintype I] {p : ℕ}

structure Jet (θ : A →+* D) where
  graph : A → D → Prop
  res : ∀ {x b}, graph x b → θ x=0
  witness : ∀ {x}, θ x=0 → ∃ b, graph x b
  unique : ∀ {x b c}, graph x b → graph x c → b=c
  sub : ∀ {x y b c}, graph x b → graph y c → graph (x-y) (b-c)
  mul : ∀ (a : A) {x b}, graph x b → graph (a*x) (θ a*b)

namespace Jet
variable {θ : A →+* D} {x y : A} {b c : D} (J : Jet θ)

theorem zero : J.graph 0 0 := by
  obtain ⟨b,hb⟩ := J.witness (map_zero θ)
  simpa only [sub_self] using J.sub hb hb

theorem neg (h : J.graph x b) : J.graph (-x) (-b) := by
  simpa only [zero_sub] using J.sub J.zero h

theorem add (h : J.graph x b) (k : J.graph y c) : J.graph (x+y) (b+c) := by
  simpa only [sub_neg_eq_add] using J.sub h (J.neg k)

theorem sum {ι : Type w} (s : Finset ι) {x : ι → A} {b : ι → D}
    (h : ∀ i, J.graph (x i) (b i)) :
    J.graph (∑ i∈s, x i) (∑ i∈s, b i) := by
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using J.zero
  | insert i s hi ih => rw [sum_insert hi,sum_insert hi];exact J.add (h i) ih

theorem divides [IsDomain D] (hp : (p:D)≠0) (h : J.graph x b) (m : ℕ) (hd : (p:A)^m ∣ x) :
    (p:D)^m ∣ b := by
  obtain ⟨z,rfl⟩ := hd
  have he := J.res h
  rw [map_mul,map_pow,map_natCast] at he
  obtain ⟨d,hd⟩ := J.witness ((mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hp))
  exact ⟨d,by simpa only [map_pow,map_natCast] using J.unique h (J.mul ((p:A)^m) hd)⟩

theorem converges [IsDomain D] (hp : (p:D)≠0) (hs : Separated p D)
    {u : ℕ → A} {v : ℕ → D} (h : ∀ n, J.graph (u n) (v n))
    (hu : Converges p u x) (hv : Converges p v b) : J.graph x b := by
  have he : θ x=0 := by
    have h₀ := map_limit θ hu
    apply hs
    intro d
    obtain ⟨n,hn⟩ := h₀ d
    simpa only [fun i ↦ J.res (h i),sum_const_zero,sub_zero] using hn n le_rfl
  obtain ⟨c,hc⟩ := J.witness he
  have hc' : Converges p v c := by
    intro m
    obtain ⟨n,hn⟩ := hu m
    exact ⟨n,fun k hk ↦ J.divides hp (J.sub hc (J.sum _ h)) m (hn k hk)⟩
  exact hc'.unique hs hv ▸ hc

end Jet

structure Slope (p : ℕ) (I : Type w) [Fintype I] (A : Type u) [CommRing A] (D : Type v)
    [CommRing D] where
  F : A →+* A
  θ : A →+* D
  J : Jet θ
  α : I → D
  v : I → A
  rel : ∑ i, θ (v i)*α i=0

namespace Slope
variable (C : Slope p I A D)

def dot (r : I → A) := ∑ i, C.v i*r i

structure Fit (z : D) (r : I → A) (b : D) : Prop where
  eigen : ∀ i, C.F (r i)=(p:A)*r i
  scalar : ∀ i, C.θ (r i)=C.α i*z
  out : C.J.graph (C.dot r) b

theorem dot_zero {r : I → A} {z : D} (h : ∀ i, C.θ (r i)=C.α i*z) :
    C.θ (C.dot r)=0 := by
  unfold dot
  rw [map_sum]
  simp only [map_mul,h,←mul_assoc,←sum_mul,C.rel,zero_mul]

variable {C : Slope p I A D} {z z' b b' : D} {r r' : I → A}

theorem Fit.sub (h : C.Fit z r b) (k : C.Fit z' r' b') :
    C.Fit (z-z') (r-r') (b-b') := by
  constructor
  · intro i
    rw [Pi.sub_apply,map_sub,h.eigen,k.eigen,mul_sub]
  · intro i
    rw [Pi.sub_apply,map_sub,h.scalar,k.scalar,mul_sub]
  · simpa only [dot,Pi.sub_apply,mul_sub,sum_sub_distrib] using C.J.sub h.out k.out

#print axioms Fit.sub
#print axioms Jet.converges
end Slope
end BUFM.Periods.Specializations
end

end


-- JSeries
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.Specializations
open scoped Classical
open Polynomial IsLocalRing
universe u v w x y
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

open BUFM.Periods.FilteredDescent BUFM.Periods.SeriesRing Finset
variable {A : Type u} [CommRing A] {D : Type v} [CommRing D]
    {I : Type w} [Fintype I] {p : ℕ}

theorem finite_limit {ι : Type w} (s : Finset ι) {u : ι → ℕ → A} {x : ι → A}
    (h : ∀ i, Converges p (u i) (x i)) :
    Converges p (fun n ↦ ∑ i∈s, u i n) (∑ i∈s, x i) := by
  induction s using Finset.induction_on with
  | empty =>
    intro d
    exact ⟨0,fun _ _ ↦ by simp⟩
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i).add ih

namespace Slope
variable (C : Slope p I A D) {r : I → ℕ → A} {x : I → A}

theorem dot_limit (h : ∀ i, Converges p (fun n ↦ (p:A)^n*r i n) (x i)) :
    Converges p (fun n ↦ (p:A)^n * C.dot (fun i ↦ r i n)) (C.dot x) := by
  have he := finite_limit univ (fun i ↦ scale_limit (C.v i) (h i))
  simp only [mul_left_comm (C.v _) ((p:A)^_),←mul_sum] at he
  exact he

theorem fit_limit [IsDomain D] (hp : (p:D)≠0) (hs : Separated p D) (ha : Separated p A)
    {z b : ℕ → D} {s t : D} (h : ∀ n, C.Fit (z n) (fun i ↦ r i n) (b n))
    (hz : Converges p (fun n ↦ (p:D)^n*z n) s)
    (hr : ∀ i, Converges p (fun n ↦ (p:A)^n*r i n) (x i))
    (hb : Converges p (fun n ↦ (p:D)^n*b n) t) :
    C.Fit s x t := by
  constructor
  · exact fun i ↦ geometric_eigen ha (fun n ↦ (h n).eigen i) (hr i)
  · intro i
    have h₁ := map_limit C.θ (hr i)
    simp only [map_mul,map_pow,map_natCast,fun n ↦ (h n).scalar i,mul_left_comm ((p:D)^_)] at h₁
    exact h₁.unique hs (scale_limit _ hz)
  apply C.J.converges hp hs _ (C.dot_limit hr) hb
  intro n
  simpa only [map_pow,map_natCast] using C.J.mul ((p:A)^n) (h n).out

theorem complete [IsDomain D] (hp : (p:D)≠0) (hs : Separated p D) (ha : Separated p A)
    (ht : Tails p D) (ht' : Tails p A) (n : ℕ)
    (h : ∀ d : D, ∃ z r b, C.Fit z r b ∧ (p:D)^(n+1)∣b-(p:D)^n*d) (d : D) :
    ∃ z r, C.Fit z r ((p:D)^n*d) := by
  choose z r b he g hg using h
  let e (m : ℕ) := (fun y ↦ -g y)^[m] d
  have h₀ (m : ℕ) : (RingHom.id D) (b (e m)) = (p:D)^n*(e m-p*e (m+1)) := by
    have h₁ : e (m+1) = -g (e m) := Function.iterate_succ_apply' _ _ _
    rw [h₁,RingHom.id_apply,sub_eq_iff_eq_add.mp (hg _),pow_succ]
    ring
  obtain ⟨s,hs'⟩ := geometric_series ht (fun m ↦ z (e m))
  choose x hx using fun i ↦ geometric_series ht' (fun m ↦ r (e m) i)
  have hh := geometric_recurrence _ (a:=fun m ↦ b (e m)) (b:=e) h₀
  exact ⟨s,x,C.fit_limit hp hs ha (z:=fun m ↦ z (e m)) (r:=fun i m ↦ r (e m) i)
    (b:=fun m ↦ b (e m)) (fun m ↦ he (e m)) hs' hx hh⟩

#print axioms complete
end Slope
end BUFM.Periods.Specializations
end

end


-- JDichotomy
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.Specializations
open scoped Classical
open Polynomial IsLocalRing
universe u v w x y
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

open BUFM.Periods.FilteredDescent BUFM.Periods.SeriesRing Finset
variable {A : Type u} [CommRing A] {D : Type v} [CommRing D]
    {I : Type w} [Fintype I] {p : ℕ}

open Filter
variable {R : Type x} [CommRing R] [IsDomain R] [IsLocalRing R] [ValuationRing R]
    {O : Type y} [CommRing O] [IsDomain O] [IsLocalRing O] [ValuationRing O] [Algebra R O]
    {j : R →+* D}
local notation "S" => Sample R O
namespace Slope
variable (C : Slope p I A D)

def Thin (j : R →+* D) : Prop :=
  ∀ x : R, ∀ m : ℕ, ∃ r b, C.Fit ((p:D)^3*j x) r b ∧ (p:D)^m∣b

def Full : Prop :=
  ∃ n : ℕ, ∀ x : D, ∃ z r, C.Fit z r ((p:D)^n*x)

variable {C} {f : Sample R O → D} {r : Sample R O → I → A} {t : O}

theorem of_flat (H : Curve R O) (ht : Generic R t) (hf : Flat j (p:R) f)
    (hr : ∀ w : S, C.Fit ((p:D)^3*j (w.2 t)) (r w) (f w)) : C.Thin j := by
  intro x m
  obtain ⟨a,ha⟩ := hf m
  obtain ⟨u,v,hu,hv,e⟩ := H.difference ht ha x
  have h := (hr u).sub (hr v)
  rw [←mul_sub,←map_sub,e] at h
  have h₁ := dvd_sub hu hv
  rw [sub_sub_sub_cancel_right,map_natCast] at h₁
  exact ⟨_,_,h,h₁⟩

theorem of_varying [IsDomain D] (hp : (p:D)≠0) (hs : Separated p D) (ha : Separated p A)
    (ht : Tails p D) (ht' : Tails p A)
    (hf : Varying j (p:R) f)
    (hr : ∀ w : S, C.Fit ((p:D)^3*j (w.2 t)) (r w) (f w)) : C.Full := by
  obtain ⟨n,h⟩ := hf
  refine ⟨n,C.complete hp hs ha ht ht' n ?_⟩
  intro d
  obtain ⟨u,v,_,_,he⟩ := h 1 d (fun _ ↦ True) (Eventually.of_forall (fun _ ↦ trivial))
  rw [map_natCast] at he
  exact ⟨_,_,_,(hr u).sub (hr v),he⟩

theorem dichotomy [IsDomain D] (C : Slope p I A D) (N : Families S A)
    (H : Curve R O) (hj : Dense j (p:R)) (hp : (p:D)≠0)
    (hs : Separated p D) (ha : Separated p A) (ht : Tails p D) (ht' : Tails p A)
    (lift : ∀ x : S → D, Controlled j (p:R) x → ∃ u : S → A, N.valid u ∧
      ∀ w, C.F (u w)=(p:A)*u w ∧ C.θ (u w)=(p:D)^3*x w)
    (read : ∀ a : S → A, N.valid a → (∀ w, C.θ (a w)=0) →
      ∃ f : S → D, Controlled j (p:R) f ∧ ∀ w, C.J.graph (a w) (f w)) :
    C.Thin j ∨ C.Full := by
  obtain ⟨t,ht₀,_⟩ := H.start
  choose u hu he using fun i ↦ lift (fun w ↦ C.α i * j (w.2 t))
    ((hj.controlled _).mul (Controlled.coordinate t))
  let r (w : S) (i : I) := u i w
  let z (w : S) := (p:D)^3*j (w.2 t)
  have hz (w i) : C.θ (r w i)=C.α i*z w :=
    (he i w).2.trans (mul_left_comm _ _ _)
  have h₁ : N.valid (fun w ↦ C.dot (r w)) := N.sum univ
    (f:=fun w i ↦ C.v i*r w i) (fun i ↦ N.mul (N.fixed _) (hu i))
  obtain ⟨f,hf,h⟩ := read _ h₁ (fun w ↦ C.dot_zero (hz w))
  have hr (w) : C.Fit (z w) (r w) (f w) :=
    ⟨fun i ↦ (he i w).1,hz w,h w⟩
  rcases hf.alternative H hj with h'|h'
  · exact Or.inl (of_flat H ht₀ h' hr)
  exact Or.inr (of_varying hp hs ha ht ht' h' (t:=t) hr)

#print axioms dichotomy
end Slope
end BUFM.Periods.Specializations
end

end


-- JGraph
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.Specializations
open scoped Classical
open Polynomial IsLocalRing
universe u v w x y
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

open Finset
variable {k : Type u} {C : Type v} {H : Type w} {I : Type x} [Fintype I]
    [Field k] [Field C] [Algebra k C] [CommRing H] [IsDomain H]

/-- Algebraic data of a slope-one period extension in Fil⁰. -/
structure Ray (k : Type u) (C : Type v) (H : Type w)
    [Field k] [Field C] [Algebra k C] [CommRing H] [IsDomain H] where
  θ : H →+* C
  s : k →+* H
  commute : ∀ x, θ (s x)=algebraMap k C x
  t : H
  nz : t ≠ 0
  kill : θ t=0
  E : H → Prop
  zero : E 0
  sub : ∀ {x y}, E x → E y → E (x-y)
  smul : ∀ (c : k) {x}, E x → E (s c*x)
  regular : ∀ {x}, E x → θ x=0 → ∃ c, x=t*s c

namespace Ray
variable (R : Ray k C H) (α : I → C) (v : I → H)

def Graph (z b : C) : Prop :=
  ∃ (x : I → H) (y : H), (∀ i, R.E (x i)) ∧ (∀ i, R.θ (x i)=α i*z) ∧
    ∑ i, v i*x i=R.t*y ∧ R.θ y=b

def Alternative : Prop :=
  ∀ {I : Type x} [Fintype I] (α : I → C) (v : I → H),
    ∑ i, R.θ (v i)*α i=0 →
      (∀ V : Submodule k C, FiniteDimensional k V → ∃ z, R.Graph α v z 0 ∧ z∉V) ∨
      (∀ b, ∃ z, R.Graph α v z b)

theorem origin : R.Graph α v 0 0 :=
  ⟨fun _ ↦ 0,0,fun _ ↦ R.zero,fun _ ↦ by rw [map_zero,mul_zero],
    by simp only [mul_zero,sum_const_zero],map_zero _⟩

variable {R α v} {z b z' b' : C}

theorem Graph.sub (h : R.Graph α v z b) (h' : R.Graph α v z' b') :
    R.Graph α v (z-z') (b-b') := by
  obtain ⟨x,y,hx,ha,hv,hb⟩ := h
  obtain ⟨x',y',hx',ha',hv',hb'⟩ := h'
  refine ⟨fun i ↦ x i-x' i,y-y',fun i ↦ R.sub (hx i) (hx' i),fun i ↦ ?_,?_,?_⟩
  · rw [map_sub,ha,ha',mul_sub]
  · simp only [mul_sub,sum_sub_distrib,hv,hv']
  rw [map_sub,hb,hb']

theorem Graph.add (h : R.Graph α v z b) (h' : R.Graph α v z' b') :
    R.Graph α v (z+z') (b+b') := by
  simpa only [zero_sub,sub_neg_eq_add] using h.sub ((R.origin α v).sub h')

theorem Graph.smul (c : k) (h : R.Graph α v z b) : R.Graph α v (c • z) (c • b) := by
  obtain ⟨x,y,hx,ha,hv,hb⟩ := h
  refine ⟨fun i ↦ R.s c*x i,R.s c*y,fun i ↦ R.smul c (hx i),fun i ↦ ?_,?_,?_⟩
  · rw [map_mul,R.commute,ha,Algebra.smul_def,mul_left_comm]
  · rw [mul_left_comm R.t,←hv,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
  rw [map_mul,R.commute,hb,Algebra.smul_def]

theorem Graph.unscale (n : ℕ) (hn : (n:k) ≠ 0)
    (h : R.Graph α v ((n:C)*z) ((n:C)*b)) : R.Graph α v z b := by
  have e (a : C) : (n:k) • a=(n:C)*a := by rw [Algebra.smul_def,map_natCast]
  rw [←e,←e] at h
  simpa only [inv_smul_smul₀ hn] using h.smul (n:k)⁻¹

def vertical (R : Ray k C H) (α : I → C) (v : I → H) : Submodule k C where
  carrier := {b | R.Graph α v 0 b}
  zero_mem' := R.origin α v
  add_mem' {b b'} h h' := (zero_add (0:C)) ▸
    (Graph.add (b:=b) (b':=b') (z:=0) (z':=0) h h')
  smul_mem' c b h := by
    have e := Graph.smul c (show R.Graph α v 0 b from h)
    rw [smul_zero] at e
    exact e

theorem vertical_finite (R : Ray k C H) (α : I → C) (v : I → H) :
    FiniteDimensional k (R.vertical α v) := by
  let V := Submodule.span k (Set.range (fun i ↦ R.θ (v i)))
  haveI : FiniteDimensional k V := Module.Finite.span_of_finite k (Set.finite_range _)
  refine Submodule.finiteDimensional_of_le (S₂:=V) ?_
  rintro b ⟨x,y,hx,ha,hv,hb⟩
  choose c hc using fun i ↦ R.regular (hx i) ((ha i).trans (mul_zero _))
  have he : ∑ i, v i*R.s (c i)=y := by
    apply mul_left_cancel₀ R.nz
    rw [←hv,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hc,mul_left_comm]
  rw [←hb,←he,map_sum]
  refine Submodule.sum_mem _ (fun i _ ↦ ?_)
  rw [map_mul,R.commute,mul_comm,←Algebra.smul_def]
  exact V.smul_mem _ (Submodule.subset_span ⟨i,rfl⟩)

#print axioms vertical_finite
end Ray
end BUFM.Periods.Specializations
end

end


-- JLimits
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.Specializations
open scoped Classical
open Polynomial IsLocalRing
universe u v w x y
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

open Finset
variable {k : Type u} {C : Type v} {H : Type w} {I : Type x} [Fintype I]
    [NontriviallyNormedField k] [CompleteSpace k]
    [NormedField C] [Algebra k C] [ContinuousSMul k C] [CommRing H] [IsDomain H]
    {R : Ray k C H} {α : I → C} {v : I → H} {D : Subring C}
    {p : ℕ} {γ : C}
namespace Ray

theorem disk_smaller (hD : ∀ x : C, x ∈ D ↔ ‖x‖ ≤ 1)
    (hp : ‖(p:C)‖ < 1) (a : C) : ∃ n : ℕ, (p:C)^n*a ∈ D := by
  by_cases h : a=0
  · exact ⟨0,by rw [h,mul_zero];exact D.zero_mem⟩
  have hn := norm_pos_iff.mpr h
  obtain ⟨n,he⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hn) hp
  refine ⟨n,(hD _).mpr ?_⟩
  rw [norm_mul,norm_pow]
  rw [←one_div,lt_div_iff₀ hn] at he
  exact he.le

theorem scale_finite (hD : ∀ x : C, x ∈ D ↔ ‖x‖ ≤ 1) (hp : ‖(p:C)‖ < 1)
    (a : I → C) : ∃ n : ℕ, ∃ b : I → D, ∀ i, (b i).val=(p:C)^n*a i := by
  choose n hn using fun i ↦ disk_smaller hD hp (a i)
  let N := Finset.univ.sup n
  refine ⟨N,fun i ↦ ⟨_,?_⟩,fun _ ↦ rfl⟩
  have h : n i ≤ N := le_sup (mem_univ _)
  rw [←Nat.sub_add_cancel h,pow_add,mul_assoc]
  exact D.mul_mem (D.pow_mem (natCast_mem D p) _) (hn i)

theorem approximate (z : C) (h : ∀ ε : ℝ, 0 < ε → ∃ b, R.Graph α v z b ∧ ‖b‖ < ε) :
    R.Graph α v z 0 := by
  obtain ⟨a,ha,_⟩ := h 1 one_pos
  haveI := R.vertical_finite α v
  have he : a ∈ closure (R.vertical α v : Set C) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨b,hb,hb'⟩ := h ε hε
    refine ⟨a-b,?_,?_⟩
    · have e := ha.sub hb
      rw [sub_self] at e
      exact e
    rw [dist_eq_norm,sub_sub_cancel]
    exact hb'
  rw [(R.vertical α v).closed_of_finiteDimensional.closure_eq] at he
  have hu := ha.sub (show R.Graph α v 0 a from he)
  rwa [sub_self,sub_zero] at hu

theorem graph_of_tiny (hD : ∀ x : C, x ∈ D ↔ ‖x‖ ≤ 1)
    (hp : ‖(p:C)‖ < 1) (hγ : γ ≠ 0) {z : C}
    (h : ∀ m : ℕ, ∃ b : D, R.Graph α v z (γ*b.val) ∧ (p:D)^m∣b) :
    R.Graph α v z 0 := by
  refine approximate _ fun ε hε ↦ ?_
  have hγ' := norm_pos_iff.mpr hγ
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos hε hγ') hp
  obtain ⟨_,he,b,rfl⟩ := h n
  refine ⟨_,he,?_⟩
  rw [norm_mul,mul_comm,←lt_div_iff₀ hγ']
  change ‖(p:C)^n*b.val‖ < _
  rw [norm_mul,norm_pow]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) ((hD _).mp b.property)) hn

theorem graph_unscale {z b : C} (hp : (p:k) ≠ 0) (n : ℕ)
    (h : R.Graph α v ((p:C)^n*z) ((p:C)^n*b)) : R.Graph α v z b := by
  refine Graph.unscale (p^n) (by rw [Nat.cast_pow];exact pow_ne_zero n hp) ?_
  rwa [Nat.cast_pow]

theorem graph_full (hD : ∀ x : C, x ∈ D ↔ ‖x‖ ≤ 1)
    (hp : ‖(p:C)‖ < 1) (hn : (p:k) ≠ 0) (hγ : γ ≠ 0)
    (h : ∀ x : D, ∃ z, R.Graph α v z (γ*x.val)) (b : C) :
    ∃ z, R.Graph α v z b := by
  obtain ⟨n,hx⟩ := disk_smaller hD hp (b/γ)
  obtain ⟨z,hz⟩ := h ⟨_,hx⟩
  have hp' : (p:C) ≠ 0 := by
    rw [←map_natCast (algebraMap k C)]
    exact (map_ne_zero_iff _ (algebraMap k C).injective).mpr hn
  refine ⟨z / (p:C)^n,graph_unscale hn n ?_⟩
  rw [mul_div_cancel₀ z (pow_ne_zero _ hp')]
  change R.Graph α v z (γ*((p:C)^n*(b/γ))) at hz
  rwa [mul_left_comm,mul_div_cancel₀ _ hγ] at hz

theorem graph_unbounded {Q : Type y} [Field Q] [Algebra k Q]
    (j : Q →ₐ[k] C) (hinf : ¬FiniteDimensional k Q)
    (h : ∀ x : Q, R.Graph α v (j x) 0) (V : Submodule k C) (hf : FiniteDimensional k V) :
    ∃ z, R.Graph α v z 0 ∧ z ∉ V := by
  by_contra! ne
  let f : Q →ₗ[k] V := j.toLinearMap.codRestrict V (fun x ↦ ne _ (h x))
  exact hinf (FiniteDimensional.of_injective f
    (fun _ _ he ↦ j.injective (congrArg Subtype.val he)))

#print axioms approximate
#print axioms graph_unbounded
end Ray
end BUFM.Periods.Specializations
end

end


-- JBridge
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.Specializations
open scoped Classical
open Polynomial IsLocalRing
universe u v w x y
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

open Finset
variable {k : Type u} {C : Type v} {H : Type w} {I : Type x} [Fintype I]
    [NontriviallyNormedField k] [CompleteSpace k]
    [NormedField C] [Algebra k C] [ContinuousSMul k C] [CommRing H] [IsDomain H]
    {R : Ray k C H} {α : I → C} {v : I → H} {D : Subring C}
    {p : ℕ} {γ : C}
namespace Ray

variable {A : Type y} [CommRing A]

/-- Conversion between an integral slope equation and a de Rham line. -/
structure Bridge (R : Ray k C H) (p : ℕ) (D : Subring C) (A : Type y) [CommRing A] where
  F : A →+* A
  θ : A →+* D
  J : Jet θ
  ρ : A →+* H
  γ : C
  ng : γ ≠ 0
  eigen : ∀ {a}, F a=(p:A)*a → R.E (ρ a)
  residue : ∀ a, R.θ (ρ a)=(θ a).val
  surj : Function.Surjective θ
  lift_t : ∃ x, ρ x=R.t
  divide : ∀ {x}, R.θ x=0 → R.t ∣ x
  read : ∀ {a b}, J.graph a b → ∃ y, ρ a=R.t*y ∧ R.θ y=γ*b.val

namespace Bridge
variable (B : R.Bridge p D A)

def equation (β : I → D) (u : I → A)
    (h : ∑ i, B.θ (u i)*β i=0) : Slope p I A D where
  F := B.F
  θ := B.θ
  J := B.J
  α := β
  v := u
  rel := h

theorem residue_lift (v : I → H)
    (h : ∀ x : C, x ∈ D ↔ ‖x‖ ≤ 1) (hp : ‖(p:C)‖ < 1) :
    ∃ n : ℕ, ∃ (u : I → A) (e : I → H), ∀ i, B.ρ (u i)=(p:H)^n*v i+R.t*e i := by
  obtain ⟨m,b,hb⟩ := scale_finite h hp (fun i ↦ R.θ (v i))
  choose u hu using fun i ↦ B.surj (b i)
  have hz (i) : R.θ (B.ρ (u i) - (p:H)^m * v i)=0 := by
    rw [map_sub,B.residue,hu,hb,map_mul,map_pow,map_natCast,sub_self]
  choose e he using fun i ↦ B.divide (hz i)
  exact ⟨m,u,e,fun i ↦ sub_eq_iff_eq_add'.mp (he i)⟩

theorem mod_square (v : I → H)
    (h : ∀ x : C, x ∈ D ↔ ‖x‖ ≤ 1) (hp : ‖(p:C)‖ < 1) :
    ∃ n : ℕ, ∃ (u : I → A) (e : I → H), ∀ i, B.ρ (u i)=(p:H)^n*v i+R.t^2*e i := by
  obtain ⟨m,u,e,he⟩ := B.residue_lift v h hp
  obtain ⟨n,w,f,hf⟩ := B.residue_lift e h hp
  obtain ⟨t,ht⟩ := B.lift_t
  refine ⟨n+m,fun i ↦ (p:A)^n*u i - t*w i,fun i ↦ -f i,fun i ↦ ?_⟩
  rw [map_sub,map_mul,map_mul,map_pow,map_natCast,he,hf,ht,pow_add]
  ring

theorem equation_relation {n m : ℕ} {β : I → D} {u : I → A} {e : I → H}
    (h : ∑ i, R.θ (v i)*α i=0)
    (hα : ∀ i, (β i).val=(p:C)^n*α i)
    (hv : ∀ i, B.ρ (u i)=(p:H)^m*v i+R.t^2*e i) :
    ∑ i, B.θ (u i)*β i=0 := by
  apply D.subtype_injective
  rw [map_sum,map_zero]
  calc
    _ = (p:C)^m*((p:C)^n*∑ i, R.θ (v i)*α i) := by
      simp only [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [map_mul]
      change (B.θ (u i)).val*(β i).val = _
      rw [←B.residue,hv,hα,map_add,map_mul,map_pow,map_natCast,map_mul,map_pow,R.kill]
      ring
    _ = 0 := by rw [h,mul_zero,mul_zero]

theorem realize {n m : ℕ} {β : I → D} {u : I → A} {e : I → H}
    (hα : ∀ i, (β i).val=(p:C)^n*α i)
    (hv : ∀ i, B.ρ (u i)=(p:H)^m*v i+R.t^2*e i)
    {h : ∑ i, B.θ (u i)*β i=0} {z b : D} {r : I → A}
    (ht : (B.equation β u h).Fit z r b) :
    R.Graph α v ((p:C)^(m+n)*z.val) (B.γ*b.val) := by
  obtain ⟨y,hy,he⟩ := B.read ht.out
  let x (i : I) := B.ρ (r i)
  let a := ∑ i, e i*x i
  refine ⟨fun i ↦ (p:H)^m*x i,y-R.t*a,fun i ↦ ?_,fun i ↦ ?_,?_,?_⟩
  · have hh := R.smul ((p:k)^m) (B.eigen (ht.eigen i))
    rw [map_pow,map_natCast] at hh
    exact hh
  · have h' : B.θ (r i)=β i*z := ht.scalar i
    dsimp only [x]
    rw [map_mul,map_pow,map_natCast,B.residue,h',Subring.coe_mul,hα,pow_add]
    ring
  · have hz : ∑ i, B.ρ (u i)*x i=R.t*y := by
      change B.ρ (∑ i, u i*r i)=_ at hy
      simpa only [map_sum,map_mul] using hy
    rw [mul_sub,←hz,←mul_assoc]
    unfold a
    rw [mul_sum,←sum_sub_distrib]
    exact sum_congr rfl fun i _ ↦ by rw [hv];ring
  rw [map_sub,map_mul,R.kill,zero_mul,sub_zero,he]

#print axioms mod_square
#print axioms realize
end Bridge
end Ray
end BUFM.Periods.Specializations
end

end


-- TDirection
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000

open BUFM.Periods.Specializations
variable {k C : Type v} [Field k] [Field C] [Algebra k C]
    {K D E : Type u} [Field K] [Field D] [AddCommGroup E] [Module K E] [Module D E]
    {H : Subring D} {F G : Submodule K E} {t : D}
    {I : Type w} [Fintype I] {s : I → E}

/-- A length-one extension of the intersection of two de Rham lattices. -/
structure Direction (F G : Submodule K E) (H : Subring D) (t : D) where
  x : E
  q : E →ₗ[D] D
  value : q x=1
  inside : x∈F
  down : t • x ∈ G
  stable : ∀ {a : D} {y : E}, a∈H → y∈F → a • y ∈ F
  internal : ∀ {y}, y∈F → q y ∈ H
  vanishes : ∀ {y}, y∈G → ∃ b : H, q y=t*b.val
  reduce : ∀ {y}, y∈F → ∀ b : H, q y=t*b.val → y∈G

namespace Direction
variable (A : Direction F G H t) (B : Direction G F H t)
    {R : Specializations.Ray k C H} {w : I → H} {r : H}
    {u : I → H} {z b : C}

def data (B : Direction G F H t) {s : I → E} (hs : ∀ i, s i ∈ G) (i : I) : H :=
  ⟨B.q (s i),B.internal (hs i)⟩

def adjust (t : D) (s : I → E) (u : I → H) : E :=
  t⁻¹ • ∑ i, (u i).val • s i

theorem relation (ht : R.t.val=t) (hs : ∀ i, s i ∈ G)
    (hw : ∑ i, (w i).val • s i = t • A.x) :
    ∑ i, R.θ (B.data hs i)*R.θ (w i) = 0 := by
  obtain ⟨c,hc⟩ := B.vanishes (A.stable (show t ∈ H from ht ▸ R.t.property) A.inside)
  have he : ∑ i, B.data hs i * w i=R.t*c := by
    apply H.subtype_injective
    rw [map_sum,map_mul]
    change ∑ i, (B.data hs i*w i).val=R.t.val*c.val
    rw [ht,←hc,←hw,map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul,smul_eq_mul,mul_comm];rfl
  simp only [←map_mul,←map_sum]
  rw [he,map_mul,R.kill,zero_mul]

theorem split_sum (ht : R.t.val=t)
    (hw : ∑ i, (w i).val • s i = t • A.x) (e : I → H)
    (he : ∀ i, u i-w i*r=R.t*e i) :
    adjust t s u = r.val • A.x + ∑ i, (e i).val • s i := by
  have hn : t ≠ 0 := by
    rw [←ht]
    exact fun h ↦ R.nz (Subtype.ext h)
  rw [adjust,inv_smul_eq_iff₀ hn,smul_add,smul_comm t r.val,←hw,Finset.smul_sum,
    Finset.smul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hi := congrArg H.subtype (he i)
  rw [map_sub,map_mul,map_mul] at hi
  rw [smul_smul,smul_smul,←add_smul,mul_comm r.val,←ht]
  exact congrArg (· • s i) (sub_eq_iff_eq_add'.mp hi)

#print axioms split_sum
end Direction
end BUFM.Periods.FilteredDescent
end

end


-- JComplete
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.Specializations
open scoped Classical
open Polynomial IsLocalRing
universe u v w x y
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

open Finset
variable {k : Type u} {C : Type v} {H : Type w} {I : Type x} [Fintype I]
    [NontriviallyNormedField k] [CompleteSpace k]
    [NormedField C] [Algebra k C] [ContinuousSMul k C] [CommRing H] [IsDomain H]
    {R : Ray k C H} {α : I → C} {v : I → H} {D : Subring C}
    {p : ℕ} {γ : C}
namespace Ray

variable {A : Type y} [CommRing A]

universe l m
namespace Bridge

theorem alternative (B : R.Bridge p D A)
    (hD : ∀ x : C, x ∈ D ↔ ‖x‖ ≤ 1) (hp : ‖(p:C)‖ < 1) (hn : (p:k) ≠ 0)
    {Q : Type l} [Field Q] [Algebra k Q] {O : Type m} [CommRing O]
    (j : Q →ₐ[k] C) (hinf : ¬FiniteDimensional k Q) (g : O →+* D)
    (hcap : ∀ x, j x ∈ D → ∃ y, (g y).val = j x)
    (ht : ∀ {I : Type x} [Fintype I] (α : I → D) (u : I → A)
      (h : ∑ i, B.θ (u i)*α i=0),
      (B.equation α u h).Thin g ∨ (B.equation α u h).Full) : Ray.Alternative.{u,v,w,x} R := by
  intro I _ α v hv
  obtain ⟨n,β,hβ⟩ := scale_finite hD hp α
  obtain ⟨m,u,e,hu⟩ := B.mod_square v hD hp
  have h₁ := B.equation_relation hv hβ hu
  rcases ht β u h₁ with h|h
  · left
    refine graph_unbounded j hinf ?_
    intro x
    obtain ⟨r,hr⟩ := disk_smaller hD hp (j x)
    obtain ⟨a,ha⟩ := hcap ((p:Q)^r*x) (by rw [map_mul,map_pow,map_natCast];exact hr)
    rw [map_mul,map_pow,map_natCast] at ha
    refine graph_unscale hn (m+n+(3+r)) ?_
    rw [mul_zero]
    apply graph_of_tiny hD hp B.ng
    intro s
    obtain ⟨w,b,hw,hb⟩ := h a s
    refine ⟨_,?_,hb⟩
    have he := B.realize hβ hu hw
    rw [Subring.coe_mul,Subring.coe_pow,Subring.coe_natCast,ha] at he
    rwa [pow_add (p:C) (m+n),pow_add (p:C) 3,mul_assoc,mul_assoc]
  obtain ⟨s,hs⟩ := h
  right
  have hp' : (p:C) ≠ 0 := by
    rw [←map_natCast (algebraMap k C)]
    exact (map_ne_zero_iff _ (algebraMap k C).injective).mpr hn
  apply graph_full hD hp hn (mul_ne_zero B.ng (pow_ne_zero s hp'))
  intro b
  obtain ⟨z,r,hr⟩ := hs b
  have he := B.realize hβ hu hr
  rw [Subring.coe_mul,Subring.coe_pow,Subring.coe_natCast,←mul_assoc] at he
  exact ⟨_,he⟩

#print axioms alternative
end Bridge
end Ray
end BUFM.Periods.Specializations
end

end
