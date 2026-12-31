import PencilCurveFixed
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof.Fox.Plane
open Polynomial AdjoinRoot Function Module
open scoped Classical nonZeroDivisors
universe u v w
variable {k : Type u} [Field k] {R : Type u} [CommRing R] {S : Type v} [CommRing S]
    {m n : ℕ}
variable {A B : k}
variable {r d : ℕ} [NeZero m] [NeZero (m:k)] [NeZero d] [NeZero (d:k)] (hd : r*d=m)

def scale {a b : k} (ha : a^m=1) (hb : b^m=1) : RingAt k m →+* RingAt k m :=
  point (base k m) (base k m a*x k m) (base k m b*y k m)
    (by rw [mul_pow,mul_pow,←map_pow,←map_pow,ha,hb,map_one,one_mul,one_mul,curve])

variable {a b : k} (ha : a^m=1) (hb : b^m=1)

@[simp] theorem scale_x : scale ha hb (x k m) = base k m a * x k m := by simp [scale]
@[simp] theorem scale_y : scale ha hb (y k m) = base k m b * y k m := by simp [scale]
@[simp] theorem scale_base (u : k) : scale ha hb (base k m u) = base k m u := by simp [scale]

theorem scale_comp {u v : k} (hu : u^m=1) (hv : v^m=1) :
    (scale ha hb).comp (scale hu hv) = scale
      (show (u*a)^m=1 by rw [mul_pow,hu,ha,one_mul])
      (show (v*b)^m=1 by rw [mul_pow,hv,hb,one_mul]) :=
  plane_ext (by intro; simp) (by simp [mul_assoc]) (by simp [mul_assoc])

include hd in
theorem scale_pull (hu : a^r=1) (hv : b^r=1) (z : RingAt k d) :
    scale ha hb (pull (RingHom.id k) m r hd z) = pull (RingHom.id k) m r hd z := by
  let f := pull (RingHom.id k) m r hd
  have he : (scale ha hb).comp f = f :=
    plane_ext (by intro; simp [f,pull])
      (by simp [f,pull,mul_pow]; rw [←map_pow,hu,map_one,one_mul])
      (by simp [f,pull,mul_pow]; rw [←map_pow,hv,map_one,one_mul])
  exact DFunLike.congr_fun he z

theorem scale_m {z : k} (hz : z^r=1) (hd : r*d=m) (i : ℕ) : (z^i)^m=1 := by
  rw [←hd,←pow_mul,Nat.mul_comm i, Nat.mul_assoc,pow_mul,hz,one_pow]


end BUFM.PoleProof.Fox.Plane
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof.Fox.Plane
open Polynomial AdjoinRoot Function Module
open scoped Classical nonZeroDivisors
universe u v w
variable {k : Type u} [Field k] {R : Type u} [CommRing R] {S : Type v} [CommRing S]
    {m n : ℕ}
variable {A B : k}
variable {r d : ℕ} [NeZero m] [NeZero (m:k)] [NeZero d] [NeZero (d:k)] (hd : r*d=m)

variable [IsIntegrallyClosed (RingAt k m)]

theorem root_scale {u v : k} (u' : u^m=1) (v' : v^m=1)
    (hu : u^r=1) (hv : v^r=1) (hn : (n:k) ≠ 0)
    {a : RingAt k d} (ha : Power n a) {z : RingAt k m}
    (hz : pull (RingHom.id k) m r hd a = z^n) :
    scale u' v' z = z := by
  let π := point (RingHom.id k) 0 1 (show (0:k)^m+1^m=1 by rw [zero_pow (NeZero.ne _),one_pow,zero_add])
  let π' := point (RingHom.id k) 1 0 (show (1:k)^m+0^m=1 by rw [zero_pow (NeZero.ne _),one_pow,add_zero])
  let σ := scale u' (one_pow m)
  let τ := scale (one_pow m) v'
  have h : π.comp σ = π := plane_ext (by intro; simp [π,σ]) (by simp [π,σ]) (by simp [π,σ])
  have h' : π'.comp τ = π' := plane_ext (by intro; simp [π',τ]) (by simp [π',τ]) (by simp [π',τ])
  have e := fixed_root _ σ π hn (scale_pull hd _ _ hu (one_pow r))
    (fun x => DFunLike.congr_fun h x) ha hz
  have e' := fixed_root _ τ π' hn (scale_pull hd _ _ (one_pow r) hv)
    (fun x => DFunLike.congr_fun h' x) ha hz
  have he : σ.comp τ = scale u' v' :=
    plane_ext (by intro; simp [σ,τ]) (by simp [σ,τ]) (by simp [σ,τ])
  rw [←he,RingHom.comp_apply,e',e]


end BUFM.PoleProof.Fox.Plane
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof.Fox.Plane
open Polynomial AdjoinRoot Function Module
open scoped Classical nonZeroDivisors
universe u v w
variable {k : Type u} [Field k] {R : Type u} [CommRing R] {S : Type v} [CommRing S]
    {m n : ℕ}
variable {A B : k}
variable {r d : ℕ} [NeZero m] [NeZero (m:k)] [NeZero d] [NeZero (d:k)] (hd : r*d=m)
variable {ζ : k} (hu : IsPrimitiveRoot ζ r)
open Finset

theorem plane_induction (P : RingAt k m → Prop) (a : RingAt k m)
    (add : ∀ x y, P x → P y → P (x+y))
    (mon : ∀ (c : k) (i j : ℕ), P (base k m c * x k m ^ i * y k m ^ j)) : P a := by
  refine AdjoinRoot.induction_on _ a ?_
  intro f
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add _ _ hp hq
  | monomial j p =>
    rw [←C_mul_X_pow_eq_monomial,map_mul,mk_C,map_pow]
    change P (AdjoinRoot.of (equation k m) p * y k m ^ j)
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add,add_mul]; exact add _ _ hp hq
    | monomial i c =>
      rw [←C_mul_X_pow_eq_monomial,map_mul,map_pow]
      exact mon c i j

include hu in
theorem geom_zero {i : ℕ} (hi : ¬r ∣ i) : ∑ a ∈ range r, (ζ ^ i) ^ a = 0 := by
  have e := geom_sum_mul (ζ^i) r
  rw [←pow_mul,Nat.mul_comm,pow_mul,hu.pow_eq_one,one_pow,sub_self] at e
  exact (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr (mt (hu.pow_eq_one_iff_dvd _).mp hi))


end BUFM.PoleProof.Fox.Plane
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof.Fox.Plane
open Polynomial AdjoinRoot Function Module
open scoped Classical nonZeroDivisors
universe u v w
variable {k : Type u} [Field k] {R : Type u} [CommRing R] {S : Type v} [CommRing S]
    {m n : ℕ}
variable {A B : k}
variable {r d : ℕ} [NeZero m] [NeZero (m:k)] [NeZero d] [NeZero (d:k)] (hd : r*d=m)
variable {ζ : k} (hu : IsPrimitiveRoot ζ r)
open Finset

def avg (a : RingAt k m) := ∑ l ∈ range r, ∑ q ∈ range r,
    scale (scale_m hu.pow_eq_one hd l) (scale_m hu.pow_eq_one hd q) a

theorem avg_mono (c : k) (i j : ℕ) : avg hd hu (base k m c * x k m ^ i * y k m ^ j) =
    base k m (c * (∑ l ∈ range r, (ζ^i)^l) * (∑ q ∈ range r, (ζ^j)^q)) *
    x k m ^ i * y k m ^ j := by
  simp only [avg,map_mul,map_pow,scale_x,scale_y,scale_base,mul_pow]
  rw [mul_assoc (base k m c),←map_mul,sum_mul_sum,map_sum,mul_sum,sum_mul,sum_mul]
  apply sum_congr rfl
  intro l _
  rw [map_sum,mul_sum,sum_mul,sum_mul]
  apply sum_congr rfl
  intro q _
  simp only [map_mul,map_pow]
  rw [←pow_mul,←pow_mul,←pow_mul,←pow_mul]
  simp only [Nat.mul_comm l i,Nat.mul_comm q j]
  ac_rfl


end BUFM.PoleProof.Fox.Plane
end

#print axioms BUFM.PoleProof.Fox.Plane.root_scale
