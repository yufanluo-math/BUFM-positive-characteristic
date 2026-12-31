import PencilCurveSpecialization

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
variable [Nontrivial R] [NeZero m]
open Finset
variable {ζ : R} {N D : ℕ} {f g f' g' : RingAt R m}

def Window (ζ : R) (n : ℕ) (f : RingAt R m) : Prop :=
  Power n f ∧ ∃ (N : ℕ) (g : RingAt R m), Flip ζ (N*n) f g ∧ Power n g

theorem power_unit {a : S} (h : IsUnit a) (n : ℕ) : Power n a :=
  ⟨1,by rw [one_pow,Ideal.one_eq_top,Ideal.span_singleton_eq_top.mpr h]⟩

theorem Window.one (ζ : R) (n : ℕ) : Window ζ n (1 : RingAt R m) :=
  ⟨power_unit isUnit_one n,0,1,by intro K _ u v _ _ _; rw [zero_mul,pow_zero,map_one,map_one,one_mul],
    power_unit isUnit_one n⟩

theorem Window.mul (h : Window ζ n f) (h' : Window ζ n f') : Window ζ n (f*f') := by
  obtain ⟨hf,N,g,h₁,hg⟩ := h
  obtain ⟨hf',D,g',h₂,hg'⟩ := h'
  exact ⟨power_mul hf hf',N+D,g*g',by rw [Nat.add_mul]; exact h₁.mul h₂,power_mul hg hg'⟩

theorem Window.pow (h : Window ζ n f) (l : ℕ) : Window ζ n (f^l) := by
  induction l with
  | zero => rw [pow_zero]; exact Window.one _ _
  | succ l ih => rw [pow_succ]; exact ih.mul h

theorem Window.prod {I : Type*} {s : Finset I} {x : I → RingAt R m}
    (h : ∀ i ∈ s, Window ζ n (x i)) : Window ζ n (∏ i ∈ s, x i) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact Window.one _ _
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact (h _ (mem_insert_self ..)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))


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
variable [Nontrivial R] [NeZero m]
open Finset
variable {ζ : R} {N D : ℕ} {f g f' g' : RingAt R m}

def rot {a b : R} (ha : a^m=1) (hb : b^m=1) : RingAt R m →+* RingAt R m :=
  point (base R m) (base R m a*x R m) (base R m b*y R m)
    (by rw [mul_pow,mul_pow,←map_pow,←map_pow,ha,hb,map_one,one_mul,one_mul,curve])

variable {a b : R} (ha : a^m=1) (hb : b^m=1)
@[simp] theorem rot_x : rot ha hb (x R m) = base R m a * x R m := by simp [rot]
@[simp] theorem rot_y : rot ha hb (y R m) = base R m b * y R m := by simp [rot]
@[simp] theorem rot_base (u : R) : rot ha hb (base R m u) = base R m u := by simp [rot]

theorem Flip.rotated (h : Flip ζ N f g) {c : R} (hc : c^m=1) (e : c*a=1) :
    Flip ζ N (rot ha hb f) ((base R m a)^N *
      rot hc (show (b*c)^m=1 by rw [mul_pow,hb,hc,one_mul]) g) := by
  intro K _ u v h₁ h₂ h₃
  let R₀ := rot hc (show (b*c)^m=1 by rw [mul_pow,hb,hc,one_mul])
  have he : u (base R m c)*u (base R m a)=1 := by rw [←map_mul,←map_mul,e,map_one,map_one]
  have hh := h (u.comp R₀) (v.comp (rot ha hb)) (fun t => by simp [R₀,h₁]) (by
    simp only [RingHom.comp_apply,R₀,rot_x,map_mul,h₁]
    rw [mul_mul_mul_comm,h₂,he,one_mul]) (by
    simp only [RingHom.comp_apply,R₀,rot_x,rot_y,rot_base,map_mul,h₁]
    rw [mul_mul_mul_comm,h₃]
    ac_rfl)
  change u (x R m)^N * v (rot ha hb f) = u (base R m a ^ N * R₀ g)
  rw [map_mul,map_pow]
  change (u (R₀ (x R m)))^N * v (rot ha hb f) = u (R₀ g) at hh
  rw [←hh,←mul_assoc,←mul_pow,show R₀ (x R m) = _ from rot_x _ _,map_mul,
    ←mul_assoc,mul_comm (u (base R m a)),he,one_mul]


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
variable [Nontrivial R] [NeZero m]
open Finset
variable {ζ : R} {N D : ℕ} {f g f' g' : RingAt R m}

theorem Window.rotated (h : Window ζ n f) {a b : R} (ha : a^m=1) (hb : b^m=1) :
    Window ζ n (rot ha hb f) := by
  obtain ⟨hf,N,g,hg,hg'⟩ := h
  have hu := (isUnit_pow_iff (NeZero.ne m)).mp (show IsUnit (a^m) from ha.symm ▸ isUnit_one)
  obtain ⟨c,hc⟩ := hu.exists_left_inv
  have he : c ^ m = 1 := by
    have t := congrArg (fun z => z ^ m) hc
    simpa only [mul_pow,ha,mul_one,one_pow] using t
  exact ⟨hf.map _,N,_,Flip.rotated ha hb hg he hc,
    power_mul (power_unit ((hu.map _).pow _) _) (hg'.map _)⟩

theorem Window.coeff (h : Window ζ n f) (σ : R →+* R) (e : σ ζ = ζ) :
    Window ζ n (coeffMap σ m f) := by
  obtain ⟨hf,N,g,hg,hg'⟩ := h
  have hu : Flip (σ ζ) (N*n) (coeffMap σ m f) (coeffMap σ m g) := hg.map σ
  rw [e] at hu
  exact ⟨hf.map _,N,_,@hu,hg'.map _⟩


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
variable [Nontrivial R] [NeZero m]
open Finset
variable {ζ : R} {N D : ℕ} {f g f' g' : RingAt R m}
variable [IsDomain R] [IsNoetherianRing R]
   [NeZero (m:k)] [IsDedekindDomain (RingAt k m)]
   (ν : R →+* k) (hν : Surjective ν)
   {π : R} (hπ : ∀ t, ν t = 0 ↔ π ∣ t) (hp : π ≠ 0) (hζ : ζ^m = -1)
   (hn : (n:k) ≠ 0) {l : ℕ}
variable {K : Type w} [Field K] [IsAlgClosed K] [Algebra R K] [NeZero (m:K)]
  [NoZeroSMulDivisors R K] [Algebra.IsAlgebraic R K]

include hπ hp hν hζ hn in
theorem Window.transfer (hf : Window ζ n f)
    (hf' : coeffMap ν m f ≠ 0) {z : RingAt k m} (hz : coeffMap ν m f = z^n) :
    ∃ t : RingAt K m, t^n = coeffMap (algebraMap R K) m f := by
  obtain ⟨h₁,N,g,hF,h₂⟩ := hf
  have hi : Injective (algebraMap R K) := NoZeroSMulDivisors.iff_algebraMap_injective.mp inferInstance
  haveI : IsDomain (RingAt R m) := (cmap_inj (algebraMap R K) m hi).isDomain _
  have hu : IsUnit (n:RingAt k m) := by
    rw [←map_natCast (base k m)]
    exact (isUnit_iff_ne_zero.mpr hn).map _
  have h₃ := prime_lift (m:=m) ν hπ hp
  exact actual_root (fun e => h₃.not_unit (e.map _)) f
    (bounded_lifts ν hν hπ h₃ hζ hu hF h₁ h₂ hf' hz)


end BUFM.PoleProof.Fox.Plane
end

#print axioms BUFM.PoleProof.Fox.Plane.Window.transfer
