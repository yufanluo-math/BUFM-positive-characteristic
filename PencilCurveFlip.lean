import PencilCurveEntries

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

def Flip {m : ℕ} (ζ : R) (N : ℕ) (f g : RingAt R m) : Prop :=
  ∀ {K : Type u} [CommRing K] (u v : RingAt R m →+* K),
    (∀ r, v (base R m r) = u (base R m r)) →
    u (x R m) * v (x R m) = 1 →
    u (x R m) * v (y R m) = u (base R m ζ) * u (y R m) →
    u (x R m) ^ N * v f = u g

theorem Flip.map (h : Flip ζ N f g) {U : Type u} [CommRing U] [Nontrivial U]
    (ν : R →+* U) :
    Flip (ν ζ) N (coeffMap ν m f) (coeffMap ν m g) := by
  intro K _ u v h₁ h₂ h₃
  have hh := h (u.comp (coeffMap ν m)) (v.comp (coeffMap ν m)) (by intro; simp [h₁])
    (by simpa using h₂) (by simpa using h₃)
  simpa only [RingHom.comp_apply,coeffMap_x] using hh

theorem Flip.pow (h : Flip ζ N f g) (n : ℕ) : Flip ζ (N*n) (f^n) (g^n) := by
  intro K _ u v h₁ h₂ h₃
  rw [map_pow,map_pow,pow_mul,←mul_pow,h u v h₁ h₂ h₃]

theorem Flip.mul (h : Flip ζ N f g) (h' : Flip ζ D f' g') :
    Flip ζ (N+D) (f*f') (g*g') := by
  intro K _ u v h₁ h₂ h₃
  rw [map_mul,map_mul,pow_add,mul_mul_mul_comm,h u v h₁ h₂ h₃,h' u v h₁ h₂ h₃]

theorem Flip.add (h : Flip ζ N f g) (h' : Flip ζ N f' g') :
    Flip ζ N (f+f') (g+g') := by
  intro K _ u v h₁ h₂ h₃
  rw [map_add,map_add,mul_add,h u v h₁ h₂ h₃,h' u v h₁ h₂ h₃]

theorem Flip.extend (h : Flip ζ N f g) (hn : N ≤ D) :
    Flip ζ D f (x R m ^ (D-N) * g) := by
  intro K _ u v h₁ h₂ h₃
  rw [map_mul,map_pow,←h u v h₁ h₂ h₃,←mul_assoc,pow_sub_mul_pow _ hn]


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

theorem flip_chart (hζ : ζ ^ m = -1) {T : Type u} [CommRing T]
    (u : RingAt R m →+* T) (hu : IsUnit (u (x R m))) :
    ∃ v : RingAt R m →+* T, (∀ r, v (base R m r) = u (base R m r)) ∧
      u (x R m) * v (x R m) = 1 ∧
      u (x R m) * v (y R m) = u (base R m ζ) * u (y R m) := by
  obtain ⟨w,hw⟩ := hu.exists_right_inv
  have hy : u (x R m) ^ m + u (y R m) ^ m = 1 := by rw [←map_pow,←map_pow,←map_add,curve,map_one]
  have hz : w^m + (w*(u (base R m ζ)*u (y R m)))^m=1 := by
    rw [mul_pow,mul_pow,←map_pow,←map_pow,hζ,map_neg,map_one,map_neg,map_one,neg_one_mul,
      mul_neg,←sub_eq_add_neg,←mul_one_sub,eq_sub_of_add_eq hy |>.symm,←mul_pow,mul_comm w,hw,one_pow]
  refine ⟨point (u.comp (base R m)) _ _ hz,by intro; simp,by rw [point_x,hw],?_⟩
  rw [point_y,←mul_assoc,hw,one_mul]

theorem Flip.unique (h : Flip ζ N f g) (h' : Flip ζ N f g') (hζ : ζ^m = -1) : g=g' := by
  let T := Localization.Away (x R m)
  let u := algebraMap (RingAt R m) T
  have hu : Injective u := IsLocalization.injective T
    (show Submonoid.powers (x R m) ≤ (RingAt R m)⁰ from fun t ht => by
      obtain ⟨i,rfl⟩ := ht
      exact Submonoid.pow_mem _ x_reg i)
  obtain ⟨v,h₁,h₂,h₃⟩ := flip_chart hζ u (IsLocalization.Away.algebraMap_isUnit _)
  exact hu ((h u v h₁ h₂ h₃).symm.trans (h' u v h₁ h₂ h₃))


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

theorem mono_flip (ζ c : R) (i j : ℕ) (h : i+j ≤ N) :
    Flip ζ N (base R m c * x R m ^ i * y R m ^ j)
      (base R m (c * ζ^j) * x R m ^ (N-(i+j)) * y R m ^ j) := by
  intro K _ u v h₁ h₂ h₃
  simp only [map_mul,map_pow,h₁]
  rw [←pow_sub_mul_pow (u (x R m)) h,pow_add]
  calc
    _ = u (x R m) ^ (N - (i+j)) *
        ((u (x R m)^i * v (x R m)^i) *
        ((u (x R m)^j*v (y R m)^j) * u (base R m c))) := by ac_rfl
    _ = _ := by rw [←mul_pow,←mul_pow,h₂,h₃,one_pow,one_mul,mul_pow]; simp only [mul_assoc,mul_comm,mul_left_comm]

theorem flip_sum {I : Type*} {s : Finset I} (a b : I → RingAt R m)
    (h : ∀ l ∈ s, Flip ζ N (a l) (b l)) :
    Flip ζ N (∑ l ∈ s, a l) (∑ l ∈ s, b l) := by
  intro K _ u v h₁ h₂ h₃
  rw [map_sum,map_sum,mul_sum]
  exact sum_congr rfl (fun i hi => h _ hi u v h₁ h₂ h₃)

def reverseAt (ζ : R) (N D : ℕ) (c : Fin m → ℕ → R) : RingAt R m :=
  ∑ j : Fin m, ∑ i ∈ range D,
    base R m (c j i * ζ^(j:ℕ)) * x R m ^ (N-(i+(j:ℕ))) * y R m ^ (j:ℕ)

theorem reverse_flip (ζ : R) (c : Fin m → ℕ → R) (h : D+m ≤ N) :
    Flip ζ N (expandAt c D) (reverseAt ζ N D c) := by
  apply flip_sum
  intro j _
  apply flip_sum
  intro i hi
  rw [mem_range] at hi
  exact mono_flip ζ _ i _ (by omega)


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

theorem reverse_at (ζ : R) (c : Fin m → ℕ → R) (h : D+m ≤ N)
    (j : Fin m) {i : ℕ} (hi : i < D) :
    term (reverseAt ζ N D c) j (N-(i+(j:ℕ))) = c j i * ζ^(j:ℕ) := by
  rw [reverseAt,term_sum,sum_eq_single_of_mem j (mem_univ _)]
  · rw [term_sum,sum_eq_single_of_mem i (mem_range.mpr hi)]
    · simp only [term_mono,if_true]
    · intro u hu hne
      rw [mem_range] at hu
      rw [term_mono,if_pos rfl,if_neg (by omega)]
  · intro u _ hu
    simp only [term_sum,term_mono,if_neg hu,sum_const_zero]

theorem Flip.bound (h : Flip ζ N f g) (hζ : ζ^m = -1)
    (j : Fin m) (i : ℕ) (hi : N < i+j) : term f j i = 0 := by
  obtain ⟨D,hD⟩ := bounded f
  by_cases hi' : i < D
  · let L := D + m + N
    have he : D+m ≤ L := by dsimp [L]; omega
    have hN : N ≤ L := by dsimp [L]; omega
    have he' : Flip ζ L (expandAt (term f) D) (reverseAt ζ L D (term f)) := reverse_flip ζ (term f) he
    rw [expand_eq f hD] at he'
    have hw := reverse_at ζ (term f) he j hi'
    rw [he'.unique (h.extend hN) hζ,term_X,if_neg (by omega)] at hw
    have hu : IsUnit ζ := (isUnit_pow_iff (NeZero.ne m)).mp (by rw [hζ]; exact isUnit_one.neg)
    exact (hu.pow (j:ℕ)).mul_right_cancel (hw.symm.trans (zero_mul _).symm)
  exact hD j i (by omega)

theorem Flip.exact_degree (h : Flip ζ N f g) (hζ : ζ^m = -1) :
    expandAt (term f) (N+1) = f :=
  expand_eq f (fun j i hi => h.bound hζ j i (by omega))


end BUFM.PoleProof.Fox.Plane
end

#print axioms BUFM.PoleProof.Fox.Plane.Flip.exact_degree
