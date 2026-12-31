import PencilCurveDescent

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
variable {F : Type w} [Field F] [Fintype F] [DecidableEq F] (j : F →+* k)
    (hc : Fintype.card Fˣ = m)
open Finset

def coeffAct (σ : k →+* k) (d : ℕ) : RingAt k d →+* RingAt k d :=
  point ((base k d).comp σ) (x k d) (y k d) (curve k d)

@[simp] theorem coeff_x (σ : k →+* k) : coeffAct σ d (x k d) = x k d := point_x .. 
@[simp] theorem coeff_y (σ : k →+* k) : coeffAct σ d (y k d) = y k d := point_y .. 
@[simp] theorem coeff_base (σ : k →+* k) (t : k) :
    coeffAct σ d (base k d t) = base k d (σ t) := point_base .. 

def δ (u : Fˣ) : Fˣ := if h : u=1 then 1 else Units.mk0 (1-(u:F))
    (sub_ne_zero.mpr (fun e => h (Units.ext e.symm)))

theorem δ_eq (u : Fˣ) (hu : u ≠ 1) : (δ u:F) = 1-u := by rw [δ,dif_neg hu];rfl

def torus (u v : Fˣ) : RingAt k d →+* RingAt k d :=
  scale (show ((j u)^r)^d = 1 by rw [←pow_mul,hd,unit_exp j hc _ (Units.ne_zero _)])
    (show ((j v)^r)^d = 1 by rw [←pow_mul,hd,unit_exp j hc _ (Units.ne_zero _)])

theorem torus_inj (u v : Fˣ) : Injective (torus hd j hc u v) := by
  have e : (torus hd j hc (u⁻¹) (v⁻¹)).comp (torus hd j hc u v) = RingHom.id _ := by
    apply plane_ext
    · intro c; simp [torus]
    · simp only [RingHom.comp_apply,torus,scale_x,map_mul,scale_base,RingHom.id_apply]
      rw [←mul_assoc,←map_mul,←mul_pow,←map_mul,Units.mul_inv,map_one,one_pow,map_one,one_mul]
    · simp only [RingHom.comp_apply,torus,scale_y,map_mul,scale_base,RingHom.id_apply]
      rw [←mul_assoc,←map_mul,←mul_pow,←map_mul,Units.mul_inv,map_one,one_pow,map_one,one_mul]
  exact LeftInverse.injective (g:=torus hd j hc (u⁻¹) (v⁻¹)) fun a => DFunLike.congr_fun e a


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
variable {F : Type w} [Field F] [Fintype F] [DecidableEq F] (j : F →+* k)
    (hc : Fintype.card Fˣ = m)
open Finset
variable {D : Type u} [Field D] (i : k →+* D) {a b : D} (e : RingAt k d →+* D)
    (hf : ∀ c, e (base k d c) = i c)
    (hx : e (x k d) = a^r) (hy : e (y k d) = b^r) (h : a^m+b^m=1)

include hf hx hy h in
theorem torus_eval (u v : Fˣ) (f : RingAt k d) :
    e (torus hd j hc u v f) = valAt i ((a*i (j u))^r) ((b*i (j v))^r) f := by
  have H : ((a*i (j u))^r)^d + ((b*i (j v))^r)^d = 1 := by
    rw [←pow_mul,←pow_mul,hd,mul_pow,mul_pow,←map_pow i,←map_pow i,
      unit_exp j hc _ (Units.ne_zero _),unit_exp j hc _ (Units.ne_zero _),map_one,mul_one,mul_one,h]
  have he : e.comp (torus hd j hc u v) =
      point i ((a*i (j u))^r) ((b*i (j v))^r) H :=
    plane_ext (by intro; simp [torus,hf])
      (by simp [torus,hf,hx,mul_pow,mul_comm]) (by simp [torus,hf,hy,mul_pow,mul_comm])
  exact (DFunLike.congr_fun he f).trans (valAt_point i _ _ H f).symm

include hc j in
theorem q_add (z t : k) : (z+t)^(m+1) = z^(m+1)+t^(m+1) := by
  obtain ⟨l,hp,he⟩ := FiniteField.card F (ringChar F)
  letI : Fact (Nat.Prime (ringChar F)) := ⟨hp⟩
  haveI := CharP.of_ringHom_of_ne_zero j (ringChar F) hp.ne_zero
  rw [←card_eq hc,he,add_pow_char_pow]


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
variable {F : Type w} [Field F] [Fintype F] [DecidableEq F] (j : F →+* k)
    (hc : Fintype.card Fˣ = m)
open Finset
variable {D : Type u} [Field D] (i : k →+* D) {a b : D} (e : RingAt k d →+* D)
    (hf : ∀ c, e (base k d c) = i c)
    (hx : e (x k d) = a^r) (hy : e (y k d) = b^r) (h : a^m+b^m=1)

def qEnd : k →+* k where
  toFun := fun z => z^(m+1)
  map_zero' := zero_pow (Nat.succ_ne_zero m)
  map_one' := one_pow _
  map_add' := q_add j hc
  map_mul' := fun _ _ => mul_pow _ _ _

theorem rev_power (z : D) (l r : ℕ) : (z^l)^r=(z^r)^l := by
  rw [←pow_mul,Nat.mul_comm,pow_mul]

include hd hf hx hy h hc j in
theorem frob_eval (σ : k →+* k) (hσ : ∀ z, σ z ^ (m+1) = z) (f : RingAt k d) :
    e ((coeffAct σ d f) ^ (m+1)) = valAt i ((a^(m+1))^r) ((b^(m+1))^r) f := by
  have H : ((a^(m+1))^r)^d + ((b^(m+1))^r)^d = 1 := by
    rw [←pow_mul _ r d,←pow_mul _ r d,hd]
    exact curve_Frob (i.comp j) hc h
  haveI : NeZero (m:D) := ⟨m_nz (i.comp j) hc⟩
  have he : (qEnd (i.comp j) hc).comp (e.comp (coeffAct σ d)) =
      point i ((a^(m+1))^r) ((b^(m+1))^r) H := by
    apply plane_ext
    · intro c
      change e (coeffAct σ d (base k d c))^(m+1) = _
      rw [coeff_base,hf,←map_pow,hσ,point_base]
    · change e (coeffAct σ d (x k d))^(m+1) = _
      rw [coeff_x,hx,point_x,rev_power]
    · change e (coeffAct σ d (y k d))^(m+1) = _
      rw [coeff_y,hy,point_y,rev_power]
  rw [map_pow]
  exact (DFunLike.congr_fun he f).trans (valAt_point i _ _ H f).symm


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
variable {F : Type w} [Field F] [Fintype F] [DecidableEq F] (j : F →+* k)
    (hc : Fintype.card Fˣ = m)
open Finset

def numerator (σ : k →+* k) (f : RingAt k d) : RingAt k d :=
  coeffAct σ d f ^ (m+1) * ∏ u ∈ (univ : Finset Fˣ).erase 1, torus hd j hc u (δ u) f

def denominator (f : RingAt k d) : RingAt k d :=
  ∏ u : Fˣ, torus hd j hc u (-u) f

theorem num_power (σ : k →+* k) {f : RingAt k d} (hf : Power n f) :
    Power n (numerator hd j hc σ f) :=
  power_mul ((hf.map (coeffAct σ d)).pow _) (Power.prod (fun _ _ => hf.map _))

theorem den_power {f : RingAt k d} (hf : Power n f) : Power n (denominator hd j hc f) :=
  Power.prod (fun _ _ => hf.map _)

theorem den_nz {f : RingAt k d} (hf : f ≠ 0) : denominator hd j hc f ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun u _ => (map_ne_zero_iff _ (torus_inj hd j hc u (-u))).mpr hf)


end BUFM.PoleProof.Fox.Plane
end

#print axioms BUFM.PoleProof.Fox.Plane.frob_eval
