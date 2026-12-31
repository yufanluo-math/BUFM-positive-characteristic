import RedGCoefficientNest
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Noetherian.Basic
import CoreBatch00122
import CoreBatch10086
import Mathlib.FieldTheory.KummerPolynomial


-- RedGCoefficientSequence
section


/-! # A coherent sequence of coefficient subrings and lifts -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.CoefficientSubring
open Module IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 290000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p m n : ℕ}

variable [IsLocalRing R] {S T : Subring R}

structure Ladder (p : ℕ) (E : ℕ → Subring R) : Prop where
  good : ∀ n, Good p n (E n)
  smaller : ∀ n, E (n+1) ≤ E n
  close : ∀ n, ∀ x ∈ E n, ∃ y ∈ E (n+1), x-y ∈ maximalIdeal R ^ (n+1)

theorem ladder (p : ℕ) [CharP (ResidueField R) p] : ∃ E : ℕ → Subring R, Ladder p E := by
  let stages := fun n ↦ {S : Subring R // Good p n S}
  let next : ∀ n, stages n → stages (n+1) := fun _ s ↦
    ⟨(step s.property).choose,(step s.property).choose_spec.1⟩
  let seq : ∀ n, stages n := Nat.rec ⟨⊤,start p⟩ next
  refine ⟨fun n ↦ (seq n).val,fun n ↦ (seq n).property,?_,?_⟩
  · intro n
    exact (step (seq n).property).choose_spec.2.1
  intro n
  exact (step (seq n).property).choose_spec.2.2

variable {E : ℕ → Subring R} (h : Ladder p E)
include h

theorem Ladder.le (hn : m ≤ n) : E n ≤ E m :=
  antitone_nat_of_succ_le h.smaller hn

theorem Ladder.lift (t : ResidueField R) :
    ∃ a : ℕ → R, residue R (a 0) = t ∧ (∀ n, a n ∈ E n) ∧
      ∀ n, a n - a (n+1) ∈ maximalIdeal R ^ (n+1) := by
  obtain ⟨x,hx⟩ := (h.good 0).onto t
  let next : ∀ n, E n → E (n+1) := fun n x ↦
    ⟨(h.close n x x.property).choose,(h.close n x x.property).choose_spec.1⟩
  let seq : ∀ n, E n := Nat.rec x next
  exact ⟨fun n ↦ (seq n).val,hx,fun n ↦ (seq n).property,
    fun n ↦ (h.close n _ (seq n).property).choose_spec.2⟩

end BUFM.Geometry.CoefficientSubring
end


end


-- RedGIntersectSubrings
section

/-! # Lifting every residue class in the intersection of the coefficient subrings -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.CoefficientSubring
open Module IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 290000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p m n : ℕ}

theorem converge {I : Ideal R} [IsPrecomplete I R]
    (a : ℕ → R) (ha : ∀ n, a n - a (n+1) ∈ I ^ n) :
    ∃ x, ∀ n, a n - x ∈ I ^ n := by
  have hc {m n : ℕ} (hm : m ≤ n) : a m - a n ∈ I ^ m := by
    induction n,hm using Nat.le_induction with
    | base => rw [sub_self]; exact zero_mem _
    | succ n hn ih =>
      rw [← sub_add_sub_cancel (a m) (a n) (a (n+1))]
      exact (I^m).add_mem ih (Ideal.pow_le_pow_right hn (ha n))
  obtain ⟨x,hx⟩ := IsPrecomplete.prec' (I:=I) a (fun h ↦ by
    rw [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top]; exact hc h)
  exact ⟨x,fun n ↦ by simpa only [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top] using hx n⟩

theorem separated {I : Ideal R} [IsHausdorff I R] {x : R}
    (h : ∀ n : ℕ, x ∈ I^n) : x = 0 := by
  apply IsHausdorff.haus' (I:=I)
  intro n
  rw [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top,sub_zero];exact h n

variable [IsLocalRing R] {E : ℕ → Subring R} (h : Ladder p E)
include h

theorem Ladder.closed {x : R} (hx : ∀ n, ∃ a ∈ E n, a-x ∈ maximalIdeal R ^ (n+1)) :
    x ∈ ⨅ n, E n := by
  apply Subring.mem_iInf.mpr
  intro n
  obtain ⟨a,ha,he⟩ := hx n
  have hh := (E n).sub_mem ha ((h.good n).deep _ he)
  rwa [sub_sub_cancel] at hh

theorem Ladder.onto [IsPrecomplete (maximalIdeal R) R] :
    Function.Surjective ((residue R).comp (⨅ n, E n).subtype) := by
  intro t
  obtain ⟨a,h₀,he,hc⟩ := h.lift t
  obtain ⟨x,hx⟩ := converge (I:=maximalIdeal R) a
    (fun n ↦ Ideal.pow_le_pow_right (Nat.le_succ n) (hc n))
  have hs : x ∈ ⨅ n, E n := h.closed
    (fun n ↦ ⟨a (n+1),h.smaller n (he (n+1)),hx (n+1)⟩)
  refine ⟨⟨x,hs⟩,?_⟩
  have hm := (maximalIdeal R ^ 1).add_mem (hc 0) (hx 1)
  rw [pow_one,sub_add_sub_cancel,← residue_eq_zero_iff,map_sub,sub_eq_zero,h₀] at hm
  exact hm.symm

end BUFM.Geometry.CoefficientSubring
end


end


-- RedGCoefficientDivision
section


/-! # The maximal ideal in the limiting coefficient subring -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.CoefficientSubring
open Module IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 290000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p m n : ℕ}

variable [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]

theorem division_shift {r : R} (hr : r ≠ 0) :
    ∃ k : ℕ, ∀ n : ℕ, ∀ x : R, r*x ∈ maximalIdeal R ^ (k+n) → x ∈ maximalIdeal R ^ n := by
  let I := maximalIdeal R
  let J : Ideal R := Ideal.span {r}
  obtain ⟨k,hk⟩ := I.exists_pow_inf_eq_pow_smul J
  refine ⟨k,fun n x hx ↦ ?_⟩
  have he := hk (k+n) (Nat.le_add_right _ _)
  rw [Nat.add_sub_cancel_left,Ideal.smul_eq_mul,Ideal.mul_top,Ideal.smul_eq_mul,
    Ideal.smul_eq_mul,Ideal.mul_top] at he
  have hs : r*x ∈ I^(k+n) ⊓ J :=
    ⟨hx,Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)⟩
  rw [he] at hs
  have ht : r*x ∈ I^n * J := (mul_le_mul_left' (show I^k ⊓ J ≤ J from inf_le_right) (I^n)) hs
  obtain ⟨z,hz,hzx⟩ := Ideal.mem_mul_span_singleton.mp ht
  exact mul_left_cancel₀ hr ((mul_comm _ _).trans hzx) ▸ hz

variable [IsAdicComplete (maximalIdeal R) R] {E : ℕ → Subring R}

theorem Ladder.closed_multiple (h : Ladder p E) {x r : R}
    (hx : ∀ n, ∃ y ∈ E n, x - r*y ∈ maximalIdeal R ^ (n+1)) :
    ∃ y ∈ (⨅ n, E n), x = r*y := by
  let I := maximalIdeal R
  choose a ha he using hx
  by_cases hp : r = 0
  · refine ⟨0,zero_mem _,?_⟩
    rw [mul_zero]
    apply separated (I:=I)
    intro n
    have hh := he n
    rw [hp,zero_mul,sub_zero] at hh
    exact Ideal.pow_le_pow_right (Nat.le_succ n) hh
  obtain ⟨k,hk⟩ := division_shift hp
  let b : ℕ → R := fun n ↦ a (k+n)
  have hb (n) : x - r*b n ∈ I^(k+n) := Ideal.pow_le_pow_right (Nat.le_succ _) (he (k+n))
  have hs (n) : b n - b (n+1) ∈ I^n := by
    apply hk
    have ht := (I^(k+n)).sub_mem (Ideal.pow_le_pow_right (Nat.le_succ _) (hb (n+1))) (hb n)
    rw [mul_sub]
    rwa [sub_sub_sub_cancel_left] at ht
  obtain ⟨y,hy⟩ := converge b hs
  refine ⟨y,h.closed (fun n ↦ ⟨b (n+1),h.le (by omega : n ≤ k+(n+1)) (ha _),hy _⟩),?_⟩
  apply sub_eq_zero.mp
  apply separated (I:=I)
  intro n
  have hh := (I^n).add_mem (Ideal.pow_le_pow_right (Nat.le_add_left n k) (hb n))
    ((I^n).mul_mem_left r (hy n))
  rwa [mul_sub,sub_add_sub_cancel] at hh

theorem Ladder.divide (h : Ladder p E) {x : R} (hx : x ∈ ⨅ n, E n) (hm : x ∈ maximalIdeal R) :
    ∃ y ∈ (⨅ n, E n), x = (p:R)*y :=
  h.closed_multiple (fun n ↦ (h.good n).divide _ (Subring.mem_iInf.mp hx n) hm)

end BUFM.Geometry.CoefficientSubring
end

end


-- RedGCoefficientUnits
section

/-! # The limiting coefficient subring is local with principal maximal ideal -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.CoefficientSubring
open Module IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 290000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p m n : ℕ}

variable [IsLocalRing R] {S T : Subring R}

structure Coefficient (p : ℕ) (S : Subring R) : Prop where
  onto : Function.Surjective ((residue R).comp S.subtype)
  divide : ∀ x ∈ S, x ∈ maximalIdeal R → ∃ y ∈ S, x = (p:R)*y
  closed : ∀ (x r : R), (∀ n : ℕ, ∃ y ∈ S, x - r*y ∈ maximalIdeal R ^ n) →
    ∃ y ∈ S, x = r*y

theorem exists_coefficient [IsNoetherianRing R] [IsDomain R] [IsAdicComplete (maximalIdeal R) R]
    (p : ℕ) [CharP (ResidueField R) p] : ∃ S : Subring R, Coefficient p S := by
  obtain ⟨E,h⟩ := ladder (R:=R) p
  refine ⟨⨅ n, E n,h.onto,fun _ ↦ h.divide,?_⟩
  intro x r hx
  apply h.closed_multiple
  intro n
  obtain ⟨y,hy,he⟩ := hx (n+1)
  exact ⟨y,Subring.mem_iInf.mp hy n,he⟩

variable (h : Coefficient p S)
include h

theorem Coefficient.approx {x : R} (hx : x ∈ S) (hu : IsUnit x) (n : ℕ) :
    ∃ y ∈ S, 1-x*y ∈ maximalIdeal R ^ n := by
  obtain ⟨b,hb⟩ := h.onto (residue R x)⁻¹
  have he : 1-x*b ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff,map_sub,map_one,map_mul,show residue R b = _ from hb,
      mul_inv_cancel₀ ((residue_ne_zero_iff_isUnit x).mpr hu),sub_self]
  induction n with
  | zero => exact ⟨0,S.zero_mem,by rw [pow_zero,Ideal.one_eq_top];trivial⟩
  | succ n ih =>
    obtain ⟨y,hy,hd⟩ := ih
    refine ⟨y+b*(1-x*y),S.add_mem hy (S.mul_mem b.property (S.sub_mem S.one_mem (S.mul_mem hx hy))),?_⟩
    rw [mul_add,← mul_assoc x (b:R),← sub_sub,← one_sub_mul,pow_succ']
    exact Ideal.mul_mem_mul he hd

theorem Coefficient.local_hom : IsLocalHom S.subtype := by
  constructor
  intro x hx
  obtain ⟨y,hy,he⟩ := h.closed 1 x (h.approx x.property hx)
  exact isUnit_of_mul_eq_one x ⟨y,hy⟩ (Subtype.ext he.symm)

theorem Coefficient.maximal [CharP (ResidueField R) p] [IsLocalRing S] :
    maximalIdeal S = Ideal.span {(p:S)} := by
  haveI := h.local_hom
  refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
  · intro x hx
    obtain ⟨y,hy,he⟩ := h.divide _ x.property (map_nonunit S.subtype x hx)
    exact Ideal.mem_span_singleton.mpr ⟨⟨y,hy⟩,Subtype.ext (by rw [Subring.coe_mul,Subring.coe_natCast];exact he)⟩
  intro hu
  have hh := S.subtype.isUnit_map hu
  rw [map_natCast] at hh
  exact (p_small (p:=p) (R:=R)) hh

end BUFM.Geometry.CoefficientSubring
end


end


-- RedGCoefficientComplete
section

/-! # Completeness for the intrinsic maximal ideal of the coefficient subring -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.CoefficientSubring
open Module IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 290000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p m n : ℕ}

variable [IsLocalRing R] {S T : Subring R}

variable [IsLocalRing S]

theorem in_power {f : A →+* R} [IsLocalRing A] [IsLocalHom f]
    {x : A} (h : x ∈ maximalIdeal A ^ n) : f x ∈ maximalIdeal R ^ n := by
  have hle : (maximalIdeal A).map f ≤ maximalIdeal R :=
    ((local_hom_TFAE f).out 0 2).mp (inferInstanceAs (IsLocalHom f))
  have ht := Ideal.pow_right_mono hle n
  rw [← Ideal.map_pow] at ht
  exact ht (Ideal.mem_map_of_mem _ h)

variable (h : Coefficient p S) [IsAdicComplete (maximalIdeal R) R] [CharP (ResidueField R) p]
include h

theorem Coefficient.complete : IsAdicComplete (maximalIdeal S) S := by
  haveI := h.local_hom
  refine { haus' := ?_, prec' := ?_ }
  · intro x hx
    apply Subtype.ext
    apply separated (I:=maximalIdeal R)
    intro n
    have ht := hx n
    rw [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top,sub_zero] at ht
    exact in_power (f:=S.subtype) ht
  intro a ha
  have he {m n : ℕ} (e : m ≤ n) : a m - a n ∈ maximalIdeal S ^ m := by
    simpa only [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top] using ha e
  obtain ⟨x,hx⟩ := converge (I:=maximalIdeal R) (fun n ↦ S.subtype (a n))
    (fun n ↦ by rw [← map_sub]; exact in_power (he (Nat.le_succ _)))
  have hs : x ∈ S := by
    obtain ⟨y,hy,he⟩ := h.closed x 1 (fun n ↦
      ⟨a n,(a n).property,by rw [one_mul];simpa only [neg_sub] using
        (maximalIdeal R ^ n).neg_mem (hx n)⟩)
    rwa [he,one_mul]
  refine ⟨⟨x,hs⟩,fun n ↦ ?_⟩
  rw [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top,h.maximal,
      Ideal.span_singleton_pow,Ideal.mem_span_singleton]
  have ha' (m : ℕ) : ∃ y ∈ S, S.subtype (a n) - x - (p:R)^n*y ∈ maximalIdeal R^m := by
    have ht := he (Nat.le_add_right n m)
    rw [h.maximal,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at ht
    obtain ⟨y,hy⟩ := ht
    have eq := congrArg S.subtype hy
    rw [map_sub,map_mul,map_pow,map_natCast] at eq
    refine ⟨y,y.property,?_⟩
    change _ - _ - _ * S.subtype y ∈ _
    rw [← eq,sub_sub_sub_cancel_left]
    exact Ideal.pow_le_pow_right (Nat.le_add_left m n) (hx (n+m))
  obtain ⟨y,hy,hxy⟩ := h.closed _ _ ha'
  exact ⟨⟨y,hy⟩,Subtype.ext (by
    rw [Subring.coe_mul,Subring.coe_pow,Subring.coe_natCast]
    exact hxy)⟩

end BUFM.Geometry.CoefficientSubring
end


end


-- RedGCohenSubring
section


/-! # A complete coefficient field or discrete valuation subring of a complete local domain -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.CoefficientSubring
open Module IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 290000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p m n : ℕ}

variable [IsLocalRing R]

theorem unit_valuation {r x : R} (h : maximalIdeal R = Ideal.span {r}) (hn : ¬r^n ∣ x) :
    ∃ (m : ℕ) (v : Rˣ), x = r^m * v.val := by
  induction n with
  | zero => simp at hn
  | succ n ih =>
    by_cases hd : r^n ∣ x
    · obtain ⟨a,rfl⟩ := hd
      have hu : IsUnit a := by
        by_contra hu
        have hm : a ∈ maximalIdeal R := hu
        rw [h,Ideal.mem_span_singleton] at hm
        exact hn (by rw [pow_succ]; exact mul_dvd_mul_left _ hm)
      exact ⟨n,hu.unit,rfl⟩
    exact ih hd

theorem principal [IsHausdorff (maximalIdeal R) R] {r : R}
    (h : maximalIdeal R = Ideal.span {r}) : IsPrincipalIdealRing R := by
  have ha {x : R} (hx : x ≠ 0) : ∃ (m : ℕ) (v : Rˣ), x = r^m * v.val := by
    have hs : ∃ n : ℕ, ¬ r^n ∣ x := not_forall.mp (fun e ↦ hx (separated (I:=maximalIdeal R)
      (fun n ↦ by rw [h,Ideal.span_singleton_pow,Ideal.mem_span_singleton]; exact e n)))
    obtain ⟨_,hn⟩ := hs
    exact unit_valuation h hn
  constructor
  intro J
  by_cases hj : J = ⊥
  · subst J
    infer_instance
  obtain ⟨x,hx,hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hj
  obtain ⟨n,u,rfl⟩ := ha hx'
  have ex : ∃ n : ℕ, r^n ∈ J := ⟨n,(J.mul_unit_mem_iff_mem u.isUnit).mp hx⟩
  refine ⟨r^Nat.find ex,le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr (Nat.find_spec ex))⟩
  intro y hy
  by_cases hz : y = 0
  · rw [hz];exact zero_mem _
  obtain ⟨i,v,rfl⟩ := ha hz
  exact Ideal.mem_span_singleton.mpr (dvd_mul_of_dvd_left (pow_dvd_pow _
    (Nat.find_min' ex ((J.mul_unit_mem_iff_mem v.isUnit).mp hy))) _)

theorem cohen [IsNoetherianRing R] [IsDomain R] [IsAdicComplete (maximalIdeal R) R]
    (p : ℕ) [CharP (ResidueField R) p] :
    ∃ (S : Subring R) (_ : IsLocalRing S) (_ : IsNoetherianRing S)
      (_ : IsAdicComplete (maximalIdeal S) S), IsLocalHom S.subtype ∧
      maximalIdeal S = Ideal.span {(p:S)} ∧ Function.Surjective ((residue R).comp S.subtype) := by
  obtain ⟨S,h⟩ := exists_coefficient (R:=R) p
  haveI := h.local_hom
  haveI := S.subtype.domain_isLocalRing
  haveI := h.complete
  haveI := principal h.maximal
  exact ⟨S,inferInstance,inferInstance,inferInstance,h.local_hom,h.maximal,h.onto⟩

#print axioms cohen

end BUFM.Geometry.CoefficientSubring
end


end


-- RedGResidueLayers
section


/-! # Finite generators modulo powers of the maximal ideal for a surjective residue map -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.CoefficientSubring
open Module IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 290000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p m n : ℕ}

variable [Algebra A R] [IsLocalRing R]

theorem layer_span (hr : Function.Surjective ((residue R).comp (algebraMap A R)))
    (T : Set R) (ht : Submodule.span R T = maximalIdeal R ^ n)
    {x : R} (hx : x ∈ maximalIdeal R ^ n) :
    ∃ y ∈ Submodule.span A T, x-y ∈ maximalIdeal R ^ (n+1) := by
  rw [← ht] at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact ⟨x,Submodule.subset_span hx,by rw [sub_self]; exact zero_mem _⟩
  | zero => exact ⟨0,zero_mem _,by rw [sub_self]; exact zero_mem _⟩
  | add x y _ _ ih ih' =>
    obtain ⟨a,ha,he⟩ := ih
    obtain ⟨b,hb,hf⟩ := ih'
    exact ⟨a+b,Submodule.add_mem _ ha hb,by
      rw [add_sub_add_comm]; exact Submodule.add_mem _ he hf⟩
  | smul r x hx ih =>
    obtain ⟨a,ha,he⟩ := ih
    obtain ⟨c,hc⟩ := hr (residue R r)
    have hj : r - algebraMap A R c ∈ maximalIdeal R := by
      rw [← residue_eq_zero_iff,map_sub,sub_eq_zero];exact hc.symm
    rw [ht] at hx
    have h₁ : (r-algebraMap A R c)*x ∈ maximalIdeal R^(n+1) := by
      rw [pow_succ']; exact Ideal.mul_mem_mul hj hx
    have h₂ := (maximalIdeal R^(n+1)).mul_mem_left (algebraMap A R c) he
    refine ⟨c • a,Submodule.smul_mem _ _ ha,?_⟩
    rw [smul_eq_mul,Algebra.smul_def]
    rw [sub_mul] at h₁
    rw [mul_sub] at h₂
    have hh := (maximalIdeal R^(n+1)).add_mem h₁ h₂
    rwa [sub_add_sub_cancel] at hh

theorem finite_layers [IsNoetherianRing R]
    (hr : Function.Surjective ((residue R).comp (algebraMap A R))) (n : ℕ) :
    ∃ V : Submodule A R, V.FG ∧ ∀ x, ∃ y ∈ V, x-y ∈ maximalIdeal R ^ n := by
  induction n with
  | zero =>
    exact ⟨⊥,Submodule.fg_bot,fun _ ↦ ⟨0,zero_mem _,by rw [pow_zero,Ideal.one_eq_top]; trivial⟩⟩
  | succ n ih =>
    obtain ⟨V,hv,h⟩ := ih
    obtain ⟨T,ht,he⟩ := Submodule.fg_def.mp (IsNoetherian.noetherian (maximalIdeal R ^ n))
    refine ⟨V ⊔ Submodule.span A T,hv.sup (Submodule.fg_span ht),fun x ↦ ?_⟩
    obtain ⟨y,hy,hxy⟩ := h x
    obtain ⟨z,hz,he⟩ := layer_span hr T he hxy
    exact ⟨y+z,Submodule.mem_sup.mpr ⟨y,hy,z,hz,rfl⟩,by rwa [← sub_sub]⟩

end BUFM.Geometry.CoefficientSubring
end


end


-- RedGAdicGeneration
section


/-! # Higher-order corrections in a finite submodule -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.CoefficientSubring
open Module IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 290000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p m n : ℕ}

variable [Algebra A R] {I : Ideal A} {V : Submodule A R}

theorem correct (h : ∀ x, ∃ y ∈ V, x-y ∈ I.map (algebraMap A R))
    {x : R} (hx : x ∈ (I.map (algebraMap A R)) ^ n) :
    ∃ y : V, y ∈ (I ^ n • ⊤ : Submodule A V) ∧
      x - V.subtype y ∈ (I.map (algebraMap A R)) ^ (n+1) := by
  have he : x ∈ (I ^ n • ⊤ : Submodule A R) := by
    rw [Ideal.smul_top_eq_map,Ideal.map_pow];exact hx
  refine Submodule.smul_induction_on he ?_ ?_
  · intro r hr z _
    obtain ⟨y,hy,hh⟩ := h z
    refine ⟨r • (⟨y,hy⟩ : V),Submodule.smul_mem_smul hr (Submodule.mem_top),?_⟩
    rw [map_smul,← smul_sub,Algebra.smul_def,pow_succ,← Ideal.map_pow]
    exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ hr) hh
  rintro a b ⟨y,hy,he⟩ ⟨z,hz,hf⟩
  exact ⟨y+z,Submodule.add_mem _ hy hz,by
    rw [map_add,add_sub_add_comm];exact Submodule.add_mem _ he hf⟩

theorem partial_sums (h : ∀ x, ∃ y ∈ V, x-y ∈ I.map (algebraMap A R)) (x : R) :
    ∃ a : ℕ → V, (∀ n, x - V.subtype (a n) ∈ (I.map (algebraMap A R)) ^ n) ∧
      ∀ n, a (n+1) - a n ∈ (I ^ n • ⊤ : Submodule A V) := by
  let M := I.map (algebraMap A R)
  let stage := fun n : ℕ ↦ {y : V // x - V.subtype y ∈ M ^ n}
  have step (n : ℕ) (y : stage n) :
      ∃ z : stage (n+1), z.val - y.val ∈ (I ^ n • ⊤ : Submodule A V) := by
    obtain ⟨v,hv,he⟩ := correct h y.property
    exact ⟨⟨y.val+v,by rw [map_add,← sub_sub];exact he⟩,by
      change y.val+v-y.val ∈ _
      rwa [add_sub_cancel_left]⟩
  let seq : ∀ n, stage n := Nat.rec ⟨0,by rw [pow_zero,Ideal.one_eq_top];trivial⟩
    (fun n y ↦ (step n y).choose)
  exact ⟨fun n ↦ (seq n).val,fun n ↦ (seq n).property,fun n ↦ (step n (seq n)).choose_spec⟩

end BUFM.Geometry.CoefficientSubring
end


end


-- RedGClosedFibreFinite
section

/-! # Finiteness without compactness of the coefficient ring -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.CoefficientSubring
open Module IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 290000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p m n : ℕ}

open Patch.CompleteAlgebra

theorem generated [Algebra A R] {I : Ideal A} {V : Submodule A R}
    [IsLocalRing R] [IsHausdorff (maximalIdeal R) R] [IsPrecomplete I A]
    (hv : V.FG) (h : ∀ x, ∃ y ∈ V, x-y ∈ I.map (algebraMap A R))
    (hi : I.map (algebraMap A R) ≤ maximalIdeal R) : V = ⊤ := by
  haveI : Module.Finite A V := Module.Finite.iff_fg.mpr hv
  haveI := finite_prec (I:=I) (M:=V)
  apply top_unique
  intro x _
  obtain ⟨a,ha,hc⟩ := partial_sums h x
  have ht : ∀ {m n : ℕ}, m ≤ n → a m ≡ a n [SMOD (I ^ m • ⊤ : Submodule A V)] := by
    intro m n e
    induction n, e using Nat.le_induction with
    | base => exact .refl _
    | succ n hn ih =>
      apply ih.trans
      apply SModEq.symm
      rw [SModEq.sub_mem]
      exact Submodule.smul_mono_left (Ideal.pow_le_pow_right hn) (hc n)
  obtain ⟨y,hy⟩ := IsPrecomplete.prec' (I:=I) a ht
  have he : x - V.subtype y = 0 := by
    apply separated (I:=maximalIdeal R)
    intro n
    have hh := map_congruence V.subtype (hy n)
    rw [SModEq.sub_mem,Ideal.smul_top_eq_map,Ideal.map_pow] at hh
    rw [← sub_add_sub_cancel x (V.subtype (a n)) (V.subtype y)]
    exact Ideal.pow_right_mono hi n (Submodule.add_mem _ (ha n) hh)
  rw [sub_eq_zero.mp he]
  exact y.property

theorem finite_radical [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A]
    [IsLocalRing R] [IsNoetherianRing R] [IsHausdorff (maximalIdeal R) R]
    {f : A →+* R} [IsLocalHom f] (hr : Function.Surjective ((residue R).comp f))
    (h : maximalIdeal R ≤ (Ideal.map f (maximalIdeal A)).radical) : f.Finite := by
  letI := f.toAlgebra
  obtain ⟨n,hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg h (IsNoetherian.noetherian _)
  obtain ⟨V,hV,hv⟩ := finite_layers (A:=A) (R:=R) hr n
  have hs (x : R) : ∃ y ∈ V, x-y ∈ Ideal.map f (maximalIdeal A) := by
    obtain ⟨y,hy,he⟩ := hv x
    exact ⟨y,hy,hn he⟩
  have hi := ((local_hom_TFAE f).out 0 2).mp (inferInstanceAs (IsLocalHom f))
  have he := generated (I:=maximalIdeal A) hV hs hi
  rw [he] at hV
  exact Module.Finite.mk hV

#print axioms finite_radical

end BUFM.Geometry.CoefficientSubring
end


end


-- RedGGeneralParameters
section


/-! # Power series normalization with an arbitrary residue field -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.CoefficientSubring
open Module IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 290000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p m n : ℕ}

open Parameters Parameters.Punctured Series MvPowerSeries FiniteResidueNormalization

variable [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R]
    [IsDomain A] [IsLocalRing A] [IsNoetherianRing A]
    [IsAdicComplete (maximalIdeal A) A] {d : ℕ}

theorem from_parameters (f : A →+* R) (hf : Function.Surjective ((residue R).comp f))
    {v : Fin d → A} (hv : maximalIdeal A = equations v)
    (hd : ringKrullDim R = ↑(d+n)) (hl : Lower (Ideal.map f (maximalIdeal A)) d) :
    ∃ g : MvPowerSeries (ULift.{u} (Fin n)) A →+* R,
      (∀ x, g (C _ A x) = f x) ∧ Function.Injective g ∧ g.Finite := by
  obtain ⟨z,hz,hcut⟩ := cut (k:=n) hd hl le_rfl
  let σ := ULift.{u} (Fin n)
  let e : Fin n ≃ σ := Equiv.ulift.symm
  let S := MvPowerSeries σ A
  obtain ⟨g,hg,hx⟩ := Series.at_complete (maximalIdeal R) f (z ∘ e.symm)
    (fun i ↦ equations_le.mp hz _)
  haveI := Filtration.series_complete (A:=A) (σ:=σ)
  haveI := Filtration.series_noetherian (A:=A) (σ:=σ)
  have hs : Function.Surjective ((residue R).comp g) := by
    intro a
    obtain ⟨b,rfl⟩ := hf a
    exact ⟨C σ A b,congrArg (residue R) (hg b)⟩
  haveI := IsLocalHom.of_surjective _ hs
  haveI := isLocalHom_of_comp g (residue R)
  have h₁ : Ideal.map f (maximalIdeal A) ≤ Ideal.map g (maximalIdeal S) := by
    rw [show f = g.comp (C σ A) from (RingHom.ext hg).symm,← Ideal.map_map]
    apply Ideal.map_mono
    apply Ideal.map_le_iff_le_comap.mpr
    exact (Variables.closed_ideal (σ:=σ) (A:=A)).symm.le
  have h₂ : equations z ≤ Ideal.map g (maximalIdeal S) := by
    apply equations_le.mpr
    intro i
    simpa only [hx,Function.comp_apply,Equiv.symm_apply_apply] using
      Ideal.mem_map_of_mem g (variable_mem (L:=A) (e i))
  have hfin : g.Finite := by
    apply CoefficientSubring.finite_radical hs
    rw [Ideal.radical_eq_sInf]
    apply le_sInf
    intro P hp
    haveI := hp.2
    exact (hcut P ((sup_le h₁ h₂).trans hp.1)).symm.le
  haveI : IsDomain S := NoZeroDivisors.to_isDomain _
  exact ⟨g,hg,injective_of_dimension hd (series_bound hv e) g hfin,hfin⟩

theorem field_parameters (f : A →+* R) (hf : Function.Surjective ((residue R).comp f))
    (hm : maximalIdeal A = ⊥) :
    ∃ (n : ℕ) (g : MvPowerSeries (ULift.{u} (Fin n)) A →+* R),
      (∀ x, g (C _ A x) = f x) ∧ Function.Injective g ∧ g.Finite := by
  obtain ⟨d,hd⟩ := HeightBound.finite_dimension (R:=R)
  refine ⟨d,from_parameters (d:=0) (v:=Fin.elim0) f hf ?_ ?_ ?_⟩
  · rw [FlatCut.empty_equations,hm]
  · rwa [zero_add]
  intro P _ _ _
  rw [Nat.cast_zero]
  exact bot_le

end BUFM.Geometry.CoefficientSubring
end


end


-- RedGCohenBase
section

/-! # Noether normalization of a complete local domain over its coefficient subring -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.CoefficientSubring
open Module IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 290000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p m n : ℕ}

open Parameters Parameters.Punctured Series MvPowerSeries FiniteResidueNormalization

def HasBase (R : Type u) [CommRing R] : Prop :=
  ∃ (B : Type u) (_ : CommRing B) (_ : IsDomain B) (_ : IsNoetherianRing B)
    (_ : IsLocalRing B) (_ : IsAdicComplete (maximalIdeal B) B)
    (g : B →+* R), RegularLocal B ∧ Function.Injective g ∧ g.Finite

theorem of_series [IsDomain A] [IsNoetherianRing A] [IsLocalRing A]
    [IsAdicComplete (maximalIdeal A) A] {σ : Type u} [Fintype σ]
    {g : MvPowerSeries σ A →+* R} (hr : RegularLocal A)
    (hi : Function.Injective g) (hf : g.Finite) : HasBase R := by
  let B := MvPowerSeries σ A
  haveI : IsDomain B := NoZeroDivisors.to_isDomain _
  haveI : IsNoetherianRing B := Filtration.series_noetherian
  haveI : IsAdicComplete (maximalIdeal B) B := Filtration.series_complete
  exact ⟨B,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    g,regular_series hr,hi,hf⟩

variable [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R]

theorem has_base : HasBase R := by
  obtain ⟨p,hp⟩ := CharP.exists (ResidueField R)
  obtain ⟨A,_,_,_,_,hm,hs⟩ := cohen (R:=R) p
  by_cases h : (p:R) = 0
  · have ha : (p:A) = 0 := Subtype.ext (by rw [Subring.coe_natCast];exact h)
    rw [ha,Ideal.span_singleton_eq_bot.mpr rfl] at hm
    obtain ⟨_,g,_,hi,hf⟩ := field_parameters A.subtype hs hm
    exact of_series (Syzygy.regular_at_field hm) hi hf
  have ha : (p:A) ≠ 0 := fun e ↦ h (by rw [← map_natCast A.subtype,e,map_zero])
  obtain ⟨d,hd⟩ := HeightBound.finite_dimension (R:=R)
  have hh := positive_height h (p_small (R:=R))
  rw [max_height hd] at hh
  have h1 : 1 ≤ d := by exact_mod_cast hh
  have hl : Lower (Ideal.map A.subtype (maximalIdeal A)) 1 := by
    intro P _ hP _
    rw [Nat.cast_one]
    apply positive_height h
    exact hP (by rw [hm,Ideal.map_span,Set.image_singleton,map_natCast]
                 exact Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨g,_,hi,hf⟩ := from_parameters (n:=d-1) (d:=1) (v:=fun _ ↦ (p:A)) A.subtype hs
    (by rw [equations,Set.range_const,hm]) (by rwa [show 1+(d-1)=d by omega]) hl
  exact of_series (principal_base ha hm) hi hf

theorem positive_chart (p : ℕ) [Fact p.Prime] [CharP R p] :
    ∃ (k : Type u) (_ : Field k) (_ : CharP k p) (n : ℕ)
      (g : MvPowerSeries (ULift.{u} (Fin n)) k →+* R), Function.Injective g ∧ g.Finite := by
  have h : (p:R) = 0 := CharP.cast_eq_zero R p
  haveI : CharP (ResidueField R) p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr
    (by rw [← map_natCast (residue R),h,map_zero])
  obtain ⟨A,_,_,_,_,hm,hs⟩ := cohen (R:=R) p
  have ha : (p:A) = 0 := Subtype.ext (by rw [Subring.coe_natCast];exact h)
  rw [ha,Ideal.span_singleton_eq_bot.mpr rfl] at hm
  obtain ⟨n,g,_,hi,hf⟩ := field_parameters A.subtype hs hm
  letI := (isField_iff_maximalIdeal_eq.mpr hm).toField
  exact ⟨A,inferInstance,(CharP.charP_iff_prime_eq_zero Fact.out).mpr ha,n,g,hi,hf⟩

#print axioms has_base
#print axioms positive_chart

end BUFM.Geometry.CoefficientSubring
end


end


-- RedGCofiniteFields
section


/-! # Excluding any prescribed non-pth-power by a finite-degree refinement -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.Arbitrary
open Module IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 290000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p m n : ℕ}

open Polynomial IntermediateField
variable [Fact p.Prime] [CharP k p]

def Large (p : ℕ) [Fact p.Prime] [CharP k p] (H : Subfield k) : Prop :=
  (frobenius k p).fieldRange ≤ H ∧ Module.Finite H k

theorem simple_degree {H : Subfield k} (hp : (frobenius k p).fieldRange ≤ H)
    {x : k} (hx : x ∉ H) : IsIntegral H x ∧ finrank H H⟮x⟯ = p := by
  let a : H := ⟨x ^ p,hp ⟨x,rfl⟩⟩
  have hn : ∀ b : H, b ^ p ≠ a := by
    intro b he
    have hb : (b : k) = x := frobenius_inj k p (congrArg H.subtype he)
    exact hx (hb ▸ b.2)
  have hr : aeval x (X ^ p - C a) = 0 := by
    rw [map_sub,map_pow,aeval_X,aeval_C]
    exact sub_self _
  have hm := monic_X_pow_sub_C a (Fact.out : p.Prime).ne_zero
  have hi : IsIntegral H x := ⟨_,hm,hr⟩
  exact ⟨hi,by rw [adjoin.finrank hi,← minpoly.eq_of_irreducible_of_monic
    (X_pow_sub_C_irreducible_of_prime Fact.out hn) hr hm,natDegree_X_pow_sub_C]⟩

theorem large_refine {H : Subfield k} (h : Large p H)
    {x : k} (hx : x ∉ (frobenius k p).fieldRange) :
    ∃ D : Subfield k, D ≤ H ∧ Large p D ∧ x ∉ D := by
  by_cases h₀ : x ∈ H
  case neg => exact ⟨H,le_rfl,h,h₀⟩
  have hmax : ∃ D : Subfield k, (frobenius k p).fieldRange ≤ D ∧
      Maximal (fun F : Subfield k ↦ F ≤ H ∧ x ∉ F) D := by
    apply zorn_le_nonempty₀ {F | F ≤ H ∧ x ∉ F} _ _ ⟨h.1,hx⟩
    intro A ha hac y hy
    refine ⟨sSup A,⟨sSup_le (fun z hz ↦ (ha hz).1),?_⟩,fun z hz ↦ le_sSup hz⟩
    intro he
    obtain ⟨T,hT,ht⟩ := (Subfield.mem_sSup_of_directedOn ⟨y,hy⟩ hac.directedOn).mp he
    exact (ha hT).2 ht
  obtain ⟨D,hd,hm⟩ := hmax
  have heq : (D⟮x⟯).toSubfield = H := by
    apply le_antisymm
    · exact (adjoin_simple_le_iff (K:=Subfield.extendScalars hm.1.1)).mpr h₀
    intro y hy
    by_cases hyd : y ∈ D
    · exact (D⟮x⟯).algebraMap_mem (⟨y,hyd⟩ : D)
    have hxy : x ∈ D⟮y⟯ := by
      by_contra hn
      have he : (D⟮y⟯).toSubfield ≤ H :=
        (adjoin_simple_le_iff (K:=Subfield.extendScalars hm.1.1)).mpr hy
      exact hyd (hm.2 ⟨he,hn⟩ (fun z hz ↦ (D⟮y⟯).algebraMap_mem (⟨z,hz⟩ : D))
        (mem_adjoin_simple_self D y))
    haveI := adjoin.finiteDimensional (simple_degree hd hyd).1
    have e : D⟮x⟯ = D⟮y⟯ := eq_of_le_of_finrank_eq
      (adjoin_simple_le_iff.mpr hxy) ((simple_degree hd hm.1.2).2.trans (simple_degree hd hyd).2.symm)
    exact e.symm ▸ mem_adjoin_simple_self D y
  haveI := adjoin.finiteDimensional (simple_degree hd hm.1.2).1
  haveI : Module.Finite D⟮x⟯ k := by
    change Module.Finite (D⟮x⟯).toSubfield k
    rw [heq]
    exact h.2
  exact ⟨D,hm.1.1,⟨hd,Module.Finite.trans D⟮x⟯ k⟩,hm.1.2⟩

end BUFM.Geometry.Arbitrary
end


end


-- RedGFiniteIndependence
section

/-! # Preserving a finite independence condition under one refinement -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.Arbitrary
open Module IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 290000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p m n : ℕ}

variable {ι : Type*} {v : ι → K} {s : Finset ι} {j : ι} {H : Subfield K}

def IndependentOver (H : Subfield K) (v : ι → K) (s : Finset ι) : Prop :=
  ∀ a : ι → K, (∀ i ∈ s, a i ∈ H) → ∑ i ∈ s, a i * v i = 0 → ∀ i ∈ s, a i = 0

theorem IndependentOver.mono {D : Subfield K} (h : IndependentOver H v s) (hd : D ≤ H) :
    IndependentOver D v s := fun a ha ↦ h a (fun i hi ↦ hd (ha i hi))

theorem IndependentOver.relation (h : IndependentOver H v s) (hj : j ∉ s)
    (hn : ¬ IndependentOver H v (insert j s)) :
    ∃ a : ι → K, (∀ i ∈ s, a i ∈ H) ∧ v j + ∑ i ∈ s, a i * v i = 0 := by
  unfold IndependentOver at hn
  push_neg at hn
  obtain ⟨a,ha,he,i,hi,hi'⟩ := hn
  rw [Finset.sum_insert hj] at he
  have hs : ∀ i ∈ s, a i ∈ H := fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
  have hj' : a j ≠ 0 := by
    intro hj'
    rw [hj',zero_mul,zero_add] at he
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact hi' hj'
    exact hi' (h a hs he i hi)
  refine ⟨fun i ↦ (a j)⁻¹ * a i,
    fun i hi ↦ H.mul_mem (H.inv_mem (ha j (Finset.mem_insert_self _ _))) (hs i hi),?_⟩
  simpa only [mul_add,← mul_assoc,inv_mul_cancel₀ hj',one_mul,mul_zero,Finset.mul_sum] using
    congrArg ((a j)⁻¹ * ·) he

theorem IndependentOver.unique (h : IndependentOver H v s) {a b : ι → K}
    (ha : ∀ i ∈ s, a i ∈ H) (hb : ∀ i ∈ s, b i ∈ H)
    (he : ∑ i ∈ s, a i * v i = ∑ i ∈ s, b i * v i) : ∀ i ∈ s, a i = b i := by
  have hg := h (fun i ↦ a i - b i) (fun i hi ↦ H.sub_mem (ha i hi) (hb i hi))
    (by simp only [sub_mul,Finset.sum_sub_distrib,he,sub_self])
  exact fun i hi ↦ sub_eq_zero.mp (hg i hi)

theorem refine_independence {α : Type*} [Preorder α] (good : α → Prop)
    (F : α → Subfield K) (hm : Monotone F)
    (hd : ∀ a, good a → ∀ x ∉ H, ∃ b ≤ a, good b ∧ x ∉ F b)
    (h : IndependentOver H v s) {a : α} (ha : good a) :
    ∃ b ≤ a, good b ∧ IndependentOver (F b) v s := by
  induction s using Finset.induction_on with
  | empty => exact ⟨a,le_rfl,ha,by simp [IndependentOver]⟩
  | @insert j s hj ih =>
    have hs : IndependentOver H v s := by
      intro r hr he
      let w : ι → K := fun i ↦ if i = j then 0 else r i
      have hw : ∀ i ∈ s, w i = r i :=
        fun i hi ↦ if_neg (fun (h' : i = j) ↦ hj (h' ▸ hi))
      have hw' : w j = 0 := if_pos rfl
      have hu : ∀ i ∈ insert j s, w i ∈ H := by
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl|hi
        · rw [hw'];exact H.zero_mem
        rw [hw i hi]
        exact hr i hi
      have he' : ∑ i ∈ insert j s, w i * v i = 0 := by
        rw [Finset.sum_insert hj,hw',zero_mul,zero_add,← he]
        exact Finset.sum_congr rfl (fun i hi ↦ by rw [hw i hi])
      intro i hi
      rw [← hw i hi]
      exact h w hu he' i (Finset.mem_insert_of_mem hi)
    obtain ⟨b,hb,hb',hi⟩ := ih hs
    by_cases hf : IndependentOver (F b) v (insert j s)
    · exact ⟨b,hb,hb',hf⟩
    obtain ⟨r,hr,he⟩ := hi.relation hj hf
    have hn : ¬ ∀ i ∈ s, r i ∈ H := by
      intro hn
      let w : ι → K := fun i ↦ if i = j then 1 else r i
      have hw : ∀ i ∈ s, w i = r i :=
        fun i hi ↦ if_neg (fun (h' : i = j) ↦ hj (h' ▸ hi))
      have hw' : w j = 1 := if_pos rfl
      have hu : ∀ i ∈ insert j s, w i ∈ H := by
        intro i hi'
        rcases Finset.mem_insert.mp hi' with rfl|hi'
        · rw [hw'];exact H.one_mem
        rw [hw i hi']
        exact hn i hi'
      have he' : ∑ i ∈ insert j s, w i * v i = 0 := by
        rw [Finset.sum_insert hj,hw',one_mul,← he]
        exact congrArg (v j + ·) (Finset.sum_congr rfl (fun i h' ↦ by rw [hw i h']))
      exact one_ne_zero (hw'.symm.trans (h w hu he' j (Finset.mem_insert_self _ _)))
    push_neg at hn
    obtain ⟨i,his,hri⟩ := hn
    obtain ⟨c,hc,hc',hh⟩ := hd b hb' _ hri
    refine ⟨c,hc.trans hb,hc',?_⟩
    apply Classical.byContradiction
    intro hbad
    obtain ⟨t,ht,he'⟩ := (hi.mono (hm hc)).relation hj hbad
    apply hh
    rw [hi.unique hr (fun i hi ↦ hm hc (ht i hi)) (add_left_cancel (he.trans he'.symm)) i his]
    exact ht i his

end BUFM.Geometry.Arbitrary
end


end


-- RedGVariablePower
section

/-! # The finite variable substitution in the Frobenius factorization -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.Arbitrary
open Module IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 290000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p m n : ℕ}

open Series MvPowerSeries
variable {σ : Type u} [Fintype σ] [Fact p.Prime] [CharP k p]

theorem series_ext {f g : MvPowerSeries σ A →+* R} [IsLocalRing R]
    [IsHausdorff (maximalIdeal R) R] (hc : ∀ x, f (C σ A x) = g (C σ A x))
    (hx : ∀ i, f (X i) = g (X i)) (hm : ∀ i, g (X i) ∈ maximalIdeal R) : f = g := by
  apply RingHom.ext
  intro x
  apply Patch.eq_of_precisions (maximalIdeal R)
  intro n
  exact Ideal.Quotient.eq.mpr (compare_hom _ _ hc hx hm n x)

theorem variable_power (σ k : Type u) [Fintype σ] [Field k]
    (p : ℕ) [Fact p.Prime] :
    ∃ g : MvPowerSeries σ k →+* MvPowerSeries σ k,
      (∀ x, g (C σ k x) = C σ k x) ∧ (∀ i, g (X i) = (X i)^p) := by
  haveI : IsAdicComplete (maximalIdeal k) k := by
    rw [isField_iff_maximalIdeal_eq.mp (Field.toIsField k)];infer_instance
  haveI := Filtration.series_complete (A:=k) (σ:=σ)
  exact at_complete (maximalIdeal _) (C σ k) (fun i ↦ (X i)^p)
    (fun i ↦ Ideal.pow_mem_of_mem _ (variable_mem i) p (Fact.out : p.Prime).pos)

def varMap (σ k : Type u) [Fintype σ] [Field k] (p : ℕ) [Fact p.Prime] :=
  (variable_power σ k p).choose

theorem field_complete (k : Type u) [Field k] : IsAdicComplete (maximalIdeal k) k := by
  rw [isField_iff_maximalIdeal_eq.mp (Field.toIsField k)];infer_instance

attribute [local instance] field_complete

omit [Fintype σ] in
theorem series_char : CharP (MvPowerSeries σ k) p :=
  (CharP.charP_iff_prime_eq_zero Fact.out).mpr
    (by rw [← map_natCast (C σ k),CharP.cast_eq_zero k p,map_zero])

attribute [local instance] series_char

theorem varMap_left (σ k : Type u) [Fintype σ] [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] :
    (varMap σ k p).comp (MvPowerSeries.map σ (frobenius k p)) =
      frobenius (MvPowerSeries σ k) p := by
  haveI := Filtration.series_noetherian (A:=k) (σ:=σ)
  obtain ⟨hc,hx⟩ := (variable_power σ k p).choose_spec
  unfold varMap
  apply series_ext
  · intro x
    rw [RingHom.comp_apply,map_C,hc,frobenius_def,frobenius_def,map_pow]
  · intro i
    rw [RingHom.comp_apply,map_X,hx,frobenius_def]
  · intro i
    exact Ideal.pow_mem_of_mem _ (variable_mem i) p (Fact.out : p.Prime).pos

theorem varMap_right (σ k : Type u) [Fintype σ] [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] :
    (MvPowerSeries.map σ (frobenius k p)).comp (varMap σ k p) =
      frobenius (MvPowerSeries σ k) p := by
  haveI := Filtration.series_noetherian (A:=k) (σ:=σ)
  obtain ⟨hc,hx⟩ := (variable_power σ k p).choose_spec
  unfold varMap
  apply series_ext
  · intro x
    rw [RingHom.comp_apply,hc,map_C,frobenius_def,frobenius_def,map_pow]
  · intro i
    rw [RingHom.comp_apply,hx,map_pow,map_X,frobenius_def]
  · intro i
    exact Ideal.pow_mem_of_mem _ (variable_mem i) p (Fact.out : p.Prime).pos

theorem varMap_injective (σ k : Type u) [Fintype σ] [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] : Function.Injective (varMap σ k p) := by
  intro x y he
  apply frobenius_inj _ p
  rw [← varMap_right σ k p,RingHom.comp_apply,RingHom.comp_apply,he]

theorem varMap_finite (σ k : Type u) [Fintype σ] [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] : (varMap σ k p).Finite := by
  let A := MvPowerSeries σ k
  haveI := Filtration.series_complete (A:=k) (σ:=σ)
  haveI := Filtration.series_noetherian (A:=k) (σ:=σ)
  have hs : Function.Surjective ((residue A).comp (varMap σ k p)) := by
    intro a
    obtain ⟨x,rfl⟩ := residue_surjective (R:=A) a
    obtain ⟨s,he⟩ := Series.expand x
    refine ⟨C σ k (constantCoeff σ k x),?_⟩
    rw [RingHom.comp_apply,varMap,(variable_power σ k p).choose_spec.1]
    symm
    refine (congrArg (residue A) he).trans ?_
    rw [map_add,map_sum,Finset.sum_eq_zero (fun i _ ↦ by
      rw [map_mul,(residue_eq_zero_iff _).mpr (variable_mem i),zero_mul]),add_zero]
  haveI := IsLocalHom.of_surjective _ hs
  haveI := isLocalHom_of_comp (varMap σ k p) (residue A)
  apply CoefficientSubring.finite_radical hs
  intro x hx
  refine ⟨p,?_⟩
  have he := DFunLike.congr_fun (varMap_left σ k p) x
  rw [RingHom.comp_apply,frobenius_def] at he
  rw [← he]
  apply Ideal.mem_map_of_mem
  intro hu
  exact hx ((isUnit_pow_iff (Fact.out : p.Prime).ne_zero).mp
    (he ▸ hu.map (varMap σ k p)))

end BUFM.Geometry.Arbitrary
end


end


-- RedGFractionImages
section

/-! # Images of fraction fields and the integrally closed denominator test -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.Arbitrary
open Module IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 290000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p m n : ℕ}

variable [IsDomain A] [IsDomain B] {f : A →+* K} {g : B →+* K} {z : K}

def extend (hf : Function.Injective f) : FractionRing A →+* K := IsFractionRing.lift hf

theorem extend_map (hf : Function.Injective f) (x : A) :
    extend hf (algebraMap A (FractionRing A) x) = f x :=
  IsFractionRing.lift_algebraMap hf x

theorem image_mem (hf : Function.Injective f) (x : A) :
    f x ∈ (extend hf).fieldRange := ⟨_,extend_map hf x⟩

theorem image_div (hf : Function.Injective f) (hz : z ∈ (extend hf).fieldRange) :
    ∃ x y, f y ≠ 0 ∧ f x / f y = z := by
  obtain ⟨t,rfl⟩ := RingHom.mem_fieldRange.mp hz
  obtain ⟨x,y,hy,rfl⟩ := IsFractionRing.div_surjective (A:=A) t
  refine ⟨x,y,?_,?_⟩
  · intro he
    exact nonZeroDivisors.ne_zero hy (hf (he.trans (map_zero f).symm))
  rw [map_div₀,extend_map,extend_map]

theorem image_interchange (hf : Function.Injective f) (hg : Function.Injective g)
    (he : ∀ x, ∃ y, g y = f x) : (extend hf).fieldRange ≤ (extend hg).fieldRange := by
  intro z hz
  obtain ⟨x,y,_,rfl⟩ := image_div hf hz
  obtain ⟨u,hu⟩ := he x
  obtain ⟨v,hv⟩ := he y
  rw [← hu,← hv]
  exact (extend hg).fieldRange.div_mem (image_mem hg u) (image_mem hg v)

theorem image_power [IsIntegrallyClosed A] (hf : Function.Injective f)
    (hz : z ∈ (extend hf).fieldRange) (hp : 0 < p) {x : A} (he : f x = z ^ p) :
    ∃ y : A, f y = z := by
  obtain ⟨t,rfl⟩ := RingHom.mem_fieldRange.mp hz
  have ha : algebraMap A (FractionRing A) x = t ^ p := by
    apply (extend hf).injective
    rw [extend_map,map_pow,he]
  obtain ⟨y,hy⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow hp
    (show IsIntegral A (t ^ p) by rw [← ha];exact isIntegral_algebraMap)
  exact ⟨y,by rw [← hy,extend_map]⟩

theorem image_identification {L : Type u} [Field L] [Algebra A L] [IsFractionRing A L]
    {e : L →+* K}
    (hf : Function.Injective f) (h : ∀ a, e (algebraMap A L a) = f a) :
    (extend hf).fieldRange = e.fieldRange := by
  apply le_antisymm
  · intro z hz
    obtain ⟨x,y,_,rfl⟩ := image_div hf hz
    exact e.fieldRange.div_mem ⟨_,h x⟩ ⟨_,h y⟩
  intro z hz
  obtain ⟨t,rfl⟩ := RingHom.mem_fieldRange.mp hz
  obtain ⟨x,y,_,rfl⟩ := IsFractionRing.div_surjective (A:=A) t
  rw [map_div₀,h,h]
  exact (extend hf).fieldRange.div_mem (image_mem hf x) (image_mem hf y)

end BUFM.Geometry.Arbitrary
end


end


-- RedGSeriesImages
section


/-! # Coefficient inclusions and finite change of the coefficient field -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.Arbitrary
open Module IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 290000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p m n : ℕ}

open MvPowerSeries FiniteResidueNormalization
variable {σ : Type u}

theorem seriesDomain {σ k : Type u} [Field k] : IsDomain (MvPowerSeries σ k) :=
  NoZeroDivisors.to_isDomain _
attribute [local instance] seriesDomain

theorem seriesClosed [Fintype σ] : IsIntegrallyClosed (MvPowerSeries σ k) :=
  (RegularAscent.normal (regular_series (Syzygy.regular_at_field
    (isField_iff_maximalIdeal_eq.mp (Field.toIsField k))))).2.2

theorem map_injective {f : A →+* B} (hi : Function.Injective f) :
    Function.Injective (MvPowerSeries.map σ f) := by
  intro x y he
  apply MvPowerSeries.ext
  intro d
  apply hi
  rw [← coeff_map,← coeff_map,he]

theorem series_lift {f : A →+* B} {x : MvPowerSeries σ B}
    (h : ∀ d, ∃ a : A, f a = coeff B d x) :
    ∃ y : MvPowerSeries σ A, MvPowerSeries.map σ f y = x := by
  choose y hy using h
  exact ⟨y,MvPowerSeries.ext fun d ↦ by rw [coeff_map];exact hy d⟩

theorem map_finite {f : A →+* B} (h : f.Finite) :
    (MvPowerSeries.map σ f).Finite := by
  letI := (MvPowerSeries.map σ f).toAlgebra
  obtain ⟨n,v,hv⟩ := SeriesFibres.combine h
  change Module.Finite (MvPowerSeries σ A) (MvPowerSeries σ B)
  let s := fun i ↦ C σ B (v i)
  have hs : Submodule.span (MvPowerSeries σ A) (Set.range s) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨w,hw⟩ := SeriesFibres.lift_coefficients hv x
    exact (Submodule.mem_span_range_iff_exists_fun _).mpr
      ⟨w,(Finset.sum_congr rfl (fun i _ ↦ mul_comm _ _)).trans hw⟩
  exact Module.Finite.mk (hs ▸ Submodule.fg_span (Set.finite_range s))

variable {b : MvPowerSeries σ k →+* K} (hb : Function.Injective b)

def subseries (H : Subfield k) : MvPowerSeries σ H →+* MvPowerSeries σ k :=
  MvPowerSeries.map σ H.subtype

theorem subseries_injective (H : Subfield k) : Function.Injective (subseries (σ:=σ) H) :=
  map_injective H.subtype.injective

theorem subseries_coeff (H : Subfield k) (x : MvPowerSeries σ H) (d : σ →₀ ℕ) :
    coeff k d (subseries H x) ∈ H := by
  rw [subseries,coeff_map]
  exact (coeff H d x).2

theorem subseries_finite (H : Subfield k) (hf : Module.Finite H k) :
    (subseries (σ:=σ) H).Finite :=
  map_finite ((finite_algebraMap_iff (A:=H) (R:=k)).mpr hf)

include hb
theorem coefficients_injective (H : Subfield k) :
    Function.Injective (b.comp (subseries H)) := hb.comp (subseries_injective H)

def coefficients (H : Subfield k) : Subfield K :=
  (extend (coefficients_injective hb H)).fieldRange

theorem coefficients_mono : Monotone (coefficients hb) := by
  intro D H hd
  refine image_interchange (coefficients_injective hb D) (coefficients_injective hb H) ?_
  intro x
  obtain ⟨y,hy⟩ := series_lift (x:=subseries D x) (f:=H.subtype)
    (fun d ↦ ⟨⟨_,hd (subseries_coeff D x d)⟩,rfl⟩)
  exact ⟨y,congrArg b hy⟩

end BUFM.Geometry.Arbitrary
end


end
