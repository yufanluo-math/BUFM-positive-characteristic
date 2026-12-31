import CoreBatch19217


-- ACWeights
section


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 720000
set_option maxRecDepth 3500
noncomputable section
open scoped Classical ComplexConjugate
namespace BUFM.ArchCharacter
open BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.LocalType.Logarithm
open Finset
variable {n : ℕ}
open BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.LocalType
theorem winding_width (k : ℤ) (i j : Fin n) :
    winding k i ≤ winding k j + 1 := by
  have hn : (0:ℤ) < n := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hi := (Int.ediv_eq_iff_of_pos hn).mp (rfl : (k+i.val)/n = winding k i)
  have hj := (Int.ediv_eq_iff_of_pos hn).mp (rfl : (k+j.val)/n = winding k j)
  by_contra h
  have e : winding k j + 1 + 1 ≤ winding k i := by omega
  have he := mul_le_mul_of_nonneg_right e (le_of_lt hn)
  rw [add_mul,add_mul,one_mul] at he
  have := i.isLt
  unfold winding at he
  omega

def separated (x : Row n) : Prop :=
  ∃ i j, (x j).first.re + 1 ≤ (x i).first.re

theorem width (c : Character) (i j : Fin n) :
    (balanced c i).first.re ≤ (balanced c j).first.re + 1/2 := by
  have he : (winding (angular c) i : ℝ) ≤ winding (angular c) j + (1:ℝ) := by
    exact_mod_cast winding_width (angular c) i j
  simp only [balanced_first,Complex.add_re,Complex.div_ofNat_re,Complex.intCast_re]
  linarith

theorem width_reflect (c : Character) (i j : Fin n) :
    (reflect (balanced c i)).first.re ≤ (reflect (balanced c j)).first.re + 1/2 := by
  rw [←balanced_reflect,←balanced_reflect]
  exact width _ _ _

def twistAndOrient (x : Row n) (t : Character) (b : Bool) : Row n :=
  fun i ↦ tensor (if b then reflect (x i) else x i) t

theorem not_separated (c t : Character) (b : Bool) :
    ¬ separated (twistAndOrient (n:=n) (balanced c) t b) := by
  rintro ⟨i,j,h⟩
  have he (x : Character) : (tensor x t).first = x.first+t.first := (tensor_indices _ _).1
  cases b
  · simp only [twistAndOrient,Bool.false_eq_true,if_false,he,Complex.add_re] at h
    linarith [width c i j]
  simp only [twistAndOrient,if_true,he,Complex.add_re] at h
  linarith [width_reflect c i j]

theorem honest {p : Spectra} {c t : Character} {b : Bool}
    (h : separated (twistAndOrient (decode n p c) t b)) :
    Realizes p c (decode n p c) := by
  by_cases he : Possible n p c
  · exact computed he
  rw [decode,dif_neg he] at h
  exact (not_separated _ _ _ h).elim

end BUFM.ArchCharacter
end

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 720000
set_option maxRecDepth 3500
noncomputable section
open scoped Classical ComplexConjugate
namespace BUFM.ArchCharacter
open BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.LocalType.Logarithm
open Finset
variable {n : ℕ}
open BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.LocalType
open BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

theorem weight_gap (hn : 1 < n) {a : Fin n → ℤ} (ha : Antitone a)
    {x : Row n} (h : ∃ e : Equiv.Perm (Fin n), ∀ i,
      (x (e i)).first = Highest.infinitesimal a i) : separated x := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,hn⟩
  obtain ⟨e,he⟩ := h
  have h1 : Highest.ht a j + 1 ≤ Highest.ht a i :=
    Highest.decreasing ha (show i < j from Nat.zero_lt_succ _)
  have h2 : (Highest.ht a j : ℝ) + 1 ≤ (Highest.ht a i : ℝ) := by exact_mod_cast h1
  refine ⟨e j.rev,e i.rev,?_⟩
  rw [he,he,Highest.dual_shift,Highest.dual_shift,Complex.sub_re,Complex.sub_re,
    Complex.intCast_re, Complex.intCast_re]
  linarith

theorem weight_calibration (hn : 1 < n) {a : Fin n → ℤ} (ha : Antitone a)
    {p : Spectra} {c t : Character} {b : Bool}
    (h : ∃ e : Equiv.Perm (Fin n), ∀ i,
      (twistAndOrient (decode n p c) t b (e i)).first = Highest.infinitesimal a i) :
    Realizes p c (decode n p c) :=
  honest (weight_gap hn ha h)



end BUFM.ArchCharacter
end


end


-- ACPaired
section


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 720000
set_option maxRecDepth 3500
noncomputable section
open scoped Classical ComplexConjugate
namespace BUFM.ArchCharacter
open BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.LocalType.Logarithm
open Finset
variable {n : ℕ}
open BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.LocalType
open Polynomial

theorem enumerate_roots (m : Multiset ℂ) (h : m.card = n) : ∃ a : Fin n → ℂ, spectrum a = m := by
  have he : m.toList.length = n := by simpa using h
  rw [←he]
  exact ⟨m.toList.get,by rw [spectrum,Fin.univ_val_map,List.ofFn_get,Multiset.coe_toList]⟩

theorem enumerate_monic (p : Polynomial ℂ) (hm : p.Monic) (hd : p.natDegree = n) :
    ∃ a : Fin n → ℂ, spectrum a = p.roots ∧ spectralPolynomial a = p := by
  have hh := Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits p)
  obtain ⟨a,ha⟩ := enumerate_roots p.roots (hh.trans hd)
  refine ⟨a,ha,?_⟩
  have hp := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm hh
  rw [←ha,spectrum,Multiset.map_map] at hp
  exact hp

theorem negative_conjugate (a : Fin n → ℂ) (z : ℂ) :
    (spectralPolynomial (fun i ↦ -conj (a i))).eval (-conj z) =
      (-1:ℂ)^n * conj ((spectralPolynomial a).eval z) := by
  simp only [spectralPolynomial,eval_prod,eval_sub,eval_C,eval_X,map_prod,map_sub]
  rw [show (-1:ℂ)^n = ∏ _ : Fin n, (-1:ℂ) by simp,←prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  ring

theorem unitary_central {c : Character} (h : ∀ z, ‖c.χ z‖ = 1) :
    c.second = -conj c.first := by
  have ht := unitary_shift h
  obtain ⟨m,hm⟩ := c.difference
  have hi := congrArg Complex.im hm
  simp only [Complex.sub_im,Complex.intCast_im] at hi
  apply Complex.ext <;> simp only [Complex.neg_re,Complex.conj_re,Complex.neg_im,
      Complex.conj_im,neg_neg] <;> linarith

end BUFM.ArchCharacter
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 720000
set_option maxRecDepth 3500
noncomputable section
open scoped Classical ComplexConjugate
namespace BUFM.ArchCharacter
open BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.LocalType.Logarithm
open Finset
variable {n : ℕ}
open BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.LocalType
structure UnitaryData (n : ℕ) (p : Spectra) (c : Character) : Prop where
  central : c.second = -conj c.first
  regularDegree : p.left.Monic ∧ p.left.natDegree = n
  trace : p.left.roots.sum = 0
  relation : ∀ z : ℂ, p.right.eval (-conj z) = (-1 : ℂ)^n * conj (p.left.eval z)

structure OrderedData (p : Spectra) (c : Character) (a : Fin n → ℂ) : Prop where
  central : c.second = -conj c.first
  sum : (∑ i, a i) = c.first
  left : spectralPolynomial (centered c.first a) = p.left
  right : spectralPolynomial (centered c.second (fun i ↦ -conj (a i))) = p.right

variable {p : Spectra} {c : Character}

theorem UnitaryData.ordered (h : UnitaryData n p c) (hn : 0 < n) :
    ∃ a : Fin n → ℂ, OrderedData p c a := by
  obtain ⟨b,hb,hp⟩ := enumerate_monic p.left h.regularDegree.1 h.regularDegree.2
  let a : Fin n → ℂ := fun i ↦ b i + c.first/n
  have h₁ : centered c.first a = b := by funext i; simp [centered,a]
  have h₂ : centered c.second (fun i ↦ -conj (a i)) = fun i ↦ -conj (b i) := by
    funext i
    rw [centered,h.central]
    simp only [a,map_add,map_div₀,map_natCast]
    ring
  refine ⟨a,h.central,?_,h₁ ▸ ?_,?_⟩
  · have hs : ∑ i, b i = 0 := by rw [sum_eq_multiset_sum,← spectrum,hb,h.trace]
    have hne : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [a,sum_add_distrib,hs,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,zero_add]
    field_simp
  · exact hp
  · rw [h₂]
    apply Polynomial.funext
    intro t
    obtain ⟨z,rfl⟩ : ∃ z, t = -conj z := ⟨-conj t,by simp⟩
    rw [negative_conjugate,h.relation,hp]

end BUFM.ArchCharacter
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 720000
set_option maxRecDepth 3500
noncomputable section
open scoped Classical ComplexConjugate
namespace BUFM.ArchCharacter
open BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.LocalType.Logarithm
open Finset
variable {n : ℕ}
open BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.LocalType
variable {p : Spectra} {c : Character} {a : Fin n → ℂ}

def Match (a : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) :=
  ∀ i, InStrip (a i) (-conj (a (σ i)))

theorem OrderedData.realize (h : OrderedData p c a) {σ : Equiv.Perm (Fin n)} (hm : Match a σ) :
    ∃ x : Row n, Realizes p c x ∧ (∀ i, (x i).first = a i) ∧
      (∀ i, (x i).second = -conj (a (σ i))) := by
  let x : Row n := fun i ↦ parameter (a i) (-conj (a (σ i))) (hm i).1
  have he : ∀ i, (x i).first = a i := fun i ↦ (indices _ _ _).1
  have hf : ∀ i, (x i).second = -conj (a (σ i)) := fun i ↦ (indices _ _ _).2
  refine ⟨x,⟨?_,?_,?_,?_⟩,he,hf⟩
  · intro i
    rw [he,hf]
    exact hm i
  · apply determinant_of_sums
    simp only [he,hf,sum_neg_distrib,←map_sum,Equiv.sum_comp σ a,h.sum,h.central,and_self]
  · simp only [he]
    exact h.left
  · rw [←h.right]
    simp only [hf,spectralPolynomial,centered]
    exact Equiv.prod_comp σ (fun i ↦ Polynomial.X - Polynomial.C (-conj (a i)-c.second/n))

theorem OrderedData.possible (h : OrderedData p c a) {σ : Equiv.Perm (Fin n)} (hm : Match a σ) :
    Possible n p c := by
  obtain ⟨x,hx,-,-⟩ := h.realize hm
  exact ⟨x,hx⟩

def HalfIntegral (a : ℂ) : Prop := ∃ k : ℤ, 2*a.re = (k:ℝ)

theorem half_match (ha : ∀ i, HalfIntegral (a i)) : Match a 1 := by
  intro i
  change InStrip (a i) (-conj (a i))
  obtain ⟨k,hk⟩ := ha i
  refine ⟨⟨k,?_⟩,?_,?_⟩
  · apply Complex.ext <;> simp <;> linarith
  · simp
  · simp

theorem UnitaryData.integral (h : UnitaryData n p c) (hn : 0 < n)
    (hi : ∀ z ∈ p.left.roots, HalfIntegral (z+c.first/n)) : Possible n p c := by
  obtain ⟨a,ha⟩ := h.ordered hn
  apply ha.possible
  apply half_match
  intro i
  have hm : (a i-c.first/n) ∈ p.left.roots := by
    rw [← ha.left,spectralPolynomial_roots,spectrum,Multiset.mem_map]
    exact ⟨i,mem_univ _,rfl⟩
  simpa only [sub_add_cancel] using hi _ hm

end BUFM.ArchCharacter
end


end


-- ACIntegralLabels
section


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 720000
set_option maxRecDepth 3500
noncomputable section
open scoped Classical ComplexConjugate
namespace BUFM.ArchCharacter
open BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.LocalType.Logarithm
open Finset
variable {n : ℕ}
open BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.LocalType
def rootLabels (n : ℕ) (p : Polynomial ℂ) (u v : ℂ) :=
  p.roots.map fun z ↦ z + u/n + v

theorem labels_eq {p : Polynomial ℂ} {u v : ℂ} {a : Fin n → ℂ}
    (hp : spectralPolynomial (centered u a) = p) :
    rootLabels n p u v = spectrum (fun i ↦ a i + v) := by
  simp [rootLabels,←hp,spectralPolynomial_roots,spectrum,centered,Function.comp_def]

theorem permute_spectrum {a b : Fin n → ℂ} (e : Equiv.Perm (Fin n)) (he : ∀ i, b (e i) = a i) :
    spectrum a = spectrum b := by
  rw [spectrum,spectrum]
  suffices h : (univ : Finset (Fin n)).val.map e = univ.val by
    conv_rhs => rw [← h, Multiset.map_map]
    simp only [Function.comp_def,he]
  change (univ.map e.toEmbedding).val = _
  simp

theorem permuted {a b : Fin n → ℂ} (h : spectrum a = spectrum b) :
    ∃ e : Equiv.Perm (Fin n), ∀ i, b (e i) = a i := by
  have ht (z) : Fintype.card {i // a i = z} = Fintype.card {i // b i = z} := by
    have he := sum_eq h (fun v ↦ marks (v=z))
    apply Nat.cast_injective (R:=ℤ)
    simp [Fintype.card_subtype,marks] at he ⊢
    exact he
  let e := fun z ↦ Fintype.equivOfCardEq (ht z)
  exact ⟨Equiv.ofFiberEquiv e,Equiv.ofFiberEquiv_map e⟩

end BUFM.ArchCharacter
end


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 720000
set_option maxRecDepth 3500
noncomputable section
open scoped Classical ComplexConjugate
namespace BUFM.ArchCharacter
open BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.LocalType.Logarithm
open Finset
variable {n : ℕ}
open BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.LocalType
variable {p : Spectra} {c t : Character}

def BiIntegral (n : ℕ) (p : Spectra) (c t : Character) :=
  ∀ x ∈ rootLabels n p.left c.first t.first, ∀ y ∈ rootLabels n p.right c.second t.second, Congr x y

theorem UnitaryData.algebraic (hu : UnitaryData n p c) (hn : 0 < n)
    (hi : BiIntegral n p c t) : Possible n p c := by
  obtain ⟨a,ha⟩ := hu.ordered hn
  apply ha.possible (σ:=1)
  unfold BiIntegral at hi
  rw [labels_eq ha.left,labels_eq ha.right] at hi
  intro i
  change InStrip (a i) (-conj (a i))
  refine ⟨?_,by simp,by simp⟩
  have h := hi (a i+t.first) (Multiset.mem_map.mpr ⟨i,mem_univ _,rfl⟩)
    (-conj (a i)+t.second) (Multiset.mem_map.mpr ⟨i,mem_univ _,rfl⟩)
  obtain ⟨m,hm⟩ := h
  obtain ⟨r,hr⟩ := t.difference
  refine ⟨m-r,?_⟩
  rw [Int.cast_sub, ←hm,←hr]
  ring

open BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

theorem highest_congr (a b : Fin n → ℤ) (i j : Fin n) :
    Congr (Highest.infinitesimal a i) (Highest.infinitesimal b j) := by
  have he (x : Fin n → ℤ) (k : Fin n) :
      Highest.infinitesimal x k = ((n:ℂ)-1)/2 - Highest.ht x k.rev := by
    simpa only [Fin.rev_rev] using Highest.dual_shift x k.rev
  rw [he,he]
  refine ⟨Highest.ht b j.rev - Highest.ht a i.rev,?_⟩
  push_cast
  ring

theorem highest_integral {a b : Fin n → ℤ}
    (hl : rootLabels n p.left c.first t.first = spectrum (Highest.infinitesimal a))
    (hr : rootLabels n p.right c.second t.second = spectrum (Highest.infinitesimal b)) :
    BiIntegral n p c t := by
  rw [BiIntegral,hl,hr]
  intro x hx y hy
  obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hx
  obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hy
  exact highest_congr a b i j

end BUFM.ArchCharacter
end


end


-- ACSingle
section


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 720000
set_option maxRecDepth 3500
noncomputable section
open scoped Classical ComplexConjugate
namespace BUFM.ArchCharacter
open BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.LocalType.Logarithm
open Finset
variable {n : ℕ}
open BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.LocalType
theorem decode_one (p : Spectra) (c : Character) (i : Fin 1) :
    decode 1 p c i = c := by
  apply character_eq
  intro w
  have he := decode_det (n:=1) (by decide) p c w
  rw [Fin.prod_univ_one] at he
  rw [Subsingleton.elim i 0]
  exact he.symm

theorem UnitaryData.possible_one {p : Spectra} {c : Character}
    (h : UnitaryData 1 p c) : Possible 1 p c := by
  obtain ⟨a,ha⟩ := h.ordered (by decide)
  apply ha.possible (σ:=1)
  intro i
  have hs := ha.sum
  rw [Fin.sum_univ_one] at hs
  change InStrip (a i) (-conj (a i))
  refine ⟨?_,by simp,by simp⟩
  rw [Subsingleton.elim i 0,hs,← h.central]
  exact c.difference



end BUFM.ArchCharacter
end


end
