import CoreBatch00337
import Mathlib.Algebra.Polynomial.Roots
import CoreBatch00334
import BUFM.TameNoSplit
import BUFM.FinitePontryagin
import Mathlib.LinearAlgebra.TensorProduct.Pi
import CoreBatch00258
import CoreBatch00288
import CoreBatch00127


-- Positive.EveryPowerOfAnArbitraryDirectSumOfJordanBlocks
section



/-! # A split minor for every truncated collection of Jordan chains -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.JordanLabel
open Matrix Module Cyclic
universe u v w z
set_option maxHeartbeats 3300000
variable {k : Type u} [Field k] {I : Type v} [Fintype I] [DecidableEq I]
    {A : Type w} [CommRing A] {p h a r n : ℕ}
theorem shift_power (A : Type w) [CommRing A] (n a : ℕ) (i j : Fin n) :
    (Cyclic.shift A n ^ a) i j = if i.val = j.val + a then 1 else 0 := by
  induction a generalizing i with
  | zero => simp [Matrix.one_apply,Fin.ext_iff]
  | succ a ih =>
    rw [pow_succ',Matrix.mul_apply]
    by_cases h : j.val + a < n
    · let z : Fin n := ⟨j.val + a,h⟩
      rw [Finset.sum_eq_single z]
      · rw [ih,if_pos (show z.val = j.val+a from rfl),mul_one]
        simp [Cyclic.shift,z,Nat.add_assoc]
      · intro l _ hl
        rw [ih,if_neg (show l.val ≠ j.val+a from fun he ↦ hl (Fin.ext he)),mul_zero]
      · simp
    · rw [if_neg (show i.val ≠ j.val + (a+1) by omega)]
      exact Finset.sum_eq_zero fun l _ ↦ by
        rw [ih,if_neg (show l.val ≠ j.val + a by omega),mul_zero]

abbrev Row (d : I → ℕ) := Σ i, Fin (d i)

def blocks (A : Type w) [CommRing A] (d : I → ℕ) : Matrix (Row d) (Row d) A :=
  Matrix.blockDiagonal' (fun i ↦ Cyclic.shift A (d i))

theorem blocks_power_same (A : Type w) [CommRing A] (d : I → ℕ)
    (a : ℕ) (i : I) (s t : Fin (d i)) :
    (blocks A d ^ a) ⟨i,s⟩ ⟨i,t⟩ = if s.val = t.val + a then 1 else 0 := by
  rw [blocks,← blockDiagonal'_pow]
  simp [blockDiagonal'_apply,shift_power]

theorem blocks_power_other (A : Type w) [CommRing A] (d : I → ℕ)
    (a : ℕ) {i j : I} (hij : i ≠ j) (s : Fin (d i)) (t : Fin (d j)) :
    (blocks A d ^ a) ⟨i,s⟩ ⟨j,t⟩ = 0 := by
  rw [blocks,← blockDiagonal'_pow,blockDiagonal'_apply_ne _ _ _ hij]
end BUFM.TameGeometry.JordanLabel
end

set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.JordanLabel
open Matrix Module Cyclic
universe u v w z
set_option maxHeartbeats 3300000
variable {k : Type u} [Field k] {I : Type v} [Fintype I] [DecidableEq I]
    {A : Type w} [CommRing A] {p h a r n : ℕ}
omit [DecidableEq I] in
theorem rank_of_columns {J : Type w} [Fintype J] [DecidableEq J]
    (M : Matrix I I k) (f g : J → I) (he : M.submatrix f g = 1)
    (hb : ∀ i, M.col i = 0 ∨ ∃ j, M.col (g j) = M.col i) :
    M.rank = Fintype.card J := by
  have hi : LinearIndependent k (M.col ∘ g) := by
    change LinearIndependent k (M.submatrix id g).col
    rw [← Matrix.mulVec_injective_iff]
    intro u v h
    have ht : M.submatrix f g *ᵥ u = M.submatrix f g *ᵥ v :=
      funext fun j ↦ congrFun h (f j)
    simpa only [he,Matrix.one_mulVec] using ht
  have hs : Submodule.span k (Set.range M.col) =
      Submodule.span k (Set.range (M.col ∘ g)) := by
    apply le_antisymm _ (Submodule.span_mono (Set.range_comp_subset_range _ _))
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rcases hb i with h | h
    · rw [h]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span h
  rw [Matrix.rank_eq_finrank_span_cols,hs,finrank_span_eq_card hi]

variable (d : I → ℕ) (a : ℕ)

def startRow : Row (fun i ↦ d i - a) → Row d :=
  fun ⟨i,j⟩ ↦ ⟨i,⟨j.val,lt_of_lt_of_le j.isLt (Nat.sub_le _ _)⟩⟩

def endRow : Row (fun i ↦ d i - a) → Row d :=
  fun ⟨i,j⟩ ↦ ⟨i,⟨j.val + a,by have := j.isLt; dsimp at this; omega⟩⟩

theorem blocks_minor (k : Type u) [Field k] :
    (blocks k d ^ a).submatrix (endRow d a) (startRow d a) = 1 := by
  ext ⟨i,x⟩ ⟨j,y⟩
  by_cases h : i = j
  · subst j
    simp [Matrix.one_apply,endRow,startRow,blocks_power_same,Fin.ext_iff]
  · rw [submatrix_apply,Matrix.one_apply,if_neg (fun e ↦ h (congrArg Sigma.fst e))]
    exact blocks_power_other k d a h _ _
end BUFM.TameGeometry.JordanLabel
end

set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.JordanLabel
open Matrix Module Cyclic
universe u v w z
set_option maxHeartbeats 3300000
variable {k : Type u} [Field k] {I : Type v} [Fintype I] [DecidableEq I]
    {A : Type w} [CommRing A] {p h a r n : ℕ}
theorem blocks_rank (k : Type u) [Field k] (d : I → ℕ) (a : ℕ) :
    (blocks k d ^ a).rank = ∑ i, (d i - a) := by
  have hh : Fintype.card (Row fun i ↦ d i - a) = ∑ i, (d i - a) := by
    simp [Row,Fintype.card_sigma]
  rw [← hh]
  apply rank_of_columns _ _ _ (blocks_minor d a k)
  rintro ⟨i,j⟩
  by_cases h : j.val < d i - a
  · exact Or.inr ⟨⟨i,⟨j.val,h⟩⟩,rfl⟩
  left
  funext ⟨l,s⟩
  by_cases he : l = i
  · subst l
    change (blocks k d ^ a) ⟨i,s⟩ ⟨i,j⟩ = 0
    rw [blocks_power_same,if_neg (by omega)]
  exact blocks_power_other k d a he s j

theorem blocks_nilpotent (A : Type w) [CommRing A] (d : I → ℕ) (a : ℕ) (hs : ∀ i, d i ≤ a) :
    blocks A d ^ a = 0 := by
  ext ⟨i,s⟩ ⟨j,t⟩
  by_cases h : i = j
  · subst j
    rw [blocks_power_same,if_neg (by have := hs i; omega)]
    rfl
  exact blocks_power_other A d a h s t
end BUFM.TameGeometry.JordanLabel

end
end


-- Positive.SeparatingTheSurvivingJordanBlocksByFrobeniusPowers
section



/-! # A Vandermonde test at a commuting block scalar matrix -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.JordanLabel
open Matrix Module Cyclic
universe u v w z
set_option maxHeartbeats 3300000
variable {k : Type u} [Field k] {I : Type v} [Fintype I] [DecidableEq I]
    {A : Type w} [CommRing A] {p h a r n : ℕ}
open Polynomial in
omit [DecidableEq I] in
theorem coefficients_on_distinct_values (b : Fin r → k) (x : I → k) (hx : Function.Injective x)
    (hr : r ≤ Fintype.card I) (hs : ∀ i, ∑ j : Fin r, b j * x i ^ j.val = 0) :
    ∀ j, b j = 0 := by
  intro j
  let P := ∑ l : Fin r, C (b l) * X ^ l.val
  have hd : P.natDegree ≤ r-1 := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have he : ∀ i, eval (x i) P = 0 := fun i ↦ by
    simpa only [P,eval_finset_sum,eval_mul,eval_C,eval_pow,eval_X] using hs i
  have ht := eq_zero_of_natDegree_lt_card_of_eval_eq_zero P hx he (by have := j.isLt; omega)
  have hw := congrArg (fun Q : k[X] ↦ Q.coeff j.val) ht
  dsimp only [P] at hw
  simp only [finset_sum_coeff,coeff_C_mul_X_pow,Fin.val_inj,coeff_zero] at hw
  simpa using hw

theorem rank_drop (k : Type u) [Field k] (d : I → ℕ) (a : ℕ) :
    (blocks k d ^ a).rank - (blocks k d ^ (a+1)).rank = Fintype.card {i // a < d i} := by
  have he : (∑ i, (d i - (a+1))) + (∑ i, if a < d i then 1 else 0) = ∑ i, (d i - a) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split <;> omega
  rw [blocks_rank,blocks_rank,← he,Nat.add_sub_cancel_left,Fintype.card_subtype,
    Finset.sum_boole,Nat.cast_id]
end BUFM.TameGeometry.JordanLabel
end

set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.JordanLabel
open Matrix Module Cyclic
universe u v w z
set_option maxHeartbeats 3300000
variable {k : Type u} [Field k] {I : Type v} [Fintype I] [DecidableEq I]
    {A : Type w} [CommRing A] {p h a r n : ℕ}
def blockScalars (d : I → ℕ) (x : I → k) : Matrix (Row d) (Row d) k :=
  Matrix.diagonal fun t ↦ x t.1

theorem scalar_commutes (d : I → ℕ) (x : I → k) :
    Commute (blockScalars d x) (blocks k d) := by
  show blockScalars d x * blocks k d = blocks k d * blockScalars d x
  ext ⟨i,s⟩ ⟨j,t⟩
  rw [blockScalars,diagonal_mul,mul_diagonal]
  by_cases e : i = j
  · subst j
    exact mul_comm _ _
  have hz := blocks_power_other k d 1 e s t
  rw [pow_one] at hz
  rw [hz,zero_mul,mul_zero]

theorem scalar_unit (d : I → ℕ) {x : I → k} (h : ∀ i, x i ≠ 0) :
    IsUnit (blockScalars d x) := by
  rw [blockScalars,Matrix.isUnit_iff_isUnit_det,det_diagonal,isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ h i.1

omit [DecidableEq I] in
theorem distinct_nonzero (k : Type u) [Field k] [Infinite k] (I : Type v) [Fintype I] :
    ∃ x : I → k, Function.Injective x ∧ ∀ i, x i ≠ 0 := by
  let e := Fintype.equivFin I
  let f := Infinite.natEmbedding k
  refine ⟨fun i ↦ f ((e i).val + 1) - f 0, ?_, ?_⟩
  · intro i j hij
    exact e.injective (Fin.ext (Nat.succ.inj (f.injective (sub_left_inj.mp hij))))
  · intro i hi
    exact Nat.succ_ne_zero _ (f.injective (sub_eq_zero.mp hi))
end BUFM.TameGeometry.JordanLabel
end

set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.JordanLabel
open Matrix Module Cyclic
universe u v w z
set_option maxHeartbeats 3300000
variable {k : Type u} [Field k] {I : Type v} [Fintype I] [DecidableEq I]
    {A : Type w} [CommRing A] {p h a r n : ℕ}
theorem blocks_detect [Fact p.Prime] [CharP k p] (d : I → ℕ) {x : I → k}
    (hx : Function.Injective x) (h : ℕ) :
    Detects (p^h) (blockScalars d x) (blocks k d) := by
  intro a
  rw [rank_drop,Fintype.linearIndependent_iff]
  intro b hb
  let y : {i // a < d i} → k := fun i ↦ x i.val ^ (p^h)
  have hy : Function.Injective y := by
    intro i j hxy
    exact Subtype.ext (hx ((iterateFrobenius k p h).injective hxy))
  apply coefficients_on_distinct_values b y hy le_rfl
  intro i
  let s : Row d := ⟨i.val,⟨a,i.property⟩⟩
  let t : Row d := ⟨i.val,⟨0,Nat.zero_lt_of_lt i.property⟩⟩
  have hw := congrArg (fun M : Matrix (Row d) (Row d) k ↦ M s t) hb
  dsimp only at hw
  rw [Matrix.sum_apply] at hw
  simpa only [Matrix.smul_apply,smul_eq_mul,blockScalars,diagonal_pow,diagonal_mul,
      Pi.pow_apply,s,t,blocks_power_same,Nat.zero_add,if_true,mul_one,zero_apply,y] using hw
end BUFM.TameGeometry.JordanLabel

end
end


-- Positive.AFullJordanBasisFromTheLastVectorsOfTheChains
section



/-! # Lifting the last vectors and generating the space by iterates -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.JordanLabel
open Module LinearMap Submodule
universe u v w z
set_option maxHeartbeats 2900000
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
    {N : Module.End k V} {a b n : ℕ} {s : Set V}
variable {I : Type w} [Fintype I] {d : I → ℕ} {y x : I → V}
def chain (N : Module.End k V) (d : I → ℕ) (x : I → V) : Row d → V :=
  fun t ↦ (N ^ t.2.val) (x t.1)

omit [Fintype I] in
theorem Tails.lift (H : Tails N d y n) :
    ∃ x : I → V, (∀ i, (N ^ (d i - 1)) (x i) = y i) ∧
      ∀ i, (N ^ d i) (x i) = 0 := by
  have ht (i) : y i ∈ lastVectors N (d i - 1) :=
    (H.at_level i _).mp (by have := H.pos i; omega)
  choose x hx using fun i ↦ (ht i).1
  refine ⟨x,hx,fun i ↦ ?_⟩
  rw [← Nat.sub_add_cancel (H.pos i)]
  rw [pow_succ',Module.End.mul_apply,hx]
  exact mem_ker.mp (ht i).2

omit [Fintype I] in
theorem Tails.level_le (H : Tails N d y n) (hx : ∀ i, (N ^ (d i - 1)) (x i) = y i)
    (a : ℕ) :
    lastVectors N a ≤ (span k (Set.range (chain N d x))).map (N ^ a) := by
  rw [← H.generates]
  apply span_le.mpr
  rintro _ ⟨⟨i,hi⟩,rfl⟩
  let t : Row d := ⟨i,⟨d i - 1 - a,by omega⟩⟩
  refine ⟨chain N d x t,subset_span (Set.mem_range_self _),?_⟩
  change (N ^ a) ((N ^ (d i - 1 - a)) (x i)) = y i
  rw [← Module.End.mul_apply,← pow_add,show a + (d i - 1 - a) = d i - 1 by omega,hx]

omit [Fintype I] in
theorem Tails.span_chain (H : Tails N d y n) (hn : N ^ n = 0)
    (hx : ∀ i, (N ^ (d i - 1)) (x i) = y i) :
    ⊤ ≤ span k (Set.range (chain N d x)) := by
  let W := span k (Set.range (chain N d x))
  have hk (a) : ∀ z, (N ^ a) z = 0 → z ∈ W := by
    induction a with
    | zero =>
      intro z hz
      rw [pow_zero,Module.End.one_apply] at hz
      exact hz ▸ W.zero_mem
    | succ a ih =>
      intro z hz
      rw [pow_succ',Module.End.mul_apply] at hz
      have hu : (N ^ a) z ∈ lastVectors N a := ⟨⟨z,rfl⟩,mem_ker.mpr hz⟩
      obtain ⟨v,hv,he⟩ := H.level_le hx a hu
      have ht := ih (z-v) (by rw [map_sub,he,sub_self])
      exact (sub_add_cancel z v) ▸ W.add_mem ht hv
  exact fun z _ ↦ hk n z (by rw [hn,zero_apply])
end BUFM.TameGeometry.JordanLabel
end

set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.JordanLabel
open Module LinearMap Submodule
universe u v w z
set_option maxHeartbeats 2900000
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
    {N : Module.End k V} {a b n : ℕ} {s : Set V}
variable {I : Type w} [Fintype I] {d : I → ℕ} {y x : I → V}
theorem Tails.chain_basis [FiniteDimensional k V] (H : Tails N d y n) (hn : N ^ n = 0) :
    ∃ (x : I → V) (b : Basis (Row d) k V),
      (∀ i, (N ^ d i) (x i) = 0) ∧ (b : Row d → V) = chain N d x := by
  obtain ⟨x,hx,h₀⟩ := H.lift
  have hc : Fintype.card (Row d) = finrank k V := by
    simp only [Row,Fintype.card_sigma,Fintype.card_fin,H.total_dimension hn]
  have hs := H.span_chain hn hx
  exact ⟨x,basisOfTopLeSpanOfCardEqFinrank _ hs hc,h₀,
    coe_basisOfTopLeSpanOfCardEqFinrank _ hs hc⟩

theorem Tails.partition [FiniteDimensional k V] (H : Tails N d y n) (hn : N ^ n = 0)
    (m : ℕ) (hm : finrank k V = m) :
    ∃ D : Nat.Partition m, D.parts = Finset.univ.val.map d ∧
      ∀ a : ℕ, finrank k (range (N ^ a)) = jordanRank D a := by
  have hpos : ∀ {i}, i ∈ (Finset.univ.val.map d) → 0 < i := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hi
    exact H.pos j
  have hsum : (Finset.univ.val.map d).sum = m :=
    (Finset.sum_eq_multiset_sum _ _).symm.trans ((H.total_dimension hn).trans hm)
  refine ⟨⟨_,hpos,hsum⟩,rfl,fun a ↦ ?_⟩
  rw [H.truncated_dimension hn,Finset.sum_eq_multiset_sum]
  simp only [jordanRank,Multiset.map_map,Function.comp_def]
end BUFM.TameGeometry.JordanLabel

end
end


-- Positive.DetectingEveryJordanPartitionByTheRankDropsAtOnePair
section


/-! # A detecting pair of matrices for each partition on any given index set -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.JordanLabel
open Matrix Module Cyclic
universe u v w z
set_option maxHeartbeats 3300000
variable {k : Type u} [Field k] {I : Type v} [Fintype I] [DecidableEq I]
    {A : Type w} [CommRing A] {p h a r n : ℕ}
theorem detects_reindex {J : Type w} [DecidableEq J] [Fintype J] (e : I ≃ J)
    {N X : Matrix I I k} {Q : ℕ} (hd : Detects Q X N) :
    Detects Q (Matrix.reindexAlgEquiv k k e X) (Matrix.reindexAlgEquiv k k e N) := by
  intro a
  let E := Matrix.reindexAlgEquiv k k e
  have hr (b : ℕ) : (E N ^ b).rank = (N ^ b).rank := by
    rw [← map_pow]
    exact Matrix.rank_reindex e e _
  change LinearIndependent k
    (fun i : Fin ((E N ^ a).rank - (E N ^ (a+1)).rank) ↦ (E X ^ Q)^i.val * E N ^ a)
  rw [hr,hr]
  have H := (hd a).map' E.toLinearMap (LinearMap.ker_eq_bot.mpr E.injective)
  change LinearIndependent k (fun i : Fin ((N ^ a).rank - (N ^ (a+1)).rank) ↦
    E ((X ^ Q)^i.val * N ^ a)) at H
  simp only [map_mul,map_pow] at H
  exact H

abbrev sizes (D : Nat.Partition n) := D.parts.toList.get

theorem sum_sizes (D : Nat.Partition n) (f : ℕ → ℕ) :
    ∑ i, f (sizes D i) = (D.parts.map f).sum := by
  conv_rhs => rw [← D.parts.coe_toList,Multiset.map_coe,Multiset.sum_coe,
    ← List.ofFn_get D.parts.toList,List.map_ofFn,List.sum_ofFn]
  rfl

theorem card_rows (D : Nat.Partition n) : Fintype.card (Row (sizes D)) = n := by
  simp only [Row,Fintype.card_sigma,Fintype.card_fin]
  simpa only [id_eq,Multiset.map_id',D.parts_sum] using sum_sizes D id
end BUFM.TameGeometry.JordanLabel
end

set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.JordanLabel
open Matrix Module Cyclic
universe u v w z
set_option maxHeartbeats 3300000
variable {k : Type u} [Field k] {I : Type v} [Fintype I] [DecidableEq I]
    {A : Type w} [CommRing A] {p h a r n : ℕ}
theorem detecting_matrices (k : Type u) [Field k] [Infinite k] [Fact p.Prime] [CharP k p]
    (D : Nat.Partition (Fintype.card I)) (h : ℕ) :
    ∃ X N : Matrix I I k, IsUnit X ∧ Commute X N ∧ N ^ Fintype.card I = 0 ∧
      Detects (p^h) X N ∧ ∀ a, (N ^ a).rank = jordanRank D a := by
  let d := sizes D
  let e : Row d ≃ I := Fintype.equivOfCardEq (card_rows D)
  let E := Matrix.reindexAlgEquiv k k e
  obtain ⟨x,hx,h₀⟩ := distinct_nonzero k (Fin D.parts.toList.length)
  refine ⟨E (blockScalars d x),E (blocks k d),(scalar_unit d h₀).map E,
    (scalar_commutes d x).map E,?_,detects_reindex e (blocks_detect (p := p) d hx h),?_⟩
  · have hle (i) : d i ≤ Fintype.card I := by
      have inj : Function.Injective (fun s : Fin (d i) ↦ (⟨i,s⟩ : Row d)) := by
        intro s t hst
        simpa using hst
      simpa only [Fintype.card_fin,show Fintype.card (Row d) = Fintype.card I from card_rows D]
        using Fintype.card_le_of_injective _ inj
    rw [← map_pow,blocks_nilpotent k d _ hle,map_zero]
  · intro a
    rw [← map_pow]
    exact (Matrix.rank_reindex e e _).trans
      ((blocks_rank k d a).trans (sum_sizes D (fun b ↦ b-a)))
end BUFM.TameGeometry.JordanLabel

end
end


-- Positive.ConjugacyOfNilpotentEndomorphismsWithEqualPowerRanks
section


/-! # Matching the chain lengths and intertwining the operators -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.JordanLabel
open Module LinearMap Submodule
universe u v w z
set_option maxHeartbeats 2900000
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
    {N : Module.End k V} {a b n : ℕ} {s : Set V}
variable {I : Type w} [Fintype I] {d : I → ℕ} {y x : I → V}
theorem matching_sizes {J : Type z} [Fintype J] {c : J → ℕ}
    (he : Finset.univ.val.map d = Finset.univ.val.map c) :
    ∃ e : I ≃ J, ∀ i, c (e i) = d i := by
  have hc (a) : Fintype.card {i // d i = a} = Fintype.card {j // c j = a} := by
    have h := congrArg (Multiset.count a) he
    rw [Multiset.count_map,Multiset.count_map] at h
    simp only [Fintype.card_subtype,Finset.card,Finset.filter_val]
    simpa only [eq_comm] using h
  let e (a) := Fintype.equivOfCardEq (hc a)
  exact ⟨Equiv.ofFiberEquiv e,Equiv.ofFiberEquiv_map e⟩

omit [Fintype I] in
theorem Tails.rename {J : Type z} {c : J → ℕ} (H : Tails N d y n)
    (e : J ≃ I) (he : ∀ j, d (e j) = c j) : Tails N c (y ∘ e) n := by
  refine ⟨fun j ↦ (he j) ▸ H.pos (e j),fun j ↦ (he j) ▸ H.bound (e j),
    H.indep.comp e e.injective,fun j a ↦ ?_,fun a ↦ ?_⟩
  · rw [← he]
    exact H.at_level _ _
  rw [← H.generates]
  apply congrArg (span k)
  ext v
  constructor
  · rintro ⟨⟨j,hj⟩,rfl⟩
    exact ⟨⟨e j,by rw [he]; exact hj⟩,rfl⟩
  · rintro ⟨⟨i,hi⟩,rfl⟩
    refine ⟨⟨e.symm i,by rw [← he,e.apply_symm_apply]; exact hi⟩,?_⟩
    exact congrArg y (e.apply_symm_apply i)
end BUFM.TameGeometry.JordanLabel
end

set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.JordanLabel
open Module LinearMap Submodule
universe u v w z
set_option maxHeartbeats 2900000
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
    {N : Module.End k V} {a b n : ℕ} {s : Set V}
variable {I : Type w} [Fintype I] {d : I → ℕ} {y x : I → V}
theorem conjugate_chains [FiniteDimensional k V] {M : Module.End k V}
    {y' : I → V} (hn : N ^ n = 0) (hm : M ^ n = 0)
    (H : Tails N d y n) (H' : Tails M d y' n) :
    ∃ e : V ≃ₗ[k] V, e.toLinearMap.comp N = M.comp e.toLinearMap := by
  obtain ⟨x,b,hx,hb⟩ := H.chain_basis hn
  obtain ⟨x',b',hx',hb'⟩ := H'.chain_basis hm
  let e := b.equiv b' (Equiv.refl _)
  have he (t : Row d) : e (chain N d x t) = chain M d x' t := by
    rw [← hb,← hb']
    exact Basis.equiv_apply _ _ _ _
  refine ⟨e,b.ext ?_⟩
  rintro ⟨i,j⟩
  rw [LinearMap.comp_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,hb,he]
  change e (N ((N ^ j.val) (x i))) = M ((M ^ j.val) (x' i))
  rw [← Module.End.mul_apply,← Module.End.mul_apply,← pow_succ',← pow_succ']
  by_cases h : j.val + 1 < d i
  · exact he ⟨i,⟨_,h⟩⟩
  rw [show j.val + 1 = d i by omega,hx,hx',map_zero]

theorem conjugate_of_ranks [FiniteDimensional k V] {M : Module.End k V}
    (hn : N ^ n = 0) (hm : M ^ n = 0)
    (hr : ∀ a : ℕ, finrank k (range (N ^ a)) = finrank k (range (M ^ a))) :
    ∃ e : V ≃ₗ[k] V, e.toLinearMap.comp N = M.comp e.toLinearMap := by
  obtain ⟨I,_,d,y,H⟩ := exists_tails hn
  obtain ⟨J,_,c,z,H'⟩ := exists_tails hm
  obtain ⟨D,hD,h₁⟩ := H.partition hn _ rfl
  obtain ⟨C,hC,h₂⟩ := H'.partition hm _ rfl
  have he := ranks_determine (d := D) (e := C) (fun a ↦
    (h₁ a).symm.trans ((hr a).trans (h₂ a)))
  obtain ⟨e,he'⟩ := matching_sizes (hD.symm.trans (he ▸ hC))
  exact conjugate_chains hn hm H (H'.rename e he')
end BUFM.TameGeometry.JordanLabel

end
end


-- Positive.TheClassificationOfNilpotentMatricesOverAnyFieldByTheirPowerRanks
section


/-! # Existence and uniqueness of the partition over an arbitrary field -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.JordanLabel
open Module LinearMap Matrix
universe u v w
set_option maxHeartbeats 3000000
variable {k : Type u} [Field k] {ι : Type v} [Fintype ι] [DecidableEq ι]
    {N M : Matrix ι ι k} {n : ℕ}
theorem partition_of_nilpotent (hn : N ^ n = 0) :
    ∃ D : Nat.Partition (Fintype.card ι), ∀ a, (N ^ a).rank = jordanRank D a := by
  let E : Matrix ι ι k ≃ₐ[k] Module.End k (ι → k) := Matrix.toLinAlgEquiv'
  have hz : E N ^ n = 0 := by rw [← map_pow,hn,map_zero]
  obtain ⟨I,_,d,y,H⟩ := exists_tails hz
  obtain ⟨D,_,hD⟩ := H.partition hz (Fintype.card ι) (finrank_pi k)
  refine ⟨D,fun a ↦ ?_⟩
  have hw := hD a
  rw [← map_pow] at hw
  exact hw

theorem matrix_conjugate_of_ranks (hn : N ^ n = 0) (hm : M ^ n = 0)
    (hr : ∀ a : ℕ, (N ^ a).rank = (M ^ a).rank) :
    ∃ G : (Matrix ι ι k)ˣ, G.val * N * G.inv = M := by
  let E : Matrix ι ι k ≃ₐ[k] Module.End k (ι → k) := Matrix.toLinAlgEquiv'
  have hz : E N ^ n = 0 := by rw [← map_pow,hn,map_zero]
  have hz' : E M ^ n = 0 := by rw [← map_pow,hm,map_zero]
  have hh (a : ℕ) : finrank k (range (E N ^ a)) = finrank k (range (E M ^ a)) := by
    rw [← map_pow,← map_pow]
    exact hr a
  obtain ⟨e,he⟩ := conjugate_of_ranks hz hz' hh
  let G : (Matrix ι ι k)ˣ :=
    ⟨E.symm e.toLinearMap,E.symm e.symm.toLinearMap,
      by rw [← map_mul,show e.toLinearMap * e.symm.toLinearMap = 1 by
                apply LinearMap.ext; intro z; exact e.apply_symm_apply z,map_one],
      by rw [← map_mul,show e.symm.toLinearMap * e.toLinearMap = 1 by
                apply LinearMap.ext; intro z; exact e.symm_apply_apply z,map_one]⟩
  have hG : G.val * N = M * G.val := by
    apply E.injective
    change E (E.symm e.toLinearMap * N) = E (M * E.symm e.toLinearMap)
    rw [map_mul,map_mul,E.apply_symm_apply]
    exact he
  exact ⟨G,by rw [hG,mul_assoc,G.val_inv,mul_one]⟩
end BUFM.TameGeometry.JordanLabel

end
end


-- Positive.AllTheTameSpecialComponentsContainTheIdentityPair
section


/-! # The vertex of every special component in the tame matrix scheme -/

noncomputable section
namespace BUFM.TameGeometry.JordanLabel
open Matrix IsLocalRing Geometry Curves
universe u
set_option maxHeartbeats 1500000
variable {A R : Type u} [CommRing A] [CommRing R]
    {ι : Type u} [Fintype ι] [DecidableEq ι] {P : Ideal R} {a : A}
    {n p q h : ℕ}
open Polynomial in
theorem meets_vertex {k : Type u} [Field k] {d : ℕ} {W : Ideal (Polys ι k)}
    (hw : W ∈ (cone ι k d).minimalPrimes) :
    W ≤ vertex MvPolynomial.X := by
  haveI := hw.1.1
  let f := Ideal.Quotient.mk W
  let c := f.comp MvPolynomial.C
  obtain ⟨τ,h⟩ := homogeneous (g := f) (d := d)
    Ideal.Quotient.mk_surjective (by simpa only [f, Ideal.mk_ker] using hw)
  have e : (evalRingHom 0).comp (τ.comp f) = c.comp MvPolynomial.constantCoeff := by
    refine MvPolynomial.ringHom_ext (fun b ↦ ?_) (fun x ↦ ?_)
    · simp only [RingHom.comp_apply, MvPolynomial.constantCoeff_C, coe_evalRingHom]
      change eval 0 (τ (c b)) = c b
      rw [h.constants, eval_C]
    · simp only [RingHom.comp_apply, MvPolynomial.constantCoeff_X, map_zero, coe_evalRingHom]
      change eval 0 (τ ((f ∘ MvPolynomial.X) x)) = 0
      rw [h.generators, eval_mul, eval_X, mul_zero]
  let g := Ideal.Quotient.mk (vertex (MvPolynomial.X : Cells ι → Polys ι k))
  have e' : g = (g.comp MvPolynomial.C).comp MvPolynomial.constantCoeff := by
    refine MvPolynomial.ringHom_ext (fun b ↦ by simp) (fun i ↦ ?_)
    simp only [RingHom.comp_apply, MvPolynomial.constantCoeff_X, map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))
  intro x hx
  have hz : f x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
  have hc : MvPolynomial.constantCoeff x = 0 := by
    apply c.injective
    rw [← RingHom.comp_apply, ← e, RingHom.comp_apply,RingHom.comp_apply,hz]
    simp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change g x = 0
  rw [e', RingHom.comp_apply, hc, map_zero]

end BUFM.TameGeometry.JordanLabel

end


noncomputable section
namespace BUFM.TameGeometry.JordanLabel
open Matrix IsLocalRing Geometry Curves
universe u
set_option maxHeartbeats 1500000
variable {A R : Type u} [CommRing A] [CommRing R]
    {ι : Type u} [Fintype ι] [DecidableEq ι] {P : Ideal R} {a : A}
    {n p q h : ℕ}
theorem at_identity [Nonempty ι] [IsLocalRing A] [Fact p.Prime] [CharP (ResidueField A) p]
    (ha : maximalIdeal A = Ideal.span {a}) (hn : Fintype.card ι ≤ p ^ h)
    (hq : ∃ t : ℕ, q = 1 + p ^ h*t) {W : Ideal (Polys ι A)}
    (hw : W ∈ (closed ι a q).minimalPrimes) :
    W ≤ center (Cells ι) a := by
  let s := MvPolynomial.map (σ := Cells ι) (residue A)
  have hs : Function.Surjective s := MvPolynomial.map_surjective _ residue_surjective
  have hρ : RingHom.ker (residue A) = Ideal.span {a} := by
    rw [← ha]
    ext x
    exact residue_eq_zero_iff _
  have hk : RingHom.ker s ≤ closed ι a q := by
    unfold s
    rw [kernel _ hρ]
    exact le_sup_right
  have HE := maps_minimal hs hk hw
  unfold s at HE
  rw [reduction_equations ha, minimal_cone hn hq] at HE
  have hle : W.map s ≤ (center (Cells ι) a).map s := by
    unfold s
    rw [image_center _ hρ]
    exact meets_vertex HE
  have H := Ideal.map_le_iff_le_comap.mp hle
  have hm : RingHom.ker s ≤ center (Cells ι) a := by
    unfold s
    rw [kernel _ hρ]
    exact le_sup_right
  rwa [Ideal.comap_map_of_surjective' s hs, sup_eq_left.mpr hm] at H

end BUFM.TameGeometry.JordanLabel

end
end


-- Positive.FiniteDualOrder
section


/-! # The exact order of the rational circle dual -/
noncomputable section
namespace BUFM.CompactSupport.Segment
universe u v w
set_option maxHeartbeats 1200000

variable {X : Type u} [AddCommGroup X]

def evaluate (x : X) : (X →+ Circle) →+ Circle where
  toFun f := f x
  map_zero' := rfl
  map_add' _ _ := rfl

theorem detects : Function.Injective (evaluate (X := X)) := by
  intro x y e
  by_contra h
  obtain ⟨f,hf⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero (sub_ne_zero.mpr h)
  exact hf ((map_sub f x y).trans (sub_eq_zero.mpr (DFunLike.congr_fun e f)))

theorem dual_order (X : Type u) [AddCommGroup X] [Finite X] :
    Nat.card (X →+ Circle) = Nat.card X := by
  obtain ⟨f,hf⟩ := circle_bound (AlgebraicClosure ℚ) X
  letI := Finite.of_injective f hf
  obtain ⟨g,hg⟩ := circle_bound (AlgebraicClosure ℚ) (X →+ Circle)
  exact le_antisymm (Nat.card_le_card_of_injective f hf)
    (Nat.card_le_card_of_injective (g ∘ evaluate) (hg.comp detects))

end BUFM.CompactSupport.Segment

end
end


-- Positive.ChangingFieldOnTheCrystallineRepresentation
section




/-! # Extension of subspaces of a representation from a finite coefficient field -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
namespace FiniteCoefficients
variable {E ι G : Type u} [Field E] [Fintype ι] [DecidableEq ι] [Group G]
    (F : Type u) [Field F] [Algebra E F]

def coordinates (E ι : Type u) [Field E] [Fintype ι] [DecidableEq ι] [Algebra E F] :
    (F ⊗[E] (ι → E)) ≃ₗ[F] (ι → F) :=
  (TensorProduct.piRight E F F (fun _ : ι ↦ E)).trans
    (LinearEquiv.piCongrRight fun _ ↦ TensorProduct.AlgebraTensorModule.rid E F F)

theorem pure (x : ι → E) : coordinates F E ι (1 ⊗ₜ[E] x) = fun i ↦ algebraMap E F (x i) := by
  funext i
  change TensorProduct.AlgebraTensorModule.rid E F F (1 ⊗ₜ[E] x i) = _
  rw [TensorProduct.AlgebraTensorModule.rid_tmul,Algebra.smul_def,mul_one]

def extend (C : Submodule E (ι → E)) : Submodule F (ι → F) :=
  (C.baseChange F).map (coordinates F E ι).toLinearMap

theorem rank (C : Submodule E (ι → E)) : finrank F (extend F C) = finrank E C := by
  rw [extend,LinearEquiv.finrank_map_eq,scalar_dim]

theorem mono {C C' : Submodule E (ι → E)} (h : C ≤ C') :
    extend F C ≤ extend F C' :=
  Submodule.map_mono (Submodule.span_mono (Submodule.map_mono h))

end FiniteCoefficients
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.ScalarExtensionOfStableSubobjects
section


/-! # Galois stability of the extended subspaces -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
namespace FiniteCoefficients
variable {E ι G : Type u} [Field E] [Fintype ι] [DecidableEq ι] [Group G]
    (F : Type u) [Field F] [Algebra E F]

variable {F}
theorem stable {s : G →* Matrix ι ι E} {r : G →* Matrix ι ι F}
    (hr : ∀ g, (algebraMap E F).mapMatrix (s g) = r g)
    {C : Submodule E (ι → E)} (h : Weil.Stable s C) : Weil.Stable r (extend F C) := by
  intro g
  have he : (extend F C).map (r g).mulVecLin ≤ extend F C := by
    unfold extend
    rw [Submodule.baseChange,Submodule.map_span,Submodule.map_span_le]
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    refine Submodule.subset_span ⟨1 ⊗ₜ[E] (s g *ᵥ x),⟨s g *ᵥ x,h g x hx,rfl⟩,?_⟩
    change coordinates F E ι _ = r g *ᵥ coordinates F E ι (1 ⊗ₜ[E] x)
    rw [pure,pure,← hr]
    ext i
    simp only [Matrix.mulVec,dotProduct,map_sum,map_mul,RingHom.mapMatrix_apply,Matrix.map_apply]
  exact fun x hx ↦ he ⟨x,hx,rfl⟩

end FiniteCoefficients
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.TheCharacterOnAnExtendedSubquotient
section


/-! # The character on a subquotient under extension of scalars -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
namespace FiniteCoefficients
variable {E ι G : Type u} [Field E] [Fintype ι] [DecidableEq ι] [Group G]
    (F : Type u) [Field F] [Algebra E F]
variable {F} {s : G →* Matrix ι ι E} {r : G →* Matrix ι ι F}
    {C D : Submodule E (ι → E)} {δ : G →* E} {χ : G →* F}

theorem scalar (hr : ∀ g, (algebraMap E F).mapMatrix (s g) = r g)
    (h : ByScalar s C D δ) :
    ByScalar r (extend F C) (extend F D) ((algebraMap E F).toMonoidHom.comp δ) := by
  intro g
  let a := algebraMap E F (δ g)
  let f := (r g).mulVecLin - a • LinearMap.id
  have he : (extend F D).map f ≤ extend F C := by
    unfold extend
    rw [Submodule.baseChange,Submodule.map_span,Submodule.map_span_le,
      Submodule.baseChange,Submodule.map_span]
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    refine Submodule.subset_span
      ⟨1 ⊗ₜ[E] (s g *ᵥ x - δ g • x),⟨s g *ᵥ x - δ g • x,h g x hx,rfl⟩,?_⟩
    change coordinates F E ι _ = r g *ᵥ coordinates F E ι (1 ⊗ₜ[E] x) -
      algebraMap E F (δ g) • coordinates F E ι (1 ⊗ₜ[E] x)
    rw [pure,pure,← hr]
    ext i
    simp only [Pi.sub_apply,Matrix.mulVec,dotProduct,Pi.smul_apply,smul_eq_mul,
      map_sub,map_sum,map_mul,RingHom.mapMatrix_apply,Matrix.map_apply]
  exact fun x hx ↦ he ⟨x,hx,rfl⟩

end FiniteCoefficients
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.ReturningToTheOriginalGaloisBasis
section



/-! # Recovering the original indexing of an extended stable subspace -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
namespace FiniteCoefficients
variable {E ι G : Type u} [Field E] [Fintype ι] [DecidableEq ι] [Group G]
    (F : Type u) [Field F] [Algebra E F]
    {J : Type u} [Fintype J] [DecidableEq J]
variable {F} {s : G →* Matrix J J E} {r : G →* Matrix ι ι F}
    {C D : Submodule E (J → E)} {δ : G →* E} {χ : G →* F}
variable (e : ι ≃ J)
open Isobaric

theorem reorder_action (g : G) (x : J → F) :
    LinearEquiv.funCongrLeft F F e (reorder e r g *ᵥ x) =
      r g *ᵥ (LinearEquiv.funCongrLeft F F e x) := by
  change LinearEquiv.funCongrLeft F F e ((reindex e e (r g)).mulVecLin x) = _
  rw [Matrix.mulVecLin_reindex,LinearMap.comp_apply,LinearMap.comp_apply]
  change LinearEquiv.funCongrLeft F F e ((LinearEquiv.funCongrLeft F F e).symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

variable (F) in
def original (C : Submodule E (J → E)) : Submodule F (ι → F) :=
  (extend F C).map (LinearEquiv.funCongrLeft F F e).toLinearMap

omit [Fintype ι] [DecidableEq ι] in
theorem original_rank : finrank F (original F e C) = finrank E C := by
  rw [original,LinearEquiv.finrank_map_eq,rank]

omit [Fintype ι] [DecidableEq ι] in
theorem original_mono (h : C ≤ D) : original F e C ≤ original F e D :=
  Submodule.map_mono (mono F h)

theorem original_stable (hr : ∀ g, (algebraMap E F).mapMatrix (s g) = reorder e r g)
    (h : Stable s C) : Stable r (original F e C) := by
  rintro g _ ⟨x,hx,rfl⟩
  exact ⟨_,stable hr h g _ hx,reorder_action e g _⟩

end FiniteCoefficients
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.DescentOfTheScalarOnAQuotient
section


/-! # Descent of the character of a one-dimensional quotient to its field of definition -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
namespace FiniteCoefficients
variable {E ι G : Type u} [Field E] [Fintype ι] [DecidableEq ι] [Group G]
    (F : Type u) [Field F] [Algebra E F]
    {J : Type u} [Fintype J] [DecidableEq J]
variable {F} {s : G →* Matrix J J E} {r : G →* Matrix ι ι F}
    {C D : Submodule E (J → E)} {δ : G →* E} {χ : G →* F}
variable (e : ι ≃ J)
open Isobaric

theorem original_scalar (hr : ∀ g, (algebraMap E F).mapMatrix (s g) = reorder e r g)
    (h : ByScalar s C D δ) :
    ByScalar r (original F e C) (original F e D) ((algebraMap E F).toMonoidHom.comp δ) := by
  rintro g _ ⟨x,hx,rfl⟩
  refine ⟨_,scalar hr h g x hx,?_⟩
  rw [LinearEquiv.coe_coe,map_sub,map_smul,reorder_action]

theorem descend (hr : ∀ g, (algebraMap E F).mapMatrix (s g) = reorder e r g)
    (hc : Stable s C) (hd : Stable s D) (h : C ≤ D)
    (h₁ : finrank F (original F e D) = finrank F (original F e C) + 1)
    (hχ : ByScalar r (original F e C) (original F e D) χ) :
    ∃ δ : G →* E, ByScalar s C D δ ∧ χ = (algebraMap E F).toMonoidHom.comp δ := by
  obtain ⟨x,hx,hn⟩ := one_more (original_mono (F:=F) e h) h₁
  rw [original_rank,original_rank] at h₁
  obtain ⟨δ,hδ⟩ := quotient_character h h₁ hc hd
  refine ⟨δ,hδ,MonoidHom.ext fun g ↦ ?_⟩
  exact only_scalar hn (hχ g x hx) (original_scalar e hr hδ g x hx)

end FiniteCoefficients
end BUFM.Periods.Weil.Splitting

end
end
