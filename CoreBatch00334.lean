import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.RingTheory.Frobenius
import Mathlib.LinearAlgebra.Matrix.Charpoly.FiniteField
import Mathlib.LinearAlgebra.Basis.VectorSpace
import BUFM.UnramifiedLayers
import Mathlib.GroupTheory.OrderOfElement
import BUFM.LocalAlphabet
import CoreBatch00269
import BUFM.LocalPrimes
import CoreBatch00329
import Mathlib.RingTheory.TensorProduct.Finite


-- Positive.TheLastVectorsOfTheJordanBlocksInTheImageOfAPower
section



/-! # Last vectors of the blocks that survive a power of a nilpotent operator -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.JordanLabel
open Module LinearMap Polynomial
universe u v w
set_option maxHeartbeats 2900000

variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
    {X N : Module.End k V} {n a p h : ℕ}

variable {U : Type w} [AddCommGroup U] [Module k U]

theorem equivariant_polynomial (f : U →ₗ[k] V) (Y : Module.End k U) (X : Module.End k V)
    (h : ∀ v, f (Y v) = X (f v)) (P : k[X]) :
    ∀ v, f (aeval Y P v) = aeval X P (f v) := by
  induction P using Polynomial.induction_on with
  | C a =>
    intro v
    rw [aeval_C,aeval_C]
    exact f.map_smul a v
  | add P Q hp hq =>
    intro v
    simp only [map_add,add_apply,hp,hq]
  | monomial n a ih =>
    intro v
    rw [pow_succ,← mul_assoc,map_mul (aeval Y),map_mul (aeval X),aeval_X,aeval_X,
      Module.End.mul_apply,Module.End.mul_apply,ih,h]

def lastVectors (N : Module.End k V) (a : ℕ) := range (N ^ a) ⊓ ker N

theorem commutes_last (hc : Commute X N) (a : ℕ) (v : V) (hv : v ∈ lastVectors N a) :
    X v ∈ lastVectors N a := by
  refine ⟨?_,mem_ker.mpr ?_⟩
  · obtain ⟨w,rfl⟩ := hv.1
    exact ⟨X w,LinearMap.congr_fun (hc.pow_right a).eq.symm _⟩
  · rw [show N (X v) = X (N v) from LinearMap.congr_fun hc.eq.symm _,
      mem_ker.mp hv.2,map_zero]
end BUFM.TameGeometry.JordanLabel
end

set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.JordanLabel
open Module LinearMap Polynomial
universe u v w
set_option maxHeartbeats 2900000

variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
    {X N : Module.End k V} {n a p h : ℕ}

theorem last_dimension [FiniteDimensional k V] (N : Module.End k V) (a : ℕ) :
    finrank k (lastVectors N a) + finrank k (range (N ^ (a+1))) =
      finrank k (range (N ^ a)) := by
  let H := range (N ^ a)
  let f := N.comp H.subtype
  have h := f.finrank_range_add_finrank_ker
  have e := (Submodule.equivMapOfInjective H.subtype H.subtype_injective (ker f)).finrank_eq
  have eq : (ker f).map H.subtype = lastVectors N a := by
    rw [show ker f = _ from LinearMap.ker_comp _ _,Submodule.map_comap_eq,
      Submodule.range_subtype]
    rfl
  have r : range f = range (N ^ (a+1)) := by
    rw [show range f = _ from LinearMap.range_comp _ _,Submodule.range_subtype,pow_succ']
    exact (LinearMap.range_comp (N^a) N).symm
  rw [e,eq,r,add_comm] at h
  exact h

theorem kills_last [FiniteDimensional k V] (hc : Commute X N) (a : ℕ) :
    ∃ P : k[X], P.Monic ∧ P.natDegree = finrank k (lastVectors N a) ∧
      ∀ v ∈ lastVectors N a, aeval X P v = 0 := by
  let L := lastVectors N a
  let Y : Module.End k L := X.restrict (commutes_last hc a)
  refine ⟨Y.charpoly, Y.charpoly_monic, Y.charpoly_natDegree,?_⟩
  intro v hv
  have h := equivariant_polynomial L.subtype Y X (fun _ ↦ rfl) Y.charpoly ⟨v,hv⟩
  rw [Y.aeval_self_charpoly,zero_apply,map_zero] at h
  exact h.symm
end BUFM.TameGeometry.JordanLabel

end
end


-- Positive.TheFrobeniusPowersOnEveryImageOfTheNilpotentOperator
section





/-! # The rank difference from independent Frobenius powers on the image -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.JordanLabel
open Module LinearMap Polynomial
universe u v w
set_option maxHeartbeats 2900000

variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
    {X N : Module.End k V} {n a p h : ℕ}

/-- A polynomial killing the last vector in each surviving block kills
the whole image after raising it to the length bound. -/
theorem kills_filtered (hc : Commute X N) {P : k[X]}
    (hp : ∀ v ∈ lastVectors N a, aeval X P v = 0)
    (j : ℕ) (v : V) (hv : v ∈ range (N ^ a)) (hz : (N ^ j) v = 0) :
    (aeval X P ^ j) v = 0 := by
  have h₂ (v : V) : N ((N ^ a) v) = (N ^ a) (N v) :=
    LinearMap.congr_fun ((Commute.refl N).pow_right a).eq v
  induction j generalizing v with
  | zero => simpa only [pow_zero,Module.End.one_apply] using hz
  | succ j ih =>
    rw [pow_succ,Module.End.mul_apply] at hz
    have hv' : N v ∈ range (N ^ a) := by
      obtain ⟨w,rfl⟩ := hv
      exact ⟨N w,(h₂ w).symm⟩
    have he := ih (N v) hv' hz
    rw [pow_succ',Module.End.mul_apply]
    apply hp
    constructor
    · obtain ⟨w,rfl⟩ := hv
      have eq := equivariant_polynomial (N^a) X X
        (fun u ↦ LinearMap.congr_fun (hc.pow_right a).eq.symm u) (P^j) w
      rw [map_pow] at eq
      exact ⟨_,eq⟩
    · apply mem_ker.mpr
      have eq := equivariant_polynomial N X X (fun u ↦ LinearMap.congr_fun hc.eq.symm u) (P^j) v
      rw [map_pow] at eq
      exact eq.trans he
end BUFM.TameGeometry.JordanLabel
end

set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.JordanLabel
open Module LinearMap Polynomial
universe u v w
set_option maxHeartbeats 2900000

variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
    {X N : Module.End k V} {n a p h : ℕ}

theorem powered_polynomial (p : ℕ) [Fact p.Prime] [CharP k p]
    (X : Module.End k V) (h : ℕ) (P : k[X]) (hp : P.Monic) :
    ∃ Q : k[X], Q.Monic ∧ Q.natDegree = P.natDegree ∧
      aeval (X ^ (p^h)) Q = aeval X P ^ (p^h) := by
  induction h with
  | zero => exact ⟨P,hp,rfl,by simp⟩
  | succ h ih =>
    obtain ⟨Q,hQ,hdeg,he⟩ := ih
    refine ⟨Q.map (_root_.frobenius k p),hQ.map _, (hQ.natDegree_map _).trans hdeg,?_⟩
    have hq := Polynomial.expand_char p Q
    rw [expand_eq_comp_X_pow,map_comp,Polynomial.map_pow,Polynomial.map_X] at hq
    have hh := congrArg (aeval (X^(p^h))) hq
    rw [aeval_comp,map_pow,aeval_X,map_pow,he] at hh
    rw [pow_succ,pow_mul,pow_mul]
    exact hh

theorem relation_on_image [FiniteDimensional k V] [Fact p.Prime] [CharP k p]
    (hc : Commute X N) (hn : N ^ (p ^ h) = 0) (a : ℕ) :
    ∃ Q : k[X], Q.Monic ∧ Q.natDegree + finrank k (range (N ^ (a+1))) =
      finrank k (range (N ^ a)) ∧ aeval (X ^ (p^h)) Q * N ^ a = 0 := by
  obtain ⟨P,hp,hd,he⟩ := kills_last hc a
  obtain ⟨Q,hQ,hdeg,hq⟩ := powered_polynomial p X h P hp
  refine ⟨Q,hQ,by rw [hdeg,hd,last_dimension],?_⟩
  ext v
  rw [hq,Module.End.mul_apply,zero_apply]
  exact kills_filtered hc he _ _ ⟨v,rfl⟩ (by rw [hn,zero_apply])
end BUFM.TameGeometry.JordanLabel
end

set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.JordanLabel
open Module LinearMap Polynomial
universe u v w
set_option maxHeartbeats 2900000

variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
    {X N : Module.End k V} {n a p h : ℕ}

theorem degree_of_independent_powers {B : Type w} [Ring B] [Algebra k B] {r : ℕ}
    {T Y : B} {P : k[X]} (hP : P.Monic) (h : aeval T P * Y = 0)
    (hi : LinearIndependent k (fun i : Fin r ↦ T ^ i.val * Y)) :
    r ≤ P.natDegree := by
  by_contra! hh
  let e : Fin (P.natDegree + 1) → Fin r := Fin.castLE hh
  have he : Function.Injective e := by intro i j h; have ht : (e i).val = (e j).val := congrArg Fin.val h; exact Fin.ext ht
  have hs : ∑ i : Fin (P.natDegree + 1), P.coeff i.val • (T ^ i.val * Y) = 0 := by
    have h₀ := congrArg (fun Q : k[X] ↦ aeval T Q * Y) P.as_sum_range_C_mul_X_pow
    dsimp only at h₀
    rw [h,map_sum,Finset.sum_mul] at h₀
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ P.coeff j • (T ^ j * Y))]
    simpa only [map_mul,aeval_C,map_pow,aeval_X,mul_assoc,Algebra.smul_def] using h₀.symm
  have hzero := Fintype.linearIndependent_iff.mp (hi.comp e he)
    (fun i ↦ P.coeff i.val) hs (Fin.last _)
  exact one_ne_zero (hP.coeff_natDegree.symm.trans hzero)

theorem rank_difference_of_independent [FiniteDimensional k V] [Fact p.Prime] [CharP k p]
    (hc : Commute X N) (hn : N ^ (p ^ h) = 0) {a r : ℕ}
    (hi : LinearIndependent k (fun i : Fin r ↦ (X ^ (p^h)) ^ i.val * N ^ a)) :
    r + finrank k (range (N ^ (a+1))) ≤ finrank k (range (N ^ a)) := by
  obtain ⟨P,hp,hd,h₀⟩ := relation_on_image hc hn a
  exact (Nat.add_le_add_right (degree_of_independent_powers hp h₀ hi) _).trans hd.le
end BUFM.TameGeometry.JordanLabel

end
end


-- Positive.NestedBasesInTheSuccessiveIntersectionsWithTheKernel
section



/-! # Compatible bases in the filtration of the kernel of a nilpotent endomorphism -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.JordanLabel
open Module LinearMap Submodule
universe u v w z
set_option maxHeartbeats 2900000
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
    {N : Module.End k V} {a b n : ℕ} {s : Set V}
theorem range_down (N : Module.End k V) (hab : a ≤ b) : range (N ^ b) ≤ range (N ^ a) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [pow_add]
  rintro _ ⟨x,rfl⟩
  exact ⟨(N ^ m) x,rfl⟩

theorem last_down (N : Module.End k V) (hab : a ≤ b) : lastVectors N b ≤ lastVectors N a :=
  inf_le_inf_right _ (range_down N hab)

/-- A basis of the kernel cuts out bases in each of its intersections with the images. -/
theorem nested_basis (hn : N ^ n = 0) (a : ℕ) :
    ∃ s : Set V, LinearIndepOn k _root_.id s ∧ s ⊆ (lastVectors N a : Set V) ∧
      ∀ b ≥ a, span k (s ∩ (lastVectors N b : Set V)) = lastVectors N b := by
  have base (j : ℕ) (hj : n ≤ j) : lastVectors N j = ⊥ := by
    rw [lastVectors,pow_eq_zero_of_le hj hn,LinearMap.range_zero,bot_inf_eq]
  by_cases h : a ≤ n
  · induction h using Nat.decreasingInduction with
    | self =>
      refine ⟨∅,linearIndepOn_empty _ _,Set.empty_subset _,fun j hj ↦ ?_⟩
      simp [base j hj]
    | of_succ j _ ih =>
      obtain ⟨s,hs,hm,hb⟩ := ih
      have ht : s ⊆ (lastVectors N j : Set V) :=
        fun _ hx ↦ last_down N (Nat.le_succ _) (hm hx)
      obtain ⟨t,ht',hst,hth,hi⟩ := exists_linearIndepOn_id_extension hs ht
      refine ⟨t,hi,ht',fun b hb' ↦ ?_⟩
      apply le_antisymm (span_le.mpr fun _ hx ↦ hx.2)
      rcases eq_or_lt_of_le hb' with rfl | hlt
      · rw [Set.inter_eq_self_of_subset_left ht']
        exact hth
      · exact (hb _ hlt).symm.le.trans (span_mono (fun _ hx ↦ ⟨hst hx.1,hx.2⟩))
  · refine ⟨∅,linearIndepOn_empty _ _,Set.empty_subset _,fun j hj ↦ ?_⟩
    simp [base j (by omega)]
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
theorem height_of_vector (hn : N ^ n = 0) {x : V} (hx : x ≠ 0) :
    ∃ d : ℕ, 0 < d ∧ d ≤ n ∧ ∀ a, a < d ↔ x ∈ range (N ^ a) := by
  classical
  have h₀ : x ∉ range (N ^ n) := by simpa only [hn,range_zero,Submodule.mem_bot] using hx
  have h : ∃ a, x ∉ range (N ^ a) := ⟨n,h₀⟩
  have he : ∀ a, a < Nat.find h ↔ x ∈ range (N ^ a) := by
    intro a
    constructor
    · intro ha
      exact not_not.mp (Nat.find_min h ha)
    intro ha
    by_contra! h₁
    exact Nat.find_spec h (range_down N h₁ ha)
  exact ⟨_,(he 0).mpr ⟨x,by simp⟩,Nat.find_min' h h₀,he⟩

structure Tails {I : Type w} (N : Module.End k V) (d : I → ℕ) (y : I → V) (n : ℕ) : Prop where
  pos : ∀ i, 0 < d i
  bound : ∀ i, d i ≤ n
  indep : LinearIndependent k y
  at_level : ∀ i a, a < d i ↔ y i ∈ lastVectors N a
  generates : ∀ a, span k (Set.range (fun i : {i // a < d i} ↦ y i.val)) = lastVectors N a

theorem exists_tails [FiniteDimensional k V] (hn : N ^ n = 0) :
    ∃ (I : Type v) (_ : Fintype I) (d : I → ℕ) (y : I → V), Tails N d y n := by
  obtain ⟨s,hi,hs,hb⟩ := nested_basis hn 0
  have hl : LinearIndependent k ((↑) : s → V) := hi
  haveI := hl.finite
  choose d hd hle he using fun i : s ↦ height_of_vector hn (hl.ne_zero i)
  have ht (i : s) (a) : a < d i ↔ (i : V) ∈ lastVectors N a :=
    ⟨fun h ↦ ⟨(he i a).mp h,(hs i.property).2⟩,fun h ↦ (he i a).mpr h.1⟩
  refine ⟨s,Fintype.ofFinite s,d,((↑) : s → V),hd,hle,hl,ht,fun a ↦ ?_⟩
  rw [← hb a (Nat.zero_le a)]
  apply congrArg (span k)
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i.val.property,(ht i.val a).mp i.property⟩
  · rintro ⟨hx,hy⟩
    exact ⟨⟨⟨x,hx⟩,(ht ⟨x,hx⟩ a).mpr hy⟩,rfl⟩
end BUFM.TameGeometry.JordanLabel

end
end


-- Positive.TheHeightsOfTheKernelVectorsDetermineTheDimensionsOfTheImages
section


/-! # Truncated sums and the total length of the chains -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.JordanLabel
open Module LinearMap Submodule
universe u v w z
set_option maxHeartbeats 2900000
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
    {N : Module.End k V} {a b n : ℕ} {s : Set V}
variable {I : Type w} [Fintype I] {d : I → ℕ} {y x : I → V}
theorem Tails.dim_level (H : Tails N d y n) (a : ℕ) :
    finrank k (lastVectors N a) = Fintype.card {i // a < d i} := by
  rw [← H.generates]
  exact finrank_span_eq_card (H.indep.comp _ Subtype.val_injective)

theorem truncation (d : I → ℕ) (a : ℕ) :
    Fintype.card {i // a < d i} + (∑ i, (d i - (a+1))) = ∑ i, (d i - a) := by
  have hc : Fintype.card {i // a < d i} = ∑ i, if a < d i then 1 else 0 := by
    rw [Fintype.card_subtype,Finset.sum_boole,Nat.cast_id]
  rw [hc,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split <;> omega

theorem Tails.truncated_dimension [FiniteDimensional k V] (H : Tails N d y n)
    (hn : N ^ n = 0) (a : ℕ) :
    finrank k (range (N ^ a)) = ∑ i, (d i - a) := by
  have base (b : ℕ) (hb : n ≤ b) : finrank k (range (N ^ b)) = ∑ i, (d i - b) := by
    rw [pow_eq_zero_of_le hb hn,range_zero,finrank_bot]
    exact (Finset.sum_eq_zero fun i _ ↦ Nat.sub_eq_zero_of_le ((H.bound i).trans hb)).symm
  by_cases h : a ≤ n
  · induction h using Nat.decreasingInduction with
    | self => exact base _ le_rfl
    | of_succ j _ ih =>
      rw [← last_dimension N j,H.dim_level,ih,truncation]
  exact base _ (le_of_not_ge h)

theorem Tails.total_dimension [FiniteDimensional k V] (H : Tails N d y n) (hn : N ^ n = 0) :
    ∑ i, d i = finrank k V := by
  have hr : range (N ^ 0) = ⊤ := by rw [pow_zero]; exact LinearMap.range_id
  have ht := (H.truncated_dimension hn 0).symm
  rw [hr,finrank_top] at ht
  simpa only [Nat.sub_zero] using ht
end BUFM.TameGeometry.JordanLabel

end
end


-- Positive.FiniteTorsionClosure
section



/-! # Finite sets in an abelian group of bounded exponent -/
noncomputable section
namespace BUFM.Reduction.Classes
open Topology
universe u v w
set_option maxHeartbeats 1200000



open scoped Pointwise
theorem torsion_closure {Q : Type u} [CommGroup Q] {m : ℕ} (hm : 0 < m)
    (he : ∀ x : Q, x^m = 1) {s : Set Q} (hs : s.Finite) :
    ((Subgroup.closure s : Subgroup Q) : Set Q).Finite := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simp
  | @insert a s _ _ ih =>
    rw [← Set.singleton_union,Subgroup.closure_union,← Subgroup.zpowers_eq_closure]
    have ha : IsOfFinOrder a := isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,he a⟩
    exact (ha.finite_zpowers.mul ih).subset fun _ hx ↦ Subgroup.mem_sup.mp hx

end BUFM.Reduction.Classes

end
end


-- Positive.RelativeCommutators
section


/-! # Abelian quotients of subgroups in ambient coordinates -/
noncomputable section
namespace BUFM.Reduction.Classes
open Topology
universe u v w
set_option maxHeartbeats 1200000

variable {G : Type u} [Group G] {H D : Subgroup G}


def AbelianMod (H D : Subgroup G) : Prop :=
  ∀ x ∈ H, ∀ y ∈ H, x*y*(y*x)⁻¹ ∈ D

theorem AbelianMod.conj (h : AbelianMod H D) {a x : G} (ha : a ∈ H)
    (hx : x ∈ H) (hd : x ∈ D) : a*x*a⁻¹ ∈ D := by
  have h₁ := D.mul_mem (h a ha x hx) hd
  rwa [mul_inv_rev,← mul_assoc,mul_assoc _ x⁻¹,inv_mul_cancel,mul_one] at h₁

theorem AbelianMod.normal (h : AbelianMod H D) (le : D ≤ H) : (D.subgroupOf H).Normal :=
  ⟨fun _ ha b ↦ h.conj b.property (le ha) ha⟩

theorem AbelianMod.commute (h : AbelianMod H D) [(D.subgroupOf H).Normal]
    (x y : H ⧸ D.subgroupOf H) : x*y = y*x := by
  refine QuotientGroup.induction_on x fun a ↦ QuotientGroup.induction_on y fun b ↦ ?_
  apply mul_inv_eq_one.mp
  let f := QuotientGroup.mk' (D.subgroupOf H)
  change f a * f b * (f b * f a)⁻¹ = 1
  rw [← map_mul,← map_mul,← map_inv,← map_mul]
  exact (QuotientGroup.eq_one_iff _).mpr (h a.val a.property b.val b.property)

theorem pow_mem_iff [(D.subgroupOf H).Normal] (x : H) (m : ℕ) :
    (QuotientGroup.mk' (D.subgroupOf H) x)^m = 1 ↔ x.val^m ∈ D := by
  rw [← map_pow]
  exact QuotientGroup.eq_one_iff _

end BUFM.Reduction.Classes

end
end


-- Positive.SchreierCorrections
section



/-! # Schreier corrections on an ambient finite coset space -/
noncomputable section
namespace BUFM.Reduction.Classes
open Primes Topology
universe u v w
set_option maxHeartbeats 1200000

variable {G : Type u} [Group G] {H D : Subgroup G}


def step (x : G) (a b : G ⧸ H) : G := b.out⁻¹ * (x * a.out)

def tests (H D : Subgroup G) : Subgroup G where
  carrier := {x | ∀ a b : G ⧸ H, step x a b ∈ H → step x a b ∈ D}
  one_mem' := by
    intro a b hab
    have he : b = a := by
      rw [← QuotientGroup.out_eq' b,← QuotientGroup.out_eq' a,QuotientGroup.eq]
      simpa only [step,one_mul] using hab
    simp only [step,he,one_mul,inv_mul_cancel]
    exact D.one_mem
  mul_mem' := by
    intro x y hx hy a b hxy
    let c : G ⧸ H := ↑(y * a.out)
    have h₁ : step y a c ∈ H := QuotientGroup.eq.mp (QuotientGroup.out_eq' c)
    have he : step x c b * step y a c = step (x*y) a b := by
      unfold step
      group
    have h₂ : step x c b ∈ H := (H.mul_mem_cancel_right h₁).mp (he.symm ▸ hxy)
    rw [← he]
    exact D.mul_mem (hx c b h₂) (hy a c h₁)
  inv_mem' := by
    intro x hx a b h
    have he : step x⁻¹ a b = (step x b a)⁻¹ := by unfold step; group
    rw [he] at h ⊢
    exact D.inv_mem (hx b a (H.inv_mem_iff.mp h))

theorem tests_closed [TopologicalSpace G] [IsTopologicalGroup G]
    (ho : IsOpen (H : Set G)) (hc : IsClosed (D : Set G)) :
    IsClosed (tests H D : Set G) := by
  change IsClosed {x | ∀ a b : G ⧸ H, step x a b ∈ H → step x a b ∈ D}
  simp only [Set.setOf_forall]
  refine isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ ?_
  have he : {x : G | step x a b ∈ H → step x a b ∈ D} =
      (fun x ↦ step x a b) ⁻¹' ((H : Set G)ᶜ ∪ (D : Set G)) := by
    ext x
    exact imp_iff_not_or
  rw [he]
  exact (ho.isClosed_compl.union hc).preimage (by unfold step; fun_prop)

end BUFM.Reduction.Classes

end
end


-- Positive.LocalCosetTests
section


/-! # Controlling all conjugates of a topologically finitely generated subgroup -/
noncomputable section
namespace BUFM.Reduction.Classes
open Primes Topology
universe u v w
set_option maxHeartbeats 1200000

variable {G : Type u} [Group G] {H D : Subgroup G}


theorem conjugate_test (h : AbelianMod H D) {x : G} (hx : x ∈ tests H D)
    (a : G) (ha : a*x*a⁻¹ ∈ H) : a*x*a⁻¹ ∈ D := by
  let b : G ⧸ H := ↑(a⁻¹)
  have h₁ : a*b.out ∈ H := by
    rw [← inv_inv a,← QuotientGroup.eq]
    exact (QuotientGroup.out_eq' b).symm
  have he : (a*b.out)⁻¹ * (a*x*a⁻¹) * (a*b.out) = step x b b := by
    unfold step
    group
  have h₂ : step x b b ∈ H := he ▸ H.mul_mem (H.mul_mem (H.inv_mem h₁) ha) h₁
  have h₃ := h.conj h₁ h₂ (hx b b h₂)
  have eq : a*b.out * step x b b * (a*b.out)⁻¹ = a*x*a⁻¹ := by rw [← he]; group
  rwa [eq] at h₃

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {F : Type v}
    [Group F] [TopologicalSpace F] {Y : Type w} [Finite Y]

theorem finite_tests (o : IsOpen (H : Set G)) (i : F →* G) (c : Continuous i)
    {l : Y → F} (gen : Marked.Generates l) :
    ∃ s : Set G, s.Finite ∧ s ⊆ H ∧ ∀ N : Subgroup G, IsClosed (N : Set G) →
      AbelianMod H N → s ⊆ N → ∀ a : G, ∀ x : F, a*i x*a⁻¹ ∈ H → a*i x*a⁻¹ ∈ N := by
  haveI := H.quotient_finite_of_isOpen o
  let z : Y × (G ⧸ H) × (G ⧸ H) → G := fun t ↦ step (i (l t.1)) t.2.1 t.2.2
  refine ⟨Set.range z ∩ H,(Set.finite_range z).inter_of_left _,Set.inter_subset_right,?_⟩
  intro N hc h hs a x hx
  apply conjugate_test h _ a hx
  let B := (tests H N).comap i
  have hb : Subgroup.closure (Set.range l) ≤ B := by
    apply (Subgroup.closure_le B).mpr
    rintro _ ⟨y,rfl⟩ b d he
    exact hs ⟨⟨(y,b,d),rfl⟩,he⟩
  exact closure_minimal (show (Subgroup.closure (Set.range l) : Set F) ⊆ B from hb)
    ((tests_closed o hc).preimage c) (gen x)

end BUFM.Reduction.Classes

end
end


-- Positive.RelativePreimage
section


/-! # Pulling a finite subgroup back to the ambient topological group -/
noncomputable section
namespace BUFM.Reduction.Classes
open Topology
universe u v w
set_option maxHeartbeats 1200000

variable {G : Type u} [Group G] {H D : Subgroup G}
variable [TopologicalSpace G] [IsTopologicalGroup G]


variable [(D.subgroupOf H).Normal]

def pre (U : Subgroup (H ⧸ D.subgroupOf H)) : Subgroup G :=
  (U.comap (QuotientGroup.mk' (D.subgroupOf H))).map H.subtype

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem mem_pre {U : Subgroup (H ⧸ D.subgroupOf H)} (x : H) :
    x.val ∈ pre U ↔ QuotientGroup.mk' (D.subgroupOf H) x ∈ U := by
  constructor
  · rintro ⟨a,ha,e⟩
    rwa [← show a = x from Subtype.ext e]
  · exact fun h ↦ ⟨x,h,rfl⟩

theorem finite_pre (o : IsOpen (H : Set G)) (le : D ≤ H) (c : IsClosed (D : Set G))
    (U : Subgroup (H ⧸ D.subgroupOf H)) (f : (U : Set (H ⧸ D.subgroupOf H)).Finite) :
    IsClosed (pre U : Set G) ∧ (IsOpen (pre U : Set G) → IsOpen (D : Set G)) := by
  haveI : IsClosed ((D.subgroupOf H : Subgroup H) : Set H) :=
    c.preimage continuous_subtype_val
  let π := QuotientGroup.mk' (D.subgroupOf H)
  have cp : Continuous π := QuotientGroup.continuous_mk
  refine ⟨(H.isClosed_of_isOpen o).isClosedMap_subtype_val _ (f.isClosed.preimage cp),?_⟩
  intro ho
  have hu : IsOpen (π ⁻¹' (U : Set (H ⧸ D.subgroupOf H))) := by
    change IsOpen (π ⁻¹' (U : Set (H ⧸ D.subgroupOf H)))
    rw [show π ⁻¹' (U : Set (H ⧸ D.subgroupOf H)) = Subtype.val ⁻¹' (pre U : Set G) from
      Set.ext fun x ↦ (mem_pre x).symm]
    exact ho.preimage continuous_subtype_val
  have hd := hu.sdiff (f.diff (t := {1}) |>.isClosed.preimage cp)
  have he : Subtype.val '' (π ⁻¹' (U : Set (H ⧸ D.subgroupOf H)) \ π ⁻¹' ((U : Set (H ⧸ D.subgroupOf H)) \ {1})) = (D : Set G) := by
    ext a
    constructor
    · rintro ⟨x,⟨hx,hn⟩,rfl⟩
      have hp : π x = 1 := by
        by_contra h
        exact hn ⟨hx,h⟩
      exact (QuotientGroup.eq_one_iff x).mp hp
    · intro h
      let x : H := ⟨a,le h⟩
      have hp : π x = 1 := (QuotientGroup.eq_one_iff x).mpr h
      exact ⟨x,⟨show π x ∈ U from hp.symm ▸ U.one_mem,fun hh ↦ hh.2 hp⟩,rfl⟩
  rw [← he]
  exact o.isOpenMap_subtype_val _ hd

end BUFM.Reduction.Classes

end
end


-- Positive.ClosedAbelianEnlargement
section


/-! # Adding finitely many elements in an abelian quotient of bounded exponent -/
noncomputable section
namespace BUFM.Reduction.Classes
open Topology
universe u v w
set_option maxHeartbeats 1200000

variable {G : Type u} [Group G] {H D : Subgroup G}
variable [TopologicalSpace G] [IsTopologicalGroup G]


theorem enlarge (o : IsOpen (H : Set G)) (le : D ≤ H) (c : IsClosed (D : Set G))
    (h : AbelianMod H D) {m : ℕ} (hm : 0 < m) (e : ∀ x ∈ H, x^m ∈ D)
    {s : Set G} (hs : s.Finite) (hsH : s ⊆ H) :
    ∃ N : Subgroup G, D ≤ N ∧ N ≤ H ∧ IsClosed (N : Set G) ∧ s ⊆ N ∧
      (IsOpen (N : Set G) → IsOpen (D : Set G)) := by
  haveI := h.normal le
  let π := QuotientGroup.mk' (D.subgroupOf H)
  letI : CommGroup (H ⧸ D.subgroupOf H) := { (inferInstance : Group (H ⧸ D.subgroupOf H)) with
    mul_comm := h.commute }
  have he (x : H ⧸ D.subgroupOf H) : x^m = 1 :=
    QuotientGroup.induction_on x fun y ↦ (pow_mem_iff y _).mpr (e _ y.property)
  let U := Subgroup.closure (π '' (Subtype.val ⁻¹' s))
  have hf := torsion_closure hm he ((hs.preimage
    (Set.injOn_of_injective (Subtype.val_injective (p := fun a ↦ a ∈ H)))).image π)
  obtain ⟨hc,ha⟩ := finite_pre o le c U hf
  refine ⟨pre U,?_,?_,hc,?_,ha⟩
  · intro a ha
    let x : H := ⟨a,le ha⟩
    apply (mem_pre x).mpr
    have hx : π x = 1 := (QuotientGroup.eq_one_iff x).mpr ha
    exact show π x ∈ U from hx.symm ▸ U.one_mem
  · rintro a ⟨x,_,rfl⟩
    exact x.property
  · intro a ha
    let x : H := ⟨a,hsH ha⟩
    exact (mem_pre x).mpr (Subgroup.subset_closure ⟨x,ha,rfl⟩)

end BUFM.Reduction.Classes

end
end


-- Positive.LocalSetOfTests
section




/-! # A finite list of elements controlling inertia at the allowed primes -/
noncomputable section
namespace BUFM.Reduction.Classes
open Primes Topology
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] [NumberField K] {H D : Subgroup (GK K)} {p : ℕ}
    {v : Place K} {w : RootIdeal K}


theorem at_place (o : IsOpen (H : Set (GK K))) (g : LocalGeneration K) (v : Place K) :
    ∃ s : Set (GK K), s.Finite ∧ s ⊆ H ∧ ∀ N : Subgroup (GK K), IsClosed (N : Set (GK K)) →
      AbelianMod H N → s ⊆ N → ∀ w, Above w v → ∀ x ∈ H, InertiaAt w x → x ∈ N := by
  haveI := compact_galois (K := K)
  haveI := top_group (K := K)
  obtain ⟨l,hl⟩ := prime_above v
  obtain ⟨Y,hY,t,ht⟩ := g v _ hl
  obtain ⟨s,hs,hsH,h⟩ := finite_tests o (decomp l).subtype continuous_subtype_val ht
  refine ⟨s,hs,hsH,?_⟩
  intro N hc hn hS w hw x hx hi
  obtain ⟨a,y,_,rfl⟩ := conjugates IntegralLevels.transitive hl hw hi
  exact h N hc hn hS a y hx

theorem at_places (o : IsOpen (H : Set (GK K))) (g : LocalGeneration K)
    {T : Set (Place K)} (ht : T.Finite) :
    ∃ s : Set (GK K), s.Finite ∧ s ⊆ H ∧ ∀ N : Subgroup (GK K), IsClosed (N : Set (GK K)) →
      AbelianMod H N → s ⊆ N → ∀ v ∈ T, ∀ w, Above w v → ∀ x ∈ H, InertiaAt w x → x ∈ N := by
  choose s hs hh he using at_place o g
  refine ⟨⋃ v ∈ T, s v,ht.biUnion (fun v _ ↦ hs v),Set.iUnion₂_subset fun v _ ↦ hh v,?_⟩
  intro N hc hn hS v hv
  exact he v N hc hn ((Set.subset_biUnion_of_mem hv).trans hS)

end BUFM.Reduction.Classes

end
end


-- Positive.OpenFromHilbert
section



/-! # Bounded abelian ramification from the ordinary unramified class field theorem -/
noncomputable section
namespace BUFM.Reduction.Classes
open Primes Topology
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] [NumberField K] {H D : Subgroup (GK K)} {p : ℕ}
    {v : Place K} {w : RootIdeal K}


/-- At every finite extension, the maximal abelian extension unramified
at all finite places is finite. Ramification at infinity is permitted. -/
def HilbertClass (K : Type u) [Field K] : Prop :=
  ∀ H D : Subgroup (GK K), IsOpen (H : Set (GK K)) → D ≤ H →
    IsClosed (D : Set (GK K)) → AbelianMod H D →
    (∀ v : Place K, ∀ w, Above w v → ∀ x ∈ H, InertiaAt w x → x ∈ D) →
    IsOpen (D : Set (GK K))

def Outside (T : Set (Place K)) (H D : Subgroup (GK K)) : Prop :=
  ∀ v : Place K, v ∉ T → ∀ w, Above w v → ∀ x ∈ H, InertiaAt w x → x ∈ D

theorem bounded (u : HilbertClass K) (g : LocalGeneration K)
    {T : Set (Place K)} (ht : T.Finite)
    (o : IsOpen (H : Set (GK K))) (le : D ≤ H) (c : IsClosed (D : Set (GK K)))
    (h : AbelianMod H D) (a : Outside T H D)
    {m : ℕ} (hm : 0 < m) (e : ∀ x ∈ H, x^m ∈ D) : IsOpen (D : Set (GK K)) := by
  haveI := top_group (K := K)
  obtain ⟨s,hs,hh,he⟩ := at_places o g ht
  obtain ⟨N,dn,nh,cn,sn,r⟩ := enlarge o le c h hm e hs hh
  have hn : AbelianMod H N := fun x hx y hy ↦ dn (h x hx y hy)
  apply r
  refine u H N o nh cn hn ?_
  intro v w hw x hx hi
  by_cases hv : v ∈ T
  · exact he N cn hn sn v hv w hw x hx hi
  · exact dn (a v hv w hw x hx hi)

end BUFM.Reduction.Classes

end
end


-- Positive.AbelianPowerKernel
section


/-! # The preimage of the m-torsion subgroup in a relative abelian quotient -/
noncomputable section
namespace BUFM.Reduction.Classes
open Primes Topology
universe u v w
set_option maxHeartbeats 1200000

variable {G : Type u} [Group G] {H D : Subgroup G}
variable [TopologicalSpace G] [IsTopologicalGroup G]


omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem AbelianMod.mul_power (h : AbelianMod H D) (le : D ≤ H) {x y : G}
    (hx : x ∈ H) (hy : y ∈ H) {m : ℕ} (a : x^m ∈ D) (b : y^m ∈ D) : (x*y)^m ∈ D := by
  haveI := h.normal le
  let f := QuotientGroup.mk' (D.subgroupOf H)
  let s : H := ⟨x,hx⟩
  let t : H := ⟨y,hy⟩
  have hc : Commute (f s) (f t) := h.commute _ _
  apply (pow_mem_iff (s*t) _).mp
  rw [map_mul,hc.mul_pow,(pow_mem_iff s _).mpr a,(pow_mem_iff t _).mpr b,one_mul]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
def roots (h : AbelianMod H D) (le : D ≤ H) (m : ℕ) : Subgroup G where
  carrier := {x | x ∈ H ∧ x^m ∈ D}
  one_mem' := ⟨H.one_mem,by rw [one_pow]; exact D.one_mem⟩
  mul_mem' := fun a b ↦ ⟨H.mul_mem a.1 b.1, h.mul_power le a.1 b.1 a.2 b.2⟩
  inv_mem' := fun a ↦ ⟨H.inv_mem a.1,by rw [inv_pow]; exact D.inv_mem a.2⟩

variable {K : Type u} [Field K] [NumberField K] {A B : Subgroup (GK K)} {p : ℕ}
    {v : Place K} {w : RootIdeal K}

theorem bounded_inertia (u : HilbertClass K) (g : LocalGeneration K) {T : Set (Place K)}
    (ht : T.Finite) (o : IsOpen (A : Set (GK K))) (le : B ≤ A)
    (c : IsClosed (B : Set (GK K))) (h : AbelianMod A B) (a : Outside T A B)
    {m : ℕ} (hm : 0 < m)
    (e : ∀ v : Place K, ∀ w, Above w v → ∀ x ∈ A, InertiaAt w x → x^m ∈ B) :
    IsOpen (B : Set (GK K)) := by
  haveI := top_group (K := K)
  let R := roots h le m
  have br : B ≤ R := fun _ hb ↦ ⟨le hb,B.pow_mem hb _⟩
  have ra : R ≤ A := fun _ hr ↦ hr.1
  have co : IsClosed (R : Set (GK K)) :=
    (A.isClosed_of_isOpen o).inter (c.preimage (continuous_id.pow m))
  have ro := u A R o ra co (fun x hx y hy ↦ br (h x hx y hy))
    (fun v w hw x hx hi ↦ ⟨hx,e v w hw x hx hi⟩)
  exact bounded u g ht ro br c (fun x hx y hy ↦ h x (ra hx) y (ra hy))
    (fun v hv w hw x hx ↦ a v hv w hw x (ra hx)) hm (fun _ hx ↦ hx.2)

end BUFM.Reduction.Classes

end
end


-- Positive.FiniteTopologicalGeneratorsOfAnOpenSubgroup
section


/-! # Finite topological generators of an open subgroup -/
noncomputable section
namespace BUFM.Reduction.Classes
open Primes Topology
open scoped Classical
universe u v w
set_option maxHeartbeats 1800000
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] {H : Subgroup G} {Y : Type v} [Finite Y] {l : Y → G}

theorem finite_schreier (ho : IsOpen (H : Set G)) (gen : Marked.Generates l) :
    ∃ s : Set G, s.Finite ∧ s ⊆ H ∧ H ≤ (Subgroup.closure s).topologicalClosure := by
  haveI := H.quotient_finite_of_isOpen ho
  let a : G ⧸ H := ↑(1:G)
  have ha : a.out ∈ H := by
    have hx : (1:G)⁻¹ * a.out ∈ H := QuotientGroup.eq.mp (QuotientGroup.out_eq' a).symm
    simpa using hx
  let z : Y × (G ⧸ H) × (G ⧸ H) → G := fun t ↦ step (l t.1) t.2.1 t.2.2
  let s := insert a.out (Set.range z ∩ (H:Set G))
  refine ⟨s,((Set.finite_range z).inter_of_left _).insert _,
    Set.insert_subset ha (Set.inter_subset_right),?_⟩
  let D := (Subgroup.closure s).topologicalClosure
  have hs : s ⊆ D := Set.Subset.trans Subgroup.subset_closure subset_closure
  have hd : a.out ∈ D := hs (Set.mem_insert _ _)
  have hb : Subgroup.closure (Set.range l) ≤ tests H D := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨y,rfl⟩ b c he
    exact hs (Set.mem_insert_of_mem _ ⟨⟨(y,b,c),rfl⟩,he⟩)
  intro x hx
  have ht : x ∈ tests H D := closure_minimal
    (show (Subgroup.closure (Set.range l) : Set G) ⊆ tests H D from hb)
    (tests_closed ho (Subgroup.closure s).isClosed_topologicalClosure) (gen x)
  have h₁ := ht a a (H.mul_mem (H.inv_mem ha) (H.mul_mem hx ha))
  have h₂ := D.mul_mem (D.mul_mem hd h₁) (D.inv_mem hd)
  simpa [step,mul_assoc] using h₂
end BUFM.Reduction.Classes

end
end


-- Positive.GeneratorsUnderAnOpenCompactEmbedding
section


/-! # Finite generation under an embedding with open image -/
noncomputable section
namespace BUFM.Reduction.Classes
open Primes Topology
open scoped Classical
universe u v w
set_option maxHeartbeats 1800000
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] {H : Subgroup G} {Y : Type v} [Finite Y] {l : Y → G}

theorem compact_embedding [T2Space G] {F : Type w} [Group F] [TopologicalSpace F]
    [CompactSpace F] (j : F →* G) (hc : Continuous j) (hi : Function.Injective j)
    (ho : IsOpen (j.range : Set G)) (h : Marked.Generates l) :
    ∃ (Y : Type w), Finite Y ∧ ∃ t : Y → F, Marked.Generates t := by
  obtain ⟨s,hf,hs,hd⟩ := finite_schreier ho h
  let S := j ⁻¹' s
  have he : j '' S = s := Set.image_preimage_eq_of_subset hs
  refine ⟨S,(hf.preimage hi.injOn).to_subtype,Subtype.val,?_⟩
  unfold Marked.Generates
  have hs' : Set.range (Subtype.val : S → F) = S := by
    ext x
    exact ⟨fun ⟨a,ha⟩ ↦ ha ▸ a.property,fun hx ↦ ⟨⟨x,hx⟩,rfl⟩⟩
  rw [hs']
  apply (hc.isClosedEmbedding hi).isEmbedding.isInducing.dense_iff.mpr
  intro x
  rw [← Subgroup.coe_map,MonoidHom.map_closure,he]
  exact hd (show j x ∈ j.range from ⟨x,rfl⟩)
end BUFM.Reduction.Classes

end
end


-- Positive.AffineProductOfBases
section



/-! # The affine base of the product of flag schemes -/
noncomputable section
namespace BUFM.Incidence
open Matrix Pattern Ordinary IsLocalRing TameGeometry
universe u v w
set_option maxHeartbeats 1200000

variable {R S T A B K Λ E : Type u} [CommRing R] [CommRing S] [CommRing T]
    [CommRing A] [CommRing B] [CommRing K] [CommRing Λ] [Field E]
    {p : ℕ} {ι J : Type u} [Fintype ι] [DecidableEq ι] {o : J → Index ι}
    {l : K →+* R} {s : K →+* S}
set_option maxHeartbeats 2500000

namespace FlagFamily
variable {F : FlagFamily R o}

open Topology TopologicalSpace
namespace FlagSpace
variable {X : FlagSpace o l s}

namespace Affine
open scoped TensorProduct
variable {s' : K →+* A}

/-- The coordinate ring of the finite base change, given by the universal
property of the tensor product. -/
structure Product (l : K →+* R) (s : K →+* S) where
  D : Type u
  [ring : CommRing D]
  [noetherian : IsNoetherianRing D]
  j : R →+* D
  b : S →+* D
  finite : j.Finite
  triangle : b.comp s = j.comp l
  lift : ∀ {T : Type u} [CommRing T] (u : R →+* T) (a : S →+* T), a.comp s = u.comp l →
    ∃ f : D →+* T, f.comp j = u ∧ f.comp b = a
  unique : ∀ {T : Type u} [CommRing T] (f g : D →+* T),
    f.comp j = g.comp j → f.comp b = g.comp b → f = g

attribute [instance] Product.ring Product.noetherian

theorem exists_product [IsNoetherianRing R] (l : K →+* R) (s : K →+* S) (hs : s.Finite) :
    Nonempty (Product l s) := by
  letI := l.toAlgebra
  letI := s.toAlgebra
  letI : Module.Finite K S := hs
  let D := R ⊗[K] S
  let j := algebraMap R D
  let b : S →+* D := Algebra.TensorProduct.includeRight.toRingHom
  have hj (x : R) : j x = x ⊗ₜ[K] (1 : S) := rfl
  have hb (y : S) : b y = (1 : R) ⊗ₜ[K] y := rfl
  letI : IsNoetherianRing D := IsNoetherianRing.of_finite R D
  refine ⟨⟨D,j,b,?_,?_,?_,?_⟩⟩
  · have he : j.toAlgebra = (inferInstance : Algebra R D) := Algebra.algebra_ext _ _ (fun _ ↦ rfl)
    unfold RingHom.Finite
    rw [he]
    infer_instance
  · exact RingHom.ext fun x ↦ (Algebra.TensorProduct.includeRight.commutes x).trans
      (IsScalarTower.algebraMap_apply K R D x)
  · intro T _ u a h
    letI := (u.comp l).toAlgebra
    let f : R →ₐ[K] T := ⟨u,fun _ ↦ rfl⟩
    let g : S →ₐ[K] T := ⟨a,fun x ↦ DFunLike.congr_fun h x⟩
    let w := Algebra.TensorProduct.lift f g (fun _ _ ↦ Commute.all _ _)
    refine ⟨w.toRingHom,RingHom.ext fun x ↦ ?_,RingHom.ext fun y ↦ ?_⟩
    · change w (x ⊗ₜ[K] (1 : S)) = f x
      unfold w
      rw [Algebra.TensorProduct.lift_tmul,map_one,mul_one]
    · change w ((1 : R) ⊗ₜ[K] y) = g y
      unfold w
      rw [Algebra.TensorProduct.lift_tmul,map_one,one_mul]
  intro T _ f g hf hg
  ext t
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero]
  | tmul x y =>
    have he : x ⊗ₜ[K] y = j x * b y := by rw [hj,hb,Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
    rw [he,map_mul,map_mul,← RingHom.comp_apply,hf,← RingHom.comp_apply f b,hg]
    rfl
  | add x y hx hy => rw [map_add,map_add,hx,hy]

end Affine

end FlagSpace
end FlagFamily
end BUFM.Incidence

end
end
