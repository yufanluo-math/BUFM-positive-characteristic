import CoreBatch00597
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.Topology.Algebra.OpenSubgroup
import CoreBatch00589
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Fin
import CoreBatch00464
import BUFM.JacquetExhaustion
import CoreBatch00366
import CoreBatch00425
import CoreBatch00259
import CoreBatch00312
import CoreBatch00306
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring


-- CompactVolumes
section




/-! # The index of an intersection from its Haar measure -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.Reflection
open scoped Classical
open Subgroup
universe u v w
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 230000
set_option linter.unusedSectionVars false
variable {G : Type u} [Group G] {M : Type v} [Group M] {W : Type w} [Group W]

open MeasureTheory TopologicalSpace
open scoped ENNReal NNReal
variable [TopologicalSpace G] [IsTopologicalGroup G] {H J : Subgroup G}

theorem mass_finite (hc : IsCompact (H : Set G)) (ho : IsOpen (J : Set G)) :
    Finite (H ⧸ J.subgroupOf H) := by
  letI : CompactSpace H := isCompact_iff_compactSpace.mp hc
  exact (J.subgroupOf H).quotient_finite_of_isOpen (ho.preimage continuous_subtype_val)

theorem size_pos (hc : IsCompact (H : Set G)) (ho : IsOpen (J : Set G)) :
    0 < size H J :=
  Nat.card_pos_iff.mpr ⟨inferInstance,mass_finite hc ho⟩

theorem measure_factor [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    (hH : IsOpen (H : Set G)) (hc : IsCompact (H : Set G)) (ho : IsOpen (J : Set G)) :
    μ.real H = (size H J : ℝ) * μ.real (H ⊓ J : Subgroup G) := by
  let T := H ⧸ J.subgroupOf H
  letI : Finite T := mass_finite hc ho
  letI := Fintype.ofFinite T
  let V := fun q : T ↦ (fun x ↦ q.out.val⁻¹*x) ⁻¹' ((H ⊓ J : Subgroup G) : Set G)
  have test (x : G) (q : T) : x ∈ V q ↔ ∃ y : H, y.val = x ∧ (y : T) = q := by
    constructor
    · intro hx
      obtain ⟨h,h'⟩ := (mem_inf.mp (show q.out.val⁻¹*x ∈ H ⊓ J from hx))
      let y : H := ⟨x,(H.mul_mem_cancel_left (H.inv_mem q.out.property)).mp h⟩
      have e : (q.out : T) = y := QuotientGroup.eq.mpr h'
      exact ⟨y,rfl,e.symm.trans (Quotient.out_eq _)⟩
    · rintro ⟨y,rfl,rfl⟩
      have e : (((y:T).out : H) : T) = y := Quotient.out_eq _
      have e' : (y:T).out⁻¹*y ∈ J.subgroupOf H := QuotientGroup.eq.mp e
      exact mem_inf.mpr ⟨H.mul_mem (H.inv_mem ((y:T).out.property)) y.property,e'⟩
  have cover : (H : Set G) = ⋃ q, V q := by
    ext x
    rw [Set.mem_iUnion]
    simp only [test]
    exact ⟨fun h ↦ ⟨((⟨x,h⟩ : H) : T),⟨x,h⟩,rfl,rfl⟩,fun ⟨_,y,e,_⟩ ↦ e ▸ y.property⟩
  have sep : Pairwise (fun q r ↦ Disjoint (V q) (V r)) := by
    intro q r h
    refine Set.disjoint_left.mpr fun x hx hy ↦ ?_
    obtain ⟨a,ha,rfl⟩ := (test _ _).mp hx
    obtain ⟨b,hb,rfl⟩ := (test _ _).mp hy
    exact h (congrArg (fun y : H ↦ (y:T)) (Subtype.ext (ha.trans hb.symm)))
  have hm (q : T) : MeasurableSet (V q) :=
    ((hH.inter ho).preimage (continuous_const.mul continuous_id)).measurableSet
  have hn (q : T) : μ (V q) = μ (H ⊓ J : Subgroup G) := measure_preimage_mul _ _ _
  have hf (q : T) : μ (V q) ≠ ⊤ := by
    rw [hn]
    exact ((measure_mono (show ((H ⊓ J : Subgroup G) : Set G) ⊆ H from inf_le_left)).trans_lt
      hc.measure_lt_top).ne
  rw [cover,measureReal_iUnion_fintype sep hm hf]
  change _ = (Nat.card T : ℝ) * _
  simp only [Measure.real,hn,Finset.sum_const,Finset.card_univ,Nat.card_eq_fintype_card,nsmul_eq_mul]

end BUFM.PositiveBG.SignedSatake.Reflection
end

end


-- HaarRatio
section


/-! # The parabolic modulus and the ratio of the two indices -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.Reflection
open scoped Classical
open Subgroup
universe u v w
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 230000
set_option linter.unusedSectionVars false
variable {G : Type u} [Group G] {M : Type v} [Group M] {W : Type w} [Group W]

open MeasureTheory TopologicalSpace
open scoped ENNReal NNReal
variable [TopologicalSpace G] [IsTopologicalGroup G] {H J : Subgroup G}

theorem open_turn (ho : IsOpen (H : Set G)) (g : G) : IsOpen (turn H g : Set G) := by
  rw [show (turn H g : Set G) = (fun x ↦ g⁻¹*x*g) ⁻¹' H from
    Set.ext fun _ ↦ mem_turn]
  exact ho.preimage ((continuous_const.mul continuous_id).mul continuous_const)

theorem compact_turn (hc : IsCompact (H : Set G)) (g : G) : IsCompact (turn H g : Set G) :=
  hc.image ((continuous_const.mul continuous_id).mul continuous_const)

variable [LocallyCompactSpace G]

def delta (g : G) : ℝ := (Measure.modularCharacter g : ℝ)

theorem delta_pos (g : G) : 0 < delta g := Measure.modularCharacterFun_pos g

theorem delta_mul (x y : G) : delta (x*y) = delta x * delta y := by
  rw [delta,map_mul,NNReal.coe_mul]
  rfl

theorem measure_turn [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (ho : IsOpen (H : Set G)) (hc : IsCompact (H : Set G)) (g : G) :
    μ.real (turn H g) = delta g * μ.real H := by
  have h : IsCompact (closure (H : Set G)) := by rwa [(H.isClosed_of_isOpen ho).closure_eq]
  have hi : μ (turn H g) = (μ.map (· * g)) H := by
    have hm : Measurable (fun x : G ↦ x*g) := measurable_id.mul_const g
    rw [Measure.map_apply hm ho.measurableSet,
      ← measure_preimage_mul μ g⁻¹ ((· * g) ⁻¹' (H : Set G))]
    exact congrArg μ (Set.ext fun x ↦ mem_turn)
  change _ = (Measure.modularCharacterFun g : ℝ) * _
  rw [Measure.real,Measure.real,hi,Measure.measure_isMulInvariant_eq_smul_of_isCompact_closure _ μ h,
    Measure.modularCharacterFun_eq_haarScalarFactor μ g,ENNReal.smul_def,smul_eq_mul,
    ENNReal.toReal_mul,ENNReal.coe_toReal]

theorem delta_mass (ho : IsOpen (H : Set G)) (hc : IsCompact (H : Set G)) (g : G) :
    (mass H g : ℝ)*delta g = (mass H g⁻¹ : ℝ) := by
  borelize G
  let μ : Measure G := Measure.haar
  have h₁ := measure_factor μ ho hc (open_turn ho g)
  have h₂ := measure_factor μ (open_turn ho g) (compact_turn hc g) ho
  rw [reverse,inf_comm,measure_turn μ ho hc,h₁] at h₂
  have hp : 0 < μ.real (H ⊓ turn H g : Subgroup G) := by
    have h := ho.inter (open_turn ho g)
    exact ENNReal.toReal_pos (h.measure_pos μ ⟨1,H.one_mem,(turn H g).one_mem⟩).ne'
      ((measure_mono Set.inter_subset_left).trans_lt hc.measure_lt_top).ne
  apply mul_right_cancel₀ hp.ne'
  rwa [mul_comm _ (delta g),mul_assoc]

end BUFM.PositiveBG.SignedSatake.Reflection
end

end


-- ModularChart
section




/-! # Constructing the square root of the modulus from the parabolic itself -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.Reflection
open scoped Classical
open Subgroup MeasureTheory
universe u v
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 410000
set_option linter.unusedSectionVars false
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K : Subgroup G} {n : ℕ}

structure Iwasawa (K : Subgroup G) (n : ℕ) where
  P : Subgroup G
  closed : IsClosed (P : Set G)
  degree : P → Weight (Fin n)
  mul : ∀ p q, degree (p*q) = degree p + degree q
  integral : ∀ p, p.val ∈ K → degree p = 0
  iwasawa : ∀ g, ∃ p : P, ∃ k : K, g = p.val*k.val
  lift : Weight (Fin n) → P
  right : ∀ y, degree (lift y) = y
  add : ∀ x y, lift (x+y) = lift x*lift y

namespace Iwasawa
variable (I : Iwasawa K n) (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G))

abbrev H := K.comap I.P.subtype
include ho in
theorem opened : IsOpen (I.H : Set I.P) := ho.preimage continuous_subtype_val
include hc in
theorem compacted : IsCompact (I.H : Set I.P) :=
  I.closed.isClosedEmbedding_subtypeVal.isCompact_preimage hc

def space : LocallyCompactSpace I.P :=
  (I.compacted hc).locallyCompactSpace_of_mem_nhds_of_group
    ((I.opened ho).mem_nhds I.H.one_mem)

theorem origin : I.lift 0 = 1 := by
  have h := I.add 0 0
  rw [zero_add] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

def chart : Chart K (Fin n) :=
  letI := I.space ho hc
  { P := I.P
    degree := I.degree
    mul := I.mul
    integral := I.integral
    iwasawa := I.iwasawa
    lift := I.lift
    right := I.right
    half := fun y ↦ Real.sqrt (delta (I.lift y))
    positive := fun y ↦ Real.sqrt_pos.mpr (delta_pos _)
    zero := by rw [I.origin,delta,map_one,NNReal.coe_one,Real.sqrt_one]
    add := fun x y ↦ by rw [I.add,delta_mul,Real.sqrt_mul (delta_pos _).le] }

end Iwasawa

end BUFM.PositiveBG.SignedSatake.Reflection
end

end


-- ModularUnits
section


/-! # Triviality of the modulus on elements with an integral power -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.Reflection
open scoped Classical
open Subgroup MeasureTheory
universe u v
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 410000
set_option linter.unusedSectionVars false
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K : Subgroup G} {n : ℕ}

variable {H : Subgroup G} [LocallyCompactSpace G] (ho : IsOpen (H : Set G))
    (hc : IsCompact (H : Set G))

include ho hc

theorem delta_one {g : G} (hg : g ∈ H) : delta g = 1 := by
  have he := delta_mass ho hc g
  rw [mass,mass,stationary hg,stationary (H.inv_mem hg),size,relindex_self,
    Nat.cast_one,one_mul] at he
  exact he

theorem delta_power {g : G} {r : ℕ} (hr : 0 < r) (hg : g^r ∈ H) : delta g = 1 := by
  have h : delta (g^r) = 1 := delta_one ho hc hg
  rw [delta,map_pow,NNReal.coe_pow] at h
  apply (pow_left_inj₀ (delta_pos g).le zero_le_one hr.ne').mp
  rw [one_pow]
  exact h

end BUFM.PositiveBG.SignedSatake.Reflection
end

end


-- PrimitiveSubspaces
section




/-! # Equivariant primitive subspaces of a nilpotent endomorphism -/

noncomputable section
namespace BUFM.PositiveBG.DeligneSL.Chains
open Module Submodule
open scoped Classical
universe u v w
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 220000
variable {k : Type v} [Field k] {V : Type w} [AddCommGroup V] [Module k V]
    {G : Type u} [Group G] {ρ : G →* Module.End k V} {N : Module.End k V}
    {q : G →* kˣ} {m j : ℕ}

def stable (ρ : G →* Module.End k V) (P : Submodule k V) : Prop :=
  ∀ g x, x ∈ P → ρ g x ∈ P

def split (ρ : G →* Module.End k V) : Prop :=
  ∀ P, stable ρ P → ∃ Q, stable ρ Q ∧ IsCompl P Q

def covariance (ρ : G →* Module.End k V) (N : Module.End k V) (q : G →* kˣ) : Prop :=
  ∀ g x, ρ g (N x) = (q g).val ^ 2 • N (ρ g x)

theorem covariance.iterate (h : covariance ρ N q) (g : G) (i : ℕ) (x : V) :
    ρ g ((N ^ i) x) = (q g).val ^ (2*i) • (N ^ i) (ρ g x) := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,Module.End.mul_apply,ih,h,map_smul,smul_smul,Nat.mul_succ,pow_add,
      Module.End.mul_apply]

abbrev K (N : Module.End k V) (i : ℕ) := LinearMap.ker (N ^ i)
abbrev R (N : Module.End k V) (i : ℕ) := LinearMap.range N ⊓ K N i
def lower (N : Module.End k V) (j : ℕ) := K N j ⊔ R N (j+1)

theorem K_le (N : Module.End k V) (i : ℕ) : K N i ≤ K N (i+1) := by
  intro x hx
  rw [LinearMap.mem_ker,pow_succ',Module.End.mul_apply,LinearMap.mem_ker.mp hx,map_zero]

theorem lower_le (N : Module.End k V) (j : ℕ) : lower N j ≤ K N (j+1) :=
  sup_le (K_le N j) inf_le_right

theorem covariance.kernel (h : covariance ρ N q) (i : ℕ) : stable ρ (K N i) := by
  intro g x hx
  have e := h.iterate g i x
  rw [LinearMap.mem_ker.mp hx,map_zero] at e
  exact LinearMap.mem_ker.mpr ((smul_eq_zero.mp e.symm).resolve_left (pow_ne_zero _ (q g).ne_zero))

theorem covariance.image (h : covariance ρ N q) : stable ρ (LinearMap.range N) := by
  rintro g _ ⟨x,rfl⟩
  exact ⟨(q g).val ^ 2 • ρ g x,by rw [map_smul,h g]⟩

theorem covariance.prev (h : covariance ρ N q) (j : ℕ) : stable ρ (lower N j) := by
  intro g x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := mem_sup.mp hx
  rw [map_add]
  exact add_mem_sup (h.kernel _ g _ hy) ⟨h.image g _ hz.1,h.kernel _ g _ hz.2⟩

structure Primitive (N : Module.End k V) (ρ : G →* Module.End k V) (j : ℕ) where
  U : Submodule k V
  inv : stable ρ U
  inside : U ≤ K N (j+1)
  span : lower N j ⊔ U = K N (j+1)
  independent : Disjoint (lower N j) U

theorem primitive_exists (hc : covariance ρ N q) (hs : split ρ) (j : ℕ) :
    Nonempty (Primitive N ρ j) := by
  obtain ⟨W,hW,h⟩ := hs _ (hc.prev j)
  refine ⟨W ⊓ K N (j+1),fun g x hx ↦ ⟨hW g x hx.1,hc.kernel _ g x hx.2⟩,
    inf_le_right,?_,h.disjoint.mono_right inf_le_left⟩
  rw [← sup_inf_assoc_of_le W (lower_le N j),h.sup_eq_top,top_inf_eq]

end BUFM.PositiveBG.DeligneSL.Chains
end

end


-- CountPrimitiveChains
section


/-! # The second differences of the nullities count the chains -/

noncomputable section
namespace BUFM.PositiveBG.DeligneSL.Chains
open Module Submodule
open scoped Classical
universe u v w
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 220000
variable {k : Type v} [Field k] {V : Type w} [AddCommGroup V] [Module k V]
    {G : Type u} [Group G] {ρ : G →* Module.End k V} {N : Module.End k V}
    {q : G →* kˣ} {m j : ℕ}

theorem range_in_kernel (N : Module.End k V) (j : ℕ) :
    (K N (j+1)).map N = R N j := by
  have e : K N (j+1) = (K N j).comap N := by
    ext x
    rw [LinearMap.mem_ker,pow_succ,Module.End.mul_apply,mem_comap,LinearMap.mem_ker]
  rw [e,map_comap_eq]

variable [FiniteDimensional k V]

theorem rank_eq (N : Module.End k V) (j : ℕ) :
    finrank k (R N j) + finrank k (LinearMap.ker N) = finrank k (K N (j+1)) := by
  have h : LinearMap.ker N ≤ K N (j+1) := by
    intro x hx
    rw [LinearMap.mem_ker,pow_succ,Module.End.mul_apply,LinearMap.mem_ker.mp hx,map_zero]
  let P := K N (j+1)
  have hx := (N.comp P.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp,range_subtype,LinearMap.ker_comp,← finrank_map_subtype_eq,
    map_comap_eq,range_subtype,inf_eq_right.mpr h] at hx
  rw [← range_in_kernel]
  exact hx

theorem primitive_size (U : Primitive N ρ j) :
    finrank k U.U + finrank k (K N j) + finrank k (K N (j+1+1)) =
    2 * finrank k (K N (j+1)) := by
  have hx := (lower N j).finrank_sup_add_finrank_inf_eq U.U
  rw [U.span,U.independent.eq_bot,finrank_bot] at hx
  have hi : K N j ⊓ R N (j+1) = R N j := by
    rw [R,← inf_assoc,inf_right_comm,inf_eq_left.mpr (K_le N j),inf_comm]
  have hy := (K N j).finrank_sup_add_finrank_inf_eq (R N (j+1))
  rw [hi] at hy
  unfold lower at hx
  have h₁ := rank_eq N j
  have h₂ := rank_eq N (j+1)
  omega

abbrev Columns (U : ∀ j, Primitive N ρ j) (m : ℕ) :=
  (j : Fin m) → Fin (j.val+1) → (U j.val).U

theorem count_columns (U : ∀ j, Primitive N ρ j) (m : ℕ) :
    (∑ j ∈ Finset.range m, (j+1)*finrank k (U j).U) + m * finrank k (K N (m+1)) =
      (m+1)*finrank k (K N m) := by
  induction m with
  | zero =>
    have he : K N 0 = ⊥ := by
      ext x
      rw [LinearMap.mem_ker,pow_zero,Module.End.one_apply,mem_bot]
    rw [he,finrank_bot]
    simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have e := congrArg (fun r : ℕ ↦ (m+1)*r) (primitive_size (U m))
    dsimp at e
    linarith

theorem dim_columns (U : ∀ j, Primitive N ρ j) (hm : N ^ m = 0) :
    finrank k (Columns U m) = finrank k V := by
  have hh := count_columns U m
  have h₁ : K N m = ⊤ := by rw [K,hm,LinearMap.ker_zero]
  have h₂ : K N (m+1) = ⊤ := top_unique (h₁ ▸ K_le N m)
  rw [h₁,h₂,finrank_top] at hh
  unfold Columns
  rw [Module.finrank_pi_fintype]
  simp_rw [Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul]
  rw [← Fin.sum_univ_eq_sum_range] at hh
  linarith

end BUFM.PositiveBG.DeligneSL.Chains
end

end


-- PrimitiveChainSum
section



/-! # The sum of all primitive chains and its shift -/

noncomputable section
namespace BUFM.PositiveBG.DeligneSL.Chains
open Module Submodule
open scoped Classical
universe u v w
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 220000
variable {k : Type v} [Field k] {V : Type w} [AddCommGroup V] [Module k V]
    {G : Type u} [Group G] {ρ : G →* Module.End k V} {N : Module.End k V}
    {q : G →* kˣ} {m j : ℕ}

def step {W : Type*} [Zero W] (x : Fin (j+1) → W) (i : Fin (j+1)) : W :=
  Fin.cases 0 (fun a ↦ x a.castSucc) i

@[simp] theorem step_zero {W : Type*} [Zero W] (x : Fin (j+1) → W) :
    step x 0 = 0 := rfl

@[simp] theorem step_succ {W : Type*} [Zero W] (x : Fin (j+1) → W) (i : Fin j) :
    step x i.succ = x i.castSucc := by simp [step]

def row (P : Primitive N ρ j) : (Fin (j+1) → P.U) →ₗ[k] V where
  toFun x := ∑ i : Fin (j+1), (N ^ i.val) (x i).val
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum]

theorem row_step (P : Primitive N ρ j) (x : Fin (j+1) → P.U) :
    row P (step x) = N (row P x) := by
  change (∑ i : Fin (j+1), (N ^ i.val) (step x i).val) =
    N (∑ i : Fin (j+1), (N ^ i.val) (x i).val)
  have hz : (N ^ (j+1)) (x (Fin.last j)).val = 0 :=
    P.inside (x (Fin.last j)).prop
  rw [map_sum,Fin.sum_univ_succ,Fin.sum_univ_castSucc (fun i : Fin (j+1) ↦ N ((N ^ i.val) (x i).val))]
  simp only [step_zero,ZeroMemClass.coe_zero,map_zero,zero_add,Fin.val_last,← Module.End.mul_apply,
    ← pow_succ',hz,add_zero,Fin.coe_castSucc,step_succ,Fin.val_succ]

theorem row_first (P : Primitive N ρ j) (x : P.U) :
    row P (Pi.single (0 : Fin (j+1)) x) = x.val := by
  change ∑ i : Fin (j+1), (N ^ i.val) ((Pi.single 0 x : Fin (j+1) → P.U) i).val = _
  rw [Finset.sum_eq_single 0]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · simp

def total (U : ∀ j, Primitive N ρ j) (m : ℕ) : Columns U m →ₗ[k] V where
  toFun x := ∑ j : Fin m, row (U j.val) (x j)
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum]

variable (U : ∀ j, Primitive N ρ j)

theorem total_step (x : Columns U m) :
    total U m (fun j ↦ step (x j)) = N (total U m x) := by
  change (∑ j : Fin m, row (U j.val) (step (x j))) =
    N (∑ j : Fin m, row (U j.val) (x j))
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ row_step _ _

theorem total_first (hj : j < m) : (U j).U ≤ LinearMap.range (total U m) := by
  intro x hx
  let a : Fin m := ⟨j,hj⟩
  let y : Fin (a.val+1) → (U a.val).U := Pi.single 0 ⟨x,hx⟩
  let z : Columns U m := Pi.single a y
  refine ⟨z,?_⟩
  change (∑ b : Fin m, row (U b.val) (z b)) = x
  rw [Finset.sum_eq_single a]
  · rw [show z a = y from Pi.single_eq_same _ _]
    exact row_first _ _
  · intro b _ hb
    rw [show z b = 0 by simp [z,hb],map_zero]
  · simp

theorem total_stable (m : ℕ) (x : V) (hx : x ∈ LinearMap.range (total U m)) :
    N x ∈ LinearMap.range (total U m) := by
  obtain ⟨y,rfl⟩ := hx
  exact ⟨_,total_step U y⟩

end BUFM.PositiveBG.DeligneSL.Chains
end

end


-- PrimitiveCoordinates
section


/-! # From spanning modulo the image to a chain isomorphism -/

noncomputable section
namespace BUFM.PositiveBG.DeligneSL.Chains
open Module Submodule
open scoped Classical
universe u v w
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 220000
variable {k : Type v} [Field k] {V : Type w} [AddCommGroup V] [Module k V]
    {G : Type u} [Group G] {ρ : G →* Module.End k V} {N : Module.End k V}
    {q : G →* kˣ} {m j : ℕ}

variable (U : ∀ j, Primitive N ρ j)

theorem modulo_range {i : ℕ} (hi : i ≤ m) :
    K N i ≤ LinearMap.range N ⊔ LinearMap.range (total U m) := by
  induction i with
  | zero =>
    intro x hx
    rw [LinearMap.mem_ker,pow_zero,Module.End.one_apply] at hx
    rw [hx]
    exact zero_mem _
  | succ i ih =>
    rw [← (U i).span,lower]
    exact sup_le (sup_le (ih (Nat.le_of_succ_le hi)) (inf_le_left.trans le_sup_left))
      ((total_first U hi).trans le_sup_right)

theorem pow_stable (m : ℕ) (i : ℕ) (x : V) (h : x ∈ LinearMap.range (total U m)) :
    (N ^ i) x ∈ LinearMap.range (total U m) := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [pow_succ',Module.End.mul_apply]
    exact total_stable U m _ ih

theorem span_total (hm : N ^ m = 0) : Function.Surjective (total U m) := by
  have decomp (x : V) : x ∈ LinearMap.range N ⊔ LinearMap.range (total U m) :=
    modulo_range U (le_refl m) (LinearMap.mem_ker.mpr (by rw [hm,LinearMap.zero_apply]))
  have descend (i : ℕ) (hi : i ≤ m) : ∀ x, (N ^ i) x ∈ LinearMap.range (total U m) := by
    induction hi using Nat.decreasingInduction with
    | self =>
      intro x
      rw [hm,LinearMap.zero_apply]
      exact zero_mem _
    | of_succ i _ ih =>
      intro x
      obtain ⟨_,⟨y,rfl⟩,z,hz,rfl⟩ := mem_sup.mp (decomp x)
      rw [map_add]
      have hy := ih y
      rw [pow_succ,Module.End.mul_apply] at hy
      exact add_mem hy (pow_stable U m i z hz)
  intro x
  have h := descend 0 (Nat.zero_le _) x
  rw [pow_zero,Module.End.one_apply] at h
  exact h

variable [FiniteDimensional k V]

def flatten (hm : N ^ m = 0) : Columns U m ≃ₗ[k] V :=
  LinearEquiv.ofBijective (total U m)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (dim_columns U hm)).mpr
      (span_total U hm), span_total U hm⟩

theorem flatten_step (hm : N ^ m = 0) (x : Columns U m) :
    flatten U hm (fun j ↦ step (x j)) = N (flatten U hm x) :=
  total_step U x

end BUFM.PositiveBG.DeligneSL.Chains
end

end


-- SmallWeilImage
section



/-! # Complete reducibility through the image of a large group -/

noncomputable section
namespace BUFM.PositiveBG.DeligneSL.Chains
open Module Submodule
open scoped Classical
universe u v w
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 220000
variable {k : Type v} [Field k] {V : Type w} [AddCommGroup V] [Module k V]
    {G : Type u} [Group G] {ρ : G →* Module.End k V} {N : Module.End k V}
    {q : G →* kˣ} {m j : ℕ}

open Isobaric

/-- Pass to two images in the universe of the coefficients before using the
finite orbit average. No lift of the field or of the representation is needed. -/
theorem split_on_image {G I : Type u} [Group G] [Group I] {H F W : Type v}
    [Group H] [Field F] [CharZero F] [AddCommGroup W] [Module F W]
    (r : H →* Module.End F W) (f : G →* H) (i : I →* G) (a : G)
    (hn : ∀ g t, ∃ s, i s = g * i t * g⁻¹)
    (hg : ∀ B : Subgroup G, (∀ t, i t ∈ B) → a ∈ B → ∀ g, g ∈ B)
    (hf : (Set.range (f.comp i)).Finite) (ha : (r (f a)).IsSemisimple) :
    split (r.comp f) := by
  let s := f.rangeRestrict
  let J := (s.comp i).range
  let t := r.comp f.range.subtype
  have hnormal (g : f.range) (z : J) : ∃ u : J, J.subtype u = g * J.subtype z * g⁻¹ := by
    obtain ⟨b,rfl⟩ := MonoidHom.rangeRestrict_surjective f g
    obtain ⟨c,hc⟩ := z.2
    obtain ⟨x,hx⟩ := hn b c
    refine ⟨(s.comp i).rangeRestrict x,?_⟩
    change s (i x) = s b * z.val * (s b)⁻¹
    rw [hx,map_mul,map_mul,map_inv]
    rw [← hc]
    rfl
  have hgen (B : Subgroup f.range) (hi : ∀ z : J, J.subtype z ∈ B)
      (h : s a ∈ B) (g : f.range) : g ∈ B := by
    obtain ⟨b,rfl⟩ := MonoidHom.rangeRestrict_surjective f g
    exact hg (B.comap s) (fun x ↦ hi ((s.comp i).rangeRestrict x)) h b
  have hfin : (Set.range (t.comp J.subtype)).Finite := by
    apply (hf.image r).subset
    rintro _ ⟨z,rfl⟩
    obtain ⟨c,hc⟩ := z.2
    refine ⟨_,⟨c,rfl⟩,?_⟩
    change r (f (i c)) = r z.val.val
    rw [← hc]
    rfl
  have hss : (t (s a)).IsSemisimple := ha
  intro U hu
  have hs : TraceCriterion.Stable t U := by
    intro g
    obtain ⟨b,rfl⟩ := MonoidHom.rangeRestrict_surjective f g
    exact hu b
  obtain ⟨P,hP,hc⟩ := FrobeniusAction.split hnormal hgen hfin hss U hs
  exact ⟨P,fun g ↦ hP (s g),hc⟩

end BUFM.PositiveBG.DeligneSL.Chains
end

end


-- SmoothAction
section



/-! # Smooth actions and finite orbit sets on compact subsets -/

noncomputable section
namespace BUFM.Jacquet.Factors
open Module
open scoped Classical
universe u
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000
set_option linter.unusedSectionVars false
variable {F V H : Type u} [Field F] [AddCommGroup V] [Module F V] [Group H]
  {r : H →* End F V} {x y : V}

open Filter Topology
variable [TopologicalSpace H] [IsTopologicalGroup H]

def LocallyFixed (r : H →* End F V) : Prop :=
  ∀ x, ∀ᶠ g in 𝓝 (1:H), r g x = x

def stabilizer (r : H →* End F V) (x : V) : Subgroup H where
  carrier := {g | r g x = x}
  one_mem' := by rw [Set.mem_setOf_eq,map_one]; rfl
  mul_mem' := fun {a b} ha hb ↦ by
    change r (a*b) x = x
    rw [map_mul,End.mul_apply,hb,ha]
  inv_mem' := fun {a} ha ↦ by
    have h := congrArg (r a⁻¹) (show r a x = x from ha)
    rw [← End.mul_apply,← map_mul,inv_mul_cancel,map_one,End.one_apply] at h
    exact h.symm

theorem LocallyFixed.open_fix (h : LocallyFixed r) (x : V) :
    ∃ U : OpenSubgroup H, ∀ g ∈ U, r g x = x := by
  have he : IsOpen (stabilizer r x : Set H) :=
    Subgroup.isOpen_of_mem_nhds _ (g:=1) (h x)
  exact ⟨⟨stabilizer r x,he⟩,fun _ hg ↦ hg⟩

theorem LocallyFixed.pull {J : Type u} [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
    (h : LocallyFixed r) (f : J →* H) (hf : Continuous f) : LocallyFixed (r.comp f) := by
  have ht : Tendsto f (𝓝 1) (𝓝 1) := by simpa using hf.tendsto 1
  exact fun x ↦ ht.eventually (h x)

theorem LocallyFixed.compact (h : LocallyFixed r) (K : Subgroup H)
    (hk : IsCompact (K : Set H)) : Smooth (r.comp K.subtype) := by
  haveI := isCompact_iff_compactSpace.mp hk
  exact smooth_of_open _ (h.pull K.subtype continuous_subtype_val).open_fix

theorem LocallyFixed.constant (h : LocallyFixed r) (x : V) :
    IsLocallyConstant (fun g ↦ r g x) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro a
  have ht : Tendsto (fun b ↦ a⁻¹*b) (𝓝 a) (𝓝 1) := by
    simpa using (continuous_const.mul continuous_id : Continuous (fun b ↦ a⁻¹*b)).tendsto a
  filter_upwards [ht.eventually (h x)] with b hb
  have he := congrArg (r a) hb
  simpa only [← End.mul_apply,← map_mul,mul_inv_cancel_left] using he

end BUFM.Jacquet.Factors
end

end


-- ScalarOnSimple
section





/-! # Central characters and smoothness of simple constituents -/

noncomputable section
namespace BUFM.Jacquet.Factors
open Matrix Control Control.Panel
open scoped Classical
universe u
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 430000
set_option linter.unusedSectionVars false
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}}

open Parabolic.Blocks Module
variable {F V : Type u} [Field F] [AddCommGroup V] [Module F V]
    {r : GL ι P.F →* End F V}

theorem character (h : ProductFactor.Absolute r) :
    ∃ a : P.Fˣ →* F, ∀ z y, r (scalarElement ι P.F z) y = a z • y := by
  have hs (z : P.Fˣ) (g : GL ι P.F) : Commute (scalarElement ι P.F z) g :=
    Units.ext (Matrix.scalar_commute z.val (fun _ ↦ Commute.all _ _) g.val).eq
  choose a ha using fun z ↦ h.scalar (r (scalarElement ι P.F z))
    (fun g y ↦ DFunLike.congr_fun ((hs z g).map r).eq y)
  obtain ⟨x,hx⟩ := h.nonzero
  refine ⟨⟨⟨a,?_⟩,?_⟩,ha⟩
  · apply smul_left_injective F hx
    dsimp only
    rw [← ha,map_one,map_one,End.one_apply,one_smul]
  intro z t
  change a (z*t) = a z * a t
  apply smul_left_injective F hx
  dsimp only
  rw [← ha,map_mul,map_mul,End.mul_apply,ha z,ha t,smul_smul]

variable [TopologicalSpace P.F] [IsTopologicalRing P.F]

theorem restricted_smooth {D : Submodule F V} (hd : Preserved r D)
    (hr : LocallyFixed r) (hs : ProductFactor.Absolute hd.subaction) :
    Frame.IrreducibleSmooth (P:=P) hd.subaction := by
  obtain ⟨v,hv⟩ := hs.nonzero
  refine ⟨nontrivial_of_ne _ _ hv,?_,hs.simple⟩
  intro w
  obtain ⟨U,hU⟩ := hr.open_fix w.val
  exact ⟨U,fun g hg ↦ Subtype.ext (hU g hg)⟩

end BUFM.Jacquet.Factors
end

end


-- SmoothReciprocity
section



/-! # Embedding by evaluation of a nonzero map on a parabolic subgroup -/

noncomputable section
namespace BUFM.Jacquet.Factors
open Module
open scoped Classical
universe u
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000
set_option linter.unusedSectionVars false
variable {F V H : Type u} [Field F] [AddCommGroup V] [Module F V] [Group H]
  {r : H →* End F V} {x y : V}

open Filter Topology Parabolic
variable {W : Type u} [AddCommGroup W] [Module F W] [TopologicalSpace H]
    [IsTopologicalGroup H] {B : Subgroup H} {s : B →* End F W}

theorem Simple.embed (h : Simple r) (hr : LocallyFixed r)
    (L : V →ₗ[F] W) (hne : ∃ x, L x ≠ 0)
    (hc : ∀ p : B, ∀ x, L (r p.val x) = s p (L x)) :
    ∃ f : V →ₗ[F] smoothVectors s, Function.Injective f ∧
      ∀ g x, f (r g x) = Parabolic.translate s g (f x) := by
  let A : V →ₗ[F] (H → W) := LinearMap.pi fun g ↦ L.comp (r g)
  have hf (x : V) : A x ∈ smoothVectors s := by
    constructor
    · intro p g
      change L (r (p.val*g) x) = s p (L (r g x))
      rw [map_mul,End.mul_apply,hc]
    filter_upwards [hr x] with a ha
    intro g
    change L (r (g*a) x) = L (r g x)
    rw [map_mul,End.mul_apply,ha]
  let f := A.codRestrict _ hf
  have he (g x) : f (r g x) = Parabolic.translate s g (f x) := by
    apply Subtype.ext
    funext t
    change L (r t (r g x)) = L (r (t*g) x)
    rw [map_mul,End.mul_apply]
  refine ⟨f,LinearMap.ker_eq_bot.mp ?_,he⟩
  have hi : Stable r (LinearMap.ker f) := by
    intro g x hx
    rw [LinearMap.mem_ker,he,LinearMap.mem_ker.mp hx,map_zero]
  refine (h _ hi).resolve_right fun ht ↦ ?_
  obtain ⟨z,hz⟩ := hne
  have hq := LinearMap.mem_ker.mp (show z ∈ LinearMap.ker f by rw [ht]; trivial)
  have hx : L (r 1 z) = 0 := congrArg (fun u : smoothVectors s ↦ u.val 1) hq
  exact hz (by simpa using hx)

end BUFM.Jacquet.Factors
end

end


-- HeckeLevelComparison
section



/-! # Fixed spaces and normalized double coset operators across a group isomorphism -/
noncomputable section
namespace BUFM.PositiveBG.CongruenceTest
open scoped Classical
open SignedSatake BUFM.Control.Adeles.SphericalHecke
universe u
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 290000
variable {G M V W : Type u} [Group G] [Group M]
  [AddCommGroup V] [Module (ULift.{u} ℂ) V]
  [AddCommGroup W] [Module (ULift.{u} ℂ) W]
  {H : Subgroup G} {K : Subgroup M} {e : G ≃* M}
  {r : G →* Module.End (ULift.{u} ℂ) V} {s : M →* Module.End (ULift.{u} ℂ) W}

def fixed (H : Subgroup G) (r : G →* Module.End (ULift.{u} ℂ) V) :
    Submodule (ULift.{u} ℂ) V where
  carrier := {v | ∀ k : H, r k.val v = v}
  zero_mem' _ := map_zero _
  add_mem' := by
    intro x y hx hy k
    rw [map_add,hx k,hy k]
  smul_mem' := by
    intro c x hx k
    rw [map_smul,hx k]

theorem fixed_map (h : ∀ g, e g ∈ K ↔ g ∈ H) (A : V ≃ₗ[ULift.{u} ℂ] W)
    (ha : ∀ g v, A (r g v) = s (e g) (A v)) :
    (fixed H r).map A.toLinearMap = fixed K s := by
  ext w
  constructor
  · rintro ⟨v,hv,rfl⟩ k
    change s k.val (A v) = A v
    obtain ⟨a,he⟩ := e.surjective k.val
    rw [← he,← ha,hv ⟨a,(h a).mp (he.symm ▸ k.prop)⟩]
  intro hw
  obtain ⟨v,rfl⟩ := A.surjective w
  refine ⟨v,?_,rfl⟩
  intro k
  apply A.injective
  rw [ha]
  exact hw ⟨_,(h _).mpr k.prop⟩

theorem cells (h : ∀ g, e g ∈ K ↔ g ∈ H) (t g : G) :
    cell K (e t) (e g) ↔ cell H t g := by
  constructor
  · rintro ⟨a,b,he⟩
    obtain ⟨x,hx⟩ := e.surjective a.val
    obtain ⟨y,hy⟩ := e.surjective b.val
    refine ⟨⟨x,(h x).mp (hx.symm ▸ a.prop)⟩,⟨y,(h y).mp (hy.symm ▸ b.prop)⟩,e.injective ?_⟩
    change e g = e (x*t*y)
    rw [map_mul,map_mul,hx,hy,he]
  rintro ⟨a,b,rfl⟩
  exact ⟨⟨e a.val,(h _).mpr a.prop⟩,⟨e b.val,(h _).mpr b.prop⟩, by rw [map_mul,map_mul]⟩

variable [TopologicalSpace G] [ContinuousMul G] [TopologicalSpace M] [ContinuousMul M]

omit [ContinuousMul G] [ContinuousMul M] in
theorem convolution (h : ∀ g, e g ∈ K ↔ g ∈ H) (A : V ≃ₗ[ULift.{u} ℂ] W)
    (ha : ∀ g v, A (r g v) = s (e g) (A v)) (T : Test H) (S : Test K)
    (he : ∀ g, S.value (e g) = T.value g) (v : V) (hv : ∀ k : K, s k.val (A v) = A v) :
    A (T.act r v) = S.act s (A v) := by
  let f : (G ⧸ H) ≃ (M ⧸ K) := Quotient.congr e.toEquiv (fun a b ↦ by
    rw [QuotientGroup.leftRel_apply,QuotientGroup.leftRel_apply]
    simpa using (h (a⁻¹ * b)).symm)
  let F (q : M ⧸ K) := (ULift.up (S.value q.out) : ULift.{u} ℂ) • s q.out (A v)
  have ht (q : G ⧸ H) :
      A ((ULift.up (T.value q.out) : ULift.{u} ℂ) • r q.out v) = F (f q) := by
    have ho : (e q.out : M ⧸ K) = (f q).out :=
      (congrArg f (Quotient.out_eq q)).trans (Quotient.out_eq (f q)).symm
    rw [map_smul,ha,← he]
    exact S.coset_term s (A v) hv ho
  change A.toLinearMap.toAddMonoidHom (∑ᶠ q : G ⧸ H,
    (ULift.up (T.value q.out) : ULift.{u} ℂ) • r q.out v) = ∑ᶠ q, F q
  rw [AddMonoidHom.map_finsum_of_injective _ (show Function.Injective A.toLinearMap.toAddMonoidHom
    from A.injective)]
  exact (congrArg finsum (funext ht)).trans (finsum_comp_equiv f)

def operator (hc : IsCompact (H : Set G)) (ho : IsOpen (H : Set G))
    (r : G →* Module.End (ULift.{u} ℂ) V) (t : G) (v : fixed H r) : fixed H r :=
  ⟨((indicator hc t).evaluation ho).sum
    (fun g c ↦ (ULift.up c : ULift.{u} ℂ) • r g v.val),by
      rw [Test.act_eq]
      exact (indicator hc t).act_fixed r v.val v.prop⟩

theorem transfer (h : ∀ g, e g ∈ K ↔ g ∈ H)
    (hc : IsCompact (H : Set G)) (ho : IsOpen (H : Set G))
    (kc : IsCompact (K : Set M)) (ko : IsOpen (K : Set M))
    (A : V ≃ₗ[ULift.{u} ℂ] W) (ha : ∀ g v, A (r g v) = s (e g) (A v)) :
    ∃ E : fixed H r ≃ₗ[ULift.{u} ℂ] fixed K s, ∀ t v,
      E (operator hc ho r t v) = operator kc ko s (e t) (E v) := by
  let E := A.ofSubmodules _ _ (fixed_map h A ha)
  refine ⟨E,fun t v ↦ Subtype.ext ?_⟩
  change A (operator hc ho r t v).val = (operator kc ko s (e t) (E v)).val
  simp only [operator, Test.act_eq]
  exact convolution h A ha (indicator hc t) (indicator kc (e t)) (fun g ↦ by simp only [indicator,cells h]) v.val (E v).prop

end BUFM.PositiveBG.CongruenceTest
end
end


-- JrLLCHeckeSupport
section


/-! # From individual double cosets to a full Hecke module -/
noncomputable section
namespace BUFM.PositiveBG.CongruenceTest
open scoped Classical
open SignedSatake BUFM.Control.Adeles.SphericalHecke
universe u
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 290000
variable {G M V W : Type u} [Group G] [Group M]
  [AddCommGroup V] [Module (ULift.{u} ℂ) V]
  [AddCommGroup W] [Module (ULift.{u} ℂ) W]
  {H : Subgroup G} {K : Subgroup M} {e : G ≃* M}
  {r : G →* Module.End (ULift.{u} ℂ) V} {s : M →* Module.End (ULift.{u} ℂ) W}


variable [TopologicalSpace G] [TopologicalSpace M] [ContinuousMul G] [ContinuousMul M]
namespace Journal

def integrate (r : G →* Module.End (ULift.{u} ℂ) V) (T : Test H)
    (v : fixed H r) : fixed H r :=
  ⟨T.act r v.val, T.act_fixed r v.val v.prop⟩

theorem cosetIntegral (hc : IsCompact (H : Set G)) (ho : IsOpen (H : Set G))
    (t : G) (v : fixed H r) : integrate r (indicator hc t) v = operator hc ho r t v :=
  Subtype.ext ((indicator hc t).act_eq r v.val ho).symm

theorem integrate_add (ho : IsOpen (H : Set G)) (T U : Test H) (c : ℂ)
    (v : fixed H r) :
    integrate r (plus ho T U c) v =
      integrate r T v + (ULift.up c : ULift.{u} ℂ) • integrate r U v := by
  apply Subtype.ext
  let f (T : Test H) (q : G ⧸ H) := (ULift.up (T.value q.out) : ULift.{u} ℂ) • r q.out v.val
  have hf (A : Test H) : (Function.support (f A)).Finite := by
    refine (A.finite ho).subset fun q hq h ↦ hq ?_
    change A.value q.out = 0 at h
    unfold f
    rw [h,show (ULift.up (0 : ℂ) : ULift.{u} ℂ) = 0 from rfl,zero_smul]
  have he (q : G ⧸ H) :
      f (plus ho T U c) q = f T q + (ULift.up c : ULift.{u} ℂ) • f U q := by
    change ((ULift.up (T.value q.out) : ULift.{u} ℂ) +
        ULift.up c * ULift.up (U.value q.out)) • r q.out v.val = _
    rw [add_smul,mul_smul]
  change (∑ᶠ q, f (plus ho T U c) q) =
    (∑ᶠ q, f T q) + (ULift.up c : ULift.{u} ℂ) • (∑ᶠ q, f U q)
  rw [smul_finsum' _ (hf U),funext he]
  apply finsum_add_distrib (hf T)
  exact (hf U).subset fun q hq h ↦ hq (by simp only [h,smul_zero])

omit [ContinuousMul G] in
theorem integrate_zero (T : Test H) (h : ∀ g, T.value g = 0) (v : fixed H r) :
    integrate r T v = 0 := by
  apply Subtype.ext
  change T.act r v.val = 0
  simp only [Test.act,h,show (ULift.up (0 : ℂ) : ULift.{u} ℂ) = 0 from rfl,zero_smul,
    finsum_zero]

omit [ContinuousMul G] in
theorem constant_on (T : Test H) {t g : G} (h : cell H t g) :
    T.value g = T.value t := by
  obtain ⟨a,b,rfl⟩ := h
  rw [T.right,T.left]

theorem support_decreases (ho : IsOpen (H : Set G)) (hc : IsCompact (H : Set G))
    (T : Test H) (t : G) (ht : T.value t ≠ 0) :
    ((plus ho T (indicator hc t) (-T.value t)).coefficients ho).support.card <
    (T.coefficients ho).support.card := by
  let X := plus ho T (indicator hc t) (-T.value t)
  have cancel (g : G) (h : cell H t g) : X.value g = 0 := by
    change T.value g + -T.value t * (if cell H t g then (1:ℂ) else 0) = 0
    rw [if_pos h,constant_on T h,mul_one,add_neg_cancel]
  have hs : (X.coefficients ho).support ⊆ (T.coefficients ho).support := by
    intro q h
    rw [Finsupp.mem_support_iff] at h ⊢
    change X.value q.out ≠ 0 at h
    change T.value q.out ≠ 0
    by_cases e : cell H t q.out
    · exact False.elim (h (cancel _ e))
    simpa only [X,plus,indicator,if_neg e,mul_zero,add_zero] using h
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset hs).mpr
  let q : G ⧸ H := t
  have hq : cell H t q.out := by
    have hh : t⁻¹ * q.out ∈ H := QuotientGroup.eq.mp (Quotient.out_eq q).symm
    exact ⟨1,⟨t⁻¹*q.out,hh⟩,by simp⟩
  refine ⟨q,Finsupp.mem_support_iff.mpr ?_,?_⟩
  · change T.value q.out ≠ 0
    rwa [constant_on T hq]
  · exact fun h ↦ (Finsupp.mem_support_iff.mp h) (cancel q.out hq)

end Journal
end BUFM.PositiveBG.CongruenceTest
end

end


-- JrLLCAllHecke
section


/-! # Hecke modules under isomorphism of the ground field -/
noncomputable section
namespace BUFM.PositiveBG.CongruenceTest
open scoped Classical
open SignedSatake BUFM.Control.Adeles.SphericalHecke
universe u
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 290000
variable {G M V W : Type u} [Group G] [Group M]
  [AddCommGroup V] [Module (ULift.{u} ℂ) V]
  [AddCommGroup W] [Module (ULift.{u} ℂ) W]
  {H : Subgroup G} {K : Subgroup M} {e : G ≃* M}
  {r : G →* Module.End (ULift.{u} ℂ) V} {s : M →* Module.End (ULift.{u} ℂ) W}


variable [TopologicalSpace G] [TopologicalSpace M] [ContinuousMul G] [ContinuousMul M]
namespace Journal

theorem all_tests (ho : IsOpen (H : Set G)) (hc : IsCompact (H : Set G))
    (ko : IsOpen (K : Set M)) (kc : IsCompact (K : Set M))
    (h : ∀ g, e g ∈ K ↔ g ∈ H)
    (E : fixed H r ≃ₗ[ULift.{u} ℂ] fixed K s)
    (he : ∀ t v, E (operator hc ho r t v) = operator kc ko s (e t) (E v))
    (T : Test H) (U : Test K) (hu : ∀ g, U.value (e g) = T.value g)
    (v : fixed H r) : E (integrate r T v) = integrate s U (E v) := by
  by_cases hz : ∀ g, T.value g = 0
  · have hw (m : M) : U.value m = 0 := by
      obtain ⟨g,rfl⟩ := e.surjective m
      exact (hu g).trans (hz g)
    rw [integrate_zero T hz,integrate_zero U hw,map_zero]
  obtain ⟨t,ht⟩ := not_forall.mp hz
  let c := -T.value t
  have h' (g : G) : (plus ko U (indicator kc (e t)) c).value (e g) =
      (plus ho T (indicator hc t) c).value g := by
    simp only [plus,indicator,hu,cells h]
  have eq := all_tests ho hc ko kc h E he _ _ h' v
  rw [integrate_add,integrate_add,map_add,map_smul,cosetIntegral hc ho,
    cosetIntegral kc ko,he] at eq
  exact add_right_cancel eq
termination_by (T.coefficients ho).support.card
decreasing_by exact support_decreases ho hc T t ht

end Journal
end BUFM.PositiveBG.CongruenceTest
end

end


-- DividedPowerCurve
section






/-! # Divided powers on the rational normal curve -/

noncomputable section
namespace BUFM.PositiveBG.DeligneSL.Strings
open Module
open scoped Classical
universe u v
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 270000
variable {d : ℕ}

abbrev Line (d : ℕ) := Fin (d+1) → ℂ

def fact (i : ℕ) : ℂ := (i.factorial : ℂ)

theorem fact_ne (i : ℕ) : fact i ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

theorem fact_next (i : ℕ) : fact (i+1) = (i+1 : ℂ) * fact i := by
  simp [fact,Nat.factorial_succ]

def curve (d : ℕ) (x y : ℂ) : Line d :=
  fun i ↦ x ^ i.val * y ^ (d-i.val) / fact i.val

def combine (d : ℕ) : Module.End ℂ (Line d) where
  toFun a := ∑ i : Fin (d+1), a i • curve d (i.val : ℂ) 1
  map_add' a b := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' a b := by simp [Finset.smul_sum,smul_smul]

theorem combine_inj (d : ℕ) : Function.Injective (combine d) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  have he : Function.Injective (fun j : Fin (d+1) ↦ (j.val : ℂ)) :=
    fun i j h ↦ Fin.ext (Nat.cast_injective (R:=ℂ) h)
  apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero he
  intro i
  have h := congrFun ha i
  change (∑ j : Fin (d+1), a j • curve d (j.val : ℂ) 1) i = 0 at h
  simp only [Finset.sum_apply,Pi.smul_apply,curve,smul_eq_mul,one_pow,mul_one,← mul_div_assoc,
    div_eq_mul_inv,← mul_assoc,← Finset.sum_mul] at h
  exact (mul_eq_zero.mp h).resolve_right (inv_ne_zero (fact_ne _))

theorem expand (x : Line d) : ∃ a : Line d, x = ∑ i : Fin (d+1), a i • curve d (i.val : ℂ) 1 := by
  obtain ⟨a,ha⟩ := (LinearMap.injective_iff_surjective.mp (combine_inj d)) x
  exact ⟨a,ha.symm⟩

theorem ext {W : Type*} [AddCommGroup W] [Module ℂ W] {A B : Line d →ₗ[ℂ] W}
    (h : ∀ x y, A (curve d x y) = B (curve d x y)) : A = B := by
  apply LinearMap.ext
  intro v
  obtain ⟨a,rfl⟩ := expand v
  simp_rw [map_sum,map_smul,h]

def attachX (d : ℕ) : Line (d+1) →ₗ[ℂ] Line d :=
  LinearMap.pi fun i ↦ ((i.val : ℂ)+1) • (LinearMap.proj i.succ : Line (d+1) →ₗ[ℂ] ℂ)

def attachY (d : ℕ) : Line (d+1) →ₗ[ℂ] Line d :=
  LinearMap.pi fun i ↦ LinearMap.proj i.castSucc

theorem curveX (d : ℕ) (x y : ℂ) :
    attachX d (curve (d+1) x y) = x • curve d x y := by
  funext i
  change ((i.val : ℂ)+1) * curve _ x y i.succ = x * curve _ x y i
  have hn : (i.val : ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero i.val)
  simp only [curve,Fin.val_succ,Nat.succ_sub_succ_eq_sub,fact_next,pow_succ]
  field_simp [fact_ne,hn]
  ring

theorem curveY (d : ℕ) (x y : ℂ) :
    attachY d (curve (d+1) x y) = y • curve d x y := by
  funext i
  change curve _ x y i.castSucc = y * curve _ x y i
  have he : d+1-i.val = d-i.val+1 := by omega
  simp only [curve,Fin.coe_castSucc,he,pow_succ]
  ring

end BUFM.PositiveBG.DeligneSL.Strings
end

end
