import UnitaryMiddle
import CoreBatch00650
import CoreBatch00660
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import CoreBatch00638
import CoreBatch00668
import CoreBatch00621
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Connected.Clopen


-- IntegralIwasawa
section


/-! # Iwasawa decomposition by integral elimination in the middle matrix -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.Reflection
open scoped Classical
universe u v
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 220000
variable {n : ℕ} {s : Weight (Fin n) → Weight (Fin n)}
open Topology Filter
set_option linter.unusedSectionVars false
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K : Subgroup G} {ho : IsOpen (K : Set G)} {hc : IsCompact (K : Set G)}

open Matrix HalfCuts UpperImage
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 540000
namespace Hyperbolic
variable {N c : ℕ}
attribute [local instance 4000] coordinateOrder
namespace Model
variable (M : Model K n)
local notation "w" => opposite M.σ
local notation "I" => Fin M.N
local notation "A" => M.ρ

variable {g : G} {r : ℕ}

theorem reduced_next (hg : M.reduced g (r+1))
    (h : ∀ b : I, b.val = r → w b < b →
      ∀ i j : I, M.interval r i → M.interval r j → j < i →
      (i = b ∨ w j = b) → A g i j = 0) :
    M.reduced g r := by
  intro i j hji h'
  by_cases hi : r < i.val
  · exact hg i j hji (.inl hi)
  by_cases hj : r < (w j).val
  · exact hg i j hji (.inr hj)
  have ei : i.val ≤ r := le_of_not_gt hi
  have ej : (w j).val ≤ r := le_of_not_gt hj
  have hpi : M.interval r i := ⟨ei,Nat.le_trans (M.anti hji).le ej⟩
  have hpj : M.interval r j := ⟨Nat.le_trans hji.le ei,ej⟩
  rcases h' with e|e
  · have lt : w i < i := (M.anti hji).trans_le (Nat.le_trans ej e)
    exact h i (le_antisymm ei e) lt i j hpi hpj hji (.inl rfl)
  have lt : w (w j) < w j := by
    rw [opposite_twice M.σ j]
    exact hji.trans_le (Nat.le_trans ei e)
  exact h (w j) (le_antisymm ej e) lt i j hpi hpj hji (.inr rfl)

theorem iwasawa_step (hg : M.reduced g (r+1)) :
    ∃ u : G, u ∈ K ∧ M.reduced (g*u) r := by
  by_cases hv : ∃ b : I, b.val = r ∧ w b < b
  · obtain ⟨b,rfl,hw⟩ := hv
    obtain ⟨t,ht,he⟩ := M.middle hg
    have hb : M.interval b.val b := ⟨le_rfl,hw.le⟩
    obtain ⟨u,hu,hp,hl⟩ := M.clear_interval b hb hw.ne ht
    refine ⟨u,hu,M.reduced_next (M.preserve_reduced hg hp) ?_⟩
    intro k hk _ i j hi hj hji hn
    have ek : k = b := Fin.ext hk
    subst k
    rw [M.middle_right he hp hi hj]
    rcases hn with e|e
    · subst i
      exact hl j hji.ne
    have ej : w b = j := by rw [← e,opposite_twice M.σ j]
    have hc := hl.column (show i ≠ w b by
      rw [ej]
      exact hji.ne')
    rw [ej] at hc
    exact hc
  refine ⟨1,K.one_mem,?_⟩
  rw [mul_one]
  exact M.reduced_next hg fun b e h ↦ False.elim (hv ⟨b,e,h⟩)

theorem triangularize (g : G) (r : ℕ) (hr : r ≤ M.N) :
    ∃ u : G, u ∈ K ∧ M.reduced (g*u) r := by
  induction hr using Nat.decreasingInduction with
  | self =>
    refine ⟨1,K.one_mem,?_⟩
    intro i j _ h
    exact False.elim (h.elim (not_le.mpr i.isLt) (not_le.mpr (w j).isLt))
  | of_succ r _ ih =>
    obtain ⟨u,hu,hg⟩ := ih
    obtain ⟨v,hv,ht⟩ := M.iwasawa_step hg
    exact ⟨u*v,K.mul_mem hu hv,mul_assoc g u v ▸ ht⟩

theorem iwasawa (g : G) : ∃ k : K, (A (g*k.val)).BlockTriangular id := by
  obtain ⟨u,hu,h⟩ := M.triangularize g 0 (Nat.zero_le _)
  exact ⟨⟨u,hu⟩,fun i j hij ↦ h i j hij (.inl (Nat.zero_le _))⟩

end Model
end Hyperbolic

end BUFM.PositiveBG.SignedSatake.Reflection
end

end


-- UnitaryCartan
section




/-! # Integral Cartan decomposition in every wall block -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.Reflection
open scoped Classical
universe u v
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 220000
variable {n : ℕ} {s : Weight (Fin n) → Weight (Fin n)}
open Topology Filter
set_option linter.unusedSectionVars false
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K : Subgroup G} {ho : IsOpen (K : Set G)} {hc : IsCompact (K : Set G)}

open Matrix HalfCuts UpperImage
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 540000
namespace Hyperbolic
variable {N c : ℕ}
attribute [local instance 4000] coordinateOrder
namespace Model
variable (M : Model K n)
local notation "w" => opposite M.σ
local notation "I" => Fin M.N
local notation "A" => M.ρ

/-- Cartan factorization in every group preserving the designated equal-weight blocks. -/
theorem cartan_blocks (s : Weight (Fin n) → Weight (Fin n)) (g : G)
    (hg : M.blocks s g) :
    ∃ (x : Weight (Fin n)) (k l : K), M.blocks s k.val ∧ M.blocks s l.val ∧
      A g = A k.val * diagonal (fun i ↦ M.π ^ (-entries x (M.σ i))) * A l.val := by
  have ha : M.active (· ∈ (Finset.univ : Finset I)) g :=
    ⟨fun _ ↦ iff_of_true (Finset.mem_univ _) (Finset.mem_univ _),
      fun i hi ↦ False.elim (hi (Finset.mem_univ i))⟩
  obtain ⟨P,u,v,hu,hv,hbu,hbv,he,hk⟩ := M.reduce_blocks Finset.univ g hg ha
  obtain ⟨x,z,hz,hbz,hgz⟩ := M.absorb he hk (M.blocks_mul hbu (M.blocks_mul hg hbv))
  refine ⟨x,⟨u⁻¹,K.inv_mem hu⟩,⟨z*v⁻¹,K.mul_mem hz (K.inv_mem hv)⟩,
    M.blocks_inv hbu,M.blocks_mul hbz (M.blocks_inv hbv),?_⟩
  change A g = A u⁻¹ * diagonal (fun i ↦ M.π ^ (-entries x (M.σ i))) * A (z*v⁻¹)
  rw [map_mul A z,← mul_assoc,mul_assoc (A u⁻¹),← hgz,
    ← map_mul,inv_mul_cancel_left,← map_mul,mul_inv_cancel_right]

theorem wall_cartan : wallCartan K M.σ A M.π :=
  fun s _ g hg ↦ M.cartan_blocks s g hg

theorem decompositions : M.Decompositions := ⟨M.iwasawa,M.wall_cartan⟩

end Model
end Hyperbolic

end BUFM.PositiveBG.SignedSatake.Reflection
end

end


-- SmallChains
section







/-! # Small singular chains for a cover by two open sets -/

noncomputable section
namespace BUFM.Singular
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
universe u v w
open FreeAbelianGroup
namespace Cell
variable {n m d : ℕ}
variable {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

open Pair Filter Topology

theorem span_radius {a : Corners (Simplex m) n} {r : ℝ} (hr : 0 ≤ r) (h : mesh a r)
    (x : Simplex n) : dist (span a x) (a 0) ≤ r := by
  change dist (span a x).val (a 0).val ≤ r
  apply (dist_pi_le_iff hr).mpr
  intro l
  rw [Real.dist_eq,abs_le]
  have he := affine_interval a x l ((a 0).val l - r) ((a 0).val l + r)
    (fun i ↦ ⟨by linarith [h 0 i l],by linarith [h i 0 l]⟩)
  exact ⟨by linarith [he.1],by linarith [he.2]⟩

variable {A B : Set X} (hA : IsOpen A) (hB : IsOpen B) (h : ∀ x, x ∈ A ∨ x ∈ B)

include hA hB h

theorem small_simplex (s : C(Simplex n,X)) :
    ∀ᶠ k : ℕ in atTop, cut k n (of s) ∈ small A B n := by
  let U : Bool → Set (Simplex n) := fun b ↦ if b then s ⁻¹' A else s ⁻¹' B
  have ho (i) : IsOpen (U i) := by
    unfold U
    split
    · exact hA.preimage s.continuous
    exact hB.preimage s.continuous
  have hc : Set.univ ⊆ ⋃ i, U i := by
    intro x _
    rcases h (s x) with hx | hx
    · exact Set.mem_iUnion.mpr ⟨true,hx⟩
    exact Set.mem_iUnion.mpr ⟨false,hx⟩
  obtain ⟨δ,hδ,g⟩ := lebesgue_number_lemma_of_metric isCompact_univ ho hc
  have e := tendsto_pow_atTop_nhds_zero_of_lt_one (factor_pos n) (factor_lt n)
  filter_upwards [e.eventually (gt_mem_nhds hδ)] with k hk
  rw [cut_of]
  refine (iterated_mesh n k).inside (realize n s) _ ?_
  intro a ha
  rw [realize_of]
  obtain ⟨i,hi⟩ := g (a 0) (Set.mem_univ _)
  have ht (x : Simplex n) : span a x ∈ U i :=
    hi (Metric.mem_ball.mpr ((span_radius (pow_nonneg (factor_pos n) k) ha x).trans_lt hk))
  cases i
  · exact AddSubgroup.mem_sup_right (support_of (fun x ↦ ht x))
  exact AddSubgroup.mem_sup_left (support_of (fun x ↦ ht x))

theorem eventually_small (c : Chain X n) : ∀ᶠ k : ℕ in atTop, cut k n c ∈ small A B n := by
  induction c using FreeAbelianGroup.induction_on with
  | C0 => exact Eventually.of_forall fun _ ↦ by rw [map_zero];exact AddSubgroup.zero_mem _
  | C1 s => exact small_simplex hA hB h s
  | Cn s hs =>
    filter_upwards [hs] with k hk
    rw [map_neg]
    exact (small A B n).neg_mem hk
  | Cp a b ha hb =>
    filter_upwards [ha,hb] with k h₁ h₂
    rw [map_add]
    exact (small A B n).add_mem h₁ h₂

end Cell
end BUFM.Singular

end
end


-- PullbackChains
section



/-! # Reflection of support and localization inside the image of a chart -/

noncomputable section
namespace BUFM.Singular
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
universe u v w
open FreeAbelianGroup
namespace Cell
variable {n m d : ℕ}
variable {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

open Pair
variable {A B : Set X} {D : Set Y}
variable {f : C(X,Y)}

theorem reflects_support (hi : Function.Injective f) {c : Chain X n}
    (h : chains n f c ∈ supported D n) : c ∈ supported (f ⁻¹' D) n := by
  let p := fun a : C(Simplex n,X) ↦ f.comp a
  have hp : Function.Injective p := fun _ _ e ↦
    ContinuousMap.ext fun x ↦ hi (DFunLike.congr_fun e x)
  let t := FreeAbelianGroup.lift (Function.extend p of (fun _ ↦ (0 : Chain X n)))
  have ht : t.comp (chains n f) = AddMonoidHom.id _ := by
    apply FreeAbelianGroup.lift.ext
    intro a
    rw [AddMonoidHom.comp_apply,chains_simplex]
    unfold t
    rw [FreeAbelianGroup.lift.of]
    exact hp.extend_apply _ _ _
  rw [← show t (chains n f c) = c from DFunLike.congr_fun ht c]
  refine support_test t _ ?_ h
  intro s hs
  unfold t
  rw [FreeAbelianGroup.lift.of]
  by_cases he : ∃ a, p a = s
  · obtain ⟨a,rfl⟩ := he
    rw [hp.extend_apply]
    exact support_of fun x ↦ hs x
  rw [Function.extend,dif_neg he]
  exact AddSubgroup.zero_mem _

structure Window (D : Set Y) (f : C(X,Y)) where
  U : Set Y
  chart : X ≃ₜ U
  agrees : ∀ x, (chart x).val = f x
  opened : IsOpen D
  cover : ∀ y : Y, y ∈ D ∨ y ∈ interior U

namespace Window
variable (G : Window D f)
include G

theorem injective : Function.Injective f :=
  fun _ _ h ↦ G.chart.injective (Subtype.ext (by rw [G.agrees,G.agrees,h]))

theorem localize (c : Chain Y n) : ∃ (k : ℕ) (a : Chain Y n) (b : Chain X n),
    a ∈ supported D n ∧ a + chains n f b = cut k n c := by
  obtain ⟨k,hk⟩ := (eventually_small G.opened isOpen_interior G.cover c).exists
  obtain ⟨a,ha,b,hb,he⟩ := AddSubgroup.mem_sup.mp hk
  obtain ⟨v,rfl⟩ := support_mono (interior_subset (s:=G.U)) n hb
  let j : C(G.U,X) := ⟨G.chart.symm,G.chart.symm.continuous⟩
  have e : f.comp j = inclusion G.U := by
    apply ContinuousMap.ext
    intro x
    change f (G.chart.symm x) = x.val
    rw [← G.agrees,G.chart.apply_symm_apply]
  refine ⟨k,a,chains n j v,ha,?_⟩
  rwa [← chains_comp,e]

end Window

end Cell
end BUFM.Singular

end
end


-- SupportExcision
section


/-! # Excision in a neighbourhood of the closed support -/

noncomputable section
namespace BUFM.Singular
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
universe u v w
open FreeAbelianGroup
namespace Cell
variable {n m d : ℕ}
variable {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

open Pair
variable {A B : Set X} {D : Set Y}
variable {f : C(X,Y)}

namespace Window
variable (G : Window D f)
include G

theorem excise (n : ℕ) : Compares (f ⁻¹' D) D f n := by
  refine ⟨fun _ h ↦ h,?_,?_⟩
  · intro b hb
    obtain ⟨k,a,c,ha,he⟩ := G.localize b
    have e : chains (n+1) f c = cut k (n+1) b - a := by rw [← he,add_sub_cancel_left]
    refine ⟨c,reflects_support G.injective ?_,?_⟩
    · rw [← natural,e,map_sub]
      exact (supported D n).sub_mem (cut_valid k hb) (support_edge ha)
    rw [e,sub_right_comm]
    exact (nulls D _).sub_mem (cut_rel k hb) (trivial_support ha)
  intro c hc h
  obtain ⟨_,⟨b,rfl⟩,a,ha,e⟩ := AddSubgroup.mem_sup.mp h
  obtain ⟨k,w,v,hw,hv⟩ := G.localize b
  have ha' : cut k (n+1) a ∈ supported D (n+1) := by
    obtain ⟨u,rfl⟩ := ha
    exact ⟨cut k _ u,(cut_chain k _ u).symm⟩
  have ht : cut k (n+1) c - boundary (n+1) v ∈ supported (f ⁻¹' D) (n+1) := by
    apply reflects_support G.injective
    rw [map_sub,← cut_chain,← e,map_add,← cut_boundary,← hv,map_add,← natural,
      add_right_comm (boundary (n+1) w),add_sub_cancel_right]
    exact (supported D _).add_mem (support_edge hw) ha'
  have hg := (nulls (f ⁻¹' D) _).add_mem (trivial_support ht) (trivial_bdy _ v)
  rw [sub_add_cancel] at hg
  have hg' := (nulls _ _).sub_mem hg (cut_rel k hc)
  rwa [sub_sub_cancel] at hg'

end Window

end Cell
end BUFM.Singular

end
end


-- TubeSupport
section




/-! # The embedded zero section and its complement -/

noncomputable section
namespace BUFM.Singular
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
universe u v w
open scoped RealInnerProductSpace
namespace Pair
open BUFM.Dwork.DualPair.Integral.NodalOrbit.Morse
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {X : Type v} [TopologicalSpace X] {U : Set X} {n : ℕ}
namespace NormalChart
open Tube
variable (P : NormalChart E U n)

def into : C(Fibre E P.radius,X) := ⟨fun z ↦ (P.chart z).val,P.chart.continuous.subtype_val⟩
def central : C(Sphere E,X) := P.into.comp (zeroSection P.pos.le)
def outside : Set X := (Set.range P.central)ᶜ
def ExactEdge : Prop :=
  ∀ x : U, x.val ∉ interior U → ‖(P.chart.symm x).val.2‖ = P.radius

theorem into_inj : Function.Injective P.into :=
  fun _ _ h ↦ P.chart.injective (Subtype.ext h)

theorem central_inj : Function.Injective P.central :=
  P.into_inj.comp (Function.LeftInverse.injective (left_inverse P.pos.le))

theorem zero_iff (z : Fibre E P.radius) :
    P.into z ∈ Set.range P.central ↔ z.val.2 = 0 := by
  constructor
  · rintro ⟨s,hs⟩
    have he : zeroSection P.pos.le s = z := P.into_inj hs
    rw [← he]
    rfl
  intro hz
  refine ⟨axis z,congrArg P.into ?_⟩
  rw [← deformation_end]
  apply Subtype.ext
  have ht : BUFM.Dwork.DualPair.Integral.NodalOrbit.Morse.transverse 1 z = z.val.2 := by simp [BUFM.Dwork.DualPair.Integral.NodalOrbit.Morse.transverse,hz]
  change (length (BUFM.Dwork.DualPair.Integral.NodalOrbit.Morse.transverse 1 z) • (‖z.val.1‖⁻¹ • z.val.1),BUFM.Dwork.DualPair.Integral.NodalOrbit.Morse.transverse 1 z) = z.val
  rw [ht,length_value,smul_smul,mul_inv_cancel₀ (positive z).ne',one_smul]

theorem test (z : Fibre E P.radius) :
    P.into z ∈ P.outside ↔ z ∈ puncture E P.radius := not_congr (P.zero_iff z)

theorem open_outside (hU : IsClosed U) : IsOpen P.outside := by
  rw [outside,isOpen_compl_iff]
  have hc : IsClosedMap P.into := hU.isClosedMap_subtype_val.comp P.chart.isClosedMap
  have h : Set.range P.central = P.into '' {z | z.val.2 = 0} := by
    ext x
    constructor
    · rintro ⟨s,rfl⟩
      exact ⟨zeroSection P.pos.le s,rfl,rfl⟩
    rintro ⟨z,hz,rfl⟩
    exact (P.zero_iff z).mpr hz
  rw [h]
  exact hc _ (isClosed_eq continuous_subtype_val.snd continuous_const)

theorem complement (hP : P.ExactEdge) : (interior U)ᶜ ⊆ P.outside := by
  intro x hx
  rintro ⟨s,rfl⟩
  have h := hP (P.chart (zeroSection P.pos.le s)) hx
  rw [P.chart.symm_apply_apply] at h
  change ‖(0:E)‖ = P.radius at h
  rw [norm_zero] at h
  exact P.pos.ne h

def window (hU : IsClosed U) (hP : P.ExactEdge) : Cell.Window P.outside P.into where
  U := U
  chart := P.chart
  agrees := fun _ ↦ rfl
  opened := P.open_outside hU
  cover := fun _ ↦ or_iff_not_imp_right.mpr fun h ↦ P.complement hP h

theorem compare_disk (hU : IsClosed U) (hP : P.ExactEdge) :
    Cell.Compares (puncture E P.radius) P.outside P.into n := by
  rw [show puncture E P.radius = P.into ⁻¹' P.outside from
    Set.ext (fun z ↦ (P.test z).symm)]
  exact (P.window hU hP).excise n

end NormalChart

end Pair

end BUFM.Singular

end
end


-- ReductionChain
section


/-! # Lifting the small chains through a map of pairs -/

noncomputable section
namespace BUFM.Singular
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
universe u v w
open FreeAbelianGroup
namespace Cell
variable {n m d : ℕ}
variable {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

open Pair
variable {A B : Set X} {D : Set Y}
variable {f : C(X,Y)}

namespace Reduction
variable (G : Reduction A D f)

theorem back_edge_of {s : C(Simplex (n+1),Y)} (h : ∀ x, s x ∉ D) :
    boundary n (G.back (n+1) (of s)) = G.back n (boundary n (of s)) := by
  rw [G.back_ok h,boundary_simplex,boundary_simplex,map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_zsmul,G.back_ok (s:=s.comp (face i)) (fun x ↦ h _)]
  rfl

theorem back_right_of {s : C(Simplex n,Y)} (h : ∀ x, s x ∉ D) :
    chains n f (G.back n (of s)) = chains n G.R.r (of s) := by
  rw [G.back_ok h,chains_simplex,chains_simplex]
  exact congrArg of (ContinuousMap.ext fun x ↦ G.ret_on h x)

theorem back_left_of {s : C(Simplex n,X)} (h : ∀ x, s x ∉ A) :
    G.back n (chains n f (of s)) = chains n G.L.r (of s) := by
  have g : ∀ x, f.comp s x ∉ D := fun x e ↦ h x ((G.fibre _).mp e)
  rw [chains_simplex,G.back_ok g,chains_simplex]
  refine congrArg of (ContinuousMap.ext fun x ↦ ?_)
  exact congrArg G.L.r (G.inverse_eq (s x) (g x))

theorem back_edge {c : Chain Y (n+1)} (hc : c ∈ small Dᶜ G.V (n+1)) :
    boundary n (G.back (n+1) c) - G.back n (boundary n c) ∈ supported A n := by
  obtain ⟨x,hx,y,hy,rfl⟩ := AddSubgroup.mem_sup.mp hc
  have h : boundary n (G.back (n+1) x) = G.back n (boundary n x) := by
    have z := support_test ((boundary n).comp (G.back (n+1)) - (G.back n).comp (boundary n))
      ⊥ (fun s hs ↦ show boundary n (G.back (n+1) (of s)) - G.back n (boundary n (of s)) = 0
        from sub_eq_zero.mpr (G.back_edge_of hs)) hx
    exact sub_eq_zero.mp z
  rw [map_add,map_add,h,map_add,map_add,add_sub_add_left_eq_sub]
  exact (supported A n).sub_mem (support_edge (G.back_close hy)) (G.back_close (support_edge hy))

theorem back_right {c : Chain Y n} (hc : c ∈ small Dᶜ G.V n) :
    chains n f (G.back n c) - chains n G.R.r c ∈ supported D n := by
  obtain ⟨x,hx,y,hy,rfl⟩ := AddSubgroup.mem_sup.mp hc
  have h : chains n f (G.back n x) = chains n G.R.r x := by
    have z := support_test ((chains n f).comp (G.back n) - chains n G.R.r)
      ⊥ (fun s hs ↦ show chains n f (G.back n (of s)) - chains n G.R.r (of s) = 0
        from sub_eq_zero.mpr (G.back_right_of hs)) hx
    exact sub_eq_zero.mp z
  rw [map_add,map_add,h,map_add,add_sub_add_left_eq_sub]
  exact (supported D n).sub_mem (support_image (G.back_close hy) f G.respects)
    (support_image hy _ G.R.compress)

theorem back_left {c : Chain X n} (hc : c ∈ small Aᶜ (f ⁻¹' G.V) n) :
    G.back n (chains n f c) - chains n G.L.r c ∈ supported A n := by
  obtain ⟨x,hx,y,hy,rfl⟩ := AddSubgroup.mem_sup.mp hc
  have h : G.back n (chains n f x) = chains n G.L.r x := by
    have z := support_test ((G.back n).comp (chains n f) - chains n G.L.r)
      ⊥ (fun s hs ↦ show G.back n (chains n f (of s)) - chains n G.L.r (of s) = 0
        from sub_eq_zero.mpr (G.back_left_of hs)) hx
    exact sub_eq_zero.mp z
  rw [map_add,map_add,h,map_add,add_sub_add_left_eq_sub]
  exact (supported A n).sub_mem (G.back_close (support_image hy f (fun _ h ↦ h)))
    (support_image hy _ G.L.compress)

end Reduction

end Cell
end BUFM.Singular

end
end


-- CompressionComparison
section




/-! # Excision for pairs with controlled compressions -/

noncomputable section
namespace BUFM.Singular
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
universe u v w
open FreeAbelianGroup
namespace Cell
variable {n m d : ℕ}
variable {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

open Pair
variable {A B : Set X} {D : Set Y}
variable {f : C(X,Y)}

namespace Reduction
variable (G : Reduction A D f)

open Filter
theorem small_Y (c : Chain Y n) :
    ∀ᶠ k : ℕ in atTop, cut k n c ∈ small Dᶜ G.V n :=
  eventually_small G.closed.isOpen_compl G.opened
    (fun x ↦ or_iff_not_imp_left.mpr fun h ↦ G.inside (not_not.mp h)) c

theorem small_X (c : Chain X n) :
    ∀ᶠ k : ℕ in atTop, cut k n c ∈ small Aᶜ (f ⁻¹' G.V) n :=
  eventually_small G.pre_closed.isOpen_compl (G.opened.preimage f.continuous)
    (fun x ↦ or_iff_not_imp_left.mpr fun h ↦ G.inside (G.respects (not_not.mp h))) c

theorem back_boundary {b : Chain Y (n+1)} (hb : b ∈ small Dᶜ G.V (n+1))
    (e : boundary n b ∈ supported D n) : boundary n (G.back (n+1) b) ∈ supported A n := by
  have h := G.back_close (support_mono G.inside n e)
  have g := (supported A n).add_mem (G.back_edge hb) h
  rwa [sub_add_cancel] at g

theorem back_null {b : Chain Y (n+1)} (hb : b ∈ small Dᶜ G.V (n+1)) :
    G.back n (boundary n b) ∈ nulls A n := by
  have h := (nulls A n).sub_mem (trivial_bdy A (G.back (n+1) b))
    (trivial_support (G.back_edge hb))
  rwa [sub_sub_cancel] at h

include G in
theorem back_onto (b : Chain Y (n+1)) (hb : boundary n b ∈ supported D n) :
    ∃ c : Chain X (n+1), boundary n c ∈ supported A n ∧
      chains (n+1) f c - b ∈ nulls D (n+1) := by
  obtain ⟨k,hk⟩ := (G.small_Y b).exists
  have h := cut_valid k hb
  refine ⟨G.back (n+1) (cut k (n+1) b),G.back_boundary hk h,?_⟩
  have v := (nulls D _).add_mem (trivial_support (G.back_right hk))
    (homotopy_rel G.R.path G.R.stays h)
  rw [sub_add_sub_cancel] at v
  exact (relative_eq v).mpr (cut_rel k hb)

include G in
theorem back_cancels (c : Chain X (n+1)) (hc : boundary n c ∈ supported A n)
    (h : chains (n+1) f c ∈ nulls D (n+1)) : c ∈ nulls A (n+1) := by
  obtain ⟨_,⟨b,rfl⟩,a,ha,e⟩ := AddSubgroup.mem_sup.mp h
  obtain ⟨k,hk,hb⟩ := ((G.small_X c).and (G.small_Y b)).exists
  have g : G.back (n+1) (chains (n+1) f (cut k (n+1) c)) ∈ nulls A (n+1) := by
    rw [← cut_chain,← e,map_add,← cut_boundary,map_add]
    refine (nulls A _).add_mem (G.back_null hb) (trivial_support (G.back_close ?_))
    apply support_mono G.inside
    obtain ⟨w,rfl⟩ := ha
    exact ⟨cut k _ w,(cut_chain k _ w).symm⟩
  have v := (nulls A _).add_mem (trivial_support (G.back_left hk))
    (homotopy_rel G.L.path G.L.stays (cut_valid k hc))
  rw [sub_add_sub_cancel] at v
  have g' := (nulls A _).sub_mem g v
  rw [sub_sub_cancel] at g'
  have g'' := (nulls A _).sub_mem g' (cut_rel k hc)
  rwa [sub_sub_cancel] at g''

def compares (n : ℕ) : Compares A D f n :=
  ⟨G.respects,G.back_onto,G.back_cancels⟩

end Reduction

end Cell
end BUFM.Singular

end
end


-- BoundaryQuotient
section




/-! # The complement of the collapsed boundary -/

noncomputable section
namespace BUFM.Singular
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
universe u v w
open FreeAbelianGroup
namespace Cell
variable {n m d : ℕ}

open Pair
namespace QuotientCell

def rim (n : ℕ) : Set (Simplex (n+1)) := {x | Rim x}

def base (n : ℕ) : Model n := collapse n (edgePoint n)

def pt (n : ℕ) : Set (Model n) := {base n}

theorem quotient (n : ℕ) : Topology.IsQuotientMap (collapse n) := isQuotientMap_quot_mk

theorem equality (x y : Simplex (n+1)) (h : collapse n x = collapse n y) :
    x = y ∨ Rim x ∧ Rim y := by
  let P : Model n → Prop := Quot.lift (fun z ↦ x = z ∨ Rim x ∧ Rim z) (by
    intro a b e
    apply propext
    constructor
    · rintro (rfl|ha)
      · exact Or.inr e
      exact Or.inr ⟨ha.1,e.2⟩
    rintro (rfl|hb)
    · exact Or.inr ⟨e.2,e.1⟩
    exact Or.inr ⟨hb.1,e.1⟩)
  have p : P (collapse n x) := Or.inl rfl
  rw [h] at p
  exact p

theorem fibre (x : Simplex (n+1)) : collapse n x ∈ pt n ↔ Rim x := by
  constructor
  · intro h
    rcases equality x (edgePoint n) h with rfl|g
    · exact edgePoint_mem n
    exact g.1
  exact fun h ↦ Quot.sound ⟨h,edgePoint_mem n⟩

theorem base_closed (hc : IsClosed (rim n)) : IsClosed (pt n) := by
  rw [← (quotient n).isClosed_preimage]
  rwa [show (collapse n) ⁻¹' pt n = rim n from Set.ext fibre]

def inv (y : ↥((pt n)ᶜ : Set (Model n))) : Simplex (n+1) :=
  ((quotient n).surjective y.val).choose

theorem right (y : ↥((pt n)ᶜ : Set (Model n))) : collapse n (inv y) = y.val :=
  ((quotient n).surjective y.val).choose_spec

theorem left (x : Simplex (n+1)) (h : collapse n x ∉ pt n) :
    inv (n:=n) ⟨collapse n x,h⟩ = x := by
  rcases equality _ x (right (n:=n) ⟨collapse n x,h⟩) with e|e
  · exact e
  exact (h ((fibre x).mpr e.2)).elim

def inverse (hc : IsClosed (rim n)) :
    C(↥((pt n)ᶜ : Set (Model n)),Simplex (n+1)) where
  toFun := inv
  continuous_toFun := by
    apply ((quotient n).restrictPreimage_isOpen (base_closed hc).isOpen_compl).continuous_iff.mpr
    exact continuous_subtype_val.congr fun x ↦ (left x.val x.prop).symm

def project (S : Set (Simplex (n+1))) : Set (Model n) := collapse n '' S

theorem project_iff {S : Set (Simplex (n+1))} (h : rim n ⊆ S) (x : Simplex (n+1)) :
    collapse n x ∈ project S ↔ x ∈ S := by
  refine ⟨?_,fun hx ↦ ⟨x,hx,rfl⟩⟩
  rintro ⟨y,hy,e⟩
  rcases equality y x e with rfl|he
  · exact hy
  exact h he.2

theorem projected_open {S : Set (Simplex (n+1))} (h : rim n ⊆ S) (ho : IsOpen S) :
    IsOpen (project S) := by
  rw [← (quotient n).isOpen_preimage]
  rwa [show (collapse n) ⁻¹' project S = S from Set.ext (project_iff h)]

end QuotientCell

end Cell
end BUFM.Singular

end
end


-- RimHorn
section



/-! # The zeroth face and the union of all other faces -/

noncomputable section
namespace BUFM.Singular
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
universe u v w
open FreeAbelianGroup
namespace Cell
variable {n m d : ℕ}
open Pair Pair.Coordinate QuotientCell
namespace Horn

def horn (n : ℕ) : Set (Simplex (n+1)) :=
  {x | ∃ i : Fin (n+1), x.val i.succ = 0}

def rest (n : ℕ) : Set (rim n) := (inclusion (rim n)) ⁻¹' horn n

theorem sub_rim (n : ℕ) : horn n ⊆ rim n := by
  rintro x ⟨i,hi⟩
  exact (rim_iff _).mpr ⟨i.succ,hi⟩

theorem eval_cont (i : Fin (n+1)) : Continuous fun x : Simplex n ↦ x.val i :=
  (continuous_apply i).comp continuous_subtype_val

theorem closed_rim (n : ℕ) : IsClosed (rim n) := by
  rw [show rim n = ⋃ i : Fin (n+2), {x : Simplex (n+1) | x.val i = 0} from by
    ext x
    simpa only [Set.mem_iUnion,Set.mem_setOf] using (rim_iff x)]
  exact isClosed_iUnion_of_finite fun i ↦ isClosed_eq (eval_cont i) continuous_const

theorem closed_horn (n : ℕ) : IsClosed (horn n) := by
  rw [show horn n = ⋃ i : Fin (n+1), {x : Simplex (n+1) | x.val i.succ = 0} from by
    ext x
    simp only [horn,Set.mem_iUnion,Set.mem_setOf]]
  exact isClosed_iUnion_of_finite fun i ↦ isClosed_eq (eval_cont i.succ) continuous_const

theorem face0 (x : Simplex n) (j : Fin (n+1)) :
    (face 0 x).val j.succ = x.val j := by
  change (∑ i, if skipIndex 0 i = j.succ then x.val i else 0) = _
  have e (i : Fin (n+1)) : skipIndex 0 i = i.succ := by apply Fin.ext; simp [skipIndex]
  simp [e]

def front (n : ℕ) : C(Simplex n,rim n) :=
  ⟨fun x ↦ ⟨face 0 x,⟨0,x,rfl⟩⟩,(face 0).continuous.subtype_mk _⟩

theorem front_rest (x : Simplex (n+1)) : front (n+1) x ∈ rest (n+1) ↔ Rim x := by
  change (∃ i : Fin (n+2), (face 0 x).val i.succ = 0) ↔ Rim x
  rw [rim_iff]
  simp only [face0]

theorem start_eq {x : rim n} (h : x ∉ rest n) : x.val.val 0 = 0 := by
  obtain ⟨i,hi⟩ := (rim_iff x.val).mp x.prop
  cases i using Fin.cases with
  | zero => exact hi
  | succ i => exact (h ⟨i,hi⟩).elim

def tailPoint (x : ↥((rest n)ᶜ : Set (rim n))) : Simplex n :=
  ⟨fun i ↦ x.val.val.val i.succ,fun _ ↦ x.val.val.prop.1 _,by
    have e := x.val.val.prop.2
    rw [Fin.sum_univ_succ,start_eq x.prop,zero_add] at e
    exact e⟩

def tailMap (n : ℕ) : C(↥((rest n)ᶜ : Set (rim n)),Simplex n) where
  toFun := tailPoint
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact (eval_cont i.succ).comp (continuous_subtype_val.comp continuous_subtype_val)

theorem tail_right (x : ↥((rest n)ᶜ : Set (rim n))) : front n (tailMap n x) = x.val := by
  apply Subtype.ext
  apply Subtype.ext
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · exact (omit_face 0 _).trans (start_eq x.prop).symm
  exact face0 _ _

theorem tail_left (x : Simplex n) (h : front n x ∉ rest n) :
    tailMap n ⟨front n x,h⟩ = x := Subtype.ext (funext (face0 x))

end Horn

end Cell
end BUFM.Singular

end
end


-- BoundaryCompression
section



/-! # The induced homotopy on a simplex with its boundary collapsed -/

noncomputable section
namespace BUFM.Singular
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
universe u v w
open FreeAbelianGroup
namespace Cell
variable {n m d : ℕ}
open Pair
namespace QuotientCell
variable {S : Set (Simplex (n+1))} (P : Squeeze (rim n) S)

def imagePath (t : unitInterval) : Model n → Model n :=
  Quot.lift (fun x ↦ collapse n (P.path (t,x)))
    (fun a b h ↦ Quot.sound ⟨P.stays t a h.1,P.stays t b h.2⟩)

theorem image_continuous : Continuous (fun p : unitInterval × Model n ↦ imagePath P p.1 p.2) := by
  apply (quotient n).continuous_lift_prod_right
  exact (collapse n).continuous.comp P.path.continuous

def terminal : C(Model n,Model n) :=
  ⟨imagePath P 1,(image_continuous P).comp (continuous_const.prodMk continuous_id)⟩

theorem terminal_at (x : Simplex (n+1)) :
    terminal P (collapse n x) = collapse n (P.r x) :=
  congrArg (collapse n) (P.path.apply_one x)

def descended : (ContinuousMap.id _).Homotopy (terminal P) where
  toFun p := imagePath P p.1 p.2
  continuous_toFun := image_continuous P
  map_zero_left y := by
    obtain ⟨x,rfl⟩ := (quotient n).surjective y
    exact congrArg (collapse n) (P.path.apply_zero x)
  map_one_left _ := rfl

def compression : Squeeze (pt n) (project S) where
  r := terminal P
  path := descended P
  stays t y hy := by
    obtain ⟨x,rfl⟩ := (quotient n).surjective y
    exact (fibre _).mpr (P.stays t _ ((fibre _).mp hy))
  compress := by
    rintro y ⟨x,hx,rfl⟩
    rw [terminal_at]
    exact (fibre _).mpr (P.compress hx)

def quotientReduction (hc : IsClosed (rim n)) (hi : rim n ⊆ S) (ho : IsOpen S) :
    Reduction (rim n) (pt n) (collapse n) where
  closed := base_closed hc
  fibre := fibre
  away := inverse hc
  section_eq := right
  inverse_eq := left
  V := project S
  opened := projected_open hi ho
  inside := by
    intro y hy
    obtain ⟨x,rfl⟩ := (quotient n).surjective y
    exact (project_iff hi x).mpr (hi ((fibre x).mp hy))
  L := { P with compress := fun x e ↦ P.compress ((project_iff hi x).mp e) }
  R := compression P
  comm := terminal_at P

end QuotientCell

end Cell
end BUFM.Singular

end
end


-- TwoEndpoints
section





/-! # The relative degree in dimension zero at the endpoints of an interval -/

noncomputable section
namespace BUFM.Singular
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
universe u v w
open FreeAbelianGroup
namespace Cell
variable {n m d : ℕ}
open Pair Pair.Coordinate QuotientCell
namespace Horn

theorem zero_coord (x : Simplex 0) (i : Fin 1) : x.val i = 1 := by
  have e := x.prop.2
  rw [Fin.sum_univ_succ] at e
  simp only [Finset.univ_eq_empty,Finset.sum_empty,add_zero] at e
  exact (congrArg x.val (show i = 0 by omega)).trans e

theorem front_out (x : Simplex 0) : front 0 x ∉ rest 0 := by
  rintro ⟨i,h⟩
  change (face 0 x).val i.succ = 0 at h
  rw [face0,zero_coord] at h
  exact one_ne_zero h

theorem only_front (x : rim 0) (h : x ∉ rest 0) (u : Simplex 0) : x = front 0 u := by
  have e : tailMap 0 ⟨x,h⟩ = u := Subtype.ext (funext fun i ↦
    (zero_coord _ i).trans (zero_coord u i).symm)
  exact (tail_right (n:=0) ⟨x,h⟩).symm.trans (congrArg (front 0) e)

theorem clopen_rest : IsClopen (rest 0) := by
  have h : (rest 0)ᶜ = {x : rim 0 | x.val.val 0 = 0} := by
    ext x
    refine ⟨fun e ↦ start_eq e,?_⟩
    rintro (hx : x.val.val 0 = 0) ⟨i,g⟩
    have e := x.val.prop.2
    change x.val.val i.succ = 0 at g
    rw [Fin.sum_univ_succ,hx,zero_add,univ_unique,sum_singleton] at e
    have t : i = default := by omega
    rw [t,e] at g
    exact one_ne_zero g
  exact ⟨(closed_horn 0).preimage (inclusion (rim 0)).continuous,
    isClosed_compl_iff.mp (h.symm ▸ isClosed_eq
      ((eval_cont 0).comp continuous_subtype_val) continuous_const)⟩

theorem either_side (s : C(Simplex n,rim 0)) :
    (∀ x, s x ∈ rest 0) ∨ (∀ x, s x ∉ rest 0) := by
  haveI : PreconnectedSpace (Simplex n) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_stdSimplex ℝ _).isPreconnected
  by_cases h : (s ⁻¹' rest 0).Nonempty
  · have e := (clopen_rest.preimage s.continuous).eq_univ h
    exact Or.inl (fun x ↦ show x ∈ s ⁻¹' rest 0 from e.symm ▸ Set.mem_univ x)
  exact Or.inr fun x e ↦ h ⟨x,e⟩

def count : Chain (rim 0) 0 →+ ℤ :=
  FreeAbelianGroup.lift fun s ↦ if ∀ x, s x ∈ rest 0 then 0 else 1

theorem count_of (s : C(Simplex 0,rim 0)) :
    count (of s) = if ∀ x, s x ∈ rest 0 then 0 else 1 :=
  FreeAbelianGroup.lift.of _ _

theorem count_out (s : C(Simplex 0,rim 0)) (h : ∀ x, s x ∉ rest 0) :
    count (of s) = 1 := by
  rw [count_of,if_neg (fun H ↦ h (centre 0) (H _))]

theorem count_boundary (b : Chain (rim 0) 1) : count (boundary 0 b) = 0 := by
  have e : count.comp (boundary 0) = 0 := by
    apply FreeAbelianGroup.lift.ext
    intro s
    rw [AddMonoidHom.comp_apply,boundary_simplex,map_sum,Fin.sum_univ_succ,
      univ_unique,sum_singleton,map_zsmul,map_zsmul]
    rcases either_side s with h|h
    · simp only [count_of,ContinuousMap.comp_apply,h,implies_true,ite_true,smul_zero,add_zero,
        AddMonoidHom.zero_apply]
    rw [count_out _ (fun _ ↦ h _),count_out _ (fun _ ↦ h _)]
    simp [sign]
  exact DFunLike.congr_fun e b

theorem count_null {b : Chain (rim 0) 0} (h : b ∈ nulls (rest 0) 0) : count b = 0 := by
  obtain ⟨_,⟨c,rfl⟩,v,hv,rfl⟩ := AddSubgroup.mem_sup.mp h
  rw [map_add,count_boundary,zero_add]
  refine support_test count ⊥ ?_ hv
  exact fun s hs ↦ show count (of s) = 0 from by rw [count_of,if_pos hs]

end Horn

end Cell
end BUFM.Singular

end
end


-- RetractingPairs
section



/-! # Vanishing of relative chains for a deformation retraction -/

noncomputable section
namespace BUFM.Singular
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
universe u v w
open FreeAbelianGroup
namespace Cell
variable {n m d : ℕ}
variable {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

open Pair
variable {A B : Set X} {D : Set Y}

theorem prism_zero {f g : C(X,Y)} (h : f.Homotopy g) (c : Chain X 0) :
    boundary 0 (cylinder h 0 c) = chains 0 g c - chains 0 f c := by
  suffices e : (boundary 0).comp (cylinder h 0) = chains 0 g - chains 0 f from
    DFunLike.congr_fun e c
  apply FreeAbelianGroup.lift.ext
  intro s
  rw [AddMonoidHom.comp_apply,cylinder_simplex,Fin.sum_univ_one,AddMonoidHom.sub_apply,
    chains_simplex,chains_simplex,show sign (0:Fin 1).val = 1 by decide,one_smul,
    boundary_simplex,Fin.sum_univ_two,ContinuousMap.comp_assoc,ContinuousMap.comp_assoc,
    show (0:Fin 2) = (0:Fin 1).castSucc from rfl,show (1:Fin 2) = (0:Fin 1).succ from rfl,
    left_slice,right_slice,show (0:Fin 1).val = 0 from rfl,track_start,track_end]
  simp [sign,sub_eq_add_neg]

structure PullsTo (A : Set X) where
  last : C(X,X)
  path : (ContinuousMap.id X).Homotopy last
  ends : ∀ x, last x ∈ A
  stays : ∀ t x, x ∈ A → path (t,x) ∈ A

namespace PullsTo
variable (R : PullsTo A)
include R

theorem final_supported (c : Chain X n) : chains n R.last c ∈ supported A n :=
  (buildAny (fun _ ↦ True) (fun _ ↦ trivial) c).inside _ _ fun s _ ↦ by
    rw [chains_simplex]
    exact support_of fun x ↦ R.ends _

theorem null_zero (c : Chain X 0) : c ∈ nulls A 0 := by
  have e := prism_zero R.path c
  rw [chains_id] at e
  have t := (nulls A 0).sub_mem (trivial_support (R.final_supported c))
    (trivial_bdy A (cylinder R.path 0 c))
  rwa [e,sub_sub_cancel] at t

theorem null_pos {c : Chain X (n+1)} (h : boundary n c ∈ supported A n) :
    c ∈ nulls A (n+1) := by
  have t := (nulls A _).sub_mem (trivial_support (R.final_supported c))
    (homotopy_rel R.path R.stays h)
  rwa [sub_sub_cancel] at t

end PullsTo

end Cell
end BUFM.Singular

end
end


-- ChangeOfSupport
section


/-! # Moving the support by an internal deformation of the subspace -/

noncomputable section
namespace BUFM.Singular
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
universe u v w
open FreeAbelianGroup
namespace Cell
variable {n m d : ℕ}
variable {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

open Pair
variable {A B : Set X} {D : Set Y}

namespace PullsTo
variable (h : A ⊆ B) (R : PullsTo (inclusion B ⁻¹' A))
include R

theorem fill_boundary {b : Chain X (n+1)} {c : Chain B n}
    (e : chains n (inclusion B) c = boundary n b) :
    c ∈ nulls (inclusion B ⁻¹' A) n := by
  cases n with
  | zero => exact R.null_zero _
  | succ i =>
    apply R.null_pos
    rw [support_bdy e]
    exact AddSubgroup.zero_mem _

include h
theorem ambient_null {b : Chain X (n+1)}
    (hb : b ∈ supported B (n+1)) (he : boundary n b ∈ supported A n) :
    b ∈ nulls A (n+1) := by
  obtain ⟨c,rfl⟩ := hb
  rw [natural] at he
  exact nulls_maps (f:=inclusion B) (fun _ hx ↦ hx) (R.null_pos (support_reflect h he))

theorem compare_subspace (n : ℕ) : Compares A B (ContinuousMap.id X) n := by
  refine ⟨fun _ hx ↦ h hx,?_,?_⟩
  · intro b hb
    obtain ⟨c,e⟩ := hb
    obtain ⟨_,⟨d,rfl⟩,a,ha,rfl⟩ := AddSubgroup.mem_sup.mp (R.fill_boundary e)
    refine ⟨b - chains _ (inclusion B) d,?_,?_⟩
    · rw [map_sub,← e,map_add,natural,add_sub_cancel_left]
      exact support_into ha
    rw [chains_id,sub_right_comm,sub_self,zero_sub]
    exact (nulls B _).neg_mem (trivial_support ⟨d,rfl⟩)
  intro b hb he
  rw [chains_id] at he
  obtain ⟨_,⟨d,rfl⟩,a,ha,rfl⟩ := AddSubgroup.mem_sup.mp he
  rw [map_add,square,zero_add] at hb
  exact (nulls A _).add_mem (trivial_bdy _ _) (R.ambient_null h ha hb)

end PullsTo

end Cell
end BUFM.Singular

end
end


-- RetractionCriterion
section


/-! # A criterion for changing the support along a continuous path -/

noncomputable section
namespace BUFM.Singular
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
universe u v w
open FreeAbelianGroup
namespace Cell
variable {n m d : ℕ}
variable {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

open Pair
variable {A B : Set X} {D : Set Y}

def PullsTo.fromPath (F : unitInterval → X → X)
    (h : Continuous fun p : unitInterval × X ↦ F p.1 p.2)
    (h₀ : ∀ x, F 0 x = x) (h₁ : ∀ x, F 1 x ∈ A)
    (ha : ∀ t x, x ∈ A → F t x = x) : PullsTo A where
  last := ⟨F 1,h.comp (f:=fun x : X ↦ ((1:unitInterval),x))
    (continuous_const.prodMk continuous_id)⟩
  path := {
    toFun := fun p ↦ F p.1 p.2
    continuous_toFun := h
    map_zero_left := h₀
    map_one_left := fun _ ↦ rfl
  }
  ends := h₁
  stays := by
    intro t x hx
    change F t x ∈ A
    rw [ha t x hx]
    exact hx

end Cell
end BUFM.Singular

end
end


-- PuncturedRetraction
section



/-! # The punctured tube retracts onto its outer face in every dimension -/

noncomputable section
namespace BUFM.Singular
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
universe u v w
open scoped RealInnerProductSpace
namespace Pair
open BUFM.Dwork.DualPair.Integral.NodalOrbit.Morse
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Tube
open unitInterval
variable {r : ℝ}
local notation "T" => (puncture E r)

theorem stretch_of_eq (t : I) (z : T) (e : lateral t z = z.val.val.2) : stretch t z = z := by
  apply Subtype.ext
  apply Subtype.ext
  change (length (lateral t z) • (‖z.val.val.1‖⁻¹ • z.val.val.1),lateral t z) = z.val.val
  rw [e,length_value,smul_smul,mul_inv_cancel₀ (positive z.val).ne',one_smul]

theorem stretch_zero (z : T) : stretch 0 z = z := by
  apply stretch_of_eq
  simp [lateral,factor]

theorem stretch_one (z : T) : (stretch 1 z).val ∈ edge E r := by
  change ‖lateral 1 z‖ = r
  rw [radius_at,show (1 : I).val = (1:ℝ) from rfl,one_mul]
  abel

theorem stretch_fixed (t : I) (z : T) (hz : z.val ∈ edge E r) : stretch t z = z := by
  apply stretch_of_eq
  change ‖z.val.val.2‖ = r at hz
  simp [lateral,factor,hz]

def retraction (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (r : ℝ) :
    Cell.PullsTo (inclusion (puncture E r) ⁻¹' edge E r) :=
  Cell.PullsTo.fromPath (stretch (r:=r) (E:=E)) continuous_stretch stretch_zero
    stretch_one stretch_fixed

theorem edge_in (hr : 0 < r) : edge E r ⊆ puncture E r := by
  intro z hz
  exact norm_pos_iff.mp (show 0 < ‖z.val.2‖ from (show ‖z.val.2‖ = r from hz).symm ▸ hr)

theorem compare_edge (hr : 0 < r) (n : ℕ) :
    Cell.Compares (edge E r) (puncture E r) (ContinuousMap.id _) n :=
  (retraction E r).compare_subspace (edge_in hr) n

end Tube

end Pair

end BUFM.Singular

end
end
