import Mathlib.LinearAlgebra.PiTensorProduct
import Mathlib.LinearAlgebra.Basis.VectorSpace
import CoreBatch00366
import CoreBatch00597
import CoreBatch00248
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Algebra.Ring.Aut
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.CharP.Lemmas


-- GeneratingTensors
section



/-! # Spanning a finite tensor product from generating sets in each coordinate -/

noncomputable section
namespace BUFM.Jacquet.Parabolic.Iterated
open Module LinearMap
open scoped TensorProduct Classical
universe u v w
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 270000
set_option linter.unusedSectionVars false
variable {I : Type u} [Fintype I] {F : Type u} [Field F]
  {V W : I → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module F (W i)]

open PiTensorProduct

theorem span_rows {κ : I → Type u} (b : ∀ i, κ i → V i)
    (h : ∀ i, Submodule.span F (Set.range (b i)) = ⊤)
    (A : Submodule F (⨂[F] i, V i))
    (ha : ∀ c : ∀ i, κ i, tprod F (fun i ↦ b i (c i)) ∈ A) :
    A = ⊤ := by
  classical
  have go (s : Finset I) (x : ∀ i, V i)
      (hx : ∀ i ∉ s, x i ∈ Set.range (b i)) : tprod F x ∈ A := by
    induction s using Finset.induction_on generalizing x with
    | empty =>
      choose c hc using fun i ↦ hx i (by simp)
      rw [← show (fun i ↦ b i (c i)) = x from funext hc]
      exact ha c
    | @insert i s hi ih =>
      have hi' : x i ∈ Submodule.span F (Set.range (b i)) := by rw [h];trivial
      suffices ∀ y ∈ Submodule.span F (Set.range (b i)),
          tprod F (Function.update x i y) ∈ A by
        simpa using this (x i) hi'
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        apply ih
        intro j hj
        by_cases e : j = i
        · subst j
          simpa using hy
        rw [Function.update_of_ne e]
        exact hx j (by simp [e,hj])
      | zero =>
        rw [MultilinearMap.map_coord_zero _ i (Function.update_self _ _ _)]
        exact A.zero_mem
      | add a b _ _ ha hb =>
        rw [MultilinearMap.map_update_add]
        exact A.add_mem ha hb
      | smul a y _ hy =>
        rw [MultilinearMap.map_update_smul]
        exact A.smul_mem a hy
  refine top_unique ?_
  rw [← PiTensorProduct.span_tprod_eq_top (s:=V) (R:=F)]
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  exact go Finset.univ x (by simp)

def value (a : ∀ i, V i →ₗ[F] F) : (⨂[F] i, V i) →ₗ[F] F :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra F I F).compLinearMap a)

@[simp] theorem value_pure (a : ∀ i, V i →ₗ[F] F) (x : ∀ i, V i) :
    value a (tprod F x) = ∏ i, a i (x i) := by
  rw [value,PiTensorProduct.lift.tprod]
  rfl

theorem value_map (a : ∀ i, W i →ₗ[F] F) (f : ∀ i, V i →ₗ[F] W i)
    (x : ⨂[F] i, V i) :
    value a (PiTensorProduct.map f x) = value (fun i ↦ (a i).comp (f i)) x := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r y => simp only [map_smul,map_tprod,value_pure,LinearMap.comp_apply]
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add]

end BUFM.Jacquet.Parabolic.Iterated
end

end


-- PureCoordinates
section


/-! # Dual tensor coordinates over an arbitrary field -/

noncomputable section
namespace BUFM.Jacquet.Parabolic.Iterated
open Module LinearMap
open scoped TensorProduct Classical
universe u v w
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 270000
set_option linter.unusedSectionVars false
variable {I : Type u} [Fintype I] {F : Type u} [Field F]
  {V W : I → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module F (W i)]

open PiTensorProduct

theorem coord_pure {κ : I → Type u} (b : ∀ i, Basis (κ i) F (V i))
    (c d : ∀ i, κ i) :
    value (fun i ↦ (b i).coord (c i)) (tprod F fun i ↦ b i (d i)) =
      if c = d then (1:F) else 0 := by
  classical
  rw [value_pure]
  by_cases e : c = d
  · subst d
    simp [Basis.coord_apply]
  rw [if_neg e]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp e
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by
    simp [Basis.coord_apply,Finsupp.single_apply,hi.symm])

theorem separates (x : ⨂[F] i, V i) (h : ∀ a : ∀ i, V i →ₗ[F] F, value a x = 0) :
    x = 0 := by
  let b := fun i ↦ Basis.ofVectorSpace F (V i)
  let w := fun c : ∀ i, ↥(Basis.ofVectorSpaceIndex F (V i)) ↦
    tprod F fun i ↦ b i (c i)
  have hx : x ∈ LinearMap.range (Finsupp.linearCombination F w) := by
    rw [Finsupp.range_linearCombination,span_rows (F:=F) (fun i ↦ b i)
      (fun i ↦ (b i).span_eq) (Submodule.span F (Set.range w))
        (fun c ↦ Submodule.subset_span (show w c ∈ Set.range w from ⟨c,rfl⟩))]
    trivial
  obtain ⟨l,rfl⟩ := hx
  have hl : l = 0 := by
    ext c
    have hz := h (fun i ↦ (b i).coord (c i))
    rw [Finsupp.linearCombination_apply,Finsupp.sum,map_sum] at hz
    simp only [map_smul,w,coord_pure,smul_eq_mul,mul_ite,mul_one,mul_zero] at hz
    by_cases hc : c ∈ l.support
    · simpa [Finset.sum_ite_eq,hc] using hz
    · exact not_ne_iff.mp (mt Finsupp.mem_support_iff.mpr hc)
  rw [hl,map_zero]

theorem slice_value (x : ⨂[F] i, V i) (a : ∀ i, V i →ₗ[F] F) (i : I) :
    ∃ v : V i, ∀ l : V i →ₗ[F] F, value (Function.update a i l) x = l v := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r y =>
    refine ⟨r • ((∏ j ∈ Finset.univ.erase i, a j (y j)) • y i),fun l ↦ ?_⟩
    rw [map_smul,map_smul,map_smul,value_pure,
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ i),Function.update_self,smul_eq_mul,smul_eq_mul]
    have e : (∏ j ∈ Finset.univ.erase i, (Function.update a i l j) (y j)) =
        ∏ j ∈ Finset.univ.erase i, a j (y j) :=
      Finset.prod_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [e]
    rfl
  | add x y hx hy =>
    obtain ⟨v,hv⟩ := hx
    obtain ⟨w,hw⟩ := hy
    exact ⟨v+w,fun l ↦ by rw [map_add,hv,hw,map_add]⟩

end BUFM.Jacquet.Parabolic.Iterated
end

end


-- SeparatingRows
section


/-! # Replacing one family of tests by all linear forms -/

noncomputable section
namespace BUFM.Jacquet.Parabolic.Iterated
open Module LinearMap
open scoped TensorProduct Classical
universe u v w
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 270000
set_option linter.unusedSectionVars false
variable {I : Type u} [Fintype I] {F : Type u} [Field F]
  {V W : I → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module F (W i)]

open PiTensorProduct

theorem basis_separates (F : Type u) [Field F] {E : Type u} [AddCommGroup E] [Module F E]
    (x : E) (h : ∀ l : E →ₗ[F] F, l x = 0) : x = 0 := by
  let b := Basis.ofVectorSpace F E
  apply b.repr.injective
  rw [map_zero]
  ext i
  exact h (b.coord i)

theorem extend_tests (x : ⨂[F] i, V i) (D : ∀ i, Set (V i →ₗ[F] F))
    (a : ∀ i, V i →ₗ[F] F)
    (hd : ∀ (i : I) (v : V i), (∀ l ∈ D i, l v = 0) → a i v = 0)
    (hh : ∀ b : ∀ i, V i →ₗ[F] F, (∀ i, b i ∈ D i) → value b x = 0) :
    value a x = 0 := by
  have go (s : Finset I) (b : ∀ i, V i →ₗ[F] F)
      (hb : ∀ i ∉ s, b i ∈ D i) (he : ∀ i ∈ s, b i = a i) : value b x = 0 := by
    induction s using Finset.induction_on generalizing b with
    | empty => exact hh b fun i ↦ hb i (by simp)
    | @insert i s hi ih =>
      obtain ⟨v,hv⟩ := slice_value x b i
      have hi' := he i (Finset.mem_insert_self _ _)
      suffices a i v = 0 by
        have h₁ := hv (b i)
        rw [Function.update_eq_self,hi',this] at h₁
        exact h₁
      apply hd
      intro l hl
      rw [← hv]
      apply ih
      · intro j hj
        by_cases h : j = i
        · subst j
          simpa using hl
        rw [Function.update_of_ne h]
        exact hb j (by simp [h,hj])
      · intro j hj
        rw [Function.update_of_ne (show j ≠ i from fun h ↦ hi (h ▸ hj))]
        exact he j (Finset.mem_insert_of_mem hj)
  exact go Finset.univ a (by simp) (by simp)

variable {G : I → Type u}
def tests (f : ∀ i, G i → V i →ₗ[F] W i) (i : I) : Set (V i →ₗ[F] F) :=
  {l | ∃ g : G i, ∃ h : W i →ₗ[F] F, l = h.comp (f i g)}

theorem detect (f : ∀ i, G i → V i →ₗ[F] W i)
    (hf : ∀ i (v : V i), (∀ g, f i g v = 0) → v = 0)
    (i : I) (v : V i) (hv : ∀ l ∈ tests f i, l v = 0) : v = 0 := by
  apply hf
  intro g
  exact basis_separates F _ fun l ↦ hv _ ⟨g,l,rfl⟩

theorem joint_kernel (f : ∀ i, G i → V i →ₗ[F] W i)
    (hf : ∀ i (v : V i), (∀ g, f i g v = 0) → v = 0)
    (x : ⨂[F] i, V i)
    (hx : ∀ g : ∀ i, G i, PiTensorProduct.map (fun i ↦ f i (g i)) x = 0) : x = 0 := by
  refine separates x fun a ↦ extend_tests x (tests f) a ?_ ?_
  · intro i v hv
    rw [detect f hf i v hv,map_zero]
  intro b hb
  choose g l e using hb
  rw [funext e,← value_map,hx,map_zero]

end BUFM.Jacquet.Parabolic.Iterated
end

end


-- TensorSections
section


/-! # Subspace criteria by evaluating the other variables -/

noncomputable section
namespace BUFM.Jacquet.Parabolic.Iterated
open Module LinearMap
open scoped TensorProduct Classical
universe u v w
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 270000
set_option linter.unusedSectionVars false
variable {I : Type u} [Fintype I] {F : Type u} [Field F]
  {V W : I → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module F (W i)]

variable (S : ∀ i, Submodule F (V i)) (x : ⨂[F] i, V i)

def Slices (D : ∀ i, Set (V i →ₗ[F] F)) : Prop :=
  ∀ i (a : ∀ j, V j →ₗ[F] F), (∀ j, a j ∈ D j) →
    ∃ v ∈ S i, ∀ l : V i →ₗ[F] F, value (Function.update a i l) x = l v

theorem Slices.kill {D : ∀ i, Set (V i →ₗ[F] F)} (hs : Slices S x D)
    (hz : ∀ i, (0 : V i →ₗ[F] F) ∈ D i)
    (hd : ∀ i (v : V i), (∀ l ∈ D i, l v = 0) → v = 0)
    (i : I) (a : ∀ j, V j →ₗ[F] F) (ha : ∀ y ∈ S i, a i y = 0) :
    value a x = 0 := by
  let D' := fun j ↦ {l : V j →ₗ[F] F | (j = i → l = a j) ∧ (j ≠ i → l ∈ D j)}
  refine extend_tests x D' a ?_ ?_
  · intro j v hv
    by_cases h : j = i
    · exact hv _ ⟨fun _ ↦ rfl,fun e ↦ (e h).elim⟩
    rw [hd j v (fun l hl ↦ hv l ⟨fun e ↦ (h e).elim,fun _ ↦ hl⟩),map_zero]
  intro b hb
  have hD : ∀ j, Function.update b i 0 j ∈ D j := by
    intro j
    by_cases hj : j = i
    · subst j
      rw [Function.update_self]
      exact hz i
    rw [Function.update_of_ne hj]
    exact (hb j).2 hj
  obtain ⟨v,hv,he⟩ := hs i _ hD
  have e := he (b i)
  rw [Function.update_idem,Function.update_eq_self,(hb i).1 rfl,ha v hv] at e
  exact e

theorem Slices.restrict {D : ∀ i, Set (V i →ₗ[F] F)} (hs : Slices S x D)
    (hz : ∀ i, (0 : V i →ₗ[F] F) ∈ D i)
    (hd : ∀ i (v : V i), (∀ l ∈ D i, l v = 0) → v = 0)
    (a b : ∀ i, V i →ₗ[F] F) (h : ∀ i y, y ∈ S i → a i y = b i y) :
    value a x = value b x := by
  have go (s : Finset I) (c : ∀ i, V i →ₗ[F] F)
      (hc : ∀ i ∉ s, c i = b i) (he : ∀ i ∈ s, c i = a i) : value c x = value b x := by
    induction s using Finset.induction_on generalizing c with
    | empty => rw [funext fun i ↦ hc i (by simp)]
    | @insert i s hi ih =>
      have hk := Slices.kill S x hs hz hd i (Function.update c i (c i - b i)) (by
        intro y hy
        rw [Function.update_self,he i (by simp),LinearMap.sub_apply,h i y hy,sub_self])
      obtain ⟨v,hv⟩ := slice_value x c i
      rw [hv,LinearMap.sub_apply,sub_eq_zero] at hk
      have eq := hv (c i)
      rw [Function.update_eq_self,hk,← hv] at eq
      rw [eq]
      refine ih _ ?_ ?_
      · intro j hj
        by_cases hji : j = i
        · subst j
          rw [Function.update_self]
        rw [Function.update_of_ne hji]
        exact hc j (by simp [hji,hj])
      · intro j hj
        rw [Function.update_of_ne (show j ≠ i from fun e ↦ hi (e ▸ hj))]
        exact he j (Finset.mem_insert_of_mem hj)
  exact go Finset.univ a (by simp) (by simp)

theorem Slices.lift {D : ∀ i, Set (V i →ₗ[F] F)} (hs : Slices S x D)
    (hz : ∀ i, (0 : V i →ₗ[F] F) ∈ D i)
    (hd : ∀ i (v : V i), (∀ l ∈ D i, l v = 0) → v = 0) :
    ∃ y : ⨂[F] i, S i, PiTensorProduct.map (fun i ↦ (S i).subtype) y = x := by
  choose p hp using fun i ↦ LinearMap.exists_leftInverse_of_injective (S i).subtype
    (LinearMap.ker_eq_bot.mpr (S i).subtype_injective)
  refine ⟨PiTensorProduct.map p x,sub_eq_zero.mp (separates _ ?_)⟩
  intro a
  rw [map_sub,value_map,value_map,sub_eq_zero]
  apply Slices.restrict S x hs hz hd
  intro i v hv
  have e := LinearMap.congr_fun (hp i) ⟨v,hv⟩
  change p i v = ⟨v,hv⟩ at e
  exact congrArg (fun t ↦ a i ((S i).subtype t)) e

end BUFM.Jacquet.Parabolic.Iterated
end

end


-- ModelTensor
section




/-! # Cyclic relations for the algebraic tensor action -/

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
variable {I : Type u} [DecidableEq I] {G : I → Type u} [∀ i, Group (G i)]
    {R : (∀ i, G i) →* End F V}

open ProductFactor Parabolic.Iterated
open scoped TensorProduct
variable [Fintype I]

def together (P : ∀ i, ProductFactor.Model F (G i)) :
    (∀ i, G i) →* End F (⨂[F] i, (P i).W) where
  toFun g := PiTensorProduct.map (fun i ↦ (P i).r (g i))
  map_one' := by simp only [Pi.one_apply,map_one,PiTensorProduct.map_one]
  map_mul' a b := by
    simp only [Pi.mul_apply,map_mul]
    exact PiTensorProduct.map_mul (fun i ↦ (P i).r (a i)) (fun i ↦ (P i).r (b i))

def actual (P : ∀ i, ProductFactor.Model F (G i)) : ProductFactor.Tensor P (together P) where
  pure := PiTensorProduct.tprod F
  gen := PiTensorProduct.span_tprod_eq_top
  equiv _ _ := PiTensorProduct.map_tprod _ _
  dual l := ⟨value l,value_pure l⟩

theorem realize {P : ∀ i, ProductFactor.Model F (G i)} (A : ProductFactor.Factors R (MonoidHom.id _) P)
    (hx : A.Matches x) (hne : x ≠ 0) :
    ∃ f : V →ₗ[F] (⨂[F] i, (P i).W), Function.Injective f ∧
      ∀ g y, f (R g y) = PiTensorProduct.map (fun i ↦ (P i).r (g i)) (f y) := by
  obtain ⟨w,_,hw⟩ := (actual P).orbit
  have h : BUFM.Jacquet.Factors.Simple R := A.simple
  refine orbit_map (s:=R) (r:=together P) (x:=x) (y:=w) (h.cyclic hne) ?_
  intro S c
  exact (A.criterion hx hne _ S c id (by simp)).trans (hw S c).symm

end BUFM.Jacquet.Factors
end

end


-- PanelMagnitude
section




/-! # The normalized absolute value on the local field in the panel -/

noncomputable section
namespace BUFM.Control.Panel.Place.Valuation
open Filter Topology
open scoped Classical
universe u v
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 460000
set_option linter.unusedSectionVars false
variable {P : Place.{u}} (d : P.Valuation)

def size (P : Place.{u}) : ℝ := Fintype.card P.K
theorem large (P : Place.{u}) : 1 < size P := by
  unfold size
  exact_mod_cast Fintype.one_lt_card
theorem positive (P : Place.{u}) : 0 < size P := zero_lt_one.trans (large P)

def gauge (x : P.F) : ℝ := if h : x = 0 then 0 else size P ^ (-d.order (Units.mk0 x h))

theorem gauge_eq_zero : d.gauge 0 = 0 := by simp [gauge]

theorem gauge_unit (u : P.Fˣ) : d.gauge u.val = size P ^ (-d.order u) := by
  rw [gauge,dif_neg u.ne_zero,show Units.mk0 u.val u.ne_zero = u from Units.ext rfl]

theorem gauge_pos {x : P.F} (h : x ≠ 0) : 0 < d.gauge x := by
  rw [gauge,dif_neg h]
  exact zpow_pos (positive P) _

theorem gauge_nonneg (x : P.F) : 0 ≤ d.gauge x := by
  by_cases h : x = 0
  · rw [h,d.gauge_eq_zero]
  exact (d.gauge_pos h).le

theorem gauge_zero {x : P.F} : d.gauge x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ Classical.byContradiction fun hn ↦ (d.gauge_pos hn).ne' h,?_⟩
  rintro rfl
  exact d.gauge_eq_zero

theorem gauge_mul (x y : P.F) : d.gauge (x*y) = d.gauge x * d.gauge y := by
  by_cases hx : x = 0
  · rw [hx,zero_mul,d.gauge_eq_zero,zero_mul]
  by_cases hy : y = 0
  · rw [hy,mul_zero,d.gauge_eq_zero,mul_zero]
  let u := Units.mk0 x hx
  let v := Units.mk0 y hy
  change d.gauge (u*v).val = d.gauge u.val * d.gauge v.val
  rw [d.gauge_unit,d.gauge_unit,d.gauge_unit,d.mul,neg_add,zpow_add₀ (positive P).ne']

theorem gauge_inv (x : P.F) : d.gauge x⁻¹ = (d.gauge x)⁻¹ := by
  by_cases hx : x = 0
  · rw [hx,inv_zero,d.gauge_eq_zero,inv_zero]
  let u := Units.mk0 x hx
  change d.gauge (u.val⁻¹) = (d.gauge u.val)⁻¹
  rw [← Units.val_inv_eq_inv_val,d.gauge_unit,d.gauge_unit,d.inverse,_root_.zpow_neg]

theorem unit_ball (x : P.F) : d.gauge x ≤ 1 ↔ x ∈ P.O := by
  by_cases hx : x = 0
  · rw [hx,d.gauge_eq_zero]
    exact iff_of_true zero_le_one P.O.zero_mem
  let u := Units.mk0 x hx
  change d.gauge u.val ≤ 1 ↔ u.val ∈ P.O
  rw [d.gauge_unit,zpow_le_one_iff_right₀ (large P),neg_nonpos,d.integral_iff]

theorem compare (x y : P.F) (hy : y ≠ 0) :
    d.gauge x ≤ d.gauge y ↔ x*y⁻¹ ∈ P.O := by
  rw [← d.unit_ball,d.gauge_mul,d.gauge_inv,← div_eq_mul_inv,div_le_one (d.gauge_pos hy)]

theorem dominant {x y : P.F} (h : d.gauge x ≤ d.gauge y) : d.gauge (x+y) ≤ d.gauge y := by
  by_cases hy : y = 0
  · rwa [hy,add_zero,← hy]
  rw [d.compare _ y hy,add_mul,mul_inv_cancel₀ hy]
  exact P.O.add_mem ((d.compare x y hy).mp h) P.O.one_mem

theorem nonarch (x y : P.F) : d.gauge (x+y) ≤ max (d.gauge x) (d.gauge y) := by
  rcases le_total (d.gauge x) (d.gauge y) with h|h
  · exact le_max_of_le_right (d.dominant h)
  rw [add_comm]
  exact le_max_of_le_left (d.dominant h)

def absolute : AbsoluteValue P.F ℝ where
  toFun := d.gauge
  nonneg' := d.gauge_nonneg
  map_mul' := d.gauge_mul
  eq_zero' _ := d.gauge_zero
  add_le' x y := (d.nonarch x y).trans
    (max_le (le_add_of_nonneg_right (d.gauge_nonneg y)) (le_add_of_nonneg_left (d.gauge_nonneg x)))

theorem ultra : letI := d.absolute.toNormedField
    IsUltrametricDist P.F := by
  letI := d.absolute.toNormedField
  exact IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm d.nonarch

theorem gauge_pi : d.gauge P.π = (size P)⁻¹ := by
  change d.gauge P.uniformizer.val = _
  rw [d.gauge_unit,d.uniformizer,_root_.zpow_neg,zpow_one]

theorem discrete (x : P.F) (hx : x ≠ 0) : ∃ a : ℤ, d.gauge x = size P ^ a := by
  rw [gauge,dif_neg hx]
  exact ⟨_,rfl⟩

end BUFM.Control.Panel.Place.Valuation
end

end


-- PrincipalTowers
section



/-! # Coordinates of a completion at one element

The source need not be Noetherian. All comparisons below are in the ordinary
adic completion, with its actual quotient coordinates.
-/
noncomputable section
namespace BUFM.Periods.PrincipalTowers
open Ideal
set_option maxHeartbeats 1800000
universe u
variable {R : Type u} [CommRing R] (s : R)

abbrev I := (Ideal.span {s} : Ideal R)
abbrev D := AdicCompletion (I s) R
abbrev Stage (n : ℕ) := R ⧸ (I s)^n
def proj (n : ℕ) : R →+* Stage s n := Ideal.Quotient.mk _
def cut (n : ℕ) : D s →+* Stage s n := (AdicCompletion.evalₐ (I s) n).toRingHom
def inc : R →+* D s := algebraMap _ _
def t : D s := inc s s

@[simp] theorem cut_inc (n : ℕ) (a : R) : cut s n (inc s a) = proj s n a :=
  (AdicCompletion.evalₐ (I s) n).commutes a

theorem proj_zero (n : ℕ) (a : R) : proj s n a = 0 ↔ s^n ∣ a := by
  rw [proj,Ideal.Quotient.eq_zero_iff_mem,I,Ideal.span_singleton_pow,Ideal.mem_span_singleton]

theorem proj_eq (n : ℕ) (a b : R) : proj s n a = proj s n b ↔ s^n ∣ a-b := by
  rw [← sub_eq_zero,← map_sub,proj_zero]

theorem cong (n : ℕ) (a b : R) :
    a ≡ b [SMOD ((I s)^n • ⊤ : Ideal R)] ↔ s^n ∣ a-b := by
  rw [SModEq.sub_mem,show ((I s)^n • ⊤ : Ideal R) = (I s)^n by ext; simp,
    I,Ideal.span_singleton_pow,Ideal.mem_span_singleton]

theorem cut_mk (f : AdicCompletion.AdicCauchySequence (I s) R) (n : ℕ) :
    cut s n (AdicCompletion.mk (I s) R f) = proj s n (f n) :=
  AdicCompletion.evalₐ_mk (I s) n f

theorem ext {x y : D s} (h : ∀ n, cut s n x = cut s n y) : x = y := by
  obtain ⟨f,rfl⟩ := AdicCompletion.mk_surjective (I s) R x
  obtain ⟨g,rfl⟩ := AdicCompletion.mk_surjective (I s) R y
  apply AdicCompletion.ext
  intro n
  have he := h n
  rw [cut_mk,cut_mk,proj_eq] at he
  exact (cong s n (f n) (g n)).mpr he

theorem later {m n : ℕ} (e : m ≤ n) (f : AdicCompletion.AdicCauchySequence (I s) R) :
    cut s m (AdicCompletion.mk (I s) R f) = proj s m (f n) := by
  rw [cut_mk,proj_eq]
  exact (cong s _ _ _).mp (f.property e)

theorem restrict {m n : ℕ} (e : m ≤ n) {x y : D s} (h : cut s n x = cut s n y) :
    cut s m x = cut s m y := by
  obtain ⟨f,rfl⟩ := AdicCompletion.mk_surjective (I s) R x
  obtain ⟨g,rfl⟩ := AdicCompletion.mk_surjective (I s) R y
  rw [cut_mk,cut_mk,proj_eq] at h
  rw [later s e,later s e,proj_eq]
  exact dvd_trans (pow_dvd_pow s e) h

theorem glue (f : ℕ → R) (hf : ∀ m n : ℕ, m ≤ n → s^m ∣ f m - f n) :
    ∃ x : D s, ∀ n, cut s n x = proj s n (f n) := by
  let z : AdicCompletion.AdicCauchySequence (I s) R := ⟨f,fun {m n} e ↦ (cong s m _ _).mpr (hf m n e)⟩
  exact ⟨AdicCompletion.mk (I s) R z,cut_mk s z⟩

theorem compatible_limit (f : ℕ → D s)
    (h : ∀ m n : ℕ, m ≤ n → cut s m (f m) = cut s m (f n)) :
    ∃ x : D s, ∀ n, cut s n (f n) = cut s n x := by
  choose g hg using fun n ↦ (Ideal.Quotient.mk_surjective (cut s n (f n)))
  have he (n : ℕ) : cut s n (inc s (g n)) = cut s n (f n) := (cut_inc _ _ _).trans (hg n)
  obtain ⟨x,hx⟩ := glue s g (fun m n e ↦ by
    rw [← proj_eq,← cut_inc,← cut_inc,he m,h m n e]
    exact (restrict s e (he n)).symm)
  exact ⟨x,fun n ↦ by rw [hx]; exact (hg n).symm⟩

end BUFM.Periods.PrincipalTowers

end
end


-- PrincipalDivision
section


/-! # Division by arbitrary powers of a regular parameter after completion -/
noncomputable section
namespace BUFM.Periods.PrincipalTowers
open Ideal
set_option maxHeartbeats 2400000
universe u
variable {R : Type u} [CommRing R] {s : R}

theorem cut_power (s : R) (k : ℕ) : cut s k (t s ^ k) = 0 := by
  rw [t,← map_pow,cut_inc,proj_zero]

theorem cancel_dvd (hs : IsLeftRegular s) (k n : ℕ) {x : R}
    (h : s^(k+n) ∣ s^k * x) : s^n ∣ x := by
  rw [pow_add] at h
  obtain ⟨z,hz⟩ := h
  exact ⟨z,(hs.pow k) (hz.trans (mul_assoc _ _ _))⟩

theorem cut_zero_iff (hs : IsLeftRegular s) (k : ℕ) (x : D s) :
    cut s k x = 0 ↔ t s ^ k ∣ x := by
  constructor
  · intro hx
    obtain ⟨f,rfl⟩ := AdicCompletion.mk_surjective (I s) R x
    have h (n : ℕ) : s^k ∣ f (k+n) := (proj_zero _ _ _).mp
      ((later s (Nat.le_add_right k n) f).symm.trans hx)
    choose g hg using h
    have hc (m n : ℕ) (e : m ≤ n) : s^m ∣ g m - g n := by
      apply cancel_dvd hs k
      rw [mul_sub,← hg,← hg]
      exact (cong s _ _ _).mp (f.property (Nat.add_le_add_left e k))
    obtain ⟨y,hy⟩ := glue s g hc
    refine ⟨y,ext s fun n ↦ ?_⟩
    rw [later s (Nat.le_add_left n k),hg,map_mul,map_pow,map_mul,map_pow,t,cut_inc,hy]
  · rintro ⟨y,rfl⟩
    rw [map_mul,cut_power,zero_mul]

theorem regular (hs : IsLeftRegular s) : IsLeftRegular (t s) := by
  have h {x : D s} (hx : t s * x = 0) : x = 0 := by
    obtain ⟨f,rfl⟩ := AdicCompletion.mk_surjective (I s) R x
    apply ext s
    intro n
    have ha := congrArg (cut s (1+n)) hx
    rw [map_mul,t,cut_inc,cut_mk,map_zero,← map_mul,proj_zero] at ha
    rw [later s (Nat.le_add_left n 1),map_zero,proj_zero]
    exact cancel_dvd hs 1 n (by rw [pow_one]; exact ha)
  intro x y he
  change t s * x = t s * y at he
  exact sub_eq_zero.mp (h (by rw [mul_sub,he,sub_self]))

theorem equal_iff (hs : IsLeftRegular s) (k : ℕ) (x y : D s) :
    cut s k x = cut s k y ↔ t s ^ k ∣ x-y := by
  rw [← sub_eq_zero,← map_sub,cut_zero_iff hs]

theorem complete (hs : IsLeftRegular s) : IsAdicComplete (I (t s)) (D s) where
  haus' x h := ext s fun n ↦ (equal_iff hs n _ _).mpr ((cong (t s) n _ _).mp (h n))
  prec' f h := by
    obtain ⟨x,hx⟩ := compatible_limit s f fun m n e ↦
      (equal_iff hs m _ _).mpr ((cong (t s) m _ _).mp (h e))
    exact ⟨x,fun n ↦ (cong (t s) n _ _).mpr ((equal_iff hs n _ _).mp (hx n))⟩

end BUFM.Periods.PrincipalTowers

end
end


-- PrincipalValuation
section



/-! # A complete discrete valuation ring from a regular principal maximal ideal -/

noncomputable section
namespace BUFM.Periods.PrincipalTowers
open Ideal IsLocalRing
set_option maxHeartbeats 2200000
universe u v
variable {R : Type u} [CommRing R] {s : R}

section Complete
variable [hmax : (I s).IsMaximal] [hc : IsAdicComplete (I s) R]

theorem factor {x : R} (hx : x ≠ 0) : ∃ n : ℕ, Associated (s^n) x := by
  have h : ∃ n : ℕ, ¬ s^n ∣ x := by
    by_contra! h
    apply hx
    exact IsHausdorff.haus (show IsHausdorff (I s) R from inferInstance) _ fun n ↦
      (cong s n _ _).mpr (by rw [sub_zero]; exact h n)
  obtain ⟨n,hn⟩ := h
  clear hx
  induction n generalizing x with
  | zero => exact False.elim (hn (by rw [pow_zero]; exact one_dvd _))
  | succ n ih =>
    by_cases hu : IsUnit x
    · obtain ⟨u,rfl⟩ := hu
      exact ⟨0,u,by rw [pow_zero,one_mul]⟩
    have hm : x ∈ I s := by
      by_contra h
      exact hu ((isUnit_iff_nmem_of_isAdicComplete_maximal (I s) x).mpr h)
    obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp hm
    obtain ⟨k,u,hu⟩ := ih (x:=y) (fun h ↦ hn (by rw [pow_succ']; exact mul_dvd_mul dvd_rfl h))
    exact ⟨k+1,u,by rw [pow_succ',mul_assoc,hu]⟩

theorem domain (hs : IsLeftRegular s) : IsDomain R := by
  letI : IsLocalRing R := isLocalRing_of_isAdicComplete_maximal (I s)
  haveI : NoZeroDivisors R := by
    constructor
    intro x y hxy
    by_cases hx : x = 0
    · exact .inl hx
    obtain ⟨n,u,rfl⟩ := factor (s:=s) hx
    right
    rw [mul_assoc] at hxy
    have hz : u.val * y = 0 := (hs.pow n) (hxy.trans (mul_zero _).symm)
    exact u.isUnit.mul_right_eq_zero.mp hz
  exact NoZeroDivisors.to_isDomain _

theorem maximal [IsLocalRing R] : maximalIdeal R = I s := by
  ext x
  change ¬ IsUnit x ↔ x ∈ I s
  rw [isUnit_iff_nmem_of_isAdicComplete_maximal (I s),not_not]

theorem dvr [IsDomain R] (hs : IsLeftRegular s) : IsDiscreteValuationRing R := by
  letI : IsLocalRing R := isLocalRing_of_isAdicComplete_maximal (I s)
  have hn : s ≠ 0 := by
    intro he
    exact one_ne_zero (hs (show s * 1 = s * 0 by rw [he,zero_mul,zero_mul]))
  refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨s,IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal s hn (maximal (s:=s)),?_⟩
  exact fun {_} hx ↦ factor (s:=s) hx

end Complete

variable {K : Type v} [Field K]

def residue (q : R →+* K) (hk : RingHom.ker q = I s) : D s →+* K :=
  (Ideal.Quotient.lift ((I s)^1) q (by intro a ha; rw [← RingHom.mem_ker,hk]; rwa [pow_one] at ha)).comp (cut s 1)

theorem residue_inc (q : R →+* K) (hk : RingHom.ker q = I s) (a : R) :
    residue q hk (inc s a) = q a := by
  rw [residue,RingHom.comp_apply,cut_inc]
  rfl

theorem residue_onto (q : R →+* K) (hk : RingHom.ker q = I s) (hq : Function.Surjective q) :
    Function.Surjective (residue q hk) := by
  intro x
  obtain ⟨r,rfl⟩ := hq x
  exact ⟨_,residue_inc q hk r⟩

theorem residue_kernel (hs : IsLeftRegular s) (q : R →+* K) (hk : RingHom.ker q = I s) :
    RingHom.ker (residue q hk) = I (t s) := by
  ext x
  have he : x ∈ I (t s) ↔ cut s 1 x = 0 := by
    rw [cut_zero_iff hs,pow_one]
    exact Ideal.mem_span_singleton
  rw [RingHom.mem_ker,he,residue,RingHom.comp_apply]
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (cut s 1 x)
  rw [← ha,Ideal.Quotient.lift_mk,← RingHom.mem_ker,hk,Ideal.Quotient.eq_zero_iff_mem,pow_one]

theorem maximal_completion (hs : IsLeftRegular s) (q : R →+* K) (hk : RingHom.ker q = I s)
    (hq : Function.Surjective q) : (I (t s)).IsMaximal := by
  rw [← residue_kernel hs q hk]
  exact RingHom.ker_isMaximal_of_surjective _ (residue_onto q hk hq)

end BUFM.Periods.PrincipalTowers

end
end


-- InvertedParameter
section



/-! # The kernel and residue field after inverting one constant -/
noncomputable section
namespace BUFM.Periods.PrincipalTowers
open Ideal
set_option maxHeartbeats 1800000
universe u v
variable {R : Type u} [CommRing R] {s : R} (r : R)
    {K : Type v} [Field K]

abbrev Inv := Localization.Away r
def j : R →+* Inv r := algebraMap R _

theorem factor_denominator (x : Inv r) : ∃ (n : ℕ) (a : R), x * j r r ^ n = j r a :=
  IsLocalization.Away.surj r x

theorem j_unit : IsUnit (j r r) :=
  IsLocalization.Away.algebraMap_isUnit r

theorem j_regular (hs : IsLeftRegular s) : IsLeftRegular (j r s) := by
  have aux {x : Inv r} (e : j r s * x = 0) : x = 0 := by
    obtain ⟨n,a,ha⟩ := factor_denominator r x
    have hc : j r (s*a) = 0 := by rw [map_mul,← ha,← mul_assoc,e,zero_mul]
    have hz : j r a = 0 := by
      obtain ⟨m,hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers r) (Inv r) _).mp hc
      refine (IsLocalization.map_eq_zero_iff (Submonoid.powers r) (Inv r) a).mpr ⟨m,?_⟩
      rw [mul_left_comm] at hm
      exact hs.mul_left_eq_zero_iff.mp hm
    exact ((j_unit r).pow n).mul_left_eq_zero.mp (ha.trans hz)
  intro x y he
  apply sub_eq_zero.mp
  apply aux
  rw [mul_sub,sub_eq_zero]
  exact he

def specialized (q : R →+* K) (hr : q r ≠ 0) : Inv r →+* K :=
  IsLocalization.Away.lift r (isUnit_iff_ne_zero.mpr hr)

@[simp] theorem specialized_j (q : R →+* K) (hr : q r ≠ 0) (a : R) :
    specialized r q hr (j r a) = q a :=
  IsLocalization.Away.lift_eq r (isUnit_iff_ne_zero.mpr hr) a

theorem specialized_onto (q : R →+* K) (hr : q r ≠ 0)
    (h : ∀ z, ∃ (n : ℕ) (a : R), q a = q r ^ n * z) :
    Function.Surjective (specialized r q hr) := by
  intro z
  obtain ⟨n,a,ha⟩ := h z
  obtain ⟨x,hx⟩ := ((j_unit r).pow n).exists_left_inv
  refine ⟨j r a * x,?_⟩
  have he := congrArg (specialized r q hr) hx
  rw [map_mul,map_pow,specialized_j,map_one] at he
  rw [map_mul,specialized_j,ha,mul_comm,mul_comm (q r^n),mul_left_comm,he,mul_one]

theorem specialized_kernel (q : R →+* K) (hr : q r ≠ 0) (hk : RingHom.ker q = I s) :
    RingHom.ker (specialized r q hr) = I (j r s) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨n,a,ha⟩ := factor_denominator r x
    have hz : q a = 0 := by
      rw [← specialized_j r q hr,← ha,map_mul,RingHom.mem_ker.mp hx,zero_mul]
    have h : s ∣ a := Ideal.mem_span_singleton.mp (show a ∈ I s from hk ▸ (show a ∈ RingHom.ker q from hz))
    apply ((I (j r s)).mul_unit_mem_iff_mem ((j_unit r).pow n)).mp
    rw [ha]
    exact Ideal.mem_span_singleton.mpr (map_dvd (j r) h)
  apply (Ideal.span_singleton_le_iff_mem _).mpr
  rw [RingHom.mem_ker,specialized_j,← RingHom.mem_ker,hk]
  exact Ideal.subset_span (Set.mem_singleton _)

end BUFM.Periods.PrincipalTowers

end
end


-- PrincipalMaps
section


/-! # Functoriality of the principal completion over a changing base ring -/
noncomputable section
namespace BUFM.Periods.PrincipalTowers
open Ideal
set_option maxHeartbeats 1800000
universe u v w
variable {R : Type u} [CommRing R] {S : Type v} [CommRing S] {T : Type w} [CommRing T]
    {s : R} {b : S} {c : T}

theorem represented (x : D s) (n : ℕ) : ∃ a, cut s n x = proj s n a := by
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (cut s n x)
  exact ⟨a,ha.symm⟩

theorem descend {x : D s} {n m : ℕ} (e : m ≤ n) {a : R}
    (h : cut s n x = proj s n a) : cut s m x = proj s m a := by
  rw [← cut_inc] at h ⊢
  exact restrict s e h

variable (f : R →+* S) (h : b ∣ f s)

include h in
theorem lift_exists (x : D s) :
    ∃ y : D b, ∀ n a, cut s n x = proj s n a → cut b n y = proj b n (f a) := by
  choose a ha using represented x
  have he (m n : ℕ) (e : m ≤ n) : b^m ∣ f (a m) - f (a n) := by
    rw [← map_sub]
    exact (pow_dvd_pow_of_dvd h m).trans (by
      rw [← map_pow]
      exact map_dvd f ((proj_eq _ _ _ _).mp ((ha m).symm.trans (descend e (ha n)))))
  obtain ⟨y,hy⟩ := glue b (fun n ↦ f (a n)) he
  refine ⟨y,fun n r hr ↦ ?_⟩
  rw [hy,proj_eq,← map_sub]
  exact (pow_dvd_pow_of_dvd h n).trans (by
    rw [← map_pow]
    exact map_dvd f ((proj_eq _ _ _ _).mp ((ha n).symm.trans hr)))

def lift : D s →+* D b where
  toFun x := (lift_exists f h x).choose
  map_zero' := ext b fun n ↦ by
    rw [(lift_exists f h 0).choose_spec n 0 (by rw [map_zero,map_zero]),map_zero,map_zero,map_zero]
  map_one' := ext b fun n ↦ by
    rw [(lift_exists f h 1).choose_spec n 1 (by rw [map_one,map_one]),map_one,map_one,map_one]
  map_add' x y := ext b fun n ↦ by
    obtain ⟨a,ha⟩ := represented x n
    obtain ⟨d,hd⟩ := represented y n
    rw [(lift_exists f h (x+y)).choose_spec n (a+d) (by rw [map_add,ha,hd,map_add]),
      map_add f,map_add,map_add,(lift_exists f h x).choose_spec n _ ha,
      (lift_exists f h y).choose_spec n _ hd]
  map_mul' x y := ext b fun n ↦ by
    obtain ⟨a,ha⟩ := represented x n
    obtain ⟨d,hd⟩ := represented y n
    rw [(lift_exists f h (x*y)).choose_spec n (a*d) (by rw [map_mul,ha,hd,map_mul]),
      map_mul f,map_mul,map_mul,(lift_exists f h x).choose_spec n _ ha,
      (lift_exists f h y).choose_spec n _ hd]

theorem lift_proj (x : D s) (n : ℕ) (a : R) (ha : cut s n x = proj s n a) :
    cut b n (lift f h x) = proj b n (f a) :=
  (lift_exists f h x).choose_spec n a ha

theorem lift_inc (a : R) : lift f h (inc s a) = inc b (f a) := by
  apply ext b
  intro n
  rw [lift_proj f h _ n a (cut_inc _ _ _),cut_inc]

theorem lift_id (g : R →+* R) (hg : ∀ r, g r = r) (h : s ∣ g s) (x : D s) :
    lift g h x = x := by
  apply ext s
  intro n
  obtain ⟨a,ha⟩ := represented x n
  rw [lift_proj _ _ _ _ _ ha,hg,ha]

theorem lift_comp (g : S →+* T) (hg : c ∣ g b) (u : R →+* T) (hu : c ∣ u s)
    (e : ∀ r, u r = g (f r)) (x : D s) : lift u hu x = lift g hg (lift f h x) := by
  apply ext c
  intro n
  obtain ⟨a,ha⟩ := represented x n
  rw [lift_proj u hu _ _ _ ha,lift_proj g hg _ _ _ (lift_proj f h _ _ _ ha),e]

end BUFM.Periods.PrincipalTowers

end
end


-- RationalCompletion
section



/-! # Completing the rationalization of a ring with prescribed integral reduction -/

noncomputable section
namespace BUFM.Periods
open PrincipalTowers Ideal IsLocalRing
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 320000
universe u v
variable {p : ℕ} {R : Type u} [CommRing R] {K : Type v} [Field K]

structure IntegralDatum (p : ℕ) (R : Type u) [CommRing R] (K : Type v) [Field K] where
  q : R →+* K
  s : R
  reg : IsLeftRegular s
  ker : RingHom.ker q = I s
  small : q p ≠ 0
  fractions : ∀ z, ∃ (n : ℕ) (a : R), q a = q p ^ n * z

namespace IntegralDatum
variable (B : IntegralDatum p R K)

abbrev A (p : ℕ) (R : Type u) [CommRing R] := PrincipalTowers.Inv (p:R)
def seed : A p R := j (p:R) B.s
def rational : A p R →+* K := specialized (p:R) B.q B.small

theorem rational_j (a : R) : B.rational (j (p:R) a) = B.q a := specialized_j _ _ _ _

theorem rational_onto : Function.Surjective B.rational :=
  specialized_onto _ _ _ B.fractions

theorem rational_kernel : RingHom.ker B.rational = I B.seed :=
  specialized_kernel _ _ _ B.ker

theorem seed_regular : IsLeftRegular B.seed := j_regular _ B.reg

/-- The completion is taken after inverting p. -/
def Plus : Type u := D B.seed

instance plusRing : CommRing B.Plus := inferInstanceAs (CommRing (D B.seed))

def eta : A p R →+* B.Plus := inc B.seed
def embed : R →+* B.Plus := B.eta.comp (j (p:R))
def parameter : B.Plus := B.embed B.s
def reduction : B.Plus →+* K := residue B.rational B.rational_kernel

theorem reduction_eta (x : A p R) : B.reduction (B.eta x) = B.rational x :=
  residue_inc _ _ x

theorem reduction_embed (x : R) : B.reduction (B.embed x) = B.q x :=
  (B.reduction_eta _).trans (B.rational_j x)

theorem onto : Function.Surjective B.reduction :=
  residue_onto _ _ B.rational_onto

theorem kernel : RingHom.ker B.reduction = I B.parameter :=
  residue_kernel B.seed_regular _ B.rational_kernel

theorem parameter_regular : IsLeftRegular B.parameter := regular B.seed_regular

instance complete_at_parameter : IsAdicComplete (I B.parameter) B.Plus :=
  complete B.seed_regular

instance parameter_maximal : (I B.parameter).IsMaximal := by
  rw [← B.kernel]
  exact RingHom.ker_isMaximal_of_surjective _ B.onto

instance plusDomain : IsDomain B.Plus := domain B.parameter_regular
instance plusDVR : IsDiscreteValuationRing B.Plus := dvr B.parameter_regular

theorem maximal_parameter : maximalIdeal B.Plus = I B.parameter := maximal (s:=B.parameter)

instance plusComplete : IsAdicComplete (maximalIdeal B.Plus) B.Plus := by
  rw [B.maximal_parameter]
  exact B.complete_at_parameter

theorem prime_unit : IsUnit (p:B.Plus) := by
  have h := (j_unit (p:R)).map B.eta
  rwa [map_natCast,map_natCast] at h

theorem irreducible : Irreducible B.parameter :=
  (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr B.maximal_parameter

end IntegralDatum
end BUFM.Periods

end
end


-- CompletedActions
section



/-! # The action on the rational completion and its residue -/
noncomputable section
namespace BUFM.Periods.IntegralDatum
open PrincipalTowers Ideal
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 320000
universe u v w
variable {p : ℕ} {R : Type u} [CommRing R] {K : Type v} [Field K]
    (B : IntegralDatum p R K) {G : Type w} [Group G]

theorem approximate (x : B.Plus) (n : ℕ) :
    ∃ a : A p R, B.parameter ^ n ∣ x - B.eta a := by
  obtain ⟨a,ha⟩ := represented (s:=B.seed) x n
  exact ⟨a,(equal_iff B.seed_regular n x _).mp (ha.trans (cut_inc _ _ _).symm)⟩

theorem end_ext {f g : B.Plus →+* B.Plus} (h : ∀ a, f (B.embed a) = g (B.embed a))
    (hf : B.parameter ∣ f B.parameter) : f = g := by
  have he (a : A p R) : f (B.eta a) = g (B.eta a) := by
    obtain ⟨m,c,hc⟩ := factor_denominator (p:R) a
    have e := h c
    rw [embed,RingHom.comp_apply,← hc,map_mul,map_pow,map_natCast,map_natCast,
      map_mul,map_mul,map_pow,map_pow,map_natCast,map_natCast] at e
    exact (B.prime_unit.pow m).mul_left_inj.mp e
  have hg : B.parameter ∣ g B.parameter := (h B.s) ▸ hf
  apply RingHom.ext
  intro x
  apply PrincipalTowers.ext B.seed
  intro n
  obtain ⟨a,ha⟩ := B.approximate x n
  apply (equal_iff B.seed_regular n _ _).mpr
  have div (l : B.Plus →+* B.Plus) (hl : B.parameter ∣ l B.parameter) :
      B.parameter ^ n ∣ l x - l (B.eta a) := by
    rw [← map_sub]
    exact (pow_dvd_pow_of_dvd hl n).trans (by rw [← map_pow]; exact map_dvd l ha)
  have hd := dvd_sub (div f hf) (div g hg)
  rw [he,sub_sub_sub_cancel_right] at hd
  exact hd

structure Operations (B : IntegralDatum p R K) (G : Type w) [Group G] where
  onR : G → R →+* R
  onK : G → K →+* K
  one : ∀ x, onR 1 x = x
  mul : ∀ g h x, onR (g*h) x = onR g (onR h x)
  equiv : ∀ g a, B.q (onR g a) = onK g (B.q a)

namespace Operations
variable {B} (H : B.Operations G)

def onA (g : G) : A p R →+* A p R :=
  IsLocalization.Away.lift (p:R) (g:=(j (p:R)).comp (H.onR g)) (by
    rw [RingHom.comp_apply,map_natCast]
    exact j_unit _)

theorem onA_j (g : G) (a : R) : H.onA g (j (p:R) a) = j (p:R) (H.onR g a) :=
  IsLocalization.Away.lift_eq (p:R) (g:=(j (p:R)).comp (H.onR g)) _ a

theorem onA_seed (g : G) : B.seed ∣ H.onA g B.seed := by
  have hx : B.q B.s = 0 := by rw [← RingHom.mem_ker,B.ker]; exact Ideal.subset_span rfl
  have hy : H.onR g B.s ∈ RingHom.ker B.q := by rw [RingHom.mem_ker,H.equiv,hx,map_zero]
  rw [B.ker] at hy
  rw [seed,H.onA_j]
  exact map_dvd _ (Ideal.mem_span_singleton.mp hy)

def onPlus (g : G) : B.Plus →+* B.Plus :=
  PrincipalTowers.lift (H.onA g) (H.onA_seed g)

theorem onPlus_eta (g : G) (a : A p R) : H.onPlus g (B.eta a) = B.eta (H.onA g a) :=
  lift_inc _ _ _

theorem onPlus_embed (g : G) (a : R) :
    H.onPlus g (B.embed a) = B.embed (H.onR g a) := by
  rw [embed,RingHom.comp_apply,RingHom.comp_apply,onPlus_eta,onA_j]

theorem onPlus_parameter (g : G) : B.parameter ∣ H.onPlus g B.parameter := by
  change B.eta B.seed ∣ H.onPlus g (B.eta B.seed)
  rw [H.onPlus_eta]
  exact map_dvd _ (H.onA_seed g)

theorem onPlus_one (x : B.Plus) : H.onPlus 1 x = x := by
  have e : H.onPlus 1 = RingHom.id _ :=
    B.end_ext (fun a ↦ by rw [onPlus_embed,H.one]; rfl) (H.onPlus_parameter 1)
  rw [e]
  rfl

theorem onPlus_mul (g h : G) (x : B.Plus) :
    H.onPlus (g*h) x = H.onPlus g (H.onPlus h x) := by
  have e : H.onPlus (g*h) = (H.onPlus g).comp (H.onPlus h) :=
    B.end_ext (fun a ↦ by rw [RingHom.comp_apply,onPlus_embed,onPlus_embed,onPlus_embed,H.mul])
      (H.onPlus_parameter _)
  rw [e]
  rfl

def action : G →* (B.Plus ≃+* B.Plus) where
  toFun g := RingEquiv.ofRingHom (H.onPlus g) (H.onPlus g⁻¹)
    (RingHom.ext fun x ↦ by rw [RingHom.comp_apply,← onPlus_mul,mul_inv_cancel,onPlus_one]; rfl)
    (RingHom.ext fun x ↦ by rw [RingHom.comp_apply,← onPlus_mul,inv_mul_cancel,onPlus_one]; rfl)
  map_one' := RingEquiv.ext H.onPlus_one
  map_mul' g h := RingEquiv.ext (H.onPlus_mul g h)

theorem reduction (g : G) (x : B.Plus) :
    B.reduction (H.action g x) = H.onK g (B.reduction x) := by
  obtain ⟨a,ha⟩ := B.approximate x 1
  rw [pow_one] at ha
  have h1 : B.reduction x = B.reduction (B.eta a) := by
    rw [← sub_eq_zero,← map_sub,← RingHom.mem_ker,B.kernel]
    exact Ideal.mem_span_singleton.mpr ha
  have h2 : B.reduction (H.onPlus g x) = B.reduction (H.onPlus g (B.eta a)) := by
    rw [← sub_eq_zero,← map_sub,← map_sub,← RingHom.mem_ker,B.kernel]
    exact Ideal.mem_span_singleton.mpr ((H.onPlus_parameter g).trans (map_dvd _ ha))
  change B.reduction (H.onPlus g x) = _
  rw [h1,h2,onPlus_eta,B.reduction_eta,B.reduction_eta]
  obtain ⟨m,c,hc⟩ := factor_denominator (p:R) a
  have e := H.equiv g c
  rw [← B.rational_j,← H.onA_j,← B.rational_j c,← hc] at e
  simp only [map_mul,map_pow,map_natCast] at e
  have hp : (p:K) ≠ 0 := by simpa using B.small
  exact mul_right_cancel₀ (pow_ne_zero m hp) e

end Operations
end BUFM.Periods.IntegralDatum

end
end


-- PDSeries
section








/-! # The integral subring of divided power series in a de Rham field -/

noncomputable section
namespace BUFM.Periods.SeriesRing
open Finset
open scoped Classical
set_option maxHeartbeats 1400000
universe u v
variable {E : Type u} [Field E] {W : Type v} [CommRing W]
    {p : ℕ} {D : Subring E} {k : W →+* E} {q : W}
    {f g : ℕ → W} {x y : E}

def Null (p : ℕ) (f : ℕ → W) : Prop :=
  ∀ d : ℕ, ∃ N : ℕ, ∀ i ≥ N, (p:W)^d ∣ f i

def term (k : W →+* E) (q : W) (f : ℕ → W) (i : ℕ) : E :=
  k (f i) * (k q ^ i / (i.factorial:E))

def Expands (D : Subring E) (k : W →+* E) (q : W) (f : ℕ → W) (x : E) : Prop :=
  ∀ n : ℕ, ∃ z ∈ D, x = (∑ i ∈ range n, term k q f i) + (k q)^n * z

def conv (f g : ℕ → W) (m : ℕ) : W :=
  ∑ i ∈ range (m+1), (m.choose i:W) * f i * g (m-i)

theorem Null.conv (hf : Null p f) (hg : Null p g) : Null p (conv f g) := by
  intro d
  obtain ⟨a,ha⟩ := hf d
  obtain ⟨b,hb⟩ := hg d
  refine ⟨a+b, fun n hn ↦ Finset.dvd_sum fun i _ ↦ ?_⟩
  by_cases hi : a ≤ i
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (ha i hi) _) _
  exact dvd_mul_of_dvd_right (hb (n-i) (by omega)) _

theorem Expands.mem (h : Expands D k q f x) : x ∈ D := by
  obtain ⟨a,ha,e⟩ := h 0
  simpa [e] using ha

theorem Expands.neg (h : Expands D k q f x) :
    Expands D k q (fun i ↦ -f i) (-x) := by
  intro n
  obtain ⟨z,hz,e⟩ := h n
  refine ⟨-z,neg_mem hz,?_⟩
  simp only [e,term,map_neg,neg_mul,sum_neg_distrib,mul_neg,neg_add]

theorem Expands.add (h : Expands D k q f x) (l : Expands D k q g y) :
    Expands D k q (fun i ↦ f i + g i) (x+y) := by
  intro n
  obtain ⟨a,ha,ea⟩ := h n
  obtain ⟨b,hb,eb⟩ := l n
  refine ⟨a+b,add_mem ha hb,?_⟩
  simp only [ea,eb,term,map_add,add_mul,sum_add_distrib,mul_add]
  ring

variable [CharZero E]

theorem gamma_mul (t : E) (i j : ℕ) :
    (t^i / (i.factorial:E)) * (t^j / (j.factorial:E)) =
      ((i+j).choose i:E) * (t^(i+j) / ((i+j).factorial:E)) := by
  have hi : (i.factorial:E) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  have hj : (j.factorial:E) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  have hk : ((i+j).factorial:E) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  have he : ((i+j).choose i:E) * i.factorial * j.factorial = (i+j).factorial := by
    have hc := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i j)
    rw [Nat.add_sub_cancel_left] at hc
    exact_mod_cast hc
  rw [pow_add]
  field_simp
  rw [← he]
  ring

theorem term_conv (k : W →+* E) (q : W) (f g : ℕ → W) (n : ℕ) :
    (∑ i ∈ range n, term k q (conv f g) i) =
      ∑ i ∈ range n, term k q f i * ∑ j ∈ range (n-i), term k q g j := by
  simp_rw [Finset.mul_sum]
  rw [← sum_range_diag_flip n (fun i j ↦ term k q f i * term k q g j)]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [term,conv,map_sum,sum_mul]
  refine sum_congr rfl fun i hi ↦ ?_
  have he : i+(m-i) = m := Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))
  have hm := gamma_mul (k q) i (m-i)
  rw [he] at hm
  rw [map_mul,map_mul,map_natCast,term,term,mul_mul_mul_comm (k (f i)) _ (k (g _)),hm]
  ring

theorem Expands.mul (h : Expands D k q f x) (l : Expands D k q g y)
    (hk : ∀ a, k a ∈ D) (hd : ∀ i : ℕ, (i:E)⁻¹ ∈ D) :
    Expands D k q (conv f g) (x*y) := by
  intro n
  obtain ⟨z,hz,e⟩ := h n
  have hl := l.mem
  choose w hw ew using l
  refine ⟨(∑ i ∈ range n, k (f i) * (i.factorial:E)⁻¹ * w (n-i)) + z*y,
    add_mem (D.sum_mem fun i _ ↦ mul_mem (mul_mem (hk _) (hd _)) (hw _)) (mul_mem hz hl),?_⟩
  rw [e,add_mul,sum_mul,term_conv,mul_add,← mul_assoc (k q ^ n) z,
    ← add_assoc,Finset.mul_sum,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i hi ↦ ?_
  have he : k q ^ i * k q ^ (n-i) = k q ^ n := by
    rw [← pow_add,Nat.add_sub_of_le (mem_range.mp hi).le]
  rw [ew (n-i),← he,term,div_eq_mul_inv]
  ring

end BUFM.Periods.SeriesRing

end
end


-- PDAlgebra
section


/-! # Binomial multiplication and integral divided monomials -/

noncomputable section
namespace BUFM.Periods.SeriesRing
open Finset
open scoped Classical
set_option maxHeartbeats 1400000
universe u v
variable {E : Type u} [Field E] {W : Type v} [CommRing W]
    {p : ℕ} {D : Subring E} {k : W →+* E} {q : W}
    {f g : ℕ → W} {x y : E}

structure Base (k : W →+* E) (D : Subring E) : Prop where
  coef : ∀ a, k a ∈ D
  denom : ∀ i : ℕ, (i:E)⁻¹ ∈ D

def mon (m : ℕ) (a : W) (i : ℕ) : W := if i = m then a else 0

theorem mon_null (p m : ℕ) (a : W) : Null p (mon m a) := by
  refine fun d ↦ ⟨m+1,fun i hi ↦ ?_⟩
  rw [mon,if_neg (show i ≠ m by omega)]
  exact dvd_zero _

theorem mon_expands (B : Base k D) (q : W) (m : ℕ) (a : W) :
    Expands D k q (mon m a) (k a * (k q^m / (m.factorial:E))) := by
  intro n
  by_cases h : m < n
  · refine ⟨0,zero_mem _,?_⟩
    rw [sum_eq_single_of_mem m (mem_range.mpr h), term,mon,if_pos rfl,mul_zero,add_zero]
    intro b _ hb
    rw [term,mon,if_neg hb,map_zero,zero_mul]
  have hn : n ≤ m := le_of_not_gt h
  have he : (∑ i ∈ range n, term k q (mon m a) i) = 0 := by
    refine sum_eq_zero fun i hi ↦ ?_
    rw [term,mon,if_neg ((mem_range.mp hi).trans_le hn).ne,map_zero,zero_mul]
  refine ⟨k a * k q^(m-n) * (m.factorial:E)⁻¹,
    mul_mem (mul_mem (B.coef _) (pow_mem (B.coef _) _)) (B.denom _),?_⟩
  have hp : k q ^ n * k q ^ (m-n) = k q ^ m := by rw [← pow_add,Nat.add_sub_of_le hn]
  rw [he,zero_add,div_eq_mul_inv,← hp]
  ring

def integral (p : ℕ) (k : W →+* E) (q : W) (D : Subring E) (x : E) : Prop :=
  ∃ f : ℕ → W, Null p f ∧ Expands D k q f x

theorem constant (p : ℕ) (B : Base k D) (q a : W) : integral p k q D (k a) := by
  refine ⟨_,mon_null p 0 a,?_⟩
  simpa only [Nat.factorial_zero,pow_zero,Nat.cast_one,div_one,mul_one] using
    mon_expands B q 0 a

variable [CharZero E]

def ring (p : ℕ) (q : W) (B : Base k D) : Subring E where
  carrier := {x | integral p k q D x}
  zero_mem' := by simpa only [map_zero] using constant p B q 0
  one_mem' := by simpa only [map_one] using constant p B q 1
  neg_mem' := by
    rintro _ ⟨f,hf,e⟩
    refine ⟨_,?_,e.neg⟩
    intro d
    obtain ⟨m,hm⟩ := hf d
    exact ⟨m,fun i hi ↦ dvd_neg.mpr (hm i hi)⟩
  add_mem' := by
    rintro _ _ ⟨f,hf,e⟩ ⟨g,hg,r⟩
    refine ⟨_,?_,e.add r⟩
    intro d
    obtain ⟨m,hm⟩ := hf d
    obtain ⟨n,hn⟩ := hg d
    exact ⟨max m n,fun i hi ↦ dvd_add (hm i (le_of_max_le_left hi)) (hn i (le_of_max_le_right hi))⟩
  mul_mem' := by
    rintro _ _ ⟨f,hf,e⟩ ⟨g,hg,r⟩
    exact ⟨_,hf.conv hg,e.mul r B.coef B.denom⟩

theorem coefficient (p : ℕ) (B : Base k D) (q a : W) : k a ∈ ring p q B :=
  constant p B q a

theorem gamma (p : ℕ) (B : Base k D) (q : W) (m : ℕ) :
    k q ^ m / (m.factorial:E) ∈ ring p q B := by
  have h : k (1:W) * (k q ^ m / (m.factorial:E)) ∈ ring p q B :=
    ⟨_,mon_null p m 1,mon_expands B q m 1⟩
  simpa only [map_one,one_mul] using h

theorem ring_le (p : ℕ) (B : Base k D) (q : W) : ring p q B ≤ D := by
  rintro a ⟨_,_,h⟩
  exact h.mem

end BUFM.Periods.SeriesRing

end
end


-- PDNil
section



/-! # Divisibility of the pth power of an integral period -/

noncomputable section
namespace BUFM.Periods.SeriesRing
open Finset
open scoped Classical
set_option maxHeartbeats 1400000
universe u v
variable {E : Type u} [Field E] {W : Type v} [CommRing W]
    {p : ℕ} {D : Subring E} {k : W →+* E} {q : W}
    {f g : ℕ → W} {x y : E}

def Scaled (A : Subring E) (p : ℕ) (x : E) : Prop :=
  ∃ z ∈ A, x = (p:E) * z

variable {A : Subring E}

theorem scaled_zero (p : ℕ) (A : Subring E) : Scaled A p 0 := ⟨0,zero_mem _,(mul_zero _).symm⟩

theorem Scaled.mem (h : Scaled A p x) : x ∈ A := by
  obtain ⟨z,hz,rfl⟩ := h
  exact mul_mem (natCast_mem A _) hz

theorem Scaled.dvd (h : Scaled A p x) (hx : x ∈ A) : (p:A) ∣ (⟨x,hx⟩:A) := by
  obtain ⟨z,hz,e⟩ := h
  exact ⟨⟨z,hz⟩,Subtype.ext (by simpa using e)⟩

theorem Scaled.of_dvd (hx : x ∈ A) (h : (p:A) ∣ (⟨x,hx⟩:A)) : Scaled A p x := by
  obtain ⟨z,hz⟩ := h
  exact ⟨z,z.property,by simpa using congrArg A.subtype hz⟩

theorem Scaled.mul_left (h : Scaled A p x) (hy : y ∈ A) : Scaled A p (y*x) := by
  obtain ⟨z,hz,rfl⟩ := h
  exact ⟨_,mul_mem hy hz,by ring⟩

theorem Scaled.pow (h : Scaled A p x) (hp : 0 < p) : Scaled A p (x^p) := by
  apply Scaled.of_dvd (pow_mem h.mem _)
  exact dvd_pow (h.dvd h.mem) hp.ne'

theorem Scaled.add_pow (hp : p.Prime) (hx : x ∈ A) (hy : y ∈ A)
    (h : Scaled A p (x^p)) (e : Scaled A p (y^p)) : Scaled A p ((x+y)^p) := by
  apply Scaled.of_dvd (pow_mem (add_mem hx hy) _)
  let a : A := ⟨x,hx⟩
  let b : A := ⟨y,hy⟩
  have ha : (p:A) ∣ a^p := h.dvd (pow_mem hx _)
  have hb : (p:A) ∣ b^p := e.dvd (pow_mem hy _)
  have hl : (p:A) ∣ (a+b)^p - b^p :=
    hp.dvd_add_pow_sub_pow_of_dvd _ _ ha (dvd_mul_right _ _)
  exact (dvd_sub_left hb).mp hl

theorem choose_blocks (hp : 0 < p) {m : ℕ} (hm : 0 < m) : p ∣ (p*m).choose m := by
  have hpn := Nat.mul_pos hp hm
  have h := Nat.succ_mul_choose_eq (p*m).pred m.pred
  rw [Nat.succ_pred_eq_of_pos hpn,Nat.succ_pred_eq_of_pos hm] at h
  refine ⟨(p*m).pred.choose m.pred,Nat.eq_of_mul_eq_mul_right hm ?_⟩
  exact h.symm.trans (Nat.mul_right_comm _ _ _)

variable [CharZero E]

theorem gamma_power (t : E) (m a : ℕ) :
    ∃ c : ℕ, (t^m / (m.factorial:E))^a = (c:E) * (t^(a*m) / ((a*m).factorial:E)) := by
  induction a with
  | zero => exact ⟨1,by simp⟩
  | succ a ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨c * (m+a*m).choose m,?_⟩
    rw [pow_succ',hc, mul_left_comm, gamma_mul, Nat.cast_mul,
      Nat.succ_mul,Nat.add_comm (a*m),mul_assoc]

theorem gamma_scaled (hp : 0 < p) (B : Base k D) (q : W) {m : ℕ} (hm : 0 < m) :
    Scaled (ring p q B) p ((k q ^ m / (m.factorial:E))^p) := by
  obtain ⟨c,hc⟩ := gamma_power (k q) m p.pred
  obtain ⟨b,hb⟩ := choose_blocks hp hm
  have he : m+p.pred*m = p*m := by rw [add_comm,←Nat.succ_mul,Nat.succ_pred_eq_of_pos hp]
  refine ⟨(c:E)*b*(k q ^ (p*m) / ((p*m).factorial:E)),mul_mem
    (mul_mem (natCast_mem _ _) (natCast_mem _ _)) (gamma _ B _ _),?_⟩
  conv_lhs => arg 2; rw [← Nat.succ_pred_eq_of_pos hp]
  rw [pow_succ',hc,mul_left_comm,gamma_mul,he,hb,Nat.cast_mul]
  ring

theorem partial_scaled (hp : p.Prime) (B : Base k D) (q : W)
    (h : f 0 = 0) (n : ℕ) : Scaled (ring p q B) p ((∑ i ∈ range n,term k q f i)^p) := by
  have ht (i : ℕ) : term k q f i ∈ ring p q B := mul_mem (coefficient _ B _ _) (gamma _ B _ _)
  induction n with
  | zero =>
    rw [sum_range_zero,zero_pow hp.ne_zero]
    exact scaled_zero _ _
  | succ n ih =>
    rw [sum_range_succ]
    refine Scaled.add_pow hp (Subring.sum_mem _ fun i _ ↦ ht _) (ht n) ih ?_
    by_cases hn : n = 0
    · rw [hn,term,h,map_zero,zero_mul,zero_pow hp.ne_zero]
      exact scaled_zero _ _
    rw [term,mul_pow]
    exact (gamma_scaled hp.pos B q (Nat.pos_of_ne_zero hn)).mul_left (pow_mem (coefficient _ B _ _) _)

end BUFM.Periods.SeriesRing

end
end
