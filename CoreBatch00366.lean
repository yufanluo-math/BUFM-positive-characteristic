import CoreBatch00357
import CoreBatch00353
import CoreBatch00284
import Positive.SimultaneousLine
import CoreBatch00293
import Mathlib.Analysis.Complex.Polynomial.Basic


-- Positive.TraceChangeDuality
section



/-! # Independence of the scalar trace for compact duality in degrees two and three -/
noncomputable section
namespace BUFM.CompactSupport.Segment
universe u
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

variable {G V M W : Type u} [Group G] [TopologicalSpace G] [AddCommGroup M] [AddCommGroup W]
    {A : Action G M} {D : Action G W} {S : Places G V}

variable {t s : ClassTrace D S}

theorem three_on_cycles (x : thirdCycles A S) (y : invariants (dual A D)) :
    dualThree t A (qThree A S x) y = t.inv ⟨_,pushThree_cycle y x.property⟩ := by
  rw [dualThree,descent_apply]
  rfl

theorem DetectsThree.change_three [Finite M] [Finite W] (ht : DetectsThree t)
    (h : Function.Bijective (dualThree s A)) : Function.Bijective (dualThree t A) := by
  letI : Finite (M →+ W) :=
    Finite.of_injective (fun f : M →+ W ↦ (f : M → W)) DFunLike.coe_injective
  obtain ⟨f,hf⟩ := circle_bound (AlgebraicClosure ℚ) (invariants (dual A D))
  letI := Finite.of_injective f hf
  letI := Finite.of_injective _ h.1
  suffices hi : Function.Injective (dualThree t A) from
    ⟨hi,(Finite.injective_iff_surjective_of_equiv (Equiv.ofBijective _ h)).mp hi⟩
  rw [injective_iff_map_eq_zero]
  intro a ha
  apply h.1
  rw [map_zero]
  obtain ⟨x,rfl⟩ := onto _ _ a
  apply AddMonoidHom.ext
  intro y
  have he := DFunLike.congr_fun ha y
  rw [three_on_cycles] at he ⊢
  exact kills_three s (ht _ he)

variable [IsTopologicalGroup G] {ha : IsLocallyConstant A} {hd : IsLocallyConstant D}

theorem DetectsThree.change_two [Finite (HOne (dual A D))] (ht : DetectsThree t)
    (h : Function.Bijective (dualCup s ha hd)) : Function.Bijective (dualCup t ha hd) := by
  suffices hi : Function.Injective (dualCup t ha hd) from
    ⟨hi,(Finite.injective_iff_surjective_of_equiv (Equiv.ofBijective _ h)).mp hi⟩
  rw [injective_iff_map_eq_zero]
  intro y hy
  apply h.1
  rw [map_zero]
  obtain ⟨y,rfl⟩ := onto _ _ y
  apply AddMonoidHom.ext
  intro x
  obtain ⟨x,rfl⟩ := onto _ _ x
  have he := DFunLike.congr_fun hy (qc A S x)
  rw [dualCup_apply] at he ⊢
  exact kills_three s (ht _ he)

theorem DetectsThree.duality [Finite M] [Finite W] [Finite (HOne (dual A D))]
    (ht : DetectsThree t) (h₂ : ∃ r : ClassTrace D S, Function.Bijective (dualCup r ha hd))
    (h₃ : ∃ r : ClassTrace D S, Function.Bijective (dualThree r A)) :
    CupDuality t ha hd :=
  ⟨ht.change_two h₂.choose_spec,ht.change_three h₃.choose_spec⟩

end BUFM.CompactSupport.Segment

end
end


-- Positive.TensorOrbit
section


/-! # Cyclic generators for external tensor products -/
noncomputable section
namespace BUFM.Jacquet
open Module LinearMap Finset
universe u v w
set_option maxHeartbeats 1200000

open UnitaryForm
open scoped Classical
namespace ProductFactor

variable {F G H V W Z : Type u} [Field F] [Group G] [Group H]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    [AddCommGroup Z] [Module F Z]
    {s : G →* Module.End F V} {r : G →* Module.End F W} {R : H →* Module.End F V}
    {D : Submodule F V}
set_option maxHeartbeats 2600000

variable {I : Type u} {U : I → Type u} [∀ i, Group (U i)]
    {q : (∀ i, U i) →* H} {P : ∀ i, Model F (U i)}

variable [Fintype I] {E : I → Type u} [∀ i, AddCommGroup (E i)] [∀ i, Module F (E i)]

theorem multilinear_span (a : MultilinearMap F E W) (D : Submodule F W)
    (t : ∀ i, Set (E i)) (ht : ∀ i, Submodule.span F (t i) = ⊤)
    (h : ∀ x, (∀ i, x i ∈ t i) → a x ∈ D) (x : ∀ i, E i) : a x ∈ D := by
  suffices ∀ B : Finset I, ∀ y : ∀ i, E i, (∀ i ∉ B, y i ∈ t i) → a y ∈ D from
    this univ x (by simp)
  intro B
  induction B using Finset.induction_on with
  | empty => exact fun y hy ↦ h _ fun i ↦ hy i (by simp)
  | @insert i B hi ih =>
    intro y hy
    have hz : Submodule.span F (t i) ≤ D.comap (a.toLinearMap y i) := by
      apply Submodule.span_le.mpr
      intro z hZ
      change a (Function.update y i z) ∈ D
      apply ih
      intro j hj
      by_cases e : j = i
      · subst j
        simpa using hZ
      rw [Function.update_of_ne e]
      exact hy j (by simp [e,hj])
    have hx := hz (show y i ∈ Submodule.span F (t i) by rw [ht]; trivial)
    simpa only [Submodule.mem_comap,MultilinearMap.toLinearMap_apply,Function.update_eq_self]
      using hx

structure Tensor (P : ∀ i, Model F (U i)) (r₀ : (∀ i, U i) →* Module.End F W) where
  pure : MultilinearMap F (fun i ↦ (P i).W) W
  gen : Submodule.span F (Set.range pure) = ⊤
  equiv : ∀ g x, r₀ g (pure x) = pure (fun i ↦ (P i).r (g i) (x i))
  dual : ∀ l : ∀ i, Dual F (P i).W, ∃ φ : Dual F W, ∀ x, φ (pure x) = ∏ i, l i (x i)

theorem Tensor.orbit {r₀ : (∀ i, U i) →* Module.End F W}
    (T : Tensor P r₀) : ProductOrbit P r₀ := by
  let y := fun i ↦ (P i).w
  refine ⟨T.pure y,?_,?_⟩
  · apply top_unique
    rw [← T.gen,Submodule.span_le]
    rintro _ ⟨x,rfl⟩
    apply multilinear_span T.pure _ _ (fun i ↦ (P i).cyclic) _ x
    intro z hz
    choose g hg using hz
    exact Submodule.subset_span ⟨g, (T.equiv g y).trans (congrArg T.pure (funext hg))⟩
  intro S c
  simp only [T.equiv]
  constructor
  · intro h l
    obtain ⟨φ,hφ⟩ := T.dual l
    have hh := congrArg φ h
    simp only [map_sum,map_smul,smul_eq_mul,hφ,map_zero] at hh
    exact hh
  intro h
  exact multilinear_tests T.pure S c (fun g i ↦ (P i).r (g i) (y i)) h

end ProductFactor
end BUFM.Jacquet

end
end


-- Positive.OrbitOfQuotients
section


/-! # Descent along a family of quotient maps -/
noncomputable section
namespace BUFM.Jacquet
open Module LinearMap Finset
universe u v w
set_option maxHeartbeats 1200000

open UnitaryForm
open scoped Classical
namespace ProductFactor

variable {F G H V W Z : Type u} [Field F] [Group G] [Group H]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    [AddCommGroup Z] [Module F Z]
    {s : G →* Module.End F V} {r : G →* Module.End F W} {R : H →* Module.End F V}
    {D : Submodule F V}
set_option maxHeartbeats 2600000

variable {I : Type u} {U : I → Type u} [∀ i, Group (U i)]
    {q : (∀ i, U i) →* H} {P : ∀ i, Model F (U i)}

variable [Fintype I] {E : I → Type u} [∀ i, AddCommGroup (E i)] [∀ i, Module F (E i)]
    {Y : I → Type u} [∀ i, AddCommGroup (Y i)] [∀ i, Module F (Y i)]

theorem lift_multilinear (a : MultilinearMap F E W) (f : ∀ i, E i →ₗ[F] Y i)
    (hf : ∀ i, Function.Surjective (f i))
    (hz : ∀ (x : ∀ i, E i) (i : I), f i (x i) = 0 → a x = 0) :
    ∃ b : MultilinearMap F Y W, ∀ x, b (fun i ↦ f i (x i)) = a x := by
  choose g hg using fun i ↦ (f i).exists_rightInverse_of_surjective (range_eq_top.mpr (hf i))
  refine ⟨a.compLinearMap g,fun x ↦ ?_⟩
  suffices ∀ B : Finset I, ∀ y : ∀ i, E i, (∀ i ∉ B, y i = x i) →
      (∀ i, f i (y i) = f i (x i)) → a y = a x by
    apply this univ _ (by simp)
    intro i
    exact DFunLike.congr_fun (hg i) (f i (x i))
  intro B
  induction B using Finset.induction_on with
  | empty =>
    intro y hy _
    exact congrArg a (funext (fun i ↦ hy i (by simp)))
  | @insert i B hi ih =>
    intro y hy he
    have h := hz (Function.update y i (y i - x i)) i (by simp [he])
    rw [a.map_update_sub,Function.update_eq_self,sub_eq_zero] at h
    rw [h]
    apply ih
    · intro j hj
      by_cases e : j = i
      · subst j
        simp
      rw [Function.update_of_ne e]
      exact hy j (by simp [e,hj])
    · intro j
      by_cases e : j = i
      · subst j
        simp
      rw [Function.update_of_ne e,he]

theorem product_of_quotients {r₀ : (∀ i, U i) →* Module.End F W}
    (a : MultilinearMap F E W) (f : ∀ i, E i →ₗ[F] (P i).W)
    (hf : ∀ i, Function.Surjective (f i))
    (hz : ∀ (x : ∀ i, E i) (i : I), f i (x i) = 0 → a x = 0)
    (hgen : Submodule.span F (Set.range a) = ⊤)
    (ha : ∀ g x, ∃ y, r₀ g (a x) = a y ∧
      ∀ i, f i (y i) = (P i).r (g i) (f i (x i)))
    (hd : ∀ l : ∀ i, Dual F (P i).W, ∃ φ : Dual F W, ∀ x, φ (a x) = ∏ i, l i (f i (x i))) :
    ProductOrbit P r₀ := by
  obtain ⟨b,hb⟩ := lift_multilinear a f hf hz
  have he (z : ∀ i, (P i).W) : ∃ x : ∀ i, E i, (fun i ↦ f i (x i)) = z := by
    choose x hx using fun i ↦ hf i (z i)
    exact ⟨x,funext hx⟩
  refine Tensor.orbit ⟨b,?_,?_,?_⟩
  · apply top_unique
    rw [← hgen]
    apply Submodule.span_mono
    rintro _ ⟨x,rfl⟩
    exact ⟨_,hb x⟩
  · intro g z
    obtain ⟨x,rfl⟩ := he z
    obtain ⟨y,hy,heq⟩ := ha g x
    rw [hb,hy,← hb y]
    exact congrArg b (funext heq)
  · intro l
    obtain ⟨φ,hφ⟩ := hd l
    refine ⟨φ,fun z ↦ ?_⟩
    obtain ⟨x,rfl⟩ := he z
    rw [hb,hφ]

end ProductFactor
end BUFM.Jacquet

end
end


-- Positive.FiniteFlagRows
section



/-! # Finitely many rows of a smooth function modulo a product of Borels -/
noncomputable section
namespace BUFM.Jacquet
open Module LinearMap Finset
universe u v w
set_option maxHeartbeats 1200000

open Series Control Filter
open scoped Classical Topology

namespace Rect

variable {I F G : Type u} [Field F] [Group G] {U : I → Type u} [∀ i, Group (U i)]
    {B : ∀ i, Subgroup (U i)} {f : (∀ i, U i) → F}
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 230000

def row (f : (∀ i, U i) → F) (i : I) (x : U i) : (∀ i, U i) → F :=
  fun g ↦ f (Function.update g i x)

omit [Field F] in
theorem row_left (i : I) (b : U i) (h : ∀ g, f (Pi.mulSingle i b * g) = f g)
    (x : U i) : row f i (b * x) = row f i x := by
  funext g
  have he : Pi.mulSingle i b * Function.update g i x = Function.update g i (b*x) := by
    funext j
    by_cases e : j = i
    · subst j
      simp
    simp [Function.update_of_ne e,Pi.mulSingle_eq_of_ne e]
  exact (congrArg f he.symm).trans (h (Function.update g i x))

theorem row_borel (h : LeftRule (1 : allFactors B →* F) f) (i : I)
    (b : B i) (x : U i) : row f i (b.val * x) = row f i x := by
  apply row_left
  have hb : Pi.mulSingle i b.val ∈ allFactors B := by
    apply (Subgroup.mem_pi _).mpr
    intro j _
    by_cases e : j = i
    · subst j
      simp
    rw [Pi.mulSingle_eq_of_ne e]
    exact (B j).one_mem
  intro g
  simpa using h ⟨_,hb⟩ g

def CompactMod [TopologicalSpace G] (H : Subgroup G) : Prop :=
  ∃ K : Set G, IsCompact K ∧ ∀ x : G, ∃ b : H, ∃ k ∈ K, x = b.val*k

variable [∀ i, TopologicalSpace (U i)] [∀ i, IsTopologicalGroup (U i)]

omit [Field F] [∀ i, IsTopologicalGroup (U i)] in
theorem row_right (h : locallyFixed f) (i : I) :
    ∀ᶠ u in 𝓝 (1 : U i), ∀ x, row f i (x * u) = row f i x := by
  have ht : Tendsto (fun u : U i ↦ (Pi.mulSingle i u : ∀ j, U j)) (𝓝 1) (𝓝 1) := by
    simpa using (continuous_mulSingle (π := U) i).tendsto 1
  filter_upwards [ht.eventually h] with u hu
  intro x
  funext g
  have he : Function.update g i x * Pi.mulSingle i u = Function.update g i (x*u) := by
    funext j
    by_cases e : j = i
    · subst j
      simp
    simp [Function.update_of_ne e,Pi.mulSingle_eq_of_ne e]
  exact (congrArg f he.symm).trans (hu (Function.update g i x))

theorem finite_rows (h : f ∈ induced (1 : allFactors B →* F)) (i : I)
    (hc : CompactMod (B i)) : (Set.range (row f i)).Finite := by
  obtain ⟨K,hK,hg⟩ := hc
  letI := isCompact_iff_compactSpace.mp hK
  have hl : IsLocallyConstant (row f i) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have ht : Tendsto (fun u ↦ x⁻¹*u) (𝓝 x) (𝓝 1) := by
      simpa using (continuous_const (y := x⁻¹) |>.mul continuous_id).tendsto x
    filter_upwards [ht.eventually (row_right h.2 i)] with y hy
    simpa using hy x
  apply (hl.comp_continuous (continuous_subtype_val (p := fun x ↦ x ∈ K))).range_finite.subset
  rintro _ ⟨x,rfl⟩
  obtain ⟨b,k,hk,rfl⟩ := hg x
  exact ⟨⟨k,hk⟩,(row_borel h.1 i b k).symm⟩

end Rect
end BUFM.Jacquet

end
end


-- Positive.RectangularExpansion
section


/-! # Expansion in products preserving every one-coordinate stabilizer -/
noncomputable section
namespace BUFM.Jacquet
open Module LinearMap Finset
universe u v w
set_option maxHeartbeats 1200000

open Series Control Filter
open scoped Classical Topology

namespace Rect

variable {I F G : Type u} [Field F] [Group G] {U : I → Type u} [∀ i, Group (U i)]
    {B : ∀ i, Subgroup (U i)} {f : (∀ i, U i) → F}
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 230000

omit [Field F] [∀ i, Group (U i)] in
theorem rows_determine [Fintype I] (g y : ∀ i, U i)
    (h : ∀ i, row f i (g i) = row f i (y i)) : f g = f y := by
  suffices ∀ S : Finset I, ∀ z : ∀ i, U i, (∀ i ∉ S, z i = y i) →
      (∀ i, row f i (z i) = row f i (y i)) → f z = f y from
    this univ g (by simp) h
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro z hz _
    exact congrArg f (funext fun i ↦ hz i (by simp))
  | @insert i S hi ih =>
    intro z hz he
    have hv : f z = f (Function.update z i (y i)) := by
      simpa only [row,Function.update_eq_self] using congrFun (he i) z
    rw [hv]
    apply ih
    · intro j hj
      by_cases e : j = i
      · subst j
        simp
      rw [Function.update_of_ne e]
      exact hz j (by simp [hj,e])
    · intro j
      by_cases e : j = i
      · subst j
        simp
      rw [Function.update_of_ne e,he]

def rectangle [Fintype I] (x : ∀ i, U i → F) : (∀ i, U i) → F :=
  fun g ↦ ∏ i, x i (g i)


variable [∀ i, TopologicalSpace (U i)] [∀ i, IsTopologicalGroup (U i)]

theorem blocks [Fintype I] (h : f ∈ induced (1 : allFactors B →* F))
    (hc : ∀ i, CompactMod (B i)) (D : Submodule F ((∀ i, U i) → F))
    (hd : ∀ x : ∀ i, induced (1 : B i →* F),
      (∀ i (b : U i), (∀ g, f (Pi.mulSingle i b * g) = f g) →
        ∀ a, (x i).val (b*a) = (x i).val a) → rectangle (fun i ↦ (x i).val) ∈ D) :
    f ∈ D := by
  let J := fun i ↦ Set.range (row f i)
  letI : ∀ i, Fintype (J i) := fun i ↦ (finite_rows h i (hc i)).fintype
  let p := fun i (a : U i) ↦ (⟨row f i a,a,rfl⟩ : J i)
  have hp (i : I) (b : U i) (hb : ∀ g, f (Pi.mulSingle i b * g) = f g) (a : U i) :
      p i (b*a) = p i a := Subtype.ext (row_left i b hb a)
  let e := fun i (d : J i) (a : U i) ↦ if p i a = d then (1 : F) else 0
  have hm (i : I) (d : J i) : e i d ∈ induced (1 : B i →* F) := by
    constructor
    · intro b a
      have h₁ : p i (b.val*a) = p i a := Subtype.ext (row_borel h.1 i b a)
      simp [e,h₁]
    filter_upwards [row_right h.2 i] with u hu
    intro a
    have h₁ : p i (a*u) = p i a := Subtype.ext (hu a)
    simp only [e,h₁]
  let r := fun i (d : J i) ↦ Classical.choose d.prop
  let v := fun (d : ∀ i, J i) ↦ rectangle (fun i ↦ e i (d i))
  have hv (d : ∀ i, J i) : v d ∈ D := by
    apply hd (fun i ↦ ⟨_,hm i (d i)⟩)
    intro i b hb a
    dsimp only [e]
    rw [hp i b hb a]
  have he : f = ∑ d, f (fun i ↦ r i (d i)) • v d := by
    funext g
    rw [Finset.sum_apply,sum_eq_single (fun i ↦ p i (g i))]
    · have h₁ : f (fun i ↦ r i (p i (g i))) = f g :=
        rows_determine _ _ fun i ↦ Classical.choose_spec (p i (g i)).prop
      simp [h₁,v,rectangle,e]
    · intro d _ hne
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
      have hz : v d g = 0 := prod_eq_zero (mem_univ i) (if_neg (Ne.symm hi))
      simp [hz]
    · simp
  rw [he]
  exact D.sum_mem fun d _ ↦ D.smul_mem _ (hv d)

end Rect
end BUFM.Jacquet

end
end


-- Positive.RectangleFunctionals
section


/-! # Separation by products of arbitrary algebraic functionals -/
noncomputable section
namespace BUFM.Jacquet
open Module LinearMap Finset
universe u v w
set_option maxHeartbeats 1200000

open Series Control Filter
open scoped Classical Topology

namespace Rect

variable {I F G : Type u} [Field F] [Group G] {U : I → Type u} [∀ i, Group (U i)]
    {B : ∀ i, Subgroup (U i)} {f : (∀ i, U i) → F}
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 230000

variable [Fintype I]

def integrateOne (i : I) (l : Dual F (U i → F)) : Module.End F ((∀ i, U i) → F) where
  toFun a g := l (fun x ↦ a (Function.update g i x))
  map_add' a b := by
    funext g
    exact l.map_add (fun x ↦ a (Function.update g i x)) (fun x ↦ b (Function.update g i x))
  map_smul' c a := by
    funext g
    exact l.map_smul c (fun x ↦ a (Function.update g i x))

omit [∀ i, Group (U i)] in
theorem partial_product (l : ∀ i, Dual F (U i → F)) (S : Finset I) :
    ∃ L : Module.End F ((∀ i, U i) → F), ∀ x g, L (rectangle x) g =
      ∏ i, if i ∈ S then l i (x i) else x i (g i) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨LinearMap.id,by simp [rectangle]⟩
  | @insert i S hi ih =>
    obtain ⟨L,hL⟩ := ih
    refine ⟨(integrateOne i (l i)).comp L,fun x g ↦ ?_⟩
    let d := ∏ j ∈ univ.erase i, if j ∈ S then l j (x j) else x j (g j)
    have ht : (fun y ↦ L (rectangle x) (Function.update g i y)) = d • x i := by
      funext y
      rw [hL,← mul_prod_erase _ _ (mem_univ i),if_neg hi,Function.update_self,
        Pi.smul_apply,smul_eq_mul,mul_comm]
      apply congrArg (· * x i y)
      apply prod_congr rfl
      intro j hj
      rw [Function.update_of_ne (mem_erase.mp hj).1]
    change l i (fun y ↦ L (rectangle x) (Function.update g i y)) = _
    rw [ht,map_smul,smul_eq_mul,← mul_prod_erase _ _ (mem_univ i),if_pos (mem_insert_self _ _),
      mul_comm]
    apply congrArg (l i (x i) * ·)
    apply prod_congr rfl
    intro j hj
    simp only [mem_insert,(mem_erase.mp hj).1,false_or]

theorem product_linear (l : ∀ i, Dual F (U i → F)) :
    ∃ L : Dual F ((∀ i, U i) → F), ∀ x, L (rectangle x) = ∏ i, l i (x i) := by
  obtain ⟨L,hL⟩ := partial_product l univ
  refine ⟨(LinearMap.proj (R := F) (φ := fun _ : (∀ i, U i) ↦ F) 1).comp L,fun x ↦ ?_⟩
  change L (rectangle x) 1 = _
  simp only [hL,mem_univ,if_true]

end Rect
end BUFM.Jacquet

end
end


-- Positive.FlagProduct
section


/-! # Multilinear maps into the smooth flag representation -/
noncomputable section
namespace BUFM.Jacquet
open Module LinearMap Finset
universe u v w
set_option maxHeartbeats 1200000

open Series Control Filter
open scoped Classical Topology

namespace Rect

variable {I F G : Type u} [Field F] [Group G] {U : I → Type u} [∀ i, Group (U i)]
    {B : ∀ i, Subgroup (U i)} {f : (∀ i, U i) → F}
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 230000

abbrev flags [TopologicalSpace G] (C : Subgroup G) (F : Type u) [Field F] :=
  induced (1 : C →* F)


variable [Fintype I] [∀ i, TopologicalSpace (U i)]

theorem product_mem (x : ∀ i, flags (B i) F) :
    rectangle (fun i ↦ (x i).val) ∈ flags (allFactors B) F := by
  constructor
  · intro b g
    rw [MonoidHom.one_apply,one_mul]
    apply prod_congr rfl
    intro i _
    simpa only [MonoidHom.one_apply,one_mul] using
      (x i).prop.1 (component b i) (g i)
  have h : ∀ᶠ u in 𝓝 (1 : ∀ i, U i), ∀ i, ∀ a, (x i).val (a * u i) = (x i).val a :=
    Filter.eventually_all.mpr fun i ↦ ((continuous_apply i).tendsto 1).eventually (x i).prop.2
  filter_upwards [h] with u hu
  exact fun g ↦ prod_congr rfl fun i _ ↦ hu i (g i)

def box (B : ∀ i, Subgroup (U i)) (F : Type u) [Field F] :
    (∀ i, flags (B i) F) → flags (allFactors B) F :=
  fun x ↦ ⟨_,product_mem x⟩

theorem box_update [DecidableEq I] (x : ∀ i, flags (B i) F) (i : I)
    (y : flags (B i) F) (g : ∀ i, U i) :
    (box B F (Function.update x i y)).val g =
      y.val (g i) * ∏ j ∈ univ.erase i, (x j).val (g j) := by
  unfold box rectangle
  dsimp only
  rw [← mul_prod_erase _ _ (mem_univ i),Function.update_self]
  apply congrArg (y.val (g i) * ·)
  apply prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (mem_erase.mp hj).1]

def boxes (B : ∀ i, Subgroup (U i)) (F : Type u) [Field F] :
    MultilinearMap F (fun i ↦ flags (B i) F) (flags (allFactors B) F) where
  toFun := box B F
  map_update_add' := by
    intro dec x i y z
    apply Subtype.ext
    funext g
    change (box B F _).val g = (box B F _).val g + (box B F _).val g
    rw [box_update,box_update,box_update]
    exact add_mul _ _ _
  map_update_smul' := by
    intro dec x i c y
    apply Subtype.ext
    funext g
    change (box B F _).val g = c * (box B F _).val g
    rw [box_update,box_update]
    exact mul_assoc _ _ _

variable [∀ i, IsTopologicalGroup (U i)]

theorem boxes_span (hc : ∀ i, CompactMod (B i)) :
    Submodule.span F (Set.range (boxes B F)) = ⊤ := by
  let D := Submodule.span F (Set.range (boxes B F))
  apply top_unique
  intro y _
  have hy : y.val ∈ D.map (flags (allFactors B) F).subtype := by
    apply blocks y.prop hc
    exact fun x _ ↦ ⟨boxes B F x,Submodule.subset_span ⟨x,rfl⟩,rfl⟩
  obtain ⟨z,hz,he⟩ := hy
  exact (show z = y from Subtype.ext he) ▸ hz

end Rect
end BUFM.Jacquet

end
end


-- Positive.FlagProductRelations
section


/-! # Products descend through every local pullback relation -/
noncomputable section
namespace BUFM.Jacquet
open Module LinearMap Finset
universe u v w
set_option maxHeartbeats 1200000

open Series Control Filter
open scoped Classical Topology

namespace Rect

variable {I F G : Type u} [Field F] [Group G] {U : I → Type u} [∀ i, Group (U i)]
    {B : ∀ i, Subgroup (U i)} {f : (∀ i, U i) → F}
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 230000

def forget [TopologicalSpace G] (C : Subgroup G) (S : Set G) (F : Type u) [Field F] :
    Submodule F (flags C F) :=
  Submodule.span F {f | ∃ b ∈ S, ∀ g, f.val (b*g) = f.val g}

def family (S : ∀ i, Set (U i)) : Set (∀ i, U i) :=
  {g | ∃ i, ∃ b ∈ S i, g = Pi.mulSingle i b}

abbrev special [TopologicalSpace G] (C : Subgroup G) (S : Set G) (F : Type u) [Field F] :=
  flags C F ⧸ forget C S F

variable {S : ∀ i, Set (U i)}

variable [Fintype I] [∀ i, TopologicalSpace (U i)]

def project (B : ∀ i, Subgroup (U i)) (S : ∀ i, Set (U i)) (F : Type u) [Field F] :=
  (forget (allFactors B) (family S) F).mkQ.compMultilinearMap (boxes B F)

theorem box_fixed (x : ∀ i, flags (B i) F) (i : I) {b : U i}
    (hb : ∀ a, (x i).val (b*a) = (x i).val a) (g : ∀ i, U i) :
    (boxes B F x).val (Pi.mulSingle i b * g) = (boxes B F x).val g := by
  apply prod_congr rfl
  intro j _
  by_cases e : j = i
  · subst j
    simpa only [Pi.mul_apply,Pi.mulSingle_eq_same] using hb (g i)
  simp only [Pi.mul_apply,Pi.mulSingle_eq_of_ne e,one_mul]

theorem drop_factor (x : ∀ i, flags (B i) F) (i : I)
    (h : (forget (B i) (S i) F).mkQ (x i) = 0) : project B S F x = 0 := by
  have hl : forget (B i) (S i) F ≤
      (forget (allFactors B) (family S) F).comap ((boxes B F).toLinearMap x i) := by
    apply Submodule.span_le.mpr
    rintro a ⟨b,hb,hf⟩
    apply Submodule.mem_comap.mpr
    refine Submodule.subset_span ⟨Pi.mulSingle i b,⟨i,b,hb,rfl⟩,?_⟩
    rw [MultilinearMap.toLinearMap_apply]
    apply box_fixed _ i
    rw [Function.update_self]
    exact hf
  have hx := hl ((Submodule.Quotient.mk_eq_zero _).mp h)
  rw [Submodule.mem_comap,MultilinearMap.toLinearMap_apply,Function.update_eq_self] at hx
  exact (Submodule.Quotient.mk_eq_zero _).mpr hx

variable [∀ i, IsTopologicalGroup (U i)]

theorem projects_span (S : ∀ i, Set (U i)) (F : Type u) [Field F]
    (hc : ∀ i, CompactMod (B i)) : Submodule.span F (Set.range (project B S F)) = ⊤ := by
  let D := forget (allFactors B) (family S) F
  change Submodule.span F (Set.range (D.mkQ ∘ (boxes B F))) = ⊤
  rw [Set.range_comp,← Submodule.map_span,boxes_span hc,Submodule.map_top]
  exact LinearMap.range_eq_top.mpr D.mkQ_surjective

end Rect
end BUFM.Jacquet

end
end


-- Positive.ProductFlagDuality
section


/-! # Descent of products of functionals to the full flag quotient -/
noncomputable section
namespace BUFM.Jacquet
open Module LinearMap Finset
universe u v w
set_option maxHeartbeats 1200000

open Series Control Filter
open scoped Classical Topology

namespace Rect

variable {I F G : Type u} [Field F] [Group G] {U : I → Type u} [∀ i, Group (U i)]
    {B : ∀ i, Subgroup (U i)} {f : (∀ i, U i) → F}
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 230000

variable [∀ i, TopologicalSpace (U i)] [∀ i, IsTopologicalGroup (U i)]

variable [Fintype I] {S : ∀ i, Set (U i)}

theorem product_dual (hc : ∀ i, CompactMod (B i))
    (l : ∀ i, Dual F (special (B i) (S i) F)) :
    ∃ φ : Dual F (special (allFactors B) (family S) F),
      ∀ x, φ (project B S F x) = ∏ i, l i ((forget (B i) (S i) F).mkQ (x i)) := by
  let D := forget (allFactors B) (family S) F
  choose t ht using fun i ↦ LinearMap.exists_extend ((l i).comp (forget (B i) (S i) F).mkQ)
  obtain ⟨L,hL⟩ := product_linear t
  have he (x : ∀ i, flags (B i) F) : L (rectangle (fun i ↦ (x i).val)) =
      ∏ i, l i ((forget (B i) (S i) F).mkQ (x i)) := by
    rw [hL]
    exact prod_congr rfl fun i _ ↦ DFunLike.congr_fun (ht i) (x i)
  let l₀ := L.comp (flags (allFactors B) F).subtype
  have hh : D ≤ LinearMap.ker l₀ := by
    apply Submodule.span_le.mpr
    rintro a ⟨_,⟨i,b,hb,rfl⟩,ha⟩
    apply LinearMap.mem_ker.mpr
    change L a.val = 0
    apply LinearMap.mem_ker.mp
    apply blocks a.prop hc
    intro x hx
    apply LinearMap.mem_ker.mpr
    rw [he]
    apply prod_eq_zero (mem_univ i)
    have hq : (forget (B i) (S i) F).mkQ (x i) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨b,hb,hx i b ha⟩)
    rw [hq,map_zero]
  exact ⟨D.liftQ l₀ hh,he⟩

end Rect
end BUFM.Jacquet

end
end


-- Positive.TwistedFlagAction
section


/-! # Twisted translations on one flag quotient -/
noncomputable section
namespace BUFM.Jacquet
open Module LinearMap Finset
universe u v w
set_option maxHeartbeats 1200000

open Series Control Filter
open scoped Classical Topology

namespace Rect

variable {I F G : Type u} [Field F] [Group G] {U : I → Type u} [∀ i, Group (U i)]
    {B : ∀ i, Subgroup (U i)} {f : (∀ i, U i) → F}
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 230000

variable [TopologicalSpace G] [IsTopologicalGroup G] {C : Subgroup G} {T : Set G}

def shift (C : Subgroup G) (χ : G →* F) : G →* Module.End F (flags C F) where
  toFun g := χ g • action (1 : C →* F) g
  map_one' := by simp
  map_mul' g h := by
    simp only [map_mul,smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm]

theorem shift_stable (C : Subgroup G) (T : Set G) (χ : G →* F) (g : G) :
    forget C T F ≤ (forget C T F).comap (shift C χ g) := by
  apply Submodule.span_le.mpr
  rintro x ⟨a,hb,ha⟩
  apply Submodule.mem_comap.mpr
  refine Submodule.subset_span ⟨a,hb,fun t ↦ ?_⟩
  change χ g * x.val (a*t*g) = χ g * x.val (t*g)
  rw [mul_assoc,ha]

def twisted (C : Subgroup G) (T : Set G) (χ : G →* F) :
    G →* Module.End F (special C T F) where
  toFun g := (forget C T F).mapQ (forget C T F) (shift C χ g) (shift_stable C T χ g)
  map_one' := by
    apply LinearMap.ext
    intro x
    obtain ⟨t,rfl⟩ := (forget C T F).mkQ_surjective x
    change (forget C T F).mkQ (shift C χ 1 t) = _
    rw [map_one,Module.End.one_apply]
    rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    obtain ⟨t,rfl⟩ := (forget C T F).mkQ_surjective x
    change (forget C T F).mkQ (shift C χ (g*h) t) = _
    rw [map_mul,Module.End.mul_apply]
    rfl

open ProductFactor

structure Irreducible (C : Subgroup G) (T : Set G) (χ : G →* F) : Prop where
  simple : Simple (twisted C T χ)
  scalar : ScalarEnd (twisted C T χ)
  nonzero : ∃ x : special C T F, x ≠ 0

def model {χ : G →* F} (h : Irreducible C T χ) : ProductFactor.Model F G where
  W := special C T F
  r := twisted C T χ
  irreducible := h.simple
  scalar := h.scalar
  w := h.nonzero.choose
  nonzero := h.nonzero.choose_spec

end Rect
end BUFM.Jacquet

end
end


-- Positive.TwistedProductOrbit
section


/-! # A product description of the orbit in the simultaneous quotient -/
noncomputable section
namespace BUFM.Jacquet
open Module LinearMap Finset
universe u v w
set_option maxHeartbeats 1200000

open Series Control Filter
open scoped Classical Topology

namespace Rect

variable {I F G : Type u} [Field F] [Group G] {U : I → Type u} [∀ i, Group (U i)]
    {B : ∀ i, Subgroup (U i)} {f : (∀ i, U i) → F}
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 230000

variable [∀ i, TopologicalSpace (U i)] [∀ i, IsTopologicalGroup (U i)]

open ProductFactor
variable [Fintype I] {S : ∀ i, Set (U i)}

theorem box_shift (χ : ∀ i, U i →* F) (ψ : (∀ i, U i) →* F)
    (h : ∀ g, ψ g = ∏ i, χ i (g i)) (g : ∀ i, U i) (x : ∀ i, flags (B i) F) :
    shift (allFactors B) ψ g (boxes B F x) =
      boxes B F (fun i ↦ shift (B i) (χ i) (g i) (x i)) := by
  apply Subtype.ext
  funext z
  change ψ g * (∏ i, (x i).val (z i * g i)) =
    ∏ i, χ i (g i) * (x i).val (z i * g i)
  rw [h,prod_mul_distrib]

theorem product_orbit {χ : ∀ i, U i →* F} (hc : ∀ i, CompactMod (B i))
    (h : ∀ i, Irreducible (B i) (S i) (χ i))
    (ψ : (∀ i, U i) →* F) (hψ : ∀ g, ψ g = ∏ i, χ i (g i))
    (A : Submodule F (flags (allFactors B) F)) (hA : A = forget (allFactors B) (family S) F)
    (r₀ : (∀ i, U i) →* Module.End F (flags (allFactors B) F ⧸ A))
    (hr : ∀ g x, r₀ g (A.mkQ x) = A.mkQ (shift (allFactors B) ψ g x)) :
    ProductOrbit (fun i ↦ model (h i)) r₀ := by
  subst A
  refine product_of_quotients (project B S F) (fun i ↦ (forget (B i) (S i) F).mkQ)
    (fun i ↦ (forget (B i) (S i) F).mkQ_surjective) drop_factor (projects_span S F hc)
    ?_ (product_dual hc)
  intro g x
  refine ⟨fun i ↦ shift (B i) (χ i) (g i) (x i),?_,fun _ ↦ rfl⟩
  exact (hr g (boxes B F x)).trans (congrArg _ (box_shift χ ψ hψ g x))

end Rect
end BUFM.Jacquet

end
end


-- Positive.AdjacentReflections
section


/-! # Adjacent reflections and parabolic pullbacks -/
noncomputable section
namespace BUFM.Jacquet
open Module LinearMap Finset
universe u v w
set_option maxHeartbeats 1200000

open Series Control Filter
open scoped Classical Topology

namespace Rect

variable {I F G : Type u} [Field F] [Group G] {U : I → Type u} [∀ i, Group (U i)]
    {B : ∀ i, Subgroup (U i)} {f : (∀ i, U i) → F}
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 230000

theorem fixed_closure [TopologicalSpace G] {C : Subgroup G} {x : flags C F} (s : G)
    (h : ∀ a, x.val (s*a) = x.val a) :
    ∀ g ∈ Subgroup.closure (insert s (C : Set G)), ∀ a, x.val (g*a) = x.val a := by
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem y hy =>
    rcases Set.mem_insert_iff.mp hy with rfl | h₁
    · exact h
    intro a
    simpa using x.prop.1 ⟨y,h₁⟩ a
  | one => simp
  | mul y z _ _ hy hz =>
    intro a
    rw [mul_assoc,hy,hz]
  | inv y _ hy =>
    intro a
    simpa using (hy (y⁻¹*a)).symm

open Matrix Control.Steinberg

def steps (ι E : Type u) [Fintype ι] [LinearOrder ι] [Field E] : Set (GL ι E) :=
  {s | ∃ i j : ι, i ⋖ j ∧ s = weyl ι E (Equiv.swap i j)}

end Rect
end BUFM.Jacquet

namespace BUFM.Control.Adeles.Grid
open Matrix Module Finset Steinberg Jacquet
open scoped Classical
universe u
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 240000
variable {C : Grid.{u}} {F : Type u} [Field F]

abbrev groupAtOne (C : Grid.{u}) (v : C.V) := GL C.ι (C.F v)

theorem single_reflection (v : C.V) (i j : C.ι) :
    C.reps (C.reflection v i j) =
      Pi.mulSingle (f := C.groupAtOne) v (weyl C.ι (C.F v) (Equiv.swap i j)) := by
  funext t
  by_cases e : t = v
  · subst t
    simp [reps,reflection]
  simp [reps,reflection,e,Pi.mulSingle_eq_of_ne e]

theorem pullbacks_eq (C : Grid.{u}) [TopologicalSpace C.GroupAt] (F : Type u) [Field F] :
    C.pullbacks F =
      Rect.forget C.Borel (Rect.family (fun v ↦ Rect.steps C.ι (C.F v))) F := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨v,i,j,hij,hx⟩
    refine Submodule.subset_span ⟨C.reps (C.reflection v i j),
      ⟨v,_,⟨i,j,hij,rfl⟩,single_reflection v i j⟩,?_⟩
    exact hx _ (Subgroup.subset_closure (Set.mem_insert _ _))
  apply Submodule.span_le.mpr
  rintro x ⟨_,⟨v,_,⟨i,j,hij,rfl⟩,rfl⟩,hx⟩
  refine Submodule.subset_span ⟨v,i,j,hij,?_⟩
  apply Rect.fixed_closure (x := x)
  rw [single_reflection]
  exact hx

end BUFM.Control.Adeles.Grid

end
end


-- Positive.SchurOnFixedSpace
section




/-! # Schur's lemma from one nonzero finite-dimensional space of invariants -/
noncomputable section
namespace BUFM.Jacquet
open Module LinearMap Finset
universe u v w
set_option maxHeartbeats 1200000

open UnitaryForm
open scoped Classical
namespace ProductFactor

variable {F G H V W Z : Type u} [Field F] [Group G] [Group H]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    [AddCommGroup Z] [Module F Z]
    {s : G →* Module.End F V} {r : G →* Module.End F W} {R : H →* Module.End F V}
    {D : Submodule F V}
set_option maxHeartbeats 2600000

structure Absolute (s : G →* Module.End F V) : Prop where
  simple : Simple s
  scalar : ScalarEnd s
  nonzero : ∃ x : V, x ≠ 0

theorem Absolute.by_fixed [IsAlgClosed F] (hs : Simple s) (K : Subgroup G)
    (hn : FixSpace (s.comp K.subtype) ≠ ⊥)
    (hf : FiniteDimensional F (FixSpace (s.comp K.subtype))) : Absolute s := by
  let Z := FixSpace (s.comp K.subtype)
  obtain ⟨v,hv,hne⟩ := (Submodule.ne_bot_iff _).mp hn
  refine ⟨hs,?_,v,hne⟩
  intro P hp
  letI : Nontrivial Z := Submodule.nontrivial_iff_ne_bot.mpr hn
  have hZ : ∀ x ∈ Z, P x ∈ Z := by
    intro x hx g
    exact (hp g.val x).symm.trans (congrArg P (hx g))
  obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue (P.restrict hZ)
  obtain ⟨w,hw⟩ := hc.exists_hasEigenvector
  have hw' : w.val ∈ Module.End.eigenspace P c :=
    Module.End.mem_eigenspace_iff.mpr (congrArg Subtype.val hw.apply_eq_smul)
  have hi : Preserved s (Module.End.eigenspace P c) := by
    intro g x hx
    rw [Module.End.mem_eigenspace_iff,hp,Module.End.mem_eigenspace_iff.mp hx,map_smul]
  rcases hs _ hi with hz|ht
  · rw [hz,Submodule.mem_bot] at hw'
    exact (hw.2 (Subtype.ext hw')).elim
  exact ⟨c,fun x ↦ Module.End.mem_eigenspace_iff.mp (ht.symm ▸ Submodule.mem_top : x ∈ Module.End.eigenspace P c)⟩

theorem Absolute.transport (h : Absolute s) (e : W ≃ₗ[F] V)
    (he : ∀ g x, e (r g x) = s g (e x)) : Absolute r := by
  have he' (g : G) (y : V) : e.symm (s g y) = r g (e.symm y) := by
    apply e.injective
    rw [he,e.apply_symm_apply,e.apply_symm_apply]
  obtain ⟨x,hx⟩ := h.nonzero
  refine ⟨?_,?_,e.symm x,by simpa using hx⟩
  · intro D hD
    have hp : Preserved s (D.map e.toLinearMap) := by
      rintro g _ ⟨y,hy,rfl⟩
      exact ⟨r g y,hD _ _ hy,he g y⟩
    have hi := Submodule.map_injective_of_injective (f := e.toLinearMap) e.injective
    rcases h.simple _ hp with hz|ht
    · left
      apply hi
      rw [hz,Submodule.map_bot]
    · right
      apply hi
      rw [ht,Submodule.map_top]
      exact (LinearMap.range_eq_top.mpr e.surjective).symm
  intro P hp
  obtain ⟨c,hc⟩ := h.scalar (e.toLinearMap.comp (P.comp e.symm.toLinearMap)) (by
    intro g y
    change e (P (e.symm (s g y))) = s g (e (P (e.symm y)))
    rw [he',hp,he])
  refine ⟨c,fun y ↦ e.injective ?_⟩
  simpa using hc (e y)

end ProductFactor
end BUFM.Jacquet

end
end


-- Positive.AbsoluteLocalComponent
section





/-! # Absolute simplicity of a local constituent in a definite automorphic representation -/
noncomputable section
namespace BUFM.Control.Adeles
open Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {G A X Y Z I : Type u} [Group G] [MulAction G A]
    {P : Level A X} {Q : Level A Y} {D : Level A Z} {K L N : Subgroup G}
    {R : Representatives A I}


open MulAction
namespace CompactPoints
variable {T : CompactPoints A} {B : Type u} [Group B] [MulAction B A]

variable {U V : Subgroup T.H} {e : T.Part G} {f : T.Part B}

variable {F : Type u} [Field F]

variable {D E : T.FreeOpen} {x y : A → F}

variable (j : ℂ ≃+* F)
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 2600000

open Jacquet Jacquet.UnitaryForm
namespace AutomorphicPart
variable {M : Submodule F (A → F)} (h : T.AutomorphicPart M)



include j in
omit [MulAction G A] in
theorem absolute_at [CharZero F] (m : Selector T.H G) (hm : Continuous m.applied)
    {v : M} (hv : v ≠ 0) :
    ∃ D : Submodule F M, ∃ b : SimplePart (h.atPlace m.inl) D,
      ProductFactor.Absolute (G := G) (F := F) (V := ↥D) b.2.1.subaction := by
  letI : IsAlgClosed F := IsAlgClosed.of_exists_root F fun p _ hp ↦ by
    obtain ⟨c,hc⟩ := IsAlgClosed.exists_eval₂_eq_zero j.symm.toRingHom p
      (Polynomial.degree_pos_of_irreducible hp).ne'
    obtain ⟨x,rfl⟩ := j.symm.surjective c
    exact ⟨x,j.symm.injective ((Polynomial.eval₂_at_apply j.symm.toRingHom x).symm.trans
      (hc.trans (map_zero j.symm).symm))⟩
  have ho : IsOpen (m.vectorBox h.whole v : Set T.H) :=
    (h.vector_open v).inter ((h.vector_open v).preimage hm)
  have iso := m.vector_isolates h.whole v
  obtain ⟨D,hD,he⟩ := iso.exists_supported (h.form j) (h.levels ho) (m.vector_fixed hv)
  exact ⟨D,hD,ProductFactor.Absolute.by_fixed (Selector.intrinsic hD) _
    (iso.nonzero h.irreducible hD (m.vector_fixed hv)) (iso.finite hD he (h.finite_at_open ho))⟩

end AutomorphicPart
end CompactPoints
end BUFM.Control.Adeles

end
end
