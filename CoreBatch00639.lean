import CellExpansion
import CoreBatch00312
import CoreBatch00615
import CoreBatch00619
import CoreBatch00621
import Mathlib.Topology.LocallyFinite
import Mathlib.Data.Fintype.Option
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots


-- CompactTable
section



/-! # Uniform finite covers of the compact parabolic quotients -/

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
open Topology Filter
variable {G : I → Type u} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
    [∀ i, IsTopologicalGroup (G i)]
    {P : ∀ i, Subgroup (G i)} (r : ∀ i, P i →* Module.End F (V i))
def CompactMod {H : Type u} [Group H] [TopologicalSpace H] (B : Subgroup H) : Prop :=
  ∃ K : Set H, IsCompact K ∧ ∀ g : H, ∃ p : B, ∃ k ∈ K, g = p.val*k

theorem CompactMod.table {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {B : Subgroup H} (h : CompactMod B) (U : Set H) (hu : U ∈ 𝓝 1) :
    ∃ s : Finset H, ∀ g : H, ∃ p : B, ∃ b : s, ∃ u ∈ U, g = p.val*(b.val*u) := by
  obtain ⟨K,hk,hh⟩ := h
  obtain ⟨O,ho,hop,h₁⟩ := mem_nhds_iff.mp hu
  let D := fun b : H ↦ (fun t ↦ b*t) '' O
  obtain ⟨s,hs⟩ := hk.elim_finite_subcover D (fun b ↦ isOpenMap_mul_left b O hop)
    (fun k _ ↦ Set.mem_iUnion.mpr ⟨k,1,h₁,mul_one k⟩)
  refine ⟨s,fun g ↦ ?_⟩
  obtain ⟨p,k,hK,rfl⟩ := hh g
  obtain ⟨b,hb⟩ := Set.mem_iUnion.mp (hs hK)
  obtain ⟨hs,u,hu',rfl⟩ := Set.mem_iUnion.mp hb
  exact ⟨p,⟨b,hs⟩,u,ho hu',rfl⟩

def Whole (f : (∀ i, G i) → (⨂[F] i, V i)) : Prop :=
  (∀ p : ∀ i, P i, ∀ g : ∀ i, G i, f ((fun i ↦ (p i).val)*g) =
    PiTensorProduct.map (fun i ↦ r i (p i)) (f g)) ∧
  ∀ᶠ a in 𝓝 (1 : ∀ i, G i), ∀ g, f (g*a) = f g

theorem Whole.represent {f : (∀ i, G i) → (⨂[F] i, V i)} (hf : Whole r f)
    (hk : ∀ i, CompactMod (P i)) :
    ∃ x : ⨂[F] i, (G i → V i), ∀ g, sample x g = f g := by
  have hr := hf.2
  rw [nhds_pi,Filter.eventually_iff] at hr
  obtain ⟨_,_,U,hU,hfU⟩ := Filter.mem_pi.mp hr
  choose s hs using fun i ↦ (hk i).table (U i) (hU i)
  choose p b a ha he using hs
  let A := fun i (g : G i) ↦ r i (p i g)
  refine from_cells b A (fun i t ↦ t.val) f (fun g ↦ ?_)
  let t : ∀ i, G i := fun i ↦ (b i (g i)).val
  let u : ∀ i, G i := fun i ↦ a i (g i)
  have e : g = (fun i ↦ (p i (g i)).val) * (t*u) := funext fun i ↦ he i _
  have ht : f (t*u) = f t := hfU (show u ∈ Set.pi _ U from fun i _ ↦ ha i _) t
  exact (congrArg f e).trans ((hf.1 (fun i ↦ p i (g i)) (t*u)).trans
    (congrArg (PiTensorProduct.map fun i ↦ A i (g i)) ht))

end BUFM.Jacquet.Parabolic.Iterated
end

end


-- RowEvaluation
section


/-! # One variable of a tensor-valued function recovered by linear functionals -/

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
variable {G C : I → Type u}
open PiTensorProduct

def tested (g : ∀ i, G i) (l : ∀ i, V i →ₗ[F] F) (i : I) :=
  (l i).comp (point F V G i (g i))

theorem sampled_slice (x : ⨂[F] i, (G i → V i))
    (g : ∀ i, G i) (l : ∀ i, V i →ₗ[F] F) (i : I) :
    ∃ v : G i → V i, (∀ a, value (Function.update (tested g l) i a) x = a v) ∧
      ∀ y a, value (Function.update l i a) (sample x (Function.update g i y)) = a (v y) := by
  obtain ⟨v,hv⟩ := slice_value x (tested g l) i
  refine ⟨v,hv,fun y a ↦ ?_⟩
  rw [sample_value]
  have e : (fun j ↦ (Function.update l i a j).comp
      (point F V G j (Function.update g i y j))) =
      Function.update (tested g l) i (a.comp (point F V G i y)) := by
    funext j
    by_cases h : j = i
    · subst j
      simp
    simp only [Function.update_of_ne h,tested]
  rw [e,hv]
  rfl

theorem single_apply (l : ∀ i, V i →ₗ[F] F) (x : ⨂[F] i, V i)
    (i : I) (a : V i →ₗ[F] F) (r : ∀ i, Module.End F (V i))
    (h : ∀ j, j ≠ i → r j = 1) :
    value (Function.update l i a) (PiTensorProduct.map r x) =
      value (Function.update l i (a.comp (r i))) x := by
  rw [value_map]
  congr 2
  funext j
  by_cases e : j = i
  · subst j
    simp
  rw [Function.update_of_ne e,Function.update_of_ne e,h j e]
  rfl

def sections (S : ∀ i, Submodule F (G i → V i)) (g : ∀ i, G i) :
    (⨂[F] i, S i) →ₗ[F] ⨂[F] i, V i :=
  PiTensorProduct.map (fun i ↦ (point F V G i (g i)).comp (S i).subtype)

theorem sections_injective (S : ∀ i, Submodule F (G i → V i)) (x y : ⨂[F] i, S i)
    (h : ∀ g, sections S g x = sections S g y) : x = y := by
  let f := fun i (a : G i) ↦ (point F V G i a).comp (S i).subtype
  have hf : ∀ i (v : S i), (∀ g, f i g v = 0) → v = 0 :=
    fun i v hv ↦ Subtype.ext (funext hv)
  apply sub_eq_zero.mp
  exact joint_kernel f hf _ fun g ↦ by rw [map_sub,sub_eq_zero]; exact h g

theorem sections_onto [∀ i, Nonempty (G i)] (S : ∀ i, Submodule F (G i → V i))
    (x : ⨂[F] i, (G i → V i))
    (h : ∀ i (g : ∀ j, G j) (l : ∀ j, V j →ₗ[F] F) (v : G i → V i),
       (∀ y a, value (Function.update l i a) (sample x (Function.update g i y)) = a (v y)) →
       v ∈ S i) :
    ∃ z : ⨂[F] i, S i, ∀ g, sections S g z = sample x g := by
  let f := point F V G
  have hs : Slices S x (tests f) := by
    intro i b hb
    choose g l he using hb
    obtain ⟨v,hv,h'⟩ := sampled_slice x g l i
    rw [funext he]
    exact ⟨v,h i g l v h',hv⟩
  have hz (i : I) : (0 : (G i → V i) →ₗ[F] F) ∈ tests f i :=
    ⟨Classical.arbitrary _,0,by ext; rfl⟩
  obtain ⟨y,rfl⟩ := Slices.lift S x hs hz
    (detect f (fun i v hv ↦ funext hv))
  refine ⟨y,fun g ↦ ?_⟩
  rw [sections,PiTensorProduct.map_comp]
  rfl

end BUFM.Jacquet.Parabolic.Iterated
end

end


-- SmoothCoordinate
section



/-! # Each contraction of a smooth parabolic section lies in the prescribed factor -/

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
open Topology Filter
variable {G : I → Type u} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
    [∀ i, IsTopologicalGroup (G i)]
    {P : ∀ i, Subgroup (G i)} (r : ∀ i, P i →* Module.End F (V i))
variable {f : (∀ i, G i) → ⨂[F] i, V i}

theorem Whole.left (hf : Whole r f) (i : I) (g : ∀ j, G j) (p : P i) (y : G i) :
    let t := Function.update (1 : ∀ j, P j) i p
    f (Function.update g i (p.val*y)) =
      PiTensorProduct.map (fun j ↦ r j (t j)) (f (Function.update g i y)) := by
  intro t
  rw [← hf.1 t]
  congr 1
  funext j
  by_cases h : j = i
  · subst j
    simp [t]
  simp [t,h]

theorem Whole.right (hf : Whole r f) (i : I) (g : ∀ j, G j) :
    ∀ᶠ a in 𝓝 (1 : G i), ∀ y, f (Function.update g i (y*a)) =
      f (Function.update g i y) := by
  let u := fun a ↦ Function.update (1 : ∀ j, G j) i a
  have hu : Tendsto u (𝓝 (1 : G i)) (𝓝 1) := by
    apply tendsto_pi_nhds.mpr
    intro j
    by_cases h : j = i
    · subst j
      simp only [u,Function.update_self,Pi.one_apply]
      exact tendsto_id
    simp only [u,Function.update_of_ne h]
    exact tendsto_const_nhds
  filter_upwards [hu.eventually hf.2] with a ha
  intro y
  rw [← ha (Function.update g i y)]
  congr 1
  funext j
  by_cases h : j = i
  · subst j
    simp [u]
  simp [u,h]

theorem Whole.coordinate (hf : Whole r f) (i : I) (g : ∀ j, G j)
    (l : ∀ j, V j →ₗ[F] F) (v : G i → V i)
    (h : ∀ y a, value (Function.update l i a) (f (Function.update g i y)) = a (v y)) :
    v ∈ smoothVectors (r i) := by
  constructor
  · intro p y
    refine sub_eq_zero.mp (basis_separates F _ fun a ↦ ?_)
    rw [map_sub,← h,Whole.left r hf]
    let t := Function.update (1 : ∀ j, P j) i p
    have h₀ (j) (hj : j ≠ i) : r j (t j) = 1 := by simp [t,hj]
    rw [single_apply _ _ _ _ _ h₀,h]
    simp [t]
  filter_upwards [Whole.right r hf i g] with a ha
  intro y
  refine sub_eq_zero.mp (basis_separates F _ fun b ↦ ?_)
  rw [map_sub,← h,← h,ha,sub_self]

abbrev rows := fun i ↦ smoothVectors (r i)

theorem Whole.realize (hf : Whole r f) (hk : ∀ i, CompactMod (P i)) :
    ∃ z : ⨂[F] i, rows r i, ∀ g, sections (rows r) g z = f g := by
  obtain ⟨x,hx⟩ := Whole.represent r hf hk
  have hs : ∀ i (g : ∀ j, G j) (l : ∀ j, V j →ₗ[F] F) (v : G i → V i),
       (∀ y a, value (Function.update l i a) (sample x (Function.update g i y)) = a (v y)) →
       v ∈ rows r i := by
    intro i g l v h
    apply Whole.coordinate r hf i g l v
    simp_rw [hx] at h
    exact h
  obtain ⟨z,hz⟩ := sections_onto (rows r) x hs
  exact ⟨z, fun g ↦ (hz g).trans (hx g)⟩

end BUFM.Jacquet.Parabolic.Iterated
end

end


-- LeviStages
section


/-! # Two nested parabolics with a common normalization -/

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
open Topology Filter
variable {G : I → Type u} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
    [∀ i, IsTopologicalGroup (G i)]
    {P : ∀ i, Subgroup (G i)} {r : ∀ i, P i →* Module.End F (V i)}
variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {B Q : Subgroup H} {T : Type u} [AddCommGroup T] [Module F T]
    {R : Q →* Module.End F T}
    {ρ : B →* Module.End F (⨂[F] i, rows r i)}
structure Tower (r : ∀ i, P i →* Module.End F (V i))
    (ρ : B →* Module.End F (⨂[F] i, rows r i)) (R : Q →* Module.End F T) where
  sectionMap : (∀ i, G i) →* B
  cont : Continuous sectionMap
  proj : B →* (∀ i, G i)
  right : ∀ u, proj (sectionMap u) = u
  χ : B →* Fˣ
  locally : ∀ᶠ p in 𝓝 (1:B), χ p = 1
  compact : ∀ i, CompactMod (P i)
  change : H
  same : ∀ q : Q, ∃ p : B, ∃ s : ∀ i, P i, p.val*change = change*q.val ∧
    proj p = fun i ↦ (s i).val
  back : ∀ (p : B) (s : ∀ i, P i), proj p = (fun i ↦ (s i).val) →
    ∃ q : Q, p.val*change = change*q.val
  regroup : T ≃ₗ[F] (⨂[F] i, V i)
  small : ∀ (p : B) (q : Q) (s : ∀ i, P i), p.val*change = change*q.val →
    proj p = (fun i ↦ (s i).val) → ∀ x, regroup (R q x) =
      (χ p).val • PiTensorProduct.map (fun i ↦ r i (s i)) (regroup x)
  large : ∀ (p : B) x, ρ p x =
    (χ p).val • PiTensorProduct.map (fun i ↦ translate (r i) (proj p i)) x

theorem on_left (s : ∀ i, P i) (z : ⨂[F] i, rows r i) :
    sections (rows r) (fun i ↦ (s i).val) z =
      PiTensorProduct.map (fun i ↦ r i (s i)) (sections (rows r) 1 z) := by
  induction z using PiTensorProduct.induction_on with
  | smul_tprod a v =>
    simp only [map_smul,sections,PiTensorProduct.map_tprod,LinearMap.comp_apply]
    congr 2
    funext i
    exact eval_rule (v i) (s i)
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]

theorem on_right (u w : ∀ i, G i) (z : ⨂[F] i, rows r i) :
    sections (rows r) u (PiTensorProduct.map (fun i ↦ translate (r i) (w i)) z) =
      sections (rows r) (u*w) z := by
  unfold sections
  rw [← LinearMap.comp_apply,← PiTensorProduct.map_comp]
  rfl

namespace Tower
variable (D : Tower r ρ R)

theorem read_large (p : B) (u : ∀ i, G i) (z : ⨂[F] i, rows r i) :
    sections (rows r) u (ρ p z) =
      (D.χ p).val • sections (rows r) (u * D.proj p) z := by
  rw [D.large,map_smul,on_right]

theorem linked (p : B) (q : Q) (s : ∀ i, P i) (hp : p.val*D.change = D.change*q.val)
    (hs : D.proj p = (fun i ↦ (s i).val)) (z : ⨂[F] i, rows r i) :
    D.regroup.symm (sections (rows r) 1 (ρ p z)) =
      R q (D.regroup.symm (sections (rows r) 1 z)) := by
  apply D.regroup.injective
  rw [LinearEquiv.apply_symm_apply,D.small p q s hp hs,LinearEquiv.apply_symm_apply,
    D.read_large,one_mul,hs,on_left]

end Tower

end BUFM.Jacquet.Parabolic.Iterated
end

end


-- FlattenSections
section


/-! # Evaluation at the identity intertwines the two smooth inductions -/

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
open Topology Filter
variable {G : I → Type u} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
    [∀ i, IsTopologicalGroup (G i)]
    {P : ∀ i, Subgroup (G i)} {r : ∀ i, P i →* Module.End F (V i)}
variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {B Q : Subgroup H} {T : Type u} [AddCommGroup T] [Module F T]
    {R : Q →* Module.End F T}
    {ρ : B →* Module.End F (⨂[F] i, rows r i)}

namespace Tower
variable (D : Tower r ρ R)
def flatten : smoothVectors (F:=F) (P:=B) (V:=⨂[F] i, rows r i) ρ →ₗ[F] smoothVectors R where
  toFun x := ⟨fun h ↦ D.regroup.symm (sections (rows r) 1 (x.val (D.change*h))), by
    constructor
    · intro q h
      obtain ⟨p,s,hp,hs⟩ := D.same q
      dsimp only
      rw [← mul_assoc,← hp,mul_assoc,x.prop.1 p,D.linked p q s hp hs]
    · filter_upwards [x.prop.2] with a ha
      intro h
      rw [← mul_assoc,ha]⟩
  map_add' x y := by
    apply Subtype.ext
    funext h
    exact (((D.regroup.symm.toLinearMap).comp (sections (rows r) 1)).map_add
      (x.val (D.change*h)) (y.val (D.change*h)))
  map_smul' t x := by
    apply Subtype.ext
    funext h
    exact ((D.regroup.symm.toLinearMap).comp (sections (rows r) 1)).map_smul t (x.val _)

theorem flatten_at (x : smoothVectors (F:=F) (P:=B) (V:=⨂[F] i, rows r i) ρ) (h : H) :
    (D.flatten x).val h = D.regroup.symm (sections (rows r) 1 (x.val (D.change*h))) := rfl

theorem flatten_action (h : H) (x : smoothVectors (F:=F) (P:=B) (V:=⨂[F] i, rows r i) ρ) :
    D.flatten (translate (F:=F) (P:=B) (V:=⨂[F] i, rows r i) ρ h x) = translate R h (D.flatten x) := by
  apply Subtype.ext
  funext g
  change D.regroup.symm (sections (rows r) 1 (x.val (D.change*g*h))) =
    D.regroup.symm (sections (rows r) 1 (x.val (D.change*(g*h))))
  rw [mul_assoc]

def unpack (x : smoothVectors R) (h : H) (p : B) : ⨂[F] i, V i :=
  (D.χ p).val⁻¹ • D.regroup (x.val (D.change⁻¹*(p.val*h)))

theorem recover (x : smoothVectors (F:=F) (P:=B) (V:=⨂[F] i, rows r i) ρ) (h : H) (p : B) :
    D.unpack (D.flatten x) h p = sections (rows r) (D.proj p) (x.val h) := by
  rw [unpack,D.flatten_at,mul_inv_cancel_left,LinearEquiv.apply_symm_apply,
    x.prop.1 p,D.read_large,one_mul,inv_smul_smul₀ (D.χ p).ne_zero]

theorem flatten_injective : Function.Injective D.flatten := by
  intro x y he
  apply Subtype.ext
  funext h
  apply sections_injective
  intro u
  have ht := congrArg (fun z ↦ D.unpack z h (D.sectionMap u)) he
  dsimp only at ht
  rwa [D.recover,D.recover,D.right] at ht


end Tower

end BUFM.Jacquet.Parabolic.Iterated
end

end


-- NormalizedSlices
section


/-! # The inverse construction descends through the Levi quotient -/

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
open Topology Filter
variable {G : I → Type u} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
    [∀ i, IsTopologicalGroup (G i)]
    {P : ∀ i, Subgroup (G i)} {r : ∀ i, P i →* Module.End F (V i)}
variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {B Q : Subgroup H} {T : Type u} [AddCommGroup T] [Module F T]
    {R : Q →* Module.End F T}
    {ρ : B →* Module.End F (⨂[F] i, rows r i)}

namespace Tower
variable (D : Tower r ρ R)
theorem unpack_rule (x : smoothVectors R) (h : H) (b p : B) (s : ∀ i, P i)
    (hs : D.proj b = fun i ↦ (s i).val) :
    D.unpack x h (b*p) = PiTensorProduct.map (fun i ↦ r i (s i)) (D.unpack x h p) := by
  obtain ⟨q,hq⟩ := D.back b s hs
  have e : D.change⁻¹*((b*p).val*h) = q.val*(D.change⁻¹*(p.val*h)) := by
    rw [Subgroup.coe_mul,mul_assoc,← mul_assoc]
    have he : D.change⁻¹*b.val = q.val*D.change⁻¹ := by
      rw [← mul_inv_eq_iff_eq_mul, inv_inv, mul_assoc, hq,inv_mul_cancel_left]
    rw [he,mul_assoc]
  rw [unpack,unpack,e,x.prop.1 q,D.small b q s hq hs,map_mul,Units.val_mul,
    mul_inv_rev,mul_smul,inv_smul_smul₀ (D.χ b).ne_zero,map_smul]

theorem unpack_eq (x : smoothVectors R) (h : H) {p q : B} (he : D.proj p = D.proj q) :
    D.unpack x h p = D.unpack x h q := by
  have hs : D.proj (p*q⁻¹) = fun i ↦ ((1 : ∀ j, P j) i).val := by
    rw [map_mul,map_inv,he,mul_inv_cancel]
    rfl
  have hu := D.unpack_rule x h _ q 1 hs
  simp only [inv_mul_cancel_right,Pi.one_apply,map_one,PiTensorProduct.map_one] at hu
  exact hu

theorem unpack_shift (x : smoothVectors R) (h : H) (p b : B) :
    D.unpack x (b.val*h) p = (D.χ b).val • D.unpack x h (p*b) := by
  rw [unpack,unpack,Subgroup.coe_mul,mul_assoc,map_mul,Units.val_mul,mul_inv_rev,mul_smul,
    smul_inv_smul₀ (D.χ b).ne_zero]

def reading (x : smoothVectors R) (h : H) (u : ∀ i, G i) :=
  D.unpack x h (D.sectionMap u)

theorem read_shift (x : smoothVectors R) (h : H) (p : B) (u : ∀ i, G i) :
    D.reading x (p.val*h) u = (D.χ p).val • D.reading x h (u * D.proj p) := by
  rw [reading,reading,D.unpack_shift]
  exact congrArg ((D.χ p).val • ·) (D.unpack_eq x h (by rw [map_mul,D.right,D.right]))

theorem read_whole (x : smoothVectors R) (h : H) : Whole r (D.reading x h) := by
  constructor
  · intro p g
    rw [reading,map_mul,reading]
    exact D.unpack_rule x h _ _ p (D.right _)
  have t : Tendsto D.sectionMap (𝓝 1) (𝓝 1) := by simpa using D.cont.tendsto 1
  have hu : Tendsto (fun y ↦ h⁻¹*(D.sectionMap y).val*h) (𝓝 1) (𝓝 1) := by
    have ht : Continuous (fun y ↦ h⁻¹*(D.sectionMap y).val*h) :=
      (continuous_const.mul (continuous_subtype_val.comp D.cont)).mul continuous_const
    simpa using ht.tendsto 1
  filter_upwards [t.eventually D.locally,hu.eventually x.prop.2] with a ha he
  intro u
  have e : D.change⁻¹*((D.sectionMap (u*a)).val*h) =
      (D.change⁻¹*((D.sectionMap u).val*h))*(h⁻¹*(D.sectionMap a).val*h) := by
    rw [map_mul,Subgroup.coe_mul]
    simp only [mul_assoc,mul_inv_cancel_left]
  rw [reading,reading,unpack,unpack,e,he,map_mul,map_mul,ha,mul_one]


end Tower

end BUFM.Jacquet.Parabolic.Iterated
end

end


-- InductionBijection
section


/-! # The normalized transitivity isomorphism for smooth sections -/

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
open Topology Filter
variable {G : I → Type u} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
    [∀ i, IsTopologicalGroup (G i)]
    {P : ∀ i, Subgroup (G i)} {r : ∀ i, P i →* Module.End F (V i)}
variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {B Q : Subgroup H} {T : Type u} [AddCommGroup T] [Module F T]
    {R : Q →* Module.End F T}
    {ρ : B →* Module.End F (⨂[F] i, rows r i)}

namespace Tower
variable (D : Tower r ρ R)
theorem flatten_onto : Function.Surjective D.flatten := by
  intro x
  choose y hy using fun h ↦ Whole.realize r (D.read_whole x h) D.compact
  have hp : ∀ p : B, ∀ h : H, y (p.val*h) = ρ p (y h) := by
    intro p h
    apply sections_injective
    intro u
    rw [hy,D.read_shift,D.read_large,hy]
  have ho : ∀ᶠ a in 𝓝 (1:H), ∀ h, y (h*a) = y h := by
    filter_upwards [x.prop.2] with a ha
    intro h
    apply sections_injective
    intro u
    rw [hy,hy,reading,reading,unpack,unpack,← mul_assoc (D.sectionMap u).val h a,
      ← mul_assoc,ha]
  let z : smoothVectors (F:=F) (P:=B) (V:=⨂[F] i, rows r i) ρ := ⟨y,hp,ho⟩
  refine ⟨z,?_⟩
  apply Subtype.ext
  funext h
  rw [D.flatten_at]
  change D.regroup.symm (sections (rows r) 1 (y _)) = _
  rw [hy,reading,unpack,map_one,Subgroup.coe_one,map_one,Units.val_one,inv_one,
    one_smul,one_mul,inv_mul_cancel_left,LinearEquiv.symm_apply_apply]

def equivalence : (smoothVectors (F:=F) (P:=B) (V:=⨂[F] i, rows r i) ρ) ≃ₗ[F] (smoothVectors R) :=
  LinearEquiv.ofBijective D.flatten ⟨D.flatten_injective,D.flatten_onto⟩

theorem intertwines (h : H) (x : smoothVectors (F:=F) (P:=B) (V:=⨂[F] i, rows r i) ρ) :
    D.equivalence (translate (F:=F) (P:=B) (V:=⨂[F] i, rows r i) ρ h x) = translate R h (D.equivalence x) :=
  D.flatten_action h x


end Tower

end BUFM.Jacquet.Parabolic.Iterated
end

end


-- DirectFactors
section



/-! # A product representation embeds into the tensor of its split cyclic factors -/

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

open scoped TensorProduct
variable [Fintype I]

def appear (R : (∀ i, G i) →* End F V) (h : Simple R) (x : V) (hn : x ≠ 0)
    (hs : ∀ i, ProductFactor.Absolute (inSlot R x i).subaction) :
    ProductFactor.Factors R (MonoidHom.id _) (slotModel R x hn hs) where
  localPart := projection G
  into i z := ⟨Pi.mulSingle i z,rfl,fun _ hj ↦ Pi.mulSingle_eq_of_ne hj z⟩
  out _ _ := rfl
  simple := h
  occurs i := ⟨(orbit (slot R i) x).subtype,Submodule.subtype_injective _,fun _ _ ↦ rfl⟩

theorem factor (h : Simple R) (hn : x ≠ 0)
    (hs : ∀ i, ProductFactor.Absolute (inSlot R x i).subaction) :
    ∃ f : V →ₗ[F] (⨂[F] i, ↥(orbit (slot R i) x)), Function.Injective f ∧
       ∀ g y, f (R g y) = PiTensorProduct.map
         (fun i ↦ (inSlot R x i).subaction (g i)) (f y) := by
  have ha : (appear R h x hn hs).Matches x :=
    fun i ↦ ⟨(orbit (slot R i) x).subtype,fun _ _ ↦ rfl,rfl⟩
  exact realize (appear R h x hn hs) ha hn

theorem Simple.decompose [CharZero F] [IsAlgClosed F] {K : ∀ i, Subgroup (G i)}
    (h : Simple R) (hr : ∀ i, Smooth ((slot R i).comp (K i).subtype))
    (hf : FiniteDimensional F (fixed R K)) (hx : x ∈ fixed R K) (hn : x ≠ 0) :
    ∃ y : V, y ≠ 0 ∧ (∀ i, ProductFactor.Absolute (inSlot R y i).subaction) ∧
      (∃ f : V →ₗ[F] (⨂[F] i, ↥(orbit (slot R i) y)), Function.Injective f ∧
        ∀ g z, f (R g z) = PiTensorProduct.map
          (fun i ↦ (inSlot R y i).subaction (g i)) (f z)) ∧
      ∀ i, ∀ N : Subgroup (G i), Subsingleton (V ⧸ coinvKer (slot R i) N) →
        Subsingleton (↥(orbit (slot R i) y) ⧸ coinvKer (inSlot R y i).subaction N) := by
  obtain ⟨y,hy,hne,hm⟩ := h.simultaneous hr hf hx hn
  have ha := fun i ↦ slot_absolute hf hy hne (hm i)
  refine ⟨y,hne,ha,factor h hne ha,?_⟩
  intro i
  obtain ⟨p,hp,he⟩ := splits h hne ha i
  exact descend p (fun v ↦ ⟨v.val,hp v⟩) he

end BUFM.Jacquet.Factors
end

end


-- ClosedPieces
section



/-! # Disjoint closed translates and the remaining closed subset -/

noncomputable section
namespace BUFM.Singular
open Filter Set Topology
open scoped Classical
set_option maxHeartbeats 3600000
universe u v w
variable {I : Type u} {X : Type v} [TopologicalSpace X] {d : I → X ≃ₜ X}
open Set

structure Pieces (d : I → X ≃ₜ X) where
  U : Set X
  closed : IsClosed U
  apart : ∀ i j, i ≠ j → Disjoint (d i '' U) (d j '' U)
namespace Pieces
variable (A : Pieces d)

def region (i : I) := d i '' A.U
def rest := {x : X | ∀ i, x ∉ interior (A.region i)}

theorem region_closed (i : I) : IsClosed (A.region i) := (d i).isClosedMap A.U A.closed

theorem rest_closed : IsClosed A.rest := by
  have h : A.rest = ⋂ i, (interior (A.region i))ᶜ := by ext; simp [rest]
  rw [h]
  exact isClosed_iInter fun i ↦ isOpen_interior.isClosed_compl

theorem unique {i j : I} {x : X} (hi : x ∈ A.region i) (hj : x ∈ A.region j) : i = j :=
  Classical.byContradiction fun h ↦ Set.disjoint_left.mp (A.apart i j h) hi hj

theorem outside {i : I} {x : X} (h : x ∈ A.rest) (e : d i ((d i).symm x) = x) :
    (d i).symm x ∉ interior A.U := by
  intro u
  apply h i
  rw [region, ← (d i).image_interior]
  exact ⟨_,u,e⟩

def lift (i : I) (x : X) (h : x ∈ A.region i) : A.U :=
  ⟨(d i).symm x,by
    obtain ⟨u,hu,rfl⟩ := h
    rwa [Homeomorph.symm_apply_apply]⟩

theorem lift_of (i : I) (x : A.U) (h : d i x.val ∈ A.region i) :
    A.lift i (d i x.val) h = x := Subtype.ext ((d i).symm_apply_apply _)

theorem lift_back (i : I) (x : X) (h : x ∈ A.region i) :
    d i (A.lift i x h).val = x := (d i).apply_symm_apply x

theorem alternative (x : X) : (∃ i, x ∈ A.region i) ∨ x ∈ A.rest :=
  or_iff_not_imp_left.mpr (fun h i hi ↦ h ⟨i,interior_subset hi⟩)

def sets : Option I → Set X
  | none => A.rest
  | some i => A.region i

theorem closed_sets (j : Option I) : IsClosed (A.sets j) := by
  cases j with
  | none => exact A.rest_closed
  | some i => exact A.region_closed i
end Pieces

end BUFM.Singular
end
end


-- PastingMotions
section



/-! # Pasting continuous motions on disjoint closed patches and their exterior -/

noncomputable section
namespace BUFM.Singular
open Filter Set Topology
open scoped Classical
set_option maxHeartbeats 3600000
universe u v w
variable {I : Type u} {X : Type v} [TopologicalSpace X] {d : I → X ≃ₜ X}
open Set
namespace Pieces
variable (A : Pieces d)
variable {T : Type w} {Y : Type*} [TopologicalSpace T] [TopologicalSpace Y]
    (g : ∀ _ : I, C(T × A.U,Y)) (r : C(T × A.rest,Y))

def joins := ∀ (i : I) (t : T) (x : A.U) (h : d i x.val ∈ A.rest),
  g i (t,x) = r (t,⟨d i x.val,h⟩)

def blend (q : T × X) : Y :=
  if h : ∃ i, q.2 ∈ A.region i then g h.choose (q.1,A.lift _ _ h.choose_spec)
  else r (q.1,⟨q.2,(A.alternative _).resolve_left h⟩)

theorem pieces {i : I} (t : T) {x : X} (h : x ∈ A.region i) :
    A.blend g r (t,x) = g i (t,A.lift _ _ h) := by
  have e : ∃ i, x ∈ A.region i := ⟨i,h⟩
  unfold blend
  dsimp only
  rw [dif_pos e]
  have eq := A.unique e.choose_spec h
  subst i
  rfl

theorem applied (i : I) (t : T) (x : A.U) :
    A.blend g r (t,d i x.val) = g i (t,x) := by
  have h : d i x.val ∈ A.region i := ⟨_,x.prop,rfl⟩
  rw [A.pieces g r t h,A.lift_of]

theorem outside_eq (h : A.joins g r) (t : T) (x : A.rest) :
    A.blend g r (t,x.val) = r (t,x) := by
  by_cases he : ∃ i, x.val ∈ A.region i
  · obtain ⟨i,hi⟩ := he
    have h' : d i (A.lift i x.val hi).val ∈ A.rest := by rw [A.lift_back];exact x.prop
    rw [A.pieces g r t hi,h i t _ h']
    exact congrArg (fun q ↦ r (t,q)) (Subtype.ext (A.lift_back i _ hi))
  exact dif_neg he

theorem continuous [Finite I] (h : A.joins g r) : Continuous (A.blend g r) := by
  let S : Option I → Set (T × X) := fun i ↦ Prod.snd ⁻¹' A.sets i
  have e : (⋃ i, S i) = univ := by
    apply Set.eq_univ_of_forall
    intro q
    rcases A.alternative q.2 with ⟨i,hi⟩|hr
    · exact Set.mem_iUnion.mpr ⟨some i,hi⟩
    exact Set.mem_iUnion.mpr ⟨none,hr⟩
  letI := Fintype.ofFinite I
  apply (locallyFinite_of_finite S).continuous e (fun i ↦ (A.closed_sets i).preimage continuous_snd)
  intro i
  rw [continuousOn_iff_continuous_restrict]
  cases i with
  | none =>
    let f : S none → T × A.rest := fun q ↦ (q.val.1,⟨q.val.2,q.prop⟩)
    have hf : Continuous f := continuous_subtype_val.fst.prodMk
      (continuous_subtype_val.snd.subtype_mk _)
    exact (r.continuous.comp hf).congr (fun q ↦ (A.outside_eq g r h _ (f q).2).symm)
  | some i =>
    let f : S (some i) → T × A.U := fun q ↦ (q.val.1,A.lift i q.val.2 q.prop)
    have hf : Continuous f := continuous_subtype_val.fst.prodMk
      (((d i).symm.continuous.comp continuous_subtype_val.snd).subtype_mk _)
    exact ((g i).continuous.comp hf).congr (fun q ↦ (A.pieces g r (i:=i) _ q.prop).symm)
end Pieces

end BUFM.Singular
end
end


-- SymmetricReturn
section


/-! # Cutting out one local return from a symmetric geometric monodromy -/

noncomputable section
namespace BUFM.Singular
open Filter Set Topology
open scoped Classical
set_option maxHeartbeats 3600000
universe u v w
variable {I : Type u} {X : Type v} [TopologicalSpace X] {d : I → X ≃ₜ X}

structure SymmetricReturn (d : I → X ≃ₜ X) where
  U : Set X
  closed : IsClosed U
  apart : ∀ i j, i ≠ j → Disjoint (d i '' U) (d j '' U)
  full : X ≃ₜ X
  stable : ∀ x, full x ∈ U ↔ x ∈ U
  away : ∀ x, (∀ i, x ∉ interior (d i '' U)) → full x = x
  equivariant : ∀ i x, full (d i x) = d i (full x)

namespace SymmetricReturn
variable (A : SymmetricReturn d) (h : ∃ i, ∀ x, d i x = x)

include h in
theorem boundary (x : X) (hx : x ∈ frontier A.U) : A.full x = x := by
  obtain ⟨k,hk⟩ := h
  have e : d k '' A.U = A.U := by
    rw [show ⇑(d k) = id from funext hk,image_id]
  have hu : x ∈ d k '' A.U := by
    rw [e,← A.closed.closure_eq]
    exact hx.1
  apply A.away
  intro j
  by_cases he : k = j
  · rw [←he,e]
    exact hx.2
  exact fun hj ↦ Set.disjoint_left.mp (A.apart k j he) hu (interior_subset hj)

def cut (A : SymmetricReturn d) (h : ∃ i, ∀ x, d i x = x) : X ≃ₜ X where
  toFun x := if x ∈ A.U then A.full x else x
  invFun x := if x ∈ A.U then A.full.symm x else x
  left_inv x := by
    dsimp only
    by_cases hx : x ∈ A.U
    · rw [if_pos hx,if_pos ((A.stable x).mpr hx),A.full.symm_apply_apply]
    rw [if_neg hx,if_neg hx]
  right_inv x := by
    dsimp only
    by_cases hx : x ∈ A.U
    · have h' := A.stable (A.full.symm x)
      rw [A.full.apply_symm_apply] at h'
      rw [if_pos hx,if_pos (h'.mp hx),A.full.apply_symm_apply]
    rw [if_neg hx,if_neg hx]
  continuous_toFun := Continuous.if (p:=fun x ↦ x ∈ A.U) (A.boundary h)
    A.full.continuous continuous_id
  continuous_invFun := Continuous.if (p:=fun x ↦ x ∈ A.U)
    (fun x hx ↦ A.full.symm_apply_eq.mpr (A.boundary h x hx).symm)
    A.full.symm.continuous continuous_id

theorem supported (x : X) (hx : x ∉ interior A.U) : A.cut h x = x := by
  change (if x ∈ A.U then A.full x else x) = x
  split
  · exact A.boundary h _ ⟨subset_closure (by assumption),hx⟩
  rfl

def orbit : Orbit d where
  U := A.U
  closed := A.closed
  localTurn := A.cut h
  fixed := A.supported h
  apart := A.apart

theorem assembled (L : Orbit.Listing I) : (A.orbit h).turn L = A.full := by
  apply Homeomorph.ext
  intro x
  by_cases hx : ∃ i, x ∈ (A.orbit h).set i
  · obtain ⟨i,hi⟩ := hx
    rw [Orbit.agrees _ L i hi,Orbit.translate_apply]
    have hu : (d i).symm x ∈ A.U := ((A.orbit h).mem_iff i x).mp hi
    change d i (if (d i).symm x ∈ A.U then A.full ((d i).symm x) else _) = _
    rw [if_pos hu,← A.equivariant,Homeomorph.apply_symm_apply]
  have e : ∀ i, x ∉ (A.orbit h).set i := not_exists.mp hx
  rw [Orbit.off_all _ L e,A.away x (fun i h' ↦ e i (interior_subset h'))]

end SymmetricReturn

end BUFM.Singular
end
end


-- ReturnOnPieces
section



/-! # A homeomorphism obtained by using the same local return on each piece -/

noncomputable section
namespace BUFM.Singular
open Filter Set Topology
open scoped Classical
set_option maxHeartbeats 3600000
universe u v w
variable {I : Type u} {X : Type v} [TopologicalSpace X] {d : I → X ≃ₜ X}
open Set
namespace Pieces
variable (A : Pieces d)
variable (F : A.U ≃ₜ A.U)

def locks := ∀ x : A.U, x.val ∉ interior A.U → F x = x

theorem locked_inverse (h : A.locks F) : A.locks F.symm :=
  fun x hx ↦ F.symm_apply_eq.mpr (h x hx).symm

def pieceMap (i : I) : C(Unit × A.U,X) :=
  ⟨fun x ↦ d i (F x.2).val,(d i).continuous.comp (F.continuous.comp continuous_snd).subtype_val⟩

def stationary : C(Unit × A.rest,X) := ⟨fun x ↦ x.2.val,continuous_snd.subtype_val⟩

theorem locks_join (h : A.locks F) : A.joins (A.pieceMap F) A.stationary := by
  intro i t x hx
  have e : x.val ∉ interior A.U := by
    intro u
    apply hx i
    rw [region,←(d i).image_interior]
    exact ⟨_,u,rfl⟩
  exact congrArg (fun y : A.U ↦ d i y.val) (h x e)

def apply (x : X) := A.blend (A.pieceMap F) A.stationary ((),x)

theorem at_piece (i : I) (x : A.U) :
    A.apply F (d i x.val) = d i (F x).val := A.applied _ _ i () x

theorem at_rest (h : A.locks F) (x : X) (hx : x ∈ A.rest) :
    A.apply F x = x := A.outside_eq _ _ (A.locks_join F h) () ⟨x,hx⟩

theorem inv (h : A.locks F) (x : X) : A.apply F.symm (A.apply F x) = x := by
  rcases A.alternative x with ⟨i,u,hu,rfl⟩|hx
  · let z : A.U := ⟨u,hu⟩
    change A.apply F.symm (A.apply F (d i z.val)) = d i z.val
    rw [at_piece,at_piece,F.symm_apply_apply]
  rw [A.at_rest F h x hx,A.at_rest _ (A.locked_inverse _ h) _ hx]

variable [Finite I]
theorem apply_continuous (h : A.locks F) : Continuous (A.apply F) :=
  (A.continuous _ _ (A.locks_join _ h)).comp (continuous_const.prodMk continuous_id)

def assemble (h : A.locks F) : X ≃ₜ X where
  toFun := A.apply F
  invFun := A.apply F.symm
  left_inv := A.inv _ h
  right_inv := A.inv _ (A.locked_inverse _ h)
  continuous_toFun := A.apply_continuous _ h
  continuous_invFun := A.apply_continuous _ (A.locked_inverse _ h)

omit [Finite I] in
theorem at_basic (e : ∃ i, ∀ x, d i x = x) (x : A.U) :
    A.apply F x.val = (F x).val := by
  obtain ⟨i,hi⟩ := e
  simpa only [hi] using A.at_piece F i x

omit [Finite I] in
theorem remains (h : A.locks F) (e : ∃ i, ∀ x, d i x = x) (x : X) :
    A.apply F x ∈ A.U ↔ x ∈ A.U := by
  constructor
  · intro hx
    have u : A.apply F.symm (A.apply F x) ∈ A.U := by
      rw [A.at_basic F.symm e ⟨_,hx⟩]
      exact Subtype.prop _
    rwa [A.inv F h] at u
  intro hx
  rw [A.at_basic F e ⟨_,hx⟩]
  exact Subtype.prop _
end Pieces

end BUFM.Singular
end
end


-- RootInventory
section



/-! # An enumeration from the normalized critical coordinates -/

noncomputable section
namespace BUFM.Singular
open Filter Set Topology
open scoped Classical
set_option maxHeartbeats 3600000
universe u v w
variable {I : Type u} {X : Type v} [TopologicalSpace X] {d : I → X ≃ₜ X}

namespace Fermat
variable {J : Type u} [Fintype J] {m : ℕ} [NeZero m] {ζ : ℂ}

theorem finiteInventory (h : IsPrimitiveRoot ζ m) (a : I → Root m J)
    (ha : Function.Injective fun i ↦ (a i).val) : Finite I := by
  have h' (i : I) (j : J) : ∃ k : Fin m, ζ ^ k.val = (a i).val j := by
    obtain ⟨k,hk,e⟩ := h.eq_pow_of_pow_eq_one ((a i).property j)
    exact ⟨⟨k,hk⟩,e⟩
  let v : I → J → Fin m := fun i j ↦ (h' i j).choose
  have e (i : I) (j : J) : ζ ^ (v i j).val = (a i).val j := (h' i j).choose_spec
  apply Finite.of_injective v
  intro i k h₁
  apply ha
  funext j
  change (a i).val j = (a k).val j
  rw [← e i j,← e k j,h₁]

def enumeration (I : Type u) [Finite I] : Orbit.Listing I := by
  letI := Fintype.ofFinite I
  exact ⟨Finset.univ.toList,Finset.nodup_toList _,fun _ ↦ Finset.mem_toList.mpr (Finset.mem_univ _)⟩

end Fermat

end BUFM.Singular
end
end


-- OrbitEquivariance
section


/-! # Equivariance of the composite on the whole reference fibre -/
noncomputable section
namespace BUFM.Singular
open scoped Classical
set_option maxHeartbeats 1700000
universe u v w
variable {I : Type u} {X : Type v} [TopologicalSpace X]

namespace Orbit
variable {d : I → X ≃ₜ X} (A : Orbit d) (g : X ≃ₜ X)

theorem image {i j : I} (h : ∀ z, g (d i z) = d j z) (x : X) :
    x ∈ A.set i ↔ g x ∈ A.set j := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨z,hz,(h z).symm⟩
  rintro ⟨z,hz,e⟩
  exact ⟨z,hz,g.injective ((h z).trans e)⟩

theorem sends {i j : I} (h : ∀ z, g (d i z) = d j (g z))
    (hg : ∀ z, z ∈ A.U ↔ g z ∈ A.U) (x : X) :
    x ∈ A.set i ↔ g x ∈ A.set j := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨g z,(hg z).mp hz,(h z).symm⟩
  rintro ⟨z,hz,e⟩
  obtain ⟨y,rfl⟩ := g.surjective z
  exact ⟨y,(hg _).mpr hz,g.injective ((h _).trans e)⟩

theorem on_translate {i j : I} (h : ∀ z, g (d i z) = d j z) (x : X) :
    A.translate j (g x) = g (A.translate i x) := by
  obtain ⟨z,rfl⟩ := (d i).surjective x
  rw [h,A.translate_apply,A.translate_apply,Homeomorph.symm_apply_apply,
    Homeomorph.symm_apply_apply,h]

theorem equivariant (L : Listing I) (h : ∀ i, ∃ j, ∀ z, g (d i z) = d j z)
    (k : ∀ j, ∃ i, ∀ z, g (d i z) = d j z) (x : X) :
    A.turn L (g x) = g (A.turn L x) := by
  by_cases hx : ∃ i, x ∈ A.set i
  · obtain ⟨i,hi⟩ := hx
    obtain ⟨j,hj⟩ := h i
    rw [A.agrees L i hi,A.agrees L j ((A.image g hj x).mp hi),A.on_translate g hj]
  push_neg at hx
  rw [A.off_all L hx,A.off_all]
  intro j
  obtain ⟨i,hi⟩ := k j
  exact mt (A.image g hi x).mpr (hx i)

theorem unit_region {i : I} (h : ∀ x, d i x = x) : A.set i = A.U := by
  change (d i '' A.U) = _
  rw [funext h]
  exact Set.image_id _

theorem unit_turn {i : I} (h : ∀ x, d i x = x) (x : X) :
    A.translate i x = A.localTurn x := by
  have he : (d i).symm x = x := by rw [← h ((d i).symm x),Homeomorph.apply_symm_apply]
  rw [A.translate_apply,h,he]

end Orbit

end BUFM.Singular

end
end


-- FermatOrbit
section


/-! # The projective diagonal orbit of the Fermat fibre -/
noncomputable section
namespace BUFM.Singular.Fermat
open Finset
open scoped Classical
set_option maxHeartbeats 1700000
universe u
variable {J : Type u} [Fintype J] {m : ℕ}

variable {I : Type u} {d : I → Root m J} [NeZero m]

/-- The normalized node coordinates form a complete list. -/
structure CompleteList (o : J) (d : I → Root m J) : Prop where
  anchor : ∀ i, (d i).val o = 1
  product : ∀ i, ∏ k, (d i).val k = 1
  full : ∀ z : Root m J, z.val o = 1 → (∏ k, z.val k) = 1 → ∃ i, z = d i

variable {o : J} (D : CompleteList o d)

def move (d : I → Root m J) (i : I) : Fibre m J ≃ₜ Fibre m J := diag (d i)

include D in
theorem CompleteList.origin : ∃ i, ∀ x, move d i x = x := by
  let z : Root m J := ⟨fun _ ↦ 1,fun _ ↦ one_pow _⟩
  obtain ⟨i,hi⟩ := D.full z rfl Finset.prod_const_one
  exact ⟨i,fun x ↦ diag_one (c:=d i) (by rw [←hi];exact fun _ ↦ rfl) x⟩

include D in
theorem CompleteList.ternary (i j k : I) :
    ∃ l : I, ∀ v, (d i).val v * (d l).val v = (d j).val v * (d k).val v := by
  let z : Root m J := ⟨fun v ↦ ((d i).val v)⁻¹ * ((d j).val v * (d k).val v), by
    intro v
    simp only [mul_pow,inv_pow,(d i).property,(d j).property,(d k).property]
    simp⟩
  have ha : z.val o = 1 := by simp [z,D.anchor]
  have hp : ∏ v, z.val v = 1 := by
    simp only [z,prod_mul_distrib,prod_inv_distrib,D.product,inv_one,one_mul]
  obtain ⟨l,hl⟩ := D.full z ha hp
  refine ⟨l,fun v ↦ ?_⟩
  rw [←hl]
  simp only [z,mul_inv_cancel_left₀ (Root.nonzero _ _)]

variable {c : Root m J} {a : ℂ} (ha : a ≠ 0) {i j : I}
    (h : ∀ v, c.val v * (d i).val v = a * (d j).val v)

include D ha h in
theorem CompleteList.permutes :
    (∀ k, ∃ l, ∀ z, diag c (move d k z) = move d l z) ∧
      (∀ l, ∃ k, ∀ z, diag c (move d k z) = move d l z) := by
  have hh (k l : I)
      (e : ∀ v, (d i).val v * (d l).val v = (d j).val v * (d k).val v) :
      ∀ z, diag c (move d k z) = move d l z := by
    refine diag_mul ha (c:=c) (d:=d k) (e:=d l) fun v ↦ ?_
    apply mul_left_cancel₀ (Root.nonzero (d i) v)
    calc
      _ = (c.val v * (d i).val v) * (d k).val v := by ring
      _ = a * ((d i).val v * (d l).val v) := by rw [h,e,mul_assoc]
      _ = _ := by ring
  constructor
  · intro k
    obtain ⟨l,hl⟩ := D.ternary i j k
    exact ⟨l,hh k l hl⟩
  intro l
  obtain ⟨k,hk⟩ := D.ternary j i l
  exact ⟨k,hh k l fun v ↦ (hk v).symm⟩

include D ha h in
theorem CompleteList.commutes (A : Orbit (move d)) (L : Orbit.Listing I) (x : Fibre m J) :
    A.turn L (diag c x) = diag c (A.turn L x) :=
  A.equivariant (diag c) L (D.permutes ha h).1 (D.permutes ha h).2 x

omit [Fintype J] in
theorem inverse_label {c u v : Root m J} (o : J)
    (h : ∀ k, v.val k * c.val k = u.val k * c.val o) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ k, (inverse c (Equiv.refl _)).val k * u.val k = a * v.val k := by
  refine ⟨(c.val o)⁻¹,inv_ne_zero (Root.nonzero _ _),fun k ↦ ?_⟩
  change (c.val k)⁻¹ * u.val k = _
  rw [←div_eq_inv_mul,←div_eq_inv_mul,div_eq_div_iff (Root.nonzero _ _) (Root.nonzero _ _)]
  exact (h k).symm

end BUFM.Singular.Fermat

end
end


-- SymmetricPasting
section



/-! # Equivariance of the pasted return under the normalized diagonal group -/

noncomputable section
namespace BUFM.Singular
open Filter Set Topology
open scoped Classical
set_option maxHeartbeats 3600000
universe u v w
variable {I : Type u} {X : Type v} [TopologicalSpace X] {d : I → X ≃ₜ X}
open Set
namespace Pieces
variable (A : Pieces d)
variable (F : A.U ≃ₜ A.U)

theorem permute (M : X ≃ₜ X) (h : A.locks F)
    (forw : ∀ k, ∃ l, ∀ z, M (d k z) = d l z)
    (back : ∀ l, ∃ k, ∀ z, M (d k z) = d l z) (x : X) :
    A.apply F (M x) = M (A.apply F x) := by
  by_cases hx : ∃ i, x ∈ A.region i
  · obtain ⟨i,u,hu,rfl⟩ := hx
    obtain ⟨j,hj⟩ := forw i
    let z : A.U := ⟨u,hu⟩
    change A.apply F (M (d i z.val)) = M (A.apply F (d i z.val))
    rw [hj,at_piece,at_piece,hj]
  have hy : ¬∃ j, M x ∈ A.region j := by
    rintro ⟨j,u,hu,he⟩
    obtain ⟨i,hi⟩ := back j
    exact hx ⟨i,u,hu,M.injective ((hi u).trans he)⟩
  rw [A.at_rest F h _ ((A.alternative _).resolve_left hy),
    A.at_rest F h _ ((A.alternative _).resolve_left hx)]
end Pieces

namespace Fermat
variable {J : Type u} [Fintype J] {m : ℕ} [NeZero m] {o : J} {g : I → Root m J}
    (D : CompleteList o g) (A : Pieces (move g)) (F : A.U ≃ₜ A.U) (h : A.locks F)

include D h in
theorem invariant_return (j : I) (x : Fibre m J) :
    A.apply F (move g j x) = move g j (A.apply F x) := by
  let z : Root m J := ⟨fun _ ↦ 1,fun _ ↦ one_pow _⟩
  obtain ⟨i,hi⟩ := D.full z rfl Finset.prod_const_one
  have e (v : J) : (g j).val v * (g i).val v = (1:ℂ) * (g j).val v := by
    rw [←hi,one_mul]; exact mul_one _
  have q := D.permutes one_ne_zero e
  exact A.permute F _ h q.1 q.2 x

def assembled [Finite I] (D : CompleteList o g) (A : Pieces (move g))
    (F : A.U ≃ₜ A.U) (h : A.locks F) : SymmetricReturn (move g) where
  U := A.U
  closed := A.closed
  apart := A.apart
  full := A.assemble F h
  stable := A.remains F h D.origin
  away x hx := A.at_rest F h x hx
  equivariant := invariant_return D A F h

end Fermat
end BUFM.Singular
end
end
