import CoreBatch10105
import CoreBatch10118
import CoreBatch00500
import CoreBatch00615
import CoreBatch10088
import CoreBatch10102
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Data.Sigma.Order


-- JGens
section



set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


section
variable {K G V W Z : Type u} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
    {r : G →* End K V} {s : G →* End K W} {t : G →* End K Z} {H : Subgroup G}

theorem Member.untwist {r' : G →* End K V} {s' : G →* End K W}
    (M : Member r s) (a : G → K) (ha : ∀ g, a g ≠ 0)
    (hr : ∀ g, r g = a g • r' g) (hs : ∀ g, s g = a g • s' g) :
    Nonempty (Member r' s') := by
  refine ⟨M.A,?_,M.p,?_,M.ne,M.prop⟩
  · intro g x hx
    have h := M.stable g x hx
    rw [hr,LinearMap.smul_apply,Submodule.smul_mem_iff _ (ha g)] at h
    exact h
  intro g x hx
  have h := M.law g x hx
  rw [hr,hs,LinearMap.smul_apply,LinearMap.smul_apply,map_smul] at h
  exact smul_right_injective _ (ha g) h


end

open Matrix Jacquet Jacquet.Factors Control Control.Panel PositiveBG.PlaceRing
open Parabolic.Blocks
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}}
    {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    {r : GL ι P.F →* End K V} {A C : Submodule K V}

open Parabolic
open scoped TensorProduct Multiplicative
variable {I : Type u} [LinearOrder I] [Fintype I]
    {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]
    (b : Blocks ι D)
    (L : ∀ i, CompactModule K (P.hyp (D i)))
    (s : ∀ i, GL (D i) P.F →* End K (L i).space)
    (d : P.Valuation) (a : I → ℤ) (μ : Multiplicative ℤ →* Kˣ)

variable {J : Type u} [LinearOrder J] [Fintype J]
    {E : J → Type u} [∀ j, LinearOrder (E j)] [∀ j, Fintype (E j)]
    (c : Blocks ι E) (σ : Equiv.Perm ι)
open Mackey

open Homogeneous
theorem tensor_generated {G : Type u} [Group G] (f : G →* b.group P) (i : I)
    (h : ∀ j, j ≠ i → ∀ g, b.project P j (f g) = 1) :
    Generated ((s i).comp ((b.project P i).comp f)) ((b.tensor L s 1 1).comp f) := by
  intro A hA x
  induction x using PiTensorProduct.induction_on with
  | smul_tprod k v =>
    have hh (g : G) (y : (L i).space) :
        onAxis L v i (s i (b.project P i (f g)) y) =
          b.tensor L s 1 1 (f g) (onAxis L v i y) := by
      simp only [onAxis,MultilinearMap.toLinearMap_apply,Blocks.tensor,MonoidHom.coe_mk,
        OneHom.coe_mk,MonoidHom.one_apply,Units.val_one,one_smul,
        PiTensorProduct.map_tprod]
      apply congrArg (PiTensorProduct.tprod K)
      funext j
      by_cases he : j=i
      · subst j
        rw [Function.update_self,Function.update_self]
      rw [Function.update_of_ne he,Function.update_of_ne he,h j he,map_one,End.one_apply]
    have hv := hA (onAxis L v i) hh (v i)
    rw [onAxis,MultilinearMap.toLinearMap_apply,Function.update_eq_self] at hv
    exact A.smul_mem k hv
  | add _ _ h₁ h₂ => exact A.add_mem h₁ h₂

theorem tensor_bare (g : b.group P) :
    b.tensor L s (b.normalize P d a) μ g =
      (μ (b.normalize P d a g)).val • b.tensor L s 1 1 g := by
  simp only [Blocks.tensor,MonoidHom.coe_mk,OneHom.coe_mk,MonoidHom.one_apply,
    Units.val_one,one_smul]

end BUFM.LLC
end

end


-- JSlots
section



set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Matrix Jacquet Jacquet.Factors Control Control.Panel PositiveBG.PlaceRing
open Parabolic.Blocks
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}}
    {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    {r : GL ι P.F →* End K V} {A C : Submodule K V}

open Parabolic
open scoped TensorProduct Multiplicative
variable {I : Type u} [LinearOrder I] [Fintype I]
    {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]
    (b : Blocks ι D)
    (L : ∀ i, CompactModule K (P.hyp (D i)))
    (s : ∀ i, GL (D i) P.F →* End K (L i).space)
    (d : P.Valuation) (a : I → ℤ) (μ : Multiplicative ℤ →* Kˣ)

variable {J : Type u} [LinearOrder J] [Fintype J]
    {E : J → Type u} [∀ j, LinearOrder (E j)] [∀ j, Fintype (E j)]
    (c : Blocks ι E) (σ : Equiv.Perm ι)
open Mackey

open Homogeneous PositiveBG.ChangeBasis
variable (m : Reorders b c σ)
    (A : ∀ j, CompactModule K (P.hyp (E j)))
    (t : ∀ j, GL (E j) P.F →* End K (A j).space)

theorem projected_byBlocks (j : J) (g : c.group P) :
    b.project P (m.perm j) (byBlocks b c σ P m g) =
      gl (m.basis j) P.F (c.project P j g) := by
  apply Units.ext
  ext x y
  obtain ⟨x,rfl⟩ := (m.basis j).surjective x
  obtain ⟨y,rfl⟩ := (m.basis j).surjective y
  change (byBlocks b c σ P m g).val.val
    (b.row (m.perm j) (m.basis j x)) (b.row (m.perm j) (m.basis j y)) = _
  rw [m.row,m.row,byBlocks_val,PositiveBG.ChangeBasis.entry,
    Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  exact congrArg (fun z : GL (E j) P.F ↦ z.val x y) (clipping_corner c g j)

theorem gen_byBlocks (j : J) :
    Generated ((s (m.perm j)).comp (gl (m.basis j) P.F).toMonoidHom)
      (((b.tensor L s 1 1).comp (byBlocks b c σ P m)).comp (c.insert P j)) := by
  have he : (gl (m.basis j) P.F).toMonoidHom =
      (b.project P (m.perm j)).comp ((byBlocks b c σ P m).comp (c.insert P j)) := by
    apply MonoidHom.ext
    intro x
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,projected_byBlocks,c.at_insert]
    rfl
  rw [he]
  apply tensor_generated b L s ((byBlocks b c σ P m).comp (c.insert P j)) _
  intro i hi g
  obtain ⟨k,rfl⟩ := m.perm.surjective i
  have hk : k ≠ j := ne_of_apply_ne _ hi
  rw [MonoidHom.comp_apply,projected_byBlocks,c.off_insert _ _ _ _ hk,map_one]

theorem gen_direct (j : J) :
    Generated (t j) ((c.tensor A t 1 1).comp (c.insert P j)) := by
  have he : (t j) = (t j).comp ((c.project P j).comp (c.insert P j)) := by
    apply MonoidHom.ext
    intro x
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,c.at_insert]
  rw [he]
  exact tensor_generated c A t (c.insert P j) j
    (fun k h g ↦ c.off_insert _ _ _ _ h)

theorem simple_reindex {F : Type u} [Field F] {G H : Type u} [Group G] [Group H]
    {X : Type u} [AddCommGroup X] [Module F X]
    {v : H →* End F X} (e : G ≃* H) (h : Factors.Simple v) :
    Factors.Simple (v.comp e.toMonoidHom) := by
  intro A hA
  apply h
  intro g
  obtain ⟨g,rfl⟩ := e.surjective g
  exact hA g

theorem slots_agree
    (hs : ∀ i, Factors.Simple (s i)) (ht : ∀ j, Factors.Simple (t j))
    (M : Member ((b.tensor L s 1 1).comp (byBlocks b c σ P m)) (c.tensor A t 1 1)) :
    ∀ j, ∃ e : (A j).space ≃ₗ[K] (L (m.perm j)).space, ∀ g x,
      e (t j g x) = s (m.perm j) (gl (m.basis j) P.F g) (e x) := by
  intro j
  exact same_factor (M.restrict (c.insert P j))
    (simple_reindex _ (hs _)) (ht _)
    (gen_byBlocks b L s c σ m j) (gen_direct c A t j)

end BUFM.LLC
end

end


-- JUnweighted
section


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Matrix Jacquet Jacquet.Factors Control Control.Panel PositiveBG.PlaceRing
open Parabolic.Blocks
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}}
    {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    {r : GL ι P.F →* End K V} {A C : Submodule K V}

open Parabolic
open scoped TensorProduct Multiplicative
variable {I : Type u} [LinearOrder I] [Fintype I]
    {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]
    (b : Blocks ι D)
    (L : ∀ i, CompactModule K (P.hyp (D i)))
    (s : ∀ i, GL (D i) P.F →* End K (L i).space)
    (d : P.Valuation) (a : I → ℤ) (μ : Multiplicative ℤ →* Kˣ)

variable {J : Type u} [LinearOrder J] [Fintype J]
    {E : J → Type u} [∀ j, LinearOrder (E j)] [∀ j, Fintype (E j)]
    (c : Blocks ι E) (σ : Equiv.Perm ι)
open Mackey

open Homogeneous PositiveBG.ChangeBasis
variable (m : Reorders b c σ)
    (A : ∀ j, CompactModule K (P.hyp (E j)))
    (t : ∀ j, GL (E j) P.F →* End K (A j).space)

variable [CharZero K] (T : PanelTopology P)
  (hμ : (μ (Multiplicative.ofAdd 2)).val = (Fintype.card P.K : K))

include hμ in
theorem unweighted
    (M : Member (reweight b c σ T m (b.tensor L s (b.normalize P d a) μ))
      (c.tensor A t (c.normalize P d (a ∘ m.perm)) μ)) :
    Nonempty (Member ((b.tensor L s 1 1).comp (byBlocks b c σ P m)) (c.tensor A t 1 1)) := by
  apply M.untwist (fun g ↦ (μ (c.normalize P d (a ∘ m.perm) g)).val) (fun _ ↦ Units.ne_zero _)
  · intro g
    have h : ratio b c σ K T (m.sectionLevi P g) *
        (μ (b.normalize P d a (twistCross b c σ P (m.sectionLevi P g)))).val =
        (μ (c.normalize P d (a ∘ m.perm) g)).val :=
      DFunLike.congr_fun (scalar_equality b d a μ c σ T m hμ) g
    rw [reweight_apply,tensor_bare,← MulAction.mul_smul,h]
    rfl
  exact tensor_bare c A t d (a ∘ m.perm) μ

include hμ in
theorem geometric_cusp [∀ j, Nonempty (E j)] [∀ i, Nonempty (D i)]
    (e : K ≃+* ℂ) (l : Local.Factors P)
    (hs : letI := T.top; letI := T.ring; ∀ i, LocallyFixed (s i))
    (hc : ∀ i, Factors.Cuspidal P (s i)) (hr : ∀ i, Factors.Simple (s i))
    (ht : letI := T.top; letI := T.ring; ∀ j, LocallyFixed (t j))
    (hu : ∀ j, Factors.Cuspidal P (t j)) (hv : ∀ j, Factors.Simple (t j)) :
    letI := T.top
    letI := T.ring
    let q := b.tensor L s (b.normalize P d 0) μ
    let τ := c.tensor A t (c.normalize P d 0) μ
    Member ((translate q).comp (c.group P).subtype) τ →
    ∃ σ : Equiv.Perm ι, ∃ m : Reorders b c σ,
      ∀ j, ∃ e : (A j).space ≃ₗ[K] (L (m.perm j)).space, ∀ g x,
        e (t j g x) = s (m.perm j) (gl (m.basis j) P.F g) (e x) := by
  letI := T.top
  letI := T.ring
  intro q τ M
  have ht' : LocallyFixed τ := tensor_fixed c A t d 0 μ T ht
  have hu' : ∀ x ∈ radicalIn c P, τ x = 1 :=
    fun g hg ↦ tensor_on_radical c A t d 0 μ ⟨g.val,hg⟩
  have hd : ∀ j : J, ∀ S : Set (E j), ProperSet S →
      Delta (τ.comp (c.insert P j)) (radical S P.F) = ⊤ := by
    intro j S hS
    rw [delta_comp]
    exact split_blocks c A t d 0 μ _ hS (hu j) (fun x hx ↦ ⟨x,hx,rfl⟩)
  obtain ⟨σ,⟨m⟩,⟨N⟩⟩ := reordered_layer b L s d 0 μ c e T l hs hc ht' hu' hd M
  obtain ⟨Q⟩ := reordered_member b L s d 0 μ c σ T l m hu' N
  obtain ⟨Y⟩ := unweighted b L s d 0 μ c σ m A t T hμ Q
  exact ⟨σ,m,slots_agree b L s c σ m A t hr hv Y⟩

#print axioms geometric_cusp

end BUFM.LLC
end

end


-- JTransfer
section


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Jacquet Jacquet.Parabolic Filter Topology
namespace Mackey
variable {K G V W Z I : Type u} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
    [TopologicalSpace G] [IsTopologicalGroup G]
    {B N : Subgroup G} {w : G} {t : B →* End K V}

open Jacquet.Factors
variable {U L R : Subgroup G}

variable {r : G →* End K W} {s : G →* End K Z}
theorem member_of_embedding [Nontrivial Z] {A : Submodule K W}
    (hA : Stable r A) (p : A →ₗ[K] Z) (hp : Function.Surjective p)
    (ep : ∀ g x, p ⟨r g x.val,hA g _ x.prop⟩ = s g (p x))
    (f : Z →ₗ[K] smoothVectors t) (hf : Function.Injective f)
    (ef : ∀ g x, f (s g x) = translate t g (f x)) :
    Nonempty (Member (r.comp B.subtype) t) := by
  let a : A →ₗ[K] V :=
    (LinearMap.proj 1).comp ((smoothVectors t).subtype.comp (f.comp p))
  obtain ⟨q,hq⟩ := a.exists_extend
  have he (x : A) : q x.val = (f (p x)).val 1 := LinearMap.congr_fun hq x
  refine ⟨A,fun b ↦ hA b.val,q,?_,?_,fun _ _ ↦ trivial⟩
  · intro b x hx
    let y : A := ⟨x,hx⟩
    change q (r b.val y.val) = t b (q y.val)
    rw [he y,he ⟨_,hA b.val _ y.prop⟩,ep,ef]
    change (f (p y)).val (1*b.val) = _
    rw [one_mul,eval_rule _ b]
  obtain ⟨z,hz⟩ := exists_ne (0 : Z)
  have h : ∃ g : G, (f z).val g ≠ 0 := by
    by_contra! hh
    exact hz (hf ((show f z = 0 from Subtype.ext (funext hh)).trans (map_zero f).symm))
  obtain ⟨g,hg⟩ := h
  obtain ⟨x,hx⟩ := hp (s g z)
  refine ⟨x.val,x.prop,?_⟩
  rw [he,hx,ef]
  change (f z).val (1*g) ≠ 0
  rwa [one_mul]

end Mackey

end BUFM.LLC
end

end


-- JPiece
section



set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


variable {K G V W Z : Type u} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
    {r : G →* End K V} {s : G →* End K W} {t : G →* End K Z} {H : Subgroup G}

namespace Layers
open Jacquet Jacquet.Factors Filter Topology
variable {A C : Submodule K V}

theorem interval [TopologicalSpace G] [IsTopologicalGroup G]
    (hr : LocallyFixed r) (hA : Stable r A) (hC : Stable r C) (hAC : A < C) :
    ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module K W) (s : G →* End K W),
      Nontrivial W ∧ LocallyFixed s ∧ Simple s ∧
      ∃ M : Member r s, A ≤ M.kernel ∧ M.A ≤ C := by
  obtain ⟨x,hx,hx'⟩ := SetLike.exists_of_lt hAC
  let D := A ⊔ orbit r x
  have hd : D ≤ C := sup_le hAC.le (Factors.Stable.le hC hx)
  have hD : Preserved r D := by
    intro g y hy
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hy
    rw [map_add]
    exact Submodule.mem_sup.mpr ⟨_,hA g _ ha,_,stable r x g _ hb,rfl⟩
  let u := hD.subaction
  let y : D := ⟨x,Submodule.mem_sup_right (here r x)⟩
  let B := A.comap D.subtype
  have hB : Stable u B := fun g a ha ↦ hA g a.val ha
  have hy : y ∉ B := hx'
  have hm (M : Submodule K D) (hs : Stable u M) (hb : B ≤ M) (h : y ∈ M) :
      M = ⊤ := by
    have hM : Stable r (M.map D.subtype) := by
      rintro g _ ⟨a,ha,rfl⟩
      exact ⟨u g a,hs _ _ ha,rfl⟩
    have hd : D ≤ M.map D.subtype := by
      apply sup_le
      · intro z hz
        exact ⟨⟨z,Submodule.mem_sup_left hz⟩,hb hz,rfl⟩
      exact Factors.Stable.le hM ⟨y,h,rfl⟩
    apply top_unique
    intro v _
    obtain ⟨a,ha,he⟩ := hd v.prop
    exact (show a = v from Subtype.ext he) ▸ ha
  let P : Set (Submodule K D) := {M | Stable u M ∧ M ≠ ⊤ ∧ B ≤ M}
  have hz : ∀ S ⊆ P, IsChain (· ≤ ·) S → ∀ b ∈ S,
      ∃ Y ∈ P, ∀ Z ∈ S, Z ≤ Y := by
    intro S hS hs b hb
    refine ⟨sSup S,⟨?_,?_,(hS hb).2.2.trans (le_sSup hb)⟩,fun _ h ↦ le_sSup h⟩
    · intro g v hv
      obtain ⟨M,hM,hv⟩ := (Submodule.mem_sSup_of_directed ⟨_,hb⟩ hs.directedOn).mp hv
      exact le_sSup hM ((hS hM).1 g _ hv)
    intro hh
    obtain ⟨N,hN,hn⟩ := (Submodule.mem_sSup_of_directed ⟨_,hb⟩ hs.directedOn).mp
      (show y ∈ sSup S by rw [hh]; trivial)
    exact (hS hN).2.1 (hm N (hS hN).1 (hS hN).2.2 hn)
  obtain ⟨N,hN,hz'⟩ := zorn_le_nonempty₀ P hz B
    ⟨hB,fun h ↦ hy (by rw [h]; trivial),le_rfl⟩
  have hn : Maximal (fun M ↦ Factors.Stable u M ∧ M ≠ ⊤) N :=
    ⟨⟨hz'.1.1,hz'.1.2.1⟩,fun _ ha h ↦ hz'.2 ⟨ha.1,ha.2,hN.trans h⟩ h⟩
  let s := quotient hn.1.1
  refine ⟨D ⧸ N,inferInstance,inferInstance,s,proper hn.1.2,?_,quotient_simple hn,?_⟩
  · intro v
    obtain ⟨a,rfl⟩ := N.mkQ_surjective v
    filter_upwards [hr a.val] with g hg
    exact congrArg N.mkQ (show u g a = a from Subtype.ext hg)
  obtain ⟨q,hq⟩ := N.mkQ.exists_extend
  have he (a : D) : q a.val = N.mkQ a := LinearMap.congr_fun hq a
  have hl (g : G) (a) (ha : a ∈ D) : q (r g a) = s g (q a) := by
    exact (he (u g ⟨a,ha⟩)).trans (congrArg (s g) (he ⟨a,ha⟩)).symm
  have hh : q x ≠ 0 := by
    rw [he y]
    exact fun h ↦ hn.1.2 (hm N hn.1.1 hN ((Submodule.Quotient.mk_eq_zero _).mp h))
  refine ⟨⟨D,hD,q,hl,⟨x,y.prop,hh⟩,fun _ _ ↦ trivial⟩,?_,hd⟩
  intro z hz
  let a : D := ⟨z,Submodule.mem_sup_left hz⟩
  exact ⟨a.prop,(he a).trans ((Submodule.Quotient.mk_eq_zero _).mpr (hN hz))⟩

end Layers

end BUFM.LLC
end

end


-- JSteps
section


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


variable {K G V W Z : Type u} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
    {r : G →* End K V} {s : G →* End K W} {t : G →* End K Z} {H : Subgroup G}

namespace Layers
open Jacquet Jacquet.Factors Filter Topology
variable {A C : Submodule K V}

/-- A strictly increasing integer on stable submodules controls all composition series. -/
def Graded (r : G →* End K V) : Prop :=
  ∃ m : Submodule K V → ℕ, ∀ A C, Preserved r A → Preserved r C → A < C → m A < m C

theorem Graded.of_injection (h : Graded s) (f : V →ₗ[K] W)
    (hf : Function.Injective f) (he : ∀ g x, f (r g x) = s g (f x)) :
    Graded r := by
  obtain ⟨m,h⟩ := h
  have stable (A : Submodule K V) (hA : Preserved r A) : Preserved s (A.map f) := by
    rintro g _ ⟨x,hx,rfl⟩
    exact ⟨r g x,hA g x hx,he g x⟩
  refine ⟨fun A ↦ m (A.map f),fun A C hA hC hAC ↦ h _ _ (stable _ hA) (stable _ hC) ?_⟩
  exact (Submodule.map_lt_map_iff_of_injective hf).mpr hAC

def Jump (r : G →* End K V) (A C : Submodule K V) : Prop :=
  A < C ∧ ∀ B : Submodule K V, Preserved r B → A ≤ B → B < C → B ≤ A

theorem previous (m : Submodule K V → ℕ)
    (hm : ∀ A C, Preserved r A → Preserved r C → A < C → m A < m C)
    (hC : Preserved r C) (hne : C ≠ ⊥) : ∃ A, Preserved r A ∧ Jump r A C := by
  let P (n : ℕ) := ∃ A, Preserved r A ∧ A < C ∧ m C - m A = n
  have hx : ∃ n, P n := by
    refine ⟨_,⊥,?_,bot_lt_iff_ne_bot.mpr hne,rfl⟩
    intro g x hx
    rw [(Submodule.mem_bot _).mp hx,map_zero,Submodule.mem_bot]
  obtain ⟨A,hA,hAC,ha⟩ := Nat.find_spec hx
  refine ⟨A,hA,hAC,fun B hB hAB hBC ↦ ?_⟩
  by_contra hn
  have h₁ := hm A B hA hB (show A < B from ⟨hAB,hn⟩)
  have h₂ := hm B C hB hC hBC
  have h₃ := Nat.find_min' hx (show P (m C - m B) from ⟨B,hB,hBC,rfl⟩)
  omega

theorem chain (m : Submodule K V → ℕ)
    (hm : ∀ A C, Preserved r A → Preserved r C → A < C → m A < m C)
    (hC : Preserved r C) : ∃ n : ℕ, ∃ U : ℕ → Submodule K V,
      U 0 = ⊥ ∧ U n = C ∧ (∀ i, Preserved r (U i)) ∧ Monotone U ∧ ∀ i < n, Jump r (U i) (U (i+1)) := by
  suffices h : ∀ k : ℕ, ∀ A : Submodule K V, Preserved r A → m A ≤ k →
      ∃ n : ℕ, ∃ U : ℕ → Submodule K V,
      U 0 = ⊥ ∧ U n = A ∧ (∀ i, Preserved r (U i)) ∧ Monotone U ∧ ∀ i < n, Jump r (U i) (U (i+1)) from
    h _ C hC le_rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro A hA hk
    by_cases h : A = ⊥
    · exact ⟨0,fun _ ↦ A,h,rfl,fun _ ↦ hA,monotone_const,fun i hi ↦ (Nat.not_lt_zero _ hi).elim⟩
    obtain ⟨B,hB,hBA⟩ := previous m hm hA h
    obtain ⟨n,U,h₀,hn,hU,hM,hJ⟩ := ih (m B) ((hm B A hB hA hBA.1).trans_le hk) B hB le_rfl
    let Z (i : ℕ) := if i ≤ n then U i else A
    refine ⟨n+1,Z,by simp [Z,h₀],by simp [Z],?_,?_,?_⟩
    · intro i
      dsimp [Z]
      split
      · exact hU _
      exact hA
    · intro i j hij
      by_cases hj : j ≤ n
      · simpa [Z,hj,hij.trans hj] using hM hij
      by_cases hi : i ≤ n
      · simpa [Z,hj,hi] using (hM hi).trans (show U n ≤ A from hn.symm ▸ hBA.1.le)
      simp [Z,hi,hj]
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|h
    · simpa [Z,hn] using hBA
    simpa [Z,h.le,Nat.succ_le_of_lt h] using hJ i h

end Layers

end BUFM.LLC
end

end


-- XDepth
section



set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Jacquet Jacquet.Factors
variable {K G V W Z : Type u} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
    {r : G →* End K V} {s : G →* End K W} {t : G →* End K Z}
    {A C : Submodule K V} {m n : ℕ}

namespace Layers

inductive Depth (r : G →* End K V) (t : G →* End K Z) : Submodule K V → ℕ → Prop where
  | zero (A : Submodule K V) : Depth r t A 0
  | next {A : Submodule K V} {n : ℕ} (M : Member r t) (h : M.A ≤ A)
      (hh : Depth r t M.kernel n) : Depth r t A (n+1)

theorem Depth.mono (h : Depth r t A n) (ha : A ≤ C) : Depth r t C n := by
  cases h with
  | zero => exact .zero _
  | next M hm hh => exact .next M (hm.trans ha) hh

theorem Depth.down (h : Depth r t A n) (hm : m ≤ n) : Depth r t A m := by
  induction h generalizing m with
  | zero B => exact (Nat.eq_zero_of_le_zero hm).symm ▸ Depth.zero B
  | @next B n M ha hh ih =>
    rcases Nat.eq_or_lt_of_le hm with he|he
    · exact he.symm ▸ Depth.next M ha hh
    exact (ih (Nat.le_of_lt_succ he)).mono (M.kernel_lt.le.trans ha)

theorem Depth.bound (f : Submodule K V → ℕ) (hf : Monotone f)
    (hi : ∀ M : Member r t, f M.kernel < f M.A)
    (h : Depth r t A n) : n ≤ f A := by
  induction h with
  | zero => exact Nat.zero_le _
  | next M ha _ ih => exact (Nat.succ_le_of_lt (ih.trans_lt (hi M))).trans (hf ha)

def Exactly (r : G →* End K V) (t : G →* End K Z) (A : Submodule K V) (n : ℕ) : Prop :=
  Depth r t A n ∧ ¬ Depth r t A (n+1)

theorem Exactly.le (h : Exactly r t A n) (h' : Depth r t A m) : m ≤ n :=
  le_of_not_gt (fun hh ↦ h.2 (h'.down hh))

theorem Exactly.unique (h : Exactly r t A n) (h' : Exactly r t A m) : n = m :=
  le_antisymm (h'.le h.1) (h.le h'.1)

theorem exactly_of_bound (k : ℕ) (hk : ∀ n, Depth r t A n → n ≤ k) :
    ∃ n, Exactly r t A n := by
  have hx : ∃ n, ¬ Depth r t A (n+1) :=
    ⟨k,fun h ↦ not_le_of_gt (Nat.lt_succ_self _) (hk _ h)⟩
  refine ⟨Nat.find hx,?_,Nat.find_spec hx⟩
  generalize he : Nat.find hx = n
  cases n with
  | zero => exact .zero _
  | succ n =>
    apply Classical.byContradiction
    intro hn
    have h := Nat.find_min' hx hn
    omega

end Layers
end BUFM.LLC
end

end


-- JFactors
section


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


variable {K G V W Z : Type u} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
    {r : G →* End K V} {s : G →* End K W} {t : G →* End K Z} {H : Subgroup G}

namespace Layers
open Jacquet Jacquet.Factors Filter Topology
variable {A C : Submodule K V}

theorem Jump.maximal (h : Jump r A C) (hA : Preserved r A) (hC : Preserved r C) :
    Maximal (fun M ↦ Factors.Stable hC.subaction M ∧ M ≠ ⊤) (A.comap C.subtype) := by
  refine ⟨⟨fun g x hx ↦ hA g _ hx,?_⟩,?_⟩
  · obtain ⟨x,hx,hn⟩ := SetLike.exists_of_lt h.1
    intro he
    exact hn (show (⟨x,hx⟩ : C) ∈ A.comap C.subtype by rw [he]; trivial)
  intro M hM hm
  let B := M.map C.subtype
  have hB : Preserved r B := by
    rintro g _ ⟨x,hx,rfl⟩
    exact ⟨hC.subaction g x,hM.1 _ x hx,rfl⟩
  have hAB : A ≤ B := by
    intro x hx
    exact ⟨⟨x,h.1.le hx⟩,hm (show (⟨x,h.1.le hx⟩ : C) ∈ A.comap C.subtype from hx),rfl⟩
  have hBC : B < C := by
    constructor
    · rintro _ ⟨x,_,rfl⟩
      exact x.prop
    intro hh
    apply hM.2
    apply top_unique
    intro x _
    obtain ⟨y,hy,e⟩ := hh x.prop
    exact (show y = x from Subtype.ext e) ▸ hy
  intro x hx
  exact h.2 _ hB hAB hBC (show x.val ∈ B from ⟨x,hx,rfl⟩)

theorem smooth_layer [TopologicalSpace G] [IsTopologicalGroup G]
    (hr : LocallyFixed r) (hC : Preserved r C)
    (B : Submodule K C) (hB : Factors.Stable hC.subaction B) :
    LocallyFixed (quotient hB) := by
  intro y
  obtain ⟨x,rfl⟩ := B.mkQ_surjective y
  filter_upwards [hr x.val] with g hg
  exact congrArg B.mkQ (show hC.subaction g x = x from Subtype.ext hg)

end Layers

end BUFM.LLC
end

end


-- XJoin
section


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Jacquet Jacquet.Factors
variable {K G V W Z : Type u} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
    {r : G →* End K V} {s : G →* End K W} {t : G →* End K Z}
    {A C : Submodule K V} {m n : ℕ}

namespace Layers

variable (p : V →ₗ[K] W)
    (hp : ∀ g x, x ∈ A → p (r g x) = s g (p x))

include hp in
theorem join_depth (ha : Stable r A)
    (hi : Depth r t (A ⊓ LinearMap.ker p) m) (hj : Depth s t (A.map p) n) :
    Depth r t A (m+n) := by
  generalize hb : A.map p = B at hj
  induction hj generalizing A with
  | zero B => exact hi.mono inf_le_left
  | @next B k M hm hh ih =>
    have hn : ∃ x ∈ A ⊓ M.A.comap p, (M.p.comp p) x ≠ 0 := by
      obtain ⟨y,hy,hn⟩ := M.ne
      obtain ⟨x,hx,rfl⟩ := show y ∈ A.map p by rw [hb]; exact hm hy
      exact ⟨x,⟨hx,hy⟩,hn⟩
    have hs : Stable r (A ⊓ M.A.comap p) := by
      intro g x hx
      refine ⟨ha g _ hx.1,?_⟩
      change p (r g x) ∈ M.A
      rw [hp _ _ hx.1]
      exact M.stable _ _ hx.2
    let N : Member r t :=
      ⟨_,hs,M.p.comp p,fun g x hx ↦
        (congrArg M.p (hp g x hx.1)).trans (M.law _ _ hx.2),hn,fun _ _ ↦ trivial⟩
    have hk : N.kernel.map p = M.kernel := by
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨hx.1.2,hx.2⟩
      intro hy
      obtain ⟨x,hx,rfl⟩ := show y ∈ A.map p by rw [hb]; exact hm hy.1
      exact ⟨x,⟨⟨hx,hy.1⟩,hy.2⟩,rfl⟩
    have he : A ⊓ LinearMap.ker p ≤ N.kernel ⊓ LinearMap.ker p := by
      intro x hx
      refine ⟨⟨⟨hx.1,?_⟩,?_⟩,hx.2⟩
      · change p x ∈ M.A
        rw [show p x = 0 from hx.2]
        exact M.A.zero_mem
      change M.p (p x) = 0
      rw [show p x = 0 from hx.2,map_zero]
    refine .next N inf_le_left ?_
    exact ih (fun g x hx ↦ hp _ _ hx.1.1) N.kernel_stable (hi.mono he) hk

end Layers
end BUFM.LLC
end

end


-- VStrata
section



set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


variable {K G V W Z : Type u} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
    {r : G →* End K V} {s : G →* End K W} {t : G →* End K Z} {H : Subgroup G}

namespace Layers
open Jacquet Jacquet.Factors Filter Topology
variable {A C : Submodule K V}

theorem surj (M : Member r s) (hs : Simple s) (w : W) : ∃ v ∈ M.A, M.p v = w := by
  obtain ⟨x,hx,hn⟩ := M.ne
  have he : Factors.Stable s (M.A.map M.p) := by
    rintro g _ ⟨v,hv,rfl⟩
    exact ⟨_,M.stable g _ hv,M.law g _ hv⟩
  exact (show w ∈ M.A.map M.p from he.le ⟨x,hx,rfl⟩ (hs.all hn w))

open Twisted
variable [TopologicalSpace G] [IsTopologicalGroup G] [CharZero K] {χ : H →* Kˣ}

theorem detect (hr : LocallyFixed r) (hH : Elliptic (⊤:Subgroup H))
    (hχ : ∀ᶠ g in 𝓝 (1:H), χ g = 1) (M : Member r s) (hs : Simple s)
    (hd : rel (s.comp H.subtype) χ ≠ ⊤) :
    ∃ v ∈ M.A, ∀ z ∈ M.kernel, v-z ∉ rel (r.comp H.subtype) χ := by
  let D := rel (s.comp H.subtype) χ
  obtain ⟨w,_,hw⟩ := SetLike.exists_of_lt (show D < ⊤ from lt_of_le_of_ne le_top hd)
  obtain ⟨x,hx,rfl⟩ := surj M hs w
  let R := twist (r.comp H.subtype) χ
  have he : DeltaIn R ⊤ M.A ≤ D.comap M.p := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,_,v,hv,rfl⟩
    change M.p ((χ g)⁻¹.val • r g.val v - v) ∈ D
    rw [map_sub,map_smul,M.law _ _ hv]
    exact diff (twist (s.comp H.subtype) χ) (show g ∈ (⊤:Subgroup H) from trivial) (M.p v)
  refine ⟨x,hx,fun z hz hv ↦ ?_⟩
  have hh : M.p (x-z) ∈ D := he (hH.exact (Twisted.fixed (hr.pull H.subtype
    continuous_subtype_val) hχ) (M.A.sub_mem hx hz.1) hv)
  rw [map_sub,show M.p z = 0 from hz.2,sub_zero] at hh
  exact hw hh

theorem nongeneric (hr : LocallyFixed r) (hH : Elliptic (⊤:Subgroup H))
    (hχ : ∀ᶠ g in 𝓝 (1:H), χ g = 1)
    (h : Small (rel (r.comp H.subtype) χ)) (hn : ¬Simple r) :
    ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module K W) (s : G →* End K W),
      Nontrivial W ∧ LocallyFixed s ∧ Simple s ∧ Nonempty (Member r s) ∧
        rel (s.comp H.subtype) χ = ⊤ := by
  unfold Simple at hn
  push_neg at hn
  obtain ⟨A,hA,h₀,h₁⟩ := hn
  obtain ⟨Y,ay,my,u,nu,hu,iu,M,_,hm⟩ := interval hr
    (A:=⊥) (fun g y hy ↦ by rw [show y=0 from hy,map_zero]; exact zero_mem _) hA
    (lt_of_le_of_ne bot_le (Ne.symm h₀))
  obtain ⟨Z,az,mz,v,nv,hv,iv,N,hn,_⟩ := interval hr hA
    (C:=⊤) (fun _ _ _ ↦ trivial) (lt_of_le_of_ne le_top h₁)
  by_cases hq : rel (u.comp H.subtype) χ = ⊤
  · exact ⟨Y,ay,my,u,nu,hu,iu,⟨M⟩,hq⟩
  refine ⟨Z,az,mz,v,nv,hv,iv,⟨N⟩,?_⟩
  by_contra hp
  obtain ⟨x,hx,dx⟩ := detect hr hH hχ M iu hq
  obtain ⟨y,hy,dy⟩ := detect hr hH hχ N iv hp
  obtain ⟨a,b,hne,he⟩ := h x y
  let D := rel (r.comp H.subtype) χ
  by_cases hb : b = 0
  · subst b
    rw [zero_smul,add_zero] at he
    apply dx 0 (zero_mem _)
    rw [sub_zero]
    exact (D.smul_mem_iff (hne.resolve_right (not_not.mpr rfl))).mp he
  apply dy _ (N.kernel.smul_mem (-(b⁻¹*a)) (hn (hm hx)))
  have hh := D.smul_mem b⁻¹ he
  rw [smul_add,smul_smul,inv_smul_smul₀ hb] at hh
  rwa [neg_smul,sub_neg_eq_add,add_comm]

end Layers
end BUFM.LLC
end

end


-- XTensor
section


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Matrix Jacquet Jacquet.Factors Control Control.Panel PositiveBG.PlaceRing
open Parabolic.Blocks
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}}
    {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    {r : GL ι P.F →* End K V} {A C : Submodule K V}

open Parabolic
open scoped TensorProduct Multiplicative
variable {I : Type u} [LinearOrder I] [Fintype I]
    {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]
    (b : Blocks ι D)
    (L : ∀ i, CompactModule K (P.hyp (D i)))
    (s : ∀ i, GL (D i) P.F →* End K (L i).space)
    (d : P.Valuation) (a : I → ℤ) (μ : Multiplicative ℤ →* Kˣ)

variable {J : Type u} [LinearOrder J] [Fintype J]
    {E : J → Type u} [∀ j, LinearOrder (E j)] [∀ j, Fintype (E j)]
    (c : Blocks ι E) (σ : Equiv.Perm ι)
open Mackey

namespace Layers

open PositiveBG.ChangeBasis
variable (m : Reorders b c σ)
    (A : ∀ j, CompactModule K (P.hyp (E j)))
    (t : ∀ j, GL (E j) P.F →* End K (A j).space)
    (f : ∀ j, (L (m.perm j)).space ≃ₗ[K] (A j).space)
    (hf : ∀ j g x, f j (s (m.perm j) (gl (m.basis j) P.F g) x) = t j g (f j x))

theorem move_equal {M N : J → Type u} [∀ j, AddCommGroup (M j)] [∀ j, Module K (M j)]
    [∀ j, AddCommGroup (N j)] [∀ j, Module K (N j)] (f : ∀ j, M j ≃ₗ[K] N j)
    (a : ∀ j, End K (M j)) (z : ∀ j, End K (N j))
    (h : ∀ j x, f j (a j x) = z j (f j x)) (y : ⨂[K] j, M j) :
    PiTensorProduct.congr f (PiTensorProduct.map a y) =
      PiTensorProduct.map z (PiTensorProduct.congr f y) := by
  induction y using PiTensorProduct.induction_on with
  | smul_tprod k v =>
    simp only [PiTensorProduct.map_tprod,PiTensorProduct.congr_tprod,map_smul]
    exact congrArg (k • ·) (congrArg (PiTensorProduct.tprod K) (funext fun j ↦ h j _))
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]

def tensor_move :
    (⨂[K] i, (L i).space) ≃ₗ[K] (⨂[K] j, (A j).space) :=
  (PiTensorProduct.reindex K (fun i ↦ (L i).space) m.perm.symm).trans (PiTensorProduct.congr f)

include hf in
theorem bare_move (g : c.group P) (x : ⨂[K] i, (L i).space) :
    tensor_move b L c σ m A f (b.tensor L s 1 1 (byBlocks b c σ P m g) x) =
      c.tensor A t 1 1 g (tensor_move b L c σ m A f x) := by
  let a := fun i ↦ s i (b.project P i (byBlocks b c σ P m g))
  let z := fun j ↦ t j (c.project P j g)
  let e := PiTensorProduct.reindex K (fun i ↦ (L i).space) m.perm.symm
  let f' := PiTensorProduct.congr f
  simp only [Blocks.tensor,MonoidHom.coe_mk,OneHom.coe_mk,MonoidHom.one_apply,
    Units.val_one,one_smul]
  change f' (e (PiTensorProduct.map a x)) = PiTensorProduct.map z (f' (e x))
  have hh : e (PiTensorProduct.map a x) =
      PiTensorProduct.map (fun j ↦ a (m.perm j)) (e x) :=
    (PiTensorProduct.map_reindex (s:=fun i ↦ (L i).space) (t:=fun i ↦ (L i).space)
      a m.perm.symm x).symm
  rw [hh]
  refine move_equal f (fun j ↦ a (m.perm j)) z ?_ (e x)
  intro j v
  dsimp only [a,z]
  rw [projected_byBlocks,hf]

variable [CharZero K] (T : PanelTopology P)
  (hμ : (μ (Multiplicative.ofAdd 2)).val = (Fintype.card P.K : K))

include hf hμ in
theorem scaled_move (g : c.group P) (x : ⨂[K] i, (L i).space) :
    tensor_move b L c σ m A f
      (reweight b c σ T m (b.tensor L s (b.normalize P d a) μ) g x) =
    c.tensor A t (c.normalize P d (a ∘ m.perm)) μ g (tensor_move b L c σ m A f x) := by
  have h : ratio b c σ K T (m.sectionLevi P g) *
      (μ (b.normalize P d a (twistCross b c σ P (m.sectionLevi P g)))).val =
      (μ (c.normalize P d (a ∘ m.perm) g)).val :=
    DFunLike.congr_fun (scalar_equality b d a μ c σ T m hμ) g
  rw [reweight_apply,tensor_bare,← MulAction.mul_smul,h,tensor_bare c,
    LinearMap.smul_apply,LinearMap.smul_apply,map_smul]
  exact congrArg (_ • ·) (bare_move b L s c σ m A t f hf g x)

end Layers
end BUFM.LLC
end

end


-- ABSlice
section



set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Jacquet Jacquet.Factors Layers TensorProduct
open scoped TensorProduct
namespace Factor
variable {K G H V W Y Z : Type u} [Field K] [Group G] [Group H]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z]
    {r : G →* End K V} {s : H →* End K W} {t : G →* End K Y} {a : H →* End K Z}
    {M N : Submodule K (V ⊗[K] W)}

def cross (r : G →* End K V) (s : H →* End K W) : G × H →* End K (V ⊗[K] W) where
  toFun g := TensorProduct.map (r g.1) (s g.2)
  map_one' := by
    ext x y
    simp
  map_mul' g h := by
    ext x y
    simp

theorem cross_pure (g : G × H) (x : V) (y : W) :
    cross r s g (x ⊗ₜ[K] y) = r g.1 x ⊗ₜ[K] s g.2 y := TensorProduct.map_tmul _ _ _ _

def coeff (f : W →ₗ[K] K) : V ⊗[K] W →ₗ[K] V :=
  (TensorProduct.rid K V).toLinearMap.comp (TensorProduct.map LinearMap.id f)

theorem coeff_pure (f : W →ₗ[K] K) (x : V) (y : W) : coeff f (x ⊗ₜ[K] y) = f y • x := by
  simp [coeff]

theorem coeff_sep {x : V ⊗[K] W} (h : ∀ f : W →ₗ[K] K, coeff f x = 0) : x = 0 := by
  let B := Module.Free.chooseBasis K W
  let e := TensorProduct.equivFinsuppOfBasisRight (M:=V) B
  have he (i) (y : V ⊗[K] W) : e y i = coeff (B.coord i) y := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul v w =>
      rw [coeff_pure]
      exact TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply B v w i
    | add y z h k => rw [map_add,Finsupp.add_apply,h,k,map_add]
  apply e.injective
  ext i
  rw [he,h,map_zero]
  rfl

theorem coeff_action (f : W →ₗ[K] K) (g : G × H) (x : V ⊗[K] W) :
    coeff f (cross r s g x) = r g.1 (coeff (f.comp (s g.2)) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul v w => rw [cross_pure,coeff_pure,coeff_pure,LinearMap.comp_apply,map_smul]
  | add x y h k => simp only [map_add,h,k]

theorem coeff_apply (f : W →ₗ[K] K) (p : V →ₗ[K] Y) (x : V ⊗[K] W) :
    coeff f (TensorProduct.map p LinearMap.id x) = p (coeff f x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul v w => rw [TensorProduct.map_tmul,coeff_pure,coeff_pure,LinearMap.id_apply,map_smul]
  | add x y h k => simp only [map_add,h,k]

def left (M : Submodule K (V ⊗[K] W)) : Submodule K V :=
  Submodule.span K {v | ∃ (x : V ⊗[K] W), x ∈ M ∧ ∃ f : W →ₗ[K] K, coeff f x = v}

theorem mem_left {x} (hx : x ∈ M) (f) : coeff f x ∈ left M :=
  Submodule.subset_span ⟨x,hx,f,rfl⟩

theorem left_le {A : Submodule K V}
    (h : ∀ x ∈ M, ∀ f : W →ₗ[K] K, coeff f x ∈ A) : left M ≤ A := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,f,rfl⟩
  exact h x hx f

theorem left_stable (hM : Stable (cross r s) M) : Stable r (left M) := by
  intro g x hx
  have h : left M ≤ (left M).comap (r g) := by
    apply left_le
    intro y hy f
    have hh := mem_left (hM (g,1) y hy) f
    simpa only [coeff_action,map_one,show (1:End K W) = LinearMap.id from rfl,LinearMap.comp_id] using hh
  exact h hx

theorem left_nonzero (h : M ≠ ⊥) : left M ≠ ⊥ := by
  intro he
  apply h
  apply bot_unique
  intro x hx
  rw [Submodule.mem_bot]
  apply coeff_sep
  intro f
  have hh := mem_left hx f
  rwa [he,Submodule.mem_bot] at hh

end Factor
end BUFM.LLC
end

end


-- ABProject
section



set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Jacquet Jacquet.Factors Layers TensorProduct
open scoped TensorProduct
namespace Factor
variable {K G H V W Y Z : Type u} [Field K] [Group G] [Group H]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z]
    {r : G →* End K V} {s : H →* End K W} {t : G →* End K Y} {a : H →* End K Z}
    {M N : Submodule K (V ⊗[K] W)}

def Cut (r : G →* End K V) (t : G →* End K Y) (M : Submodule K (V ⊗[K] W)) :=
  ∃ p : Member r t, p.A = left M

theorem slice_simple [TopologicalSpace G] [IsTopologicalGroup G]
    (hr : LocallyFixed r) (hg : Graded r)
    (hM : Stable (cross r s) M) (hn : M ≠ ⊥) :
    ∃ (Y : Type u) (_ : AddCommGroup Y) (_ : Module K Y) (t : G →* End K Y),
      Nontrivial Y ∧ LocallyFixed t ∧ Simple t ∧ Cut r t M := by
  obtain ⟨m,hm⟩ := hg
  have hC := left_stable hM
  obtain ⟨A,hA,h⟩ := previous m hm hC (left_nonzero hn)
  obtain ⟨Y,_,_,t,hy,ht,hs,p,h₁,h₂⟩ := interval hr hA hC h.1
  refine ⟨Y,inferInstance,inferInstance,t,hy,ht,hs,p,le_antisymm h₂ ?_⟩
  by_contra hh
  exact not_le_of_gt p.kernel_lt
    ((h.2 _ p.stable (h₁.trans p.kernel_lt.le) ⟨h₂,hh⟩).trans h₁)

def push (W : Type u) [AddCommGroup W] [Module K W] (p : Member r t) :
    (V ⊗[K] W) →ₗ[K] (Y ⊗[K] W) := TensorProduct.map p.p LinearMap.id

variable {p : Member r t}
theorem push_action (hp : p.A = left M) (g : G × H) {x} (hx : x ∈ M) :
    push W p (cross r s g x) = cross t s g (push W p x) := by
  apply sub_eq_zero.mp
  apply coeff_sep
  intro f
  unfold push
  rw [map_sub,coeff_apply,coeff_action,coeff_action,coeff_apply,p.law,sub_self]
  rw [hp]
  exact mem_left hx _

theorem push_stable (hp : p.A = left M) (hM : Stable (cross r s) M) :
    Stable (cross t s) (M.map (push W p)) := by
  rintro g _ ⟨x,hx,rfl⟩
  exact ⟨_,hM g _ hx,push_action hp g hx⟩

theorem left_kernel (p : Member r t) (h : M ≤ LinearMap.ker (push W p)) :
    left M ≤ LinearMap.ker p.p := by
  apply left_le
  intro x hx f
  rw [LinearMap.mem_ker,← coeff_apply,show TensorProduct.map p.p LinearMap.id x = 0 from h hx,map_zero]

theorem push_nonzero (hp : p.A = left M) : M.map (push W p) ≠ ⊥ := by
  intro hh
  have hk : M ≤ LinearMap.ker (push W p) := by
    intro x hx
    have h : push W p x ∈ M.map (push W p) := ⟨x,hx,rfl⟩
    rwa [hh,Submodule.mem_bot] at h
  obtain ⟨x,hx,hx'⟩ := p.ne
  rw [hp] at hx
  exact hx' (left_kernel p hk hx)

theorem push_injective (hp : p.A = left M)
    (hM : Stable (cross r s) M)
    (h : ∀ N ≤ M, Stable (cross r s) N → left N < left M → N = ⊥) :
    M ⊓ LinearMap.ker (push W p) = ⊥ := by
  apply h _ inf_le_left
  · intro g x hx
    refine ⟨hM _ _ hx.1,?_⟩
    apply LinearMap.mem_ker.mpr
    rw [push_action hp _ hx.1,LinearMap.mem_ker.mp hx.2,map_zero]
  refine ⟨left_le (fun x hx f ↦ mem_left hx.1 f),fun hh ↦ ?_⟩
  obtain ⟨x,hx,hx'⟩ := p.ne
  rw [hp] at hx
  exact hx' (left_kernel p inf_le_right (hh hx))

end Factor
end BUFM.LLC
end

end


-- ABEdge
section


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Jacquet Jacquet.Factors
variable {K G V W Z : Type u} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
    {r : G →* End K V} {s : G →* End K W} {t : G →* End K Z}
    {A C : Submodule K V} {m n : ℕ}

namespace Factor

variable {B : Submodule K W} {D : Submodule K Z} {q : Prop}

def Edge (q : Prop) (r : G →* End K V) (A : Submodule K V)
    (s : G →* End K W) (B : Submodule K W) : Prop :=
  (q → ∃ p : V →ₗ[K] W, (∀ g x, x ∈ A → p (r g x) = s g (p x)) ∧ A.map p = B) ∧
  (¬q → ∃ p : W →ₗ[K] V, (∀ g x, x ∈ B → p (s g x) = r g (p x)) ∧
    (∀ x ∈ B, p x ∈ A) ∧ ∀ x ∈ B, p x = 0 → x = 0)

theorem Edge.trans (h : Edge q r A s B) (k : Edge q s B t D) : Edge q r A t D := by
  constructor
  · intro hq
    obtain ⟨p,hp,he⟩ := h.1 hq
    obtain ⟨l,hl,hm⟩ := k.1 hq
    refine ⟨l.comp p,fun g x hx ↦ ?_,by rw [Submodule.map_comp,he,hm]⟩
    rw [LinearMap.comp_apply,hp _ _ hx,hl,LinearMap.comp_apply]
    rw [← he]
    exact ⟨x,hx,rfl⟩
  intro hq
  obtain ⟨p,hp,he,hi⟩ := h.2 hq
  obtain ⟨l,hl,hm,hj⟩ := k.2 hq
  exact ⟨p.comp l,fun g x hx ↦ (congrArg p (hl _ _ hx)).trans (hp _ _ (hm _ hx)),
    fun _ hx ↦ he _ (hm _ hx),fun _ hx h ↦ hj _ hx (hi _ (hm _ hx) h)⟩

theorem Edge.build (p : V →ₗ[K] W) (hC : Stable r C)
    (hp : ∀ g x, x ∈ C → p (r g x) = s g (p x)) (hc : C ≤ A)
    (hq : q → C = A) (hi : ¬q → C ⊓ LinearMap.ker p = ⊥) :
    Edge q r A s (C.map p) := by
  constructor
  · intro h
    rw [← hq h]
    exact ⟨p,hp,rfl⟩
  intro h
  obtain ⟨l,hl⟩ := through_map p LinearMap.id C (by
    intro x hx hz
    have hh : x ∈ C ⊓ LinearMap.ker p := ⟨hx,hz⟩
    rwa [hi h,Submodule.mem_bot] at hh)
  have he (x) (hx : x ∈ C) : l (p x) = x := hl x hx
  refine ⟨l,?_,?_,?_⟩
  · rintro g _ ⟨x,hx,rfl⟩
    rw [← hp _ _ hx,he _ (hC _ _ hx),he _ hx]
  · rintro _ ⟨x,hx,rfl⟩
    rw [he _ hx]; exact hc hx
  · rintro _ ⟨x,hx,rfl⟩ hh
    rw [he _ hx] at hh
    rw [hh,map_zero]

theorem Edge.iso (q : Prop) (e : V ≃ₗ[K] W)
    (he : ∀ g x, e (r g x) = s g (e x)) (hA : Stable r A) :
    Edge q r A s (A.map e.toLinearMap) := by
  exact Edge.build _ hA (fun g x _ ↦ he g x) le_rfl (fun _ ↦ rfl)
    (fun _ ↦ by rw [LinearMap.ker_eq_bot.mpr e.injective,inf_bot_eq])

end Factor
end BUFM.LLC
end

end


-- ABSide
section


set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Jacquet Jacquet.Factors Layers TensorProduct
open scoped TensorProduct
namespace Factor
variable {K G H V W Y Z : Type u} [Field K] [Group G] [Group H]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z]
    {r : G →* End K V} {s : H →* End K W} {t : G →* End K Y} {a : H →* End K Z}
    {M N : Submodule K (V ⊗[K] W)}

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace H] [IsTopologicalGroup H]

def Component (r : G →* End K V) (t : G →* End K Y) :=
  Nontrivial Y ∧ LocallyFixed t ∧ Simple t ∧ Nonempty (Member r t)

theorem minimum (hg : Graded r) (hM : Stable (cross r s) M) (hn : M ≠ ⊥)
    (q : Prop) :
    ∃ N ≤ M, Stable (cross r s) N ∧ N ≠ ⊥ ∧ (q → N = M) ∧
      (¬q → ∀ U ≤ N, Stable (cross r s) U → left U < left N → U = ⊥) := by
  by_cases h : q
  · exact ⟨M,le_rfl,hM,hn,fun _ ↦ rfl,fun hh ↦ (hh h).elim⟩
  obtain ⟨m,hm⟩ := hg
  let P (n : ℕ) := ∃ N ≤ M, Stable (cross r s) N ∧ N ≠ ⊥ ∧ m (left N) = n
  have hp : ∃ n, P n := ⟨_,M,le_rfl,hM,hn,rfl⟩
  obtain ⟨N,hN,hN',hn',he⟩ := Nat.find_spec hp
  refine ⟨N,hN,hN',hn',fun _ ↦ ?_,fun _ U hu hs hh ↦ ?_⟩
  · contradiction
  by_contra h₀
  have hmin := Nat.find_min' hp (show P (m (left U)) from ⟨_,hu.trans hN,hs,h₀,rfl⟩)
  exact not_le_of_gt (hm _ _ (left_stable hs) (left_stable hN') hh) (he.symm ▸ hmin)

theorem project_left (hr : LocallyFixed r) (hg : Graded r)
    (hM : Stable (cross r s) M) (hn : M ≠ ⊥) (q : Prop) :
    ∃ (Y : Type u) (_ : AddCommGroup Y) (_ : Module K Y) (t : G →* End K Y)
      (U : Submodule K (Y ⊗[K] W)), Component r t ∧ Stable (cross t s) U ∧ U ≠ ⊥ ∧
      Edge q (cross r s) M (cross t s) U := by
  obtain ⟨N,hN,hN',hn',hh,hi⟩ := minimum hg hM hn q
  obtain ⟨Y,_,_,t,hy,ht,hs,p,hp⟩ := slice_simple hr hg hN' hn'
  exact ⟨Y,inferInstance,inferInstance,t,_,⟨hy,ht,hs,⟨p⟩⟩,push_stable hp hN',push_nonzero hp,
    Edge.build _ hN' (fun g _ hx ↦ push_action hp g hx) hN hh
      (fun h ↦ push_injective hp hN' (hi h))⟩

abbrev swapped (M : Submodule K (V ⊗[K] W)) := M.map (TensorProduct.comm K V W).toLinearMap

theorem reverse (x : V ⊗[K] W) (g : G × H) :
    TensorProduct.comm K V W (cross r s g x) = cross s r g.swap (TensorProduct.comm K V W x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul v w => rw [cross_pure,TensorProduct.comm_tmul,TensorProduct.comm_tmul,cross_pure]; rfl
  | add x y h k => simp only [map_add,h,k]

theorem swap_stable (hM : Stable (cross r s) M) : Stable (cross s r) (swapped M) := by
  rintro g _ ⟨x,hx,rfl⟩
  exact ⟨_,hM g.swap _ hx,reverse x g.swap⟩

theorem swap_ne (hn : M ≠ ⊥) : swapped M ≠ ⊥ := by
  obtain ⟨x,hx,he⟩ := SetLike.exists_of_lt (show (⊥:Submodule K (V ⊗[K] W)) < M from bot_lt_iff_ne_bot.mpr hn)
  intro hh
  have hy : TensorProduct.comm K V W x ∈ swapped M := ⟨x,hx,rfl⟩
  rw [hh,Submodule.mem_bot,LinearEquiv.map_eq_zero_iff] at hy
  exact he hy

end Factor
end BUFM.LLC
end

end


-- YFrame
section



set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Matrix Jacquet Jacquet.Factors Control Control.Panel PositiveBG.PlaceRing
open Parabolic.Blocks
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}}
    {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    {r : GL ι P.F →* End K V} {A C : Submodule K V}

open Parabolic
open scoped TensorProduct Multiplicative
variable {I : Type u} [LinearOrder I] [Fintype I]
    {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]
    (b : Blocks ι D)
    (L : ∀ i, CompactModule K (P.hyp (D i)))
    (s : ∀ i, GL (D i) P.F →* End K (L i).space)
    (d : P.Valuation) (a : I → ℤ) (μ : Multiplicative ℤ →* Kˣ)

variable {J : Type u} [LinearOrder J] [Fintype J]
    {E : J → Type u} [∀ j, LinearOrder (E j)] [∀ j, Fintype (E j)]
    (c : Blocks ι E) (σ : Equiv.Perm ι)
open Mackey

namespace Shuffle

open PositiveBG.ChangeBasis
variable (φ : J → I) (i : I)

abbrev fibre (φ : J → I) (i : I) := {j : J // φ j = i}

structure Frame where
  part : Blocks (D i) (fun j : fibre φ i ↦ E j.val)
  spin : Equiv.Perm (D i)
  row : ∀ (j : fibre φ i) (y : E j.val),
    b.row i (spin (part.row j y)) = σ (c.row j.val y)

theorem framed (h : ∀ v, b.tag (σ v) = φ (c.tag v)) :
    Nonempty (Frame b c σ φ i) := by
  have h₀ (j : fibre φ i) (v : E j.val) :
      ∃ t, b.row i t = σ (c.row j.val v) :=
    b.exists_row (by rw [h,c.tag_row,j.prop])
  choose a ha using h₀
  let X := (Σ j : fibre φ i, E j.val)
  let f (x : X) := a x.1 x.2
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨j,v⟩ ⟨k,w⟩ he
      have hm : c.row j.val v = c.row k.val w :=
        σ.injective ((ha j v).symm.trans ((congrArg (b.row i) he).trans (ha k w)))
      have hh : j = k := Subtype.ext (by simpa using congrArg c.tag hm)
      subst k
      rw [(c.row _).injective hm]
    intro t
    obtain ⟨v,hv⟩ := σ.surjective (b.row i t)
    obtain ⟨y,hy⟩ := c.exists_row (a:=v) rfl
    let j : fibre φ i := ⟨c.tag v,by rw [← h,hv,b.tag_row]⟩
    exact ⟨⟨j,y⟩,(b.row i).injective ((ha j y).trans ((congrArg σ hy).trans hv))⟩
  let k := Equiv.ofBijective f hf
  let z : D i ≃o (Σₗ j : fibre φ i, E j.val) :=
    (Fintype.orderIsoFinOfCardEq (D i) (Fintype.card_congr (k.symm.trans toLex))).symm.trans
      (Fintype.orderIsoFinOfCardEq _ rfl)
  let d : Blocks (D i) (fun j : fibre φ i ↦ E j.val) := ⟨z.toEquiv.trans ofLex,by
    intro v y hv
    rcases Sigma.Lex.le_def.mp (z.monotone hv) with h|⟨he,_⟩
    · exact h.le
    exact he.le⟩
  refine ⟨d,d.e.trans k,fun j y ↦ ?_⟩
  change b.row i (k (d.e (d.e.symm ⟨j,y⟩))) = _
  rw [Equiv.apply_symm_apply]
  exact ha _ _

variable {b c σ φ i} (m : Frame b c σ φ i)

theorem Frame.in_fibre (x : D i) :
    c.tag (σ.symm (b.row i (m.spin x))) = (m.part.tag x).val := by
  obtain ⟨⟨j,y⟩,rfl⟩ := m.part.e.symm.surjective x
  change c.tag (σ.symm (b.row i (m.spin (m.part.row j y)))) =
    (m.part.tag (m.part.row j y)).val
  rw [m.row,σ.symm_apply_apply,c.tag_row,m.part.tag_row]

include m in
theorem Frame.assigned (x : D i) :
    φ (c.tag (σ.symm (b.row i x))) = i := by
  obtain ⟨x,rfl⟩ := m.spin.surjective x
  rw [m.in_fibre]
  exact (m.part.tag x).prop

end Shuffle
end BUFM.LLC
end

end
