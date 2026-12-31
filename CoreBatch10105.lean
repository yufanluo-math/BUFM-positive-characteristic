import CoreBatch10088
import CoreBatch00280
import Mathlib.LinearAlgebra.PiTensorProduct
import CoreBatch00615
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Dual.Lemmas
import CoreBatch00639
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Sigma.Order
import Mathlib.Algebra.Module.Basic
import Mathlib.Data.Fintype.Sigma
import CoreBatch00604
import Mathlib.Data.Complex.Basic
import CoreBatch00503
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.LinearAlgebra.Projection


-- JHom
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

namespace Homogeneous
variable {D : Type u} [AddCommGroup D] [Module K D] {d : G →* End K D}

def Occurs (r : G →* End K V) (s : G →* End K W) : Prop :=
  ∃ f : V →ₗ[K] W, (∀ g x, f (r g x) = s g (f x)) ∧ ∃ x, f x ≠ 0

def Generated (r : G →* End K V) (s : G →* End K W) : Prop :=
  ∀ A : Submodule K W, (∀ f : V →ₗ[K] W, (∀ g x, f (r g x) = s g (f x)) → ∀ x, f x ∈ A) →
    ∀ y, y ∈ A

def extendible (r : G →* End K V) (s : G →* End K W) : Submodule K V where
  carrier := {x | ∀ M : Member r s, ∃ N : Member r s, M.A ≤ N.A ∧
    (∀ y ∈ M.A, N.p y = M.p y) ∧ x ∈ N.A ∧ N.p x = 0}
  zero_mem' := fun M ↦ ⟨M,le_rfl,fun _ _ ↦ rfl,M.A.zero_mem,map_zero _⟩
  add_mem' := by
    intro x y hx hy M
    obtain ⟨N,hn,hp,hx,hx'⟩ := hx M
    obtain ⟨Q,hq,ht,hy,hy'⟩ := hy N
    exact ⟨Q,hn.trans hq,fun v hv ↦ (ht v (hn hv)).trans (hp v hv),
      Q.A.add_mem (hq hx) hy,by rw [map_add,ht _ hx,hx',hy',add_zero]⟩
  smul_mem' := by
    intro k x hx M
    obtain ⟨N,hn,hp,hx,hx'⟩ := hx M
    exact ⟨N,hn,hp,N.A.smul_mem k hx,by rw [map_smul,hx',smul_zero]⟩

theorem add_direct (M : Member r s) (A : Submodule K V) (hA : Stable r A)
    (hd : ∀ x ∈ M.A, x ∈ A → x = 0) :
    ∃ N : Member r s, M.A ≤ N.A ∧ (∀ y ∈ M.A, N.p y = M.p y) ∧
      A ≤ N.A ∧ ∀ x ∈ A, N.p x = 0 := by
  let f : V × V →ₗ[K] V := LinearMap.fst K V V + LinearMap.snd K V V
  let p : V × V →ₗ[K] W := M.p.comp (LinearMap.fst K V V)
  obtain ⟨q,hq⟩ := through_map f p (M.A.prod A) (by
    rintro ⟨x,y⟩ ⟨hx,hy⟩ hh
    change x+y = 0 at hh
    change M.p x = 0
    rw [hd x hx (by rw [eq_neg_of_add_eq_zero_left hh]; exact A.neg_mem hy),map_zero])
  have he (x) (hx : x ∈ M.A) (y) (hy : y ∈ A) : q (x+y) = M.p x := hq (x,y) ⟨hx,hy⟩
  have hm (x) (hx : x ∈ M.A) : q x = M.p x := by simpa using he x hx 0 A.zero_mem
  have hz (y) (hy : y ∈ A) : q y = 0 := by simpa using he 0 M.A.zero_mem y hy
  refine ⟨⟨M.A ⊔ A,?_,q,?_,?_,fun _ _ ↦ trivial⟩,le_sup_left,hm,le_sup_right,hz⟩
  · intro g z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hz
    rw [map_add]
    exact Submodule.mem_sup.mpr ⟨_,M.stable g _ hx,_,hA g _ hy,rfl⟩
  · intro g z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hz
    rw [he x hx y hy,map_add,he _ (M.stable _ _ hx) _ (hA _ _ hy),M.law _ _ hx]
  obtain ⟨x,hx,h⟩ := M.ne
  exact ⟨x,Submodule.mem_sup_left hx,by rwa [hm _ hx]⟩

end Homogeneous

end BUFM.LLC
end

end


-- JOccurrence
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

namespace Homogeneous
variable {D : Type u} [AddCommGroup D] [Module K D] {d : G →* End K D}

theorem generated_occurs (M : Member r s) (hd : Jacquet.Factors.Simple d)
    (hr : Generated d r) : Occurs d s := by
  by_contra hh
  obtain ⟨x,hx,hn⟩ := M.ne
  have he : x ∈ extendible r s := by
    apply hr
    intro f hf z A
    have hk : Stable d (A.A.comap f) := by
      intro g y hy
      change f (d g y) ∈ A.A
      rw [hf]; exact A.stable _ _ hy
    rcases hd _ hk with h|h
    · have hu : Stable r (LinearMap.range f) := by
        rintro g _ ⟨y,rfl⟩
        exact ⟨d g y,hf _ _⟩
      have hd : ∀ y ∈ A.A, y ∈ LinearMap.range f → y = 0 := by
        rintro _ hy ⟨w,rfl⟩
        have hw : w ∈ A.A.comap f := hy
        rw [h,Submodule.mem_bot] at hw
        rw [hw,map_zero]
      obtain ⟨B,hb,hp,hs,hz⟩ := add_direct A _ hu hd
      exact ⟨B,hb,hp,hs ⟨_,rfl⟩,hz _ ⟨_,rfl⟩⟩
    have hm (w : D) : f w ∈ A.A := show w ∈ A.A.comap f by rw [h]; trivial
    refine ⟨A,le_rfl,fun _ _ ↦ rfl,hm z,?_⟩
    by_contra hn
    apply hh
    exact ⟨A.p.comp f,fun g w ↦ by
      rw [LinearMap.comp_apply,hf,A.law _ _ (hm w)]; rfl,z,hn⟩
  obtain ⟨N,_,hp,_,hz⟩ := he M
  exact hn ((hp x hx).symm.trans hz)

theorem Occurs.injective (hr : Jacquet.Factors.Simple r) {f : V →ₗ[K] W}
    (hf : ∀ g x, f (r g x) = s g (f x)) (hn : ∃ x, f x ≠ 0) : Function.Injective f := by
  apply LinearMap.ker_eq_bot.mp
  have hs : Stable r (LinearMap.ker f) := by
    intro g x hx
    rw [LinearMap.mem_ker,hf,LinearMap.mem_ker.mp hx,map_zero]
  rcases hr _ hs with h|h
  · exact h
  obtain ⟨x,hx⟩ := hn
  exact (hx (show x ∈ LinearMap.ker f by rw [h]; trivial)).elim

theorem Occurs.reverse (h : Occurs r s) (hr : Jacquet.Factors.Simple r) :
    Nonempty (Member s r) := by
  obtain ⟨f,hf,hn⟩ := h
  have hi := Occurs.injective hr hf hn
  obtain ⟨x,hx⟩ := hn
  have hx' : x ≠ 0 := fun h ↦ hx (h ▸ map_zero _)
  let M : Member r r := ⟨⊤,fun _ _ _ ↦ trivial,LinearMap.id,fun _ _ _ ↦ rfl,
    ⟨x,trivial,hx'⟩,fun _ _ ↦ trivial⟩
  exact ⟨M.pass f (fun g x _ ↦ hf _ _) (fun _ _ ↦ trivial) (fun _ _ h ↦
    hi (h.trans (map_zero _).symm))⟩

theorem Occurs.iso (h : Occurs r s) (hr : Jacquet.Factors.Simple r)
    (hs : Jacquet.Factors.Simple s) :
    ∃ f : V ≃ₗ[K] W, ∀ g x, f (r g x) = s g (f x) := by
  obtain ⟨f,hf,hn⟩ := h
  refine ⟨LinearEquiv.ofBijective f ⟨Occurs.injective hr hf hn,?_⟩,hf⟩
  apply LinearMap.range_eq_top.mp
  have hw : Stable s (LinearMap.range f) := by
    rintro g _ ⟨x,rfl⟩
    exact ⟨r g x,hf _ _⟩
  rcases hs _ hw with h|h
  · obtain ⟨x,hx⟩ := hn
    exact (hx (show f x ∈ (⊥ : Submodule K W) by rw [← h]; exact ⟨_,rfl⟩)).elim
  exact h

theorem same_factor (M : Member r s) (hd : Jacquet.Factors.Simple d)
    (ht : Jacquet.Factors.Simple t)
    (hr : Generated d r) (hs : Generated t s) :
    ∃ f : Z ≃ₗ[K] D, ∀ g x, f (t g x) = d g (f x) := by
  obtain ⟨N⟩ := (generated_occurs M hd hr).reverse hd
  exact (generated_occurs N ht hs).iso ht hd

end Homogeneous

end BUFM.LLC
end

end


-- YGeneration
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

namespace Homogeneous
variable {D : Type u} [AddCommGroup D] [Module K D] {d : G →* End K D}

theorem add_killed (M : Member r s) (A : Submodule K V) (hA : Stable r A)
    (hd : ∀ x ∈ M.A, x ∈ A → M.p x = 0) :
    ∃ N : Member r s, M.A ≤ N.A ∧ (∀ y ∈ M.A, N.p y = M.p y) ∧
      A ≤ N.A ∧ ∀ x ∈ A, N.p x = 0 := by
  let f : V × V →ₗ[K] V := LinearMap.fst K V V + LinearMap.snd K V V
  let p : V × V →ₗ[K] W := M.p.comp (LinearMap.fst K V V)
  obtain ⟨q,hq⟩ := through_map f p (M.A.prod A) (by
    rintro ⟨x,y⟩ ⟨hx,hy⟩ hh
    change x+y = 0 at hh
    change M.p x = 0
    rw [hd x hx (by rw [eq_neg_of_add_eq_zero_left hh]; exact A.neg_mem hy)])
  have he (x) (hx : x ∈ M.A) (y) (hy : y ∈ A) : q (x+y) = M.p x := hq (x,y) ⟨hx,hy⟩
  have hm (x) (hx : x ∈ M.A) : q x = M.p x := by simpa using he x hx 0 A.zero_mem
  have hz (y) (hy : y ∈ A) : q y = 0 := by simpa using he 0 M.A.zero_mem y hy
  refine ⟨⟨M.A ⊔ A,?_,q,?_,?_,fun _ _ ↦ trivial⟩,le_sup_left,hm,le_sup_right,hz⟩
  · intro g z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hz
    rw [map_add]
    exact Submodule.mem_sup.mpr ⟨_,M.stable g _ hx,_,hA g _ hy,rfl⟩
  · intro g z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hz
    rw [he x hx y hy,map_add,he _ (M.stable _ _ hx) _ (hA _ _ hy),M.law _ _ hx]
  obtain ⟨x,hx,h⟩ := M.ne
  exact ⟨x,Submodule.mem_sup_left hx,by rwa [hm _ hx]⟩

theorem take_source (M : Member r s) (hg : Generated t r) : Nonempty (Member t s) := by
  by_contra hh
  obtain ⟨x,hx,hn⟩ := M.ne
  have he : x ∈ extendible r s := by
    apply hg
    intro f hf z A
    have hu : Stable r (LinearMap.range f) := by
      rintro g _ ⟨y,rfl⟩
      exact ⟨t g y,hf _ _⟩
    have hd : ∀ y ∈ A.A, y ∈ LinearMap.range f → A.p y = 0 := by
      rintro _ hy ⟨w,rfl⟩
      by_contra hn
      apply hh
      refine ⟨A.A.comap f,?_,A.p.comp f,?_,⟨w,hy,hn⟩,fun _ _ ↦ trivial⟩
      · intro g a ha
        change f (t g a) ∈ A.A
        rw [hf]
        exact A.stable g _ ha
      intro g a ha
      rw [LinearMap.comp_apply,hf,A.law _ _ ha]
      rfl
    obtain ⟨B,hb,hp,hs,hz⟩ := add_killed A _ hu hd
    exact ⟨B,hb,hp,hs ⟨_,rfl⟩,hz _ ⟨_,rfl⟩⟩
  obtain ⟨N,_,hp,_,hz⟩ := he M
  exact hn ((hp x hx).symm.trans hz)

theorem take_target (M : Member r s) (ht : Jacquet.Factors.Simple t)
    (hg : Generated t s) : Nonempty (Member r t) := by
  let A := M.A.map M.p
  have ha : Jacquet.Preserved s A := by
    rintro g _ ⟨x,hx,rfl⟩
    exact ⟨_,M.stable g _ hx,M.law _ _ hx⟩
  obtain ⟨x,hx,hn⟩ := M.ne
  let a : A := ⟨_,x,hx,rfl⟩
  obtain ⟨q,hq⟩ := (LinearMap.id (R:=K) (M:=A)).exists_extend
  have hq' (y : A) : q y.val = y := LinearMap.congr_fun hq y
  let N : Member s ha.subaction :=
    ⟨A,ha,q,fun g y hy ↦ (hq' ⟨_,ha _ _ hy⟩).trans
      (congrArg (ha.subaction g) (hq' ⟨y,hy⟩).symm),
      ⟨a.val,a.prop,fun hh ↦ hn (congrArg Subtype.val ((hq' a).symm.trans hh))⟩,fun _ _ ↦ trivial⟩
  obtain ⟨f,hf,hf'⟩ := generated_occurs N ht hg
  have hi := Occurs.injective ht hf hf'
  let p := A.subtype.comp f
  have hp : Function.Injective p := Subtype.val_injective.comp hi
  obtain ⟨l,hl⟩ := p.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hp)
  have hl' (y) : l (p y) = y := LinearMap.congr_fun hl y
  have he (g y) : s g (p y) = p (t g y) := (congrArg Subtype.val (hf g y)).symm
  refine ⟨⟨M.A ⊓ (LinearMap.range p).comap M.p,?_,l.comp M.p,?_,?_,fun _ _ ↦ trivial⟩⟩
  · intro g y hy
    obtain ⟨z,hz⟩ := hy.2
    exact ⟨M.stable g _ hy.1,t g z,by rw [M.law _ _ hy.1,← hz,he]⟩
  · intro g y hy
    obtain ⟨z,hz⟩ := hy.2
    rw [LinearMap.comp_apply,M.law _ _ hy.1,LinearMap.comp_apply,← hz,he,hl',hl']
  obtain ⟨y,hy⟩ := hf'
  obtain ⟨z,hz,hz'⟩ := (f y).prop
  have hh : M.p z = p y := hz'
  exact ⟨z,⟨hz,y,hh.symm⟩,by rw [LinearMap.comp_apply,hh,hl']; exact fun e ↦ hy (e ▸ map_zero f)⟩

end Homogeneous

end BUFM.LLC
end

end


-- YSlots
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


open scoped TensorProduct
namespace Homogeneous
variable {K G J : Type u} [Field K] [Group G]
    {A : J → Type u} [∀ j, AddCommGroup (A j)] [∀ j, Module K (A j)]
    (P : J → Prop) (v : ∀ j, A j) (x : ∀ j : Subtype P, A j.val)

def patch (j : J) := if h : P j then x ⟨j,h⟩ else v j

theorem patch_update [DecidableEq (Subtype P)] [DecidableEq J] (i : Subtype P) (y : A i.val) :
    patch P v (Function.update x i y) = Function.update (patch P v x) i.val y := by
  funext j
  by_cases he : i.val = j
  · subst j
    rw [Function.update_self,patch,dif_pos i.prop]
    exact Function.update_self _ _ _
  rw [Function.update_of_ne (Ne.symm he),patch,patch]
  split
  · exact Function.update_of_ne (fun h ↦ he ((congrArg Subtype.val h).symm)) _ _
  rfl

def insert_sub : MultilinearMap K (fun j : Subtype P ↦ A j.val) (⨂[K] j, A j) where
  toFun y := PiTensorProduct.tprod K (patch P v y)
  map_update_add' := by
    intro dec y i a b
    simp only [patch_update,MultilinearMap.map_update_add]
  map_update_smul' := by
    intro dec y i k a
    simp only [patch_update,MultilinearMap.map_update_smul]

def insert_slots : (⨂[K] j : Subtype P, A j.val) →ₗ[K] (⨂[K] j, A j) :=
  PiTensorProduct.lift (insert_sub P v)

theorem insert_tprod :
    insert_slots P v (PiTensorProduct.tprod K x) = PiTensorProduct.tprod K (patch P v x) :=
  PiTensorProduct.lift.tprod (φ:=insert_sub P v) x

theorem insert_generated
    (r : G →* End K (⨂[K] j : Subtype P, A j.val))
    (s : G →* End K (⨂[K] j, A j))
    (f : ∀ j, G → End K (A j))
    (hf : ∀ j, ¬P j → ∀ g, f j g = 1)
    (hr : ∀ g, r g = PiTensorProduct.map (fun j : Subtype P ↦ f j.val g))
    (hs : ∀ g, s g = PiTensorProduct.map (fun j ↦ f j g)) :
    Generated r s := by
  intro B hB z
  induction z using PiTensorProduct.induction_on with
  | add a b ha hb => exact B.add_mem ha hb
  | smul_tprod k y =>
    have he (g : G) (a) : insert_slots P y (r g a) = s g (insert_slots P y a) := by
      rw [hr,hs]
      induction a using PiTensorProduct.induction_on with
      | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
      | smul_tprod k u =>
        simp only [map_smul,PiTensorProduct.map_tprod,insert_tprod]
        apply congrArg (k • ·)
        apply congrArg (PiTensorProduct.tprod K)
        funext j
        by_cases h : P j
        · simp [patch,h]
        simp [patch,h,hf _ h]
    have h := hB (insert_slots P y) he (PiTensorProduct.tprod K (fun j : Subtype P ↦ y j.val))
    rw [insert_tprod,show patch P y (fun j ↦ y j.val) = y by ext j; simp [patch]] at h
    exact B.smul_mem k h

end Homogeneous
end BUFM.LLC
end

end


-- VPeriodic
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
namespace Spectral
variable {K G V : Type u} [Field K] [AddCommGroup V] [Module K V]
    [CharZero K] [IsAlgClosed K] 

theorem one_eigen {f : End K V} {x : V} (hx : x ≠ 0) {n : ℕ}
    (hn : 0 < n) (h : (f ^ n) x = x) :
    ∃ (c : K) (y : V), y ≠ 0 ∧ f y = c • y := by
  let B : Fin n → V := fun i ↦ (f ^ i.val) x
  let S := Submodule.span K (Set.range B)
  have hb (i) : B i ∈ S := Submodule.subset_span (Set.mem_range_self _)
  have hx' : x ∈ S := by simpa [B] using hb ⟨0,hn⟩
  have hf : ∀ y ∈ S, f y ∈ S := by
    intro y
    change y ∈ S → y ∈ S.comap f
    apply (show S ≤ S.comap f from ?_)
    rw [show S = _ from rfl, Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    change f ((f ^ i.val) x) ∈ S
    rw [← End.mul_apply,← pow_succ']
    rcases Nat.eq_or_lt_of_le i.isLt with he|hl
    · rw [show i.val + 1 = n from he,h]
      exact hx'
    exact hb ⟨_,hl⟩
  letI : Nontrivial S := ⟨⟨⟨x,hx'⟩,0,fun he ↦ hx (congrArg Subtype.val he)⟩⟩
  letI : FiniteDimensional K S := Module.Finite.span_of_finite _ (Set.finite_range _)
  obtain ⟨c,hc⟩ := End.exists_eigenvalue (f.restrict hf)
  obtain ⟨y,hy⟩ := hc.exists_hasEigenvector
  exact ⟨c,y.val,fun h ↦ hy.2 (Subtype.ext h),congrArg Subtype.val hy.apply_eq_smul⟩

theorem no_block {f : End K V} {x y : V} {c : K} (hx : x ≠ 0) (he : f x = c • x)
    (hy : f y - c • y = x) {n : ℕ} (hn : 0 < n) (h : (f ^ n) y = y) : False := by
  have hx' : (f ^ n) x = x := by
    rw [← hy,map_sub,map_smul,← End.mul_apply,← pow_succ,pow_succ',End.mul_apply,h]
  have he' (i : ℕ) : (f ^ i) x = c ^ i • x := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ',End.mul_apply,ih,map_smul,he,smul_smul,pow_succ]
  have hc : c ^ n = 1 := (smul_left_injective K hx) (by change c ^ n • x = (1:K) • x; rw [← he',hx',one_smul])
  have hi (i : ℕ) : c • ((f ^ i) y) = c ^ i • (c • y + (i:K) • x) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ',End.mul_apply,← map_smul,ih,map_smul,map_add,map_smul,map_smul,
        he,sub_eq_iff_eq_add.mp hy,pow_succ,← smul_smul,Nat.cast_succ,add_smul,one_smul,
        smul_add,smul_add,smul_add,smul_comm (i:K) c]
      simp only [smul_add,add_assoc,add_left_comm,add_comm]
  have hi' := hi n
  rw [h,hc,one_smul,eq_comm,add_eq_left] at hi'
  exact smul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') hx hi'

end Spectral

end BUFM.LLC
end

end


-- VCharacter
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
namespace Spectral
variable {K G V : Type u} [Field K] [AddCommGroup V] [Module K V]
    [CharZero K] [IsAlgClosed K] 

variable [CommGroup G] {r : G →* End K V} {x : V} {B : Submodule K V}


def Periodic (r : G →* End K V) : Prop :=
  ∀ g v, ∃ n : ℕ, 0 < n ∧ r (g ^ n) v = v

theorem zorn (hB : Stable r B) (hne : x ∉ B) :
    ∃ M : Submodule K V, B ≤ M ∧ Maximal (fun M ↦ Stable r M ∧ x ∉ M) M := by
  let P := {M | Stable r M ∧ x ∉ M}
  apply zorn_le_nonempty₀ P _ B ⟨hB,hne⟩
  intro C hC hc a ha
  refine ⟨sSup C,⟨?_,?_⟩,fun _ hm ↦ le_sSup hm⟩
  · intro g v hv
    obtain ⟨M,hM,hm⟩ := (Submodule.mem_sSup_of_directed ⟨a,ha⟩ hc.directedOn).mp hv
    exact le_sSup hM ((hC hM).1 g _ hm)
  · intro hx
    obtain ⟨M,hM,hm⟩ := (Submodule.mem_sSup_of_directed ⟨a,ha⟩ hc.directedOn).mp hx
    exact (hC hM).2 hm

theorem scalar (h : Periodic r) (hx : x ≠ 0)
    (hs : ∀ A : Submodule K V, Stable r A → ∀ y ∈ A, y ≠ 0 → x ∈ A) (g : G) :
    ∃ c : K, ∀ y, r g y = c • y := by
  obtain ⟨n,hn,he⟩ := h g x
  rw [map_pow] at he
  obtain ⟨c,y,hy,hc⟩ := one_eigen hx hn he
  have hcomm (t : G) (z : V) : r g (r t z) = r t (r g z) := by
    rw [← End.mul_apply,← End.mul_apply,← map_mul,← map_mul,mul_comm]
  have h₀ : Stable r ((r g).eigenspace c) := by
    intro t z hz
    rw [End.mem_eigenspace_iff] at hz ⊢
    rw [hcomm,hz,map_smul]
  have hx' := End.mem_eigenspace_iff.mp (hs _ h₀ _ (End.mem_eigenspace_iff.mpr hc) hy)
  let d := r g - c • (1:End K V)
  have h₁ : Stable r (LinearMap.range d) := by
    rintro t _ ⟨z,rfl⟩
    refine ⟨r t z,?_⟩
    change r g (r t z) - c • r t z = r t (r g z - c • z)
    rw [hcomm,map_sub,map_smul]
  refine ⟨c,fun z ↦ sub_eq_zero.mp ?_⟩
  by_contra hh
  obtain ⟨w,hw⟩ := hs _ h₁ _ (LinearMap.mem_range_self d z) hh
  obtain ⟨m,hm,hp⟩ := h g w
  rw [map_pow] at hp
  exact no_block hx hx' hw hm hp

theorem character (h : Periodic r) (hB : Stable r B) (hne : x ∉ B) :
    ∃ (χ : G →* K) (f : Dual K V), f x ≠ 0 ∧ B ≤ LinearMap.ker f ∧
      ∀ g v, f (r g v) = χ g * f v := by
  obtain ⟨M,hM,hmax⟩ := zorn hB hne
  let q := quotient hmax.1.1
  have hq : Periodic q := by
    intro g y
    obtain ⟨v,rfl⟩ := M.mkQ_surjective y
    obtain ⟨n,hn,he⟩ := h g v
    exact ⟨n,hn,congrArg M.mkQ he⟩
  have hx : M.mkQ x ≠ 0 := fun he ↦ hmax.1.2 ((Submodule.Quotient.mk_eq_zero _).mp he)
  have h₀ : ∀ A : Submodule K (V ⧸ M), Stable q A → ∀ y ∈ A, y ≠ 0 → M.mkQ x ∈ A := by
    intro A hA y hy hy' 
    obtain ⟨v,rfl⟩ := M.mkQ_surjective y
    let N := A.comap M.mkQ
    have hN : Stable r N := fun g z hz ↦ hA g (M.mkQ z) hz
    have hle : M ≤ N := by
      intro z hz
      change M.mkQ z ∈ A
      rw [show M.mkQ z = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hz]
      exact A.zero_mem
    by_contra hm
    exact hy' ((Submodule.Quotient.mk_eq_zero _).mpr (hmax.2 ⟨hN,hm⟩ hle (show v ∈ N from hy)))
  choose c hc using scalar hq hx h₀
  have hc' (g) (v) : M.mkQ (r g v) = c g • M.mkQ v := hc g (M.mkQ v)
  let χ : G →* K :=
    { toFun := c
      map_one' := by
        apply smul_left_injective K hx
        change c 1 • M.mkQ x = (1:K) • M.mkQ x
        rw [← hc',map_one,End.one_apply,one_smul]
      map_mul' := by
        intro g t
        apply smul_left_injective K hx
        change c (g*t) • M.mkQ x = (c g * c t) • M.mkQ x
        rw [← hc',map_mul,End.mul_apply,hc',hc',smul_smul] }
  obtain ⟨f,hf,hf'⟩ := Submodule.exists_dual_map_eq_bot_of_nmem hmax.1.2
    (Module.Free.of_divisionRing _ _)
  have hf₀ : M ≤ LinearMap.ker f := by
    intro v hv
    exact (Submodule.mem_bot _).mp (hf' ▸ (show f v ∈ M.map f from ⟨_,hv,rfl⟩) : f v ∈ (⊥:Submodule K K))
  refine ⟨χ,f,hf,hM.trans hf₀,fun g v ↦ ?_⟩
  have h₁ : M.mkQ (r g v - c g • v) = 0 := by rw [map_sub,map_smul,hc',sub_self]
  have h₂ := LinearMap.mem_ker.mp (hf₀ ((Submodule.Quotient.mk_eq_zero _).mp h₁))
  rw [map_sub,map_smul,smul_eq_mul] at h₂
  exact sub_eq_zero.mp h₂

end Spectral
end BUFM.LLC
end

end


-- JrAutoLLCExterior
section



/-! # Irreducibility of the exterior tensor product from scalar endomorphisms -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport.LocalLanglands.Journal.Exterior
open BUFM.Jacquet BUFM.Jacquet.Factors Module
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 350000

variable {F W : Type u} [Field F] [AddCommGroup W] [Module F W]
  {I : Type u} [Fintype I] {G : I → Type u} [∀ i, Group (G i)]
  {R : (∀ i, G i) →* End F W} {P : ∀ i, ProductFactor.Model F (G i)}

theorem nontrivial (T : ProductFactor.Tensor P R) : Nontrivial W := by
  have ex (i) : ∃ f : Dual F (P i).W, f (P i).w ≠ 0 := by
    have hn : (P i).w ∉ (⊥ : Submodule F (P i).W) := (P i).nonzero
    obtain ⟨f,hf,_⟩ := Submodule.exists_dual_map_eq_bot_of_nmem hn
      (Module.Free.of_divisionRing _ _)
    exact ⟨f,hf⟩
  choose f hf using ex
  obtain ⟨q,hq⟩ := T.dual f
  refine ⟨T.pure (fun i ↦ (P i).w),0,fun he ↦ ?_⟩
  have eq := hq (fun i ↦ (P i).w)
  rw [he,map_zero] at eq
  exact Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hf i) eq.symm

theorem finite (T : ProductFactor.Tensor P R) : GeneratedByFinite R := by
  obtain ⟨y,hy,_⟩ := T.orbit
  refine ⟨{y},Set.finite_singleton _,fun U hU hs ↦ ?_⟩
  apply top_unique
  change orbit R y = ⊤ at hy
  rw [← hy]
  exact hU.le (hs (Set.mem_singleton y))

theorem occurrence (T : ProductFactor.Tensor P R)
    {M : Submodule F W} (hm : Stable R M) (hne : M ≠ ⊤)
    (i : I) : (P i).Appears ((quotient hm).comp (projection G i).inl) := by
  have ex : ∃ x, T.pure x ∉ M := by
    by_contra! hn
    apply hne
    apply top_unique
    rw [← T.gen,Submodule.span_le]
    rintro _ ⟨x,rfl⟩
    exact hn x
  obtain ⟨x,hx⟩ := ex
  let f := M.mkQ.comp (T.pure.toLinearMap x i)
  have hf : ∀ g y, f ((P i).r g y) =
      ((quotient hm).comp (projection G i).inl) g (f y) := by
    intro g y
    change M.mkQ (T.pure (Function.update x i ((P i).r g y))) =
      M.mkQ (R (Pi.mulSingle i g) (T.pure (Function.update x i y)))
    rw [T.equiv]
    apply congrArg M.mkQ
    apply congrArg T.pure
    funext j
    by_cases hj : j = i
    · subst j
      simp
    · simp [Function.update_of_ne hj, Pi.mulSingle_eq_of_ne hj]
  have hr : f (x i) ≠ 0 := by
    change M.mkQ (T.pure (Function.update x i (x i))) ≠ 0
    rw [Function.update_eq_self]
    exact fun h ↦ hx ((Submodule.Quotient.mk_eq_zero _).mp h)
  exact ⟨f,ProductFactor.Model.injective_of_nonzero hf hr,hf⟩

/-- Every simple quotient contains copies of all the local factors. The
cyclic tensor orbit embeds back into this quotient by the product-orbit
criterion, so that the original module itself is simple. -/
theorem irreducible (T : ProductFactor.Tensor P R) : Simple R := by
  intro U hU
  by_cases hu : U = ⊤
  · exact Or.inr hu
  obtain ⟨M,_,hm⟩ := (finite T).above hU hu
  let S := quotient hm.1.1
  haveI := proper hm.1.2
  let A : ProductFactor.Factors S (MonoidHom.id _) P :=
    { localPart := projection G
      into := fun i z ↦ ⟨Pi.mulSingle i z,rfl,fun _ hj ↦ Pi.mulSingle_eq_of_ne hj z⟩
      out := fun _ _ ↦ rfl
      simple := quotient_simple hm
      occurs := occurrence T hm.1.1 hm.1.2 }
  let D : Submodule F (W ⧸ M) := ⊤
  have hd : Preserved (S.comp (MonoidHom.id _)) D := fun _ _ _ ↦ Submodule.mem_top
  obtain ⟨f,hfi,hf⟩ := A.embedding T.orbit hd top_ne_bot
  let l := D.subtype.comp f
  have hi : Function.Injective l := D.subtype_injective.comp hfi
  have he (g y) : l (R g y) = S g (l y) := congrArg D.subtype (hf g y)
  have hs : Stable S (U.map l) := by
    rintro g _ ⟨x,hx,rfl⟩
    exact ⟨_,hU g _ hx,he g x⟩
  rcases quotient_simple hm _ hs with h|h
  · left
    apply eq_bot_iff.mpr
    intro x hx
    have hx' : l x ∈ U.map l := ⟨x,hx,rfl⟩
    rw [h,Submodule.mem_bot] at hx'
    exact hi (hx'.trans (map_zero l).symm)
  · right
    apply top_unique
    intro x _
    obtain ⟨y,hy,hxy⟩ := show l x ∈ U.map l by rw [h]; exact Submodule.mem_top
    exact hi hxy ▸ hy

end BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport.LocalLanglands.Journal.Exterior
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport.LocalLanglands.Journal.Exterior.nontrivial
#print axioms BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport.LocalLanglands.Journal.Exterior.irreducible

end


-- SNested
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


open Jacquet Jacquet.Factors Jacquet.Parabolic Jacquet.Parabolic.Iterated
namespace LocalJacquet
open scoped TensorProduct
variable {I : Type u} [Fintype I] {F : Type u} [Field F]
  {V W : I → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module F (W i)]
  {G : I → Type u} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
    [∀ i, IsTopologicalGroup (G i)]
    {P : ∀ i, Subgroup (G i)} {r : ∀ i, P i →* Module.End F (V i)}
  {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {B Q : Subgroup H} {T : Type u} [AddCommGroup T] [Module F T]
    {R : Q →* Module.End F T}
    {ρ : B →* Module.End F (⨂[F] i, rows r i)}
    {X : Type u} [AddCommGroup X] [Module F X] {a : H →* Module.End F X}

theorem nested_member (D : Tower r ρ R)
    (M : Member (Z:=⨂[F] i, rows r i) (a.comp B.subtype) ρ) : Nonempty (Member (a.comp Q.subtype) R) := by
  let A := M.A.comap (a D.change)
  let p := D.regroup.symm.toLinearMap.comp ((sections (rows r) 1).comp (M.p.comp (a D.change)))
  have act {b : B} {q : Q} (he : b.val*D.change = D.change*q.val) (x : X) :
      a D.change (a q.val x) = a b.val (a D.change x) := by
    rw [← End.mul_apply,← End.mul_apply,← map_mul,← map_mul,he]
  refine ⟨A,?_,p,?_,?_,fun _ _ ↦ trivial⟩
  · intro q x hx
    obtain ⟨b,s,hb,hs⟩ := D.same q
    change a D.change (a q.val x) ∈ M.A
    rw [act hb]
    exact M.stable b _ hx
  · intro q x hx
    obtain ⟨b,s,hb,hs⟩ := D.same q
    have he : M.p (a b.val (a D.change x)) = ρ b (M.p (a D.change x)) := M.law b _ hx
    change D.regroup.symm (sections (rows r) 1 (M.p (a D.change (a q.val x)))) = _
    rw [act hb,he,D.linked b q s hb hs]
    rfl
  obtain ⟨x,hx,hn⟩ := M.ne
  obtain ⟨v,hv⟩ : ∃ v, sections (rows r) v (M.p x) ≠ 0 := by
    by_contra! he
    apply hn
    apply sections_injective
    intro v
    rw [he,map_zero]
  let b := D.sectionMap v
  let z := a D.change⁻¹ (a b.val x)
  have hz : a D.change z = a b.val x := by
    unfold z
    rw [← End.mul_apply,← map_mul,mul_inv_cancel,map_one,End.one_apply]
  refine ⟨z,show a D.change z ∈ M.A by rw [hz]; exact M.stable b _ hx,?_⟩
  change D.regroup.symm (sections (rows r) 1 (M.p (a D.change z))) ≠ 0
  have he : M.p (a b.val x) = ρ b (M.p x) := M.law b _ hx
  rw [hz,he,D.read_large,one_mul,D.right]
  exact D.regroup.symm.map_ne_zero_iff.mpr (smul_ne_zero (Units.ne_zero _) hv)

end LocalJacquet
end BUFM.LLC
end

end


-- AASequence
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


namespace Words
variable {I J : Type u} [LinearOrder I] [Fintype I] [LinearOrder J] [Fintype J]
    {A : Type v} {B : Type w}

def enumeration (I : Type u) [LinearOrder I] [Fintype I] : List I :=
  Finset.univ.sort (· ≤ ·)

@[simp] theorem enum_mem (i : I) : i ∈ enumeration I := by simp [enumeration]
@[simp] theorem enum_length (I : Type u) [LinearOrder I] [Fintype I] :
    (enumeration I).length = Fintype.card I := by simp [enumeration]
theorem enum_sorted (I : Type u) [LinearOrder I] [Fintype I] :
    List.Sorted (· < ·) (enumeration I) := Finset.sort_sorted_lt _

def enumIso (I : Type u) [LinearOrder I] [Fintype I] :
    Fin (enumeration I).length ≃o I :=
  StrictMono.orderIsoOfSurjective _ (fun _ _ h ↦ (enum_sorted I).rel_get_of_lt h)
    (fun i ↦ List.mem_iff_get.mp (enum_mem i))

def seq (f : I → A) : List A := (enumeration I).map f

theorem seq_map (g : A → B) (f : I → A) : (seq f).map g = seq (g ∘ f) := List.map_map

@[simp] theorem seq_length (f : I → A) : (seq f).length = Fintype.card I := by simp [seq]

theorem seq_nonempty [Nonempty I] (f : I → A) : seq f ≠ [] :=
  List.ne_nil_of_length_pos (by rw [seq_length]; exact Fintype.card_pos)

theorem seq_mem (f : I → A) (i) : f i ∈ seq f := List.mem_map.mpr ⟨i,enum_mem _,rfl⟩

theorem mem_seq {f : I → A} {a : A} : a ∈ seq f ↔ ∃ i, f i = a := by simp [seq]

theorem seq_decompose {f : I → A} {g : J → A} (h : seq f = seq g) :
    ∃ p : J ≃o I, ∀ j, f (p j) = g j := by
  have he : (enumeration J).length = (enumeration I).length := by
    rw [enum_length,enum_length,← seq_length g,← seq_length f,h]
  let e : Fin (enumeration J).length ≃o Fin (enumeration I).length := Fin.castOrderIso he
  refine ⟨((enumIso J).symm.trans e).trans (enumIso I),fun j ↦ ?_⟩
  obtain ⟨x,rfl⟩ := (enumIso J).surjective j
  simp only [OrderIso.trans_apply,OrderIso.symm_apply_apply]
  have hx : x.val < (seq f).length := by rw [h,seq,List.length_map]; exact x.isLt
  have hh := List.getElem_of_eq h hx
  simp only [seq,List.getElem_map] at hh
  exact hh

theorem seq_order (p : J ≃o I) (f : I → A) :
    seq (fun j ↦ f (p j)) = seq f := by
  have h : (enumeration J).map p = enumeration I := by
    refine List.Sorted.eq_of_mem_iff ?_ (enum_sorted I) (fun x ↦ ?_)
    · exact List.pairwise_map.mpr ((enum_sorted J).imp fun h ↦ p.strictMono h)
    obtain ⟨y,rfl⟩ := p.surjective x
    simp
  unfold seq
  rw [← h,List.map_map]
  rfl

theorem seq_equal {f : I → A} {g : J → A}
    (p : J ≃o I) (h : ∀ j, f (p j) = g j) : seq f = seq g := by
  rw [← seq_order p f,funext h]

end Words
end BUFM.LLC
end

end


-- AASigma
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


namespace Words
variable {I J : Type u} [LinearOrder I] [Fintype I] [LinearOrder J] [Fintype J]
    {A : Type v} {B : Type w}

theorem seq_sigma {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]
    (f : (Σₗ i, D i) → A) :
    seq f = (enumeration I).flatMap fun i ↦ seq fun j : D i ↦ f ⟨i,j⟩ := by
  let a (i : I) (j : D i) : (Σₗ i, D i) := ⟨i,j⟩
  have he : enumeration (Σₗ i, D i) =
      (enumeration I).flatMap (fun i ↦ (enumeration (D i)).map (a i)) := by
    refine List.Sorted.eq_of_mem_iff (enum_sorted _) ?_ ?_
    · apply List.pairwise_flatMap.mpr
      refine ⟨fun i _ ↦ List.pairwise_map.mpr ((enum_sorted (D i)).imp ?_),(enum_sorted I).imp ?_⟩
      · intro j k h
        exact Sigma.Lex.right j k h
      intro i k h x hx y hy
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hy
      exact Sigma.Lex.left _ _ h
    rintro ⟨i,j⟩
    exact ⟨fun _ ↦ List.mem_flatMap.mpr ⟨i,enum_mem _,List.mem_map.mpr
      ⟨j,enum_mem _,rfl⟩⟩,fun _ ↦ enum_mem _⟩
  simp only [seq,he,List.map_flatMap,List.map_map]
  rfl

theorem seq_single [Unique I] (f : I → A) : seq f = [f default] := by
  have h : enumeration I = [default] := by
    refine (enum_sorted I).eq_of_mem_iff (by simp [List.Sorted]) ?_
    intro i
    simp [Subsingleton.elim i default]
  rw [seq,h,List.map_singleton]

theorem seq_rev (f : I → A) :
    seq (fun i : Iᵒᵈ ↦ f (OrderDual.ofDual i)) = (seq f).reverse := by
  have h : (enumeration Iᵒᵈ).map OrderDual.ofDual = (enumeration I).reverse := by
    refine List.Sorted.eq_of_mem_iff (r:=(· > ·)) ?_ ?_ (fun i ↦ ?_)
    · exact List.pairwise_map.mpr (enum_sorted Iᵒᵈ)
    · exact List.pairwise_reverse.mpr (enum_sorted I)
    simp
  unfold seq
  rw [← List.map_reverse,← h,List.map_map]
  rfl

theorem seq_select (P : I → Prop) [DecidablePred P] (f : I → A) :
    seq (fun i : {x // P x} ↦ f i.val) = ((enumeration I).filter (fun i ↦ decide (P i))).map f := by
  have h : (enumeration {x // P x}).map Subtype.val =
      (enumeration I).filter (fun i ↦ decide (P i)) := by
    refine List.Sorted.eq_of_mem_iff (r:=LT.lt) ?_ ?_ (fun i ↦ ?_)
    · exact List.pairwise_map.mpr (enum_sorted _)
    · exact List.Pairwise.filter _ (enum_sorted I)
    simp
  unfold seq
  rw [← h,List.map_map]
  rfl

end Words
end BUFM.LLC
end

end


-- WObj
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

namespace WD
open PositiveBG.DeligneSL.Chains
variable {G : Type u} [Group G] {q : G →* ℂˣ} {m n : ℕ}

/-- Finite dimensional complex representations on arbitrary coordinate spaces. -/
structure Rep (G : Type u) [Group G] where
  E : Type
  [add : AddCommGroup E]
  [mod : Module ℂ E]
  [fin : FiniteDimensional ℂ E]
  r : G →* End ℂ E
attribute [instance] Rep.add Rep.mod Rep.fin

namespace Rep
variable {A B C : Rep G}

abbrev dim (A : Rep G) := finrank ℂ A.E

structure Iso (A B : Rep G) where
  e : A.E ≃ₗ[ℂ] B.E
  law : ∀ g x, e (A.r g x) = B.r g (e x)

def Iso.refl (A : Rep G) : Iso A A :=
  ⟨LinearEquiv.refl _ _,fun _ _ ↦ rfl⟩

def Iso.symm (h : Iso A B) : Iso B A := ⟨h.e.symm,by
  intro g x
  apply h.e.injective
  rw [LinearEquiv.apply_symm_apply,h.law,LinearEquiv.apply_symm_apply]⟩

def Iso.trans (h : Iso A B) (k : Iso B C) : Iso A C := ⟨h.e.trans k.e,by
  intro g x
  simp only [LinearEquiv.trans_apply,h.law,k.law]⟩

def rel (G : Type u) [Group G] : Setoid (Rep G) where
  r A B := Nonempty (Iso A B)
  iseqv := ⟨fun A ↦ ⟨Iso.refl A⟩,fun ⟨h⟩ ↦ ⟨h.symm⟩,fun ⟨h⟩ ⟨k⟩ ↦ ⟨h.trans k⟩⟩

abbrev Code (G : Type u) [Group G] := Quotient (rel G)

def code (A : Rep G) : Code G := Quotient.mk _ A

theorem code_iff : A.code = B.code ↔ Nonempty (Iso A B) := Quotient.eq

def degree : Code G → ℕ :=
  Quotient.lift dim (fun _ _ h ↦ h.some.e.finrank_eq)

@[simp] theorem degree_code (A : Rep G) : degree A.code = A.dim := rfl

def sub {A : Rep G} {S : Submodule ℂ A.E} (h : stable A.r S) : Rep G where
  E := S
  r := {
    toFun g := (A.r g).restrict (h g)
    map_one' := by
      apply LinearMap.ext
      intro x
      exact Subtype.ext (show A.r 1 x.val = x.val by rw [map_one,End.one_apply])
    map_mul' := by
      intro g v
      apply LinearMap.ext
      intro x
      exact Subtype.ext (show A.r (g*v) x.val = A.r g (A.r v x.val) by rw [map_mul,End.mul_apply]) }

def twist (χ : G →* ℂˣ) (A : Rep G) : Rep G where
  E := A.E
  r := {
    toFun g := (χ g).val • A.r g
    map_one' := by simp
    map_mul' := by
      intro g h
      simp only [map_mul,Units.val_mul,smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm] }

def Iso.twist (h : Iso A B) (χ : G →* ℂˣ) : Iso (A.twist χ) (B.twist χ) :=
  ⟨h.e,fun g x ↦ (map_smul h.e _ _).trans (congrArg ((χ g).val • ·) (h.law g x))⟩
end Rep

structure Pair (G : Type u) [Group G] extends Rep G where
  N : End ℂ E

namespace Pair
variable {A B C : Pair G}

structure Iso (A B : Pair G) extends Rep.Iso A.toRep B.toRep where
  mon : ∀ x, e (A.N x) = B.N (e x)

def Iso.refl (A : Pair G) : Iso A A :=
  ⟨Rep.Iso.refl _,fun _ ↦ rfl⟩

def Iso.symm (h : Iso A B) : Iso B A := ⟨h.toIso.symm,by
  intro x
  change h.e.symm (B.N x) = A.N (h.e.symm x)
  apply h.e.injective
  rw [LinearEquiv.apply_symm_apply,h.mon,LinearEquiv.apply_symm_apply]⟩

def Iso.trans (h : Iso A B) (k : Iso B C) : Iso A C :=
  ⟨h.toIso.trans k.toIso,fun x ↦ (congrArg k.e (h.mon x)).trans (k.mon _)⟩

def rel (G : Type u) [Group G] : Setoid (Pair G) where
  r A B := Nonempty (Iso A B)
  iseqv := ⟨fun A ↦ ⟨Iso.refl A⟩,fun ⟨h⟩ ↦ ⟨h.symm⟩,fun ⟨h⟩ ⟨k⟩ ↦ ⟨h.trans k⟩⟩

abbrev Code (G : Type u) [Group G] := Quotient (rel G)
def code (A : Pair G) : Code G := Quotient.mk _ A
theorem code_iff : A.code = B.code ↔ Nonempty (Iso A B) := Quotient.eq

def twist (χ : G →* ℂˣ) (A : Pair G) : Pair G := ⟨A.toRep.twist χ,A.N⟩
def Iso.twist (h : Iso A B) (χ : G →* ℂˣ) : Iso (A.twist χ) (B.twist χ) :=
  ⟨h.toIso.twist χ,h.mon⟩
end Pair

end WD

end BUFM.LLC
end

end


-- WChains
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

namespace WD
open PositiveBG.DeligneSL.Chains
variable {G : Type u} [Group G] {q : G →* ℂˣ} {m n : ℕ}

abbrev Col (A : Fin n → Rep G) := (i : Fin n) → Fin (i.val+1) → (A i).E

def action (q : G →* ℂˣ) (A : Fin n → Rep G) : G →* End ℂ (Col A) where
  toFun g := {
    toFun x i j := (q g).val ^ (2*j.val) • (A i).r g (x i j)
    map_add' := by
      intro x y
      funext i j
      simp only [Pi.add_apply,map_add,smul_add]
    map_smul' := by
      intro c x
      funext i j
      simp only [Pi.smul_apply,map_smul,RingHom.id_apply]
      exact smul_comm .. }
  map_one' := by
    apply LinearMap.ext
    intro x
    funext i j
    simp only [LinearMap.coe_mk,AddHom.coe_mk,map_one,Units.val_one,one_pow,one_smul,End.one_apply]
  map_mul' := by
    intro g h
    apply LinearMap.ext
    intro x
    funext i j
    simp only [LinearMap.coe_mk,AddHom.coe_mk,map_mul,End.mul_apply,map_smul,smul_smul,
      Units.val_mul,mul_pow]

def shift (A : Fin n → Rep G) : End ℂ (Col A) where
  toFun x i := step (x i)
  map_add' x y := by
    funext i j
    cases j using Fin.cases <;> simp
  map_smul' c x := by
    funext i j
    cases j using Fin.cases <;> simp

def strings (q : G →* ℂˣ) (A : Fin n → Rep G) : Pair G :=
  ⟨⟨Col A, action q A⟩,shift A⟩

variable {A B : Fin n → Rep G}

@[simp] theorem shift_apply (x : Col A) (i : Fin n) (j : Fin (i.val+1)) :
    shift A x i j = step (x i) j := rfl

@[simp] theorem action_apply (g : G) (x : Col A) (i : Fin n) (j : Fin (i.val+1)) :
    action q A g x i j = (q g).val ^ (2*j.val) • (A i).r g (x i j) := rfl

theorem action_cov (q : G →* ℂˣ) (A : Fin n → Rep G) : covariance (action q A) (shift A) q := by
  intro g x
  funext i j
  cases j using Fin.cases with
  | zero => simp
  | succ j =>
    simp only [action_apply,shift_apply,Pi.smul_apply,step_succ,Fin.val_succ,Fin.coe_castSucc,
      smul_smul]
    rw [Nat.mul_succ,pow_add,mul_comm]

def zipped (e : ∀ i, Rep.Iso (A i) (B i)) : Col A ≃ₗ[ℂ] Col B :=
  LinearEquiv.piCongrRight fun i ↦ LinearEquiv.piCongrRight fun _ ↦ (e i).e

def same_strings (q : G →* ℂˣ) (e : ∀ i, Rep.Iso (A i) (B i)) :
    Pair.Iso (strings q A) (strings q B) where
  e := zipped e
  law := by
    intro g x
    funext i j
    change (e i).e (action q A g x i j) = action q B g (zipped e x) i j
    rw [action_apply,action_apply,map_smul,(e i).law]
    rfl
  mon := by
    intro x
    funext i j
    change (e i).e (shift A x i j) = shift B (zipped e x) i j
    cases j using Fin.cases <;> simp only [shift_apply,step_zero,step_succ,map_zero]
    rfl

def twisted_strings (χ : G →* ℂˣ) (A : Fin n → Rep G) :
    Pair.Iso ((strings q A).twist χ) (strings q (fun i ↦ (A i).twist χ)) where
  e := LinearEquiv.refl _ _
  law := by
    intro g x
    funext i j
    change (χ g).val • ((q g).val ^ (2*j.val) • (A i).r g (x i j)) =
      (q g).val ^ (2*j.val) • ((χ g).val • (A i).r g (x i j))
    rw [smul_comm]
  mon := fun _ ↦ rfl

def repAt {A : Pair G} {j : ℕ} (P : Primitive A.N A.r j) : Rep G :=
  Rep.sub (A:=A.toRep) P.inv

def seq {A : Pair G} (P : ∀ j, Primitive A.N A.r j) (n : ℕ) (i : Fin n) : Rep G :=
  repAt (A:=A) (P i.val)

def recover_pair {A : Pair G} (P : ∀ j, Primitive A.N A.r j) (hn : A.N ^ n = 0)
    (hc : covariance A.r A.N q) : Pair.Iso (strings q (seq (A:=A) P n)) A where
  e := flatten P hn
  law := by
    intro g x
    change (∑ i : Fin n, ∑ j : Fin (i.val+1), (A.N ^ j.val)
      ((q g).val ^ (2*j.val) • A.r g (x i j).val)) =
      A.r g (∑ i : Fin n, ∑ j : Fin (i.val+1), (A.N ^ j.val) (x i j).val)
    simp only [map_sum,map_smul,hc.iterate]
  mon := flatten_step P hn

end WD

end BUFM.LLC
end

end


-- WFirst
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

namespace WD
open PositiveBG.DeligneSL.Chains
variable {G : Type u} [Group G] {q : G →* ℂˣ} {m n : ℕ}

variable {A B : Fin n → Rep G}

theorem moved (x : Col A) (i : Fin n) (k : ℕ) (j : Fin (i.val+1)) :
    (shift A ^ k) x i j = if h : k ≤ j.val then
      x i ⟨j.val - k,lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ else 0 := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',End.mul_apply,shift_apply]
    cases j using Fin.cases with
    | zero => simp
    | succ j =>
      rw [step_succ,ih]
      simp only [Fin.val_succ,Fin.coe_castSucc,Nat.succ_le_succ_iff,Nat.succ_sub_succ_eq_sub]

theorem shift_nil (A : Fin n → Rep G) : shift A ^ n = 0 := by
  apply LinearMap.ext
  intro x
  funext i j
  rw [moved,dif_neg (show ¬ n ≤ j.val by omega)]
  rfl

theorem first_killed {x : Col A} {k : ℕ} (hx : (shift A ^ k) x = 0)
    {i : Fin n} (hi : k ≤ i.val) : x i 0 = 0 := by
  have h := congrArg (fun a : Col A ↦ a i ⟨k,by omega⟩) hx
  simpa [moved] using h

def push (A : Fin n → Rep G) (i : Fin n) : (A i).E →ₗ[ℂ] Col A :=
  (LinearMap.single ℂ (fun j : Fin n ↦ Fin (j.val+1) → (A j).E) i).comp
    (LinearMap.single ℂ (fun _ : Fin (i.val+1) ↦ (A i).E) 0)

@[simp] theorem push_head (i : Fin n) (x : (A i).E) : push A i x i 0 = x := by
  simp [push]

theorem push_off {i j : Fin n} (h : j ≠ i) (x : (A i).E) :
    push A i x j = 0 := by simp [push,Pi.single_eq_of_ne h]

theorem push_power (i : Fin n) (x : (A i).E) : (shift A ^ (i.val+1)) (push A i x) = 0 := by
  funext j k
  rw [moved]
  by_cases h : j = i
  · subst j
    rw [dif_neg (show ¬ i.val+1 ≤ k.val by omega)]
    rfl
  split
  · rw [push_off h]
    rfl
  rfl

theorem push_action (i : Fin n) (x : (A i).E) (g : G) :
    push A i ((A i).r g x) = action q A g (push A i x) := by
  funext j k
  rw [action_apply]
  by_cases h : j = i
  · subst j
    by_cases h : k = 0
    · simp [h]
    simp [push,Pi.single_eq_of_ne h]
  rw [push_off h,push_off h]
  simp

def tailCol (x : Col A) : Col A :=
  fun i j ↦ if h : j.val < i.val then x i ⟨j.val+1,by omega⟩ else 0

theorem shift_tail (x : Col A) (i : Fin n) (j : Fin (i.val+1)) (hj : j ≠ 0) :
    shift A (tailCol x) i j = x i j := by
  cases j using Fin.cases with
  | zero => exact (hj rfl).elim
  | succ j =>
    rw [shift_apply,step_succ,tailCol,dif_pos (show j.castSucc.val < i.val from j.isLt)]
    rfl

theorem remove_first {x : Col A} (i : Fin n) (h : (shift A ^ (i.val+1)) x = 0)
    (hx : x i 0 = 0) :
    (shift A ^ i.val) (x - shift A (tailCol x)) = 0 := by
  funext j k
  rw [moved]
  split
  · rename_i hk
    let a : Fin (j.val+1) := ⟨k.val - i.val,by omega⟩
    change x j a - shift A (tailCol x) j a = 0
    apply sub_eq_zero.mpr
    by_cases ha : a = 0
    · rw [ha,shift_apply,step_zero]
      by_cases hj : i = j
      · subst j
        exact hx
      exact first_killed h (i:=j) (by omega)
    exact (shift_tail x j a ha).symm
  rfl

end WD

end BUFM.LLC
end

end


-- WInverse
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

namespace WD
open PositiveBG.DeligneSL.Chains
variable {G : Type u} [Group G] {q : G →* ℂˣ} {m n : ℕ}

variable {A B : Fin n → Rep G} (e : Pair.Iso (strings q A) (strings q B))

theorem move_power (k : ℕ) (x : Col A) :
    e.e ((shift A ^ k) x) = (shift B ^ k) (e.e x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',pow_succ',End.mul_apply,End.mul_apply,← ih]
    exact e.mon _

theorem move_first {x : Col A} (i : Fin n) (h : (shift A ^ (i.val+1)) x = 0)
    (hx : x i 0 = 0) : e.e x i 0 = 0 := by
  let z := tailCol x
  have hz : (shift B ^ i.val) (e.e (x-shift A z)) = 0 := by
    rw [← move_power,remove_first i h hx,map_zero]
  have he := first_killed hz (i:=i) le_rfl
  rw [map_sub,show e.e (shift A z) = shift B (e.e z) from e.mon z] at he
  change e.e x i 0 - shift B (e.e z) i 0 = 0 at he
  simpa only [shift_apply,step_zero,sub_zero] using he

theorem move_first_eq (x : Col A) (i : Fin n) (h : (shift A ^ (i.val+1)) x = 0) :
    e.e (push A i (x i 0)) i 0 = e.e x i 0 := by
  have h' : (shift A ^ (i.val+1)) (push A i (x i 0) - x) = 0 := by
    rw [map_sub,push_power,h,sub_self]
  have he := move_first e i h' (by simp)
  rw [map_sub] at he
  exact sub_eq_zero.mp he

def onHead (i : Fin n) : (A i).E →ₗ[ℂ] (B i).E where
  toFun x := e.e (push A i x) i 0
  map_add' x y := by rw [map_add,map_add];rfl
  map_smul' c x := by rw [map_smul,map_smul];rfl

theorem head_invert (i : Fin n) (x : (A i).E) :
    onHead e.symm i (onHead e i x) = x := by
  have h : (shift B ^ (i.val+1)) (e.e (push A i x)) = 0 := by
    rw [← move_power,push_power,map_zero]
  exact (move_first_eq e.symm _ i h).trans (by
    change e.e.symm (e.e (push A i x)) i 0 = x
    rw [LinearEquiv.symm_apply_apply,push_head])

def equiv_heads (i : Fin n) : Rep.Iso (A i) (B i) where
  e := { onHead e i with
    invFun := onHead e.symm i
    left_inv := head_invert e i
    right_inv := head_invert e.symm i }
  law := by
    intro g x
    change e.e (push A i ((A i).r g x)) i 0 = (B i).r g (e.e (push A i x) i 0)
    rw [push_action (q:=q),show e.e (action q A g (push A i x)) =
      action q B g (e.e (push A i x)) from e.law g _,action_apply]
    simp

theorem strings_exact (q : G →* ℂˣ) :
    (strings q A).code = (strings q B).code ↔ ∀ i, (A i).code = (B i).code := by
  constructor
  · intro h i
    exact Rep.code_iff.mpr ⟨equiv_heads (Pair.code_iff.mp h).some i⟩
  exact fun h ↦ Pair.code_iff.mpr ⟨same_strings q (fun i ↦ (Rep.code_iff.mp (h i)).some)⟩

theorem primitive_exact {A B : Pair G} (P : ∀ j, Primitive A.N A.r j)
    (Q : ∀ j, Primitive B.N B.r j) (ha : A.N ^ n = 0) (hb : B.N ^ n = 0)
    (ha' : covariance A.r A.N q) (hb' : covariance B.r B.N q) :
    A.code = B.code ↔ ∀ i : Fin n, (repAt (A:=A) (P i.val)).code =
      (repAt (A:=B) (Q i.val)).code := by
  have ea := Pair.code_iff.mpr ⟨recover_pair (A:=A) P ha ha'⟩
  have eb := Pair.code_iff.mpr ⟨recover_pair (A:=B) Q hb hb'⟩
  rw [← ea,← eb]
  exact strings_exact q

end WD

end BUFM.LLC
end

end


-- WGood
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

namespace WD
open PositiveBG.DeligneSL.Chains
variable {G : Type u} [Group G] {q : G →* ℂˣ} {m n : ℕ}

def overPi {V : Fin n → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (T : ∀ i, End ℂ (V i)) : End ℂ (∀ i, V i) :=
  LinearMap.pi fun i ↦ (T i).comp (LinearMap.proj i)

theorem split_pi {V : Fin n → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (T : ∀ i, End ℂ (V i)) (h : ∀ i, (T i).IsSemisimple) : (overPi T).IsSemisimple := by
  induction n with
  | zero =>
    rw [Subsingleton.elim (overPi T) 0]
    exact Module.End.isSemisimple_zero
  | succ n ih =>
    let e : ((i : Fin (n+1)) → V i) ≃ₗ[ℂ] V 0 × ((i : Fin n) → V i.succ) :=
      { (Fin.consEquiv V).symm with
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have h' := ih (V:=fun i ↦ V i.succ) (fun i ↦ T i.succ) (fun i ↦ h i.succ)
    exact (e.isSemisimple_iff _ _ (LinearMap.ext fun _ ↦ rfl)).mpr
      (LinearOperators.product (h 0) h')

open Filter Topology
variable {I : Type u} [Group I] [TopologicalSpace I] {i : I →* G} {f : G}

structure Good (i : I →* G) (f : G) (A : Rep G) : Prop where
  lc : IsLocallyConstant (fun x ↦ A.r (i x))
  ss : (A.r f).IsSemisimple

namespace Good
variable {A B : Rep G}

theorem iso (h : Good i f A) (e : Rep.Iso A B) : Good i f B := by
  refine ⟨?_,(e.e.isSemisimple_iff _ _ (LinearMap.ext (e.law f))).mp h.ss⟩
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp h.lc x] with y hy
  apply LinearMap.ext
  intro v
  obtain ⟨v,rfl⟩ := e.e.surjective v
  change A.r (i y) = A.r (i x) at hy
  rw [← e.law,← e.law,hy]

theorem sub (h : Good i f A) {S : Submodule ℂ A.E} (hs : stable A.r S) :
    Good i f (Rep.sub (A:=A) hs) := by
  refine ⟨?_,h.ss.restrict (p:=S) (hs f)⟩
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp h.lc x] with y hy
  apply LinearMap.ext
  intro v
  exact Subtype.ext (congrArg (fun u : End ℂ A.E ↦ u v.val) hy)

theorem twist (h : Good i f A) {χ : G →* ℂˣ} (hc : IsLocallyConstant (fun x ↦ χ (i x))) :
    Good i f (A.twist χ) := by
  refine ⟨?_,Module.End.IsSemisimple_smul _ h.ss⟩
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp h.lc x,
    (IsLocallyConstant.iff_eventually_eq _).mp hc x] with y hy he
  exact congrArg₂ (fun a : ℂˣ ↦ (a.val • · : End ℂ A.E → End ℂ A.E)) he hy

theorem chains {A : Fin n → Rep G} (h : ∀ j, Good i f (A j)) (hq : ∀ x, q (i x) = 1) :
    Good i f (strings q A).toRep := by
  constructor
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have he : ∀ᶠ y in 𝓝 x, ∀ j, (A j).r (i y) = (A j).r (i x) :=
      eventually_all.mpr fun j ↦ (IsLocallyConstant.iff_eventually_eq _).mp (h j).lc x
    filter_upwards [he] with y hy
    change action q A (i y) = action q A (i x)
    apply LinearMap.ext
    intro v
    funext j k
    rw [action_apply,action_apply,hy,hq,hq]
  exact split_pi (V:=fun j ↦ Fin (j.val+1) → (A j).E)
    (fun j ↦ overPi (V:=fun _ : Fin (j.val+1) ↦ (A j).E)
      (fun k ↦ (q f).val ^ (2*k.val) • (A j).r f))
    (fun j ↦ split_pi _ (fun _ ↦ Module.End.IsSemisimple_smul _ (h j).ss))
end Good

end WD

end BUFM.LLC
end

end


-- WPlus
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

namespace WD
open PositiveBG.DeligneSL.Chains
variable {G : Type u} [Group G] {q : G →* ℂˣ} {m n : ℕ}
namespace Rep
variable {A B C : Rep G}

def zeroRep (G : Type u) [Group G] : Rep G where
  E := Fin 0 → ℂ
  r := 1

instance : Subsingleton (zeroRep G).E := by
  change Subsingleton (Fin 0 → ℂ)
  infer_instance

def plus (A B : Rep G) : Rep G where
  E := A.E × B.E
  r := {
    toFun g := LinearMap.prodMap (A.r g) (B.r g)
    map_one' := by
      apply LinearMap.ext
      intro x
      rw [map_one,map_one]
      rfl
    map_mul' := by
      intro g h
      apply LinearMap.ext
      intro x
      rw [map_mul,map_mul]
      rfl }

def Iso.plus {A B C D : Rep G} (h : A.Iso B) (k : C.Iso D) : Iso (A.plus C) (B.plus D) :=
  ⟨h.e.prodCongr k.e,fun g x ↦ Prod.ext (h.law g x.1) (k.law g x.2)⟩

def plus_zero (A : Rep G) : Iso (A.plus (zeroRep G)) A where
  e := {
    toFun x := x.1
    invFun x := (x,0)
    left_inv x := Prod.ext rfl (Subsingleton.elim _ _)
    right_inv _ := rfl
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  law := fun _ _ ↦ rfl

def plus_comm (A B : Rep G) : Iso (A.plus B) (B.plus A) :=
  ⟨LinearEquiv.prodComm ℂ _ _,fun _ _ ↦ rfl⟩

def plus_assoc (A B C : Rep G) : Iso ((A.plus B).plus C) (A.plus (B.plus C)) :=
  ⟨LinearEquiv.prodAssoc ℂ _ _ _,fun _ _ ↦ rfl⟩

instance : Zero (Code G) := ⟨(zeroRep G).code⟩
instance : Add (Code G) where
  add := Quotient.lift₂ (fun A B : Rep G ↦ (A.plus B).code)
    fun _ _ _ _ h k ↦ code_iff.mpr ⟨h.some.plus k.some⟩

theorem code_plus (A B : Rep G) : (A.plus B).code = A.code+B.code := rfl

instance : AddCommMonoid (Code G) where
  add_zero a := Quotient.inductionOn a (fun A ↦ code_iff.mpr ⟨plus_zero A⟩)
  zero_add a := Quotient.inductionOn a (fun A ↦
    code_iff.mpr ⟨(plus_comm _ _).trans (plus_zero A)⟩)
  add_comm a b := Quotient.inductionOn₂ a b (fun A B ↦ code_iff.mpr ⟨plus_comm A B⟩)
  add_assoc a b c := Quotient.inductionOn₃ a b c
    (fun A B C ↦ code_iff.mpr ⟨plus_assoc A B C⟩)
  nsmul := nsmulRec

@[simp] theorem degree_zero : degree (0 : Code G) = 0 := by
  change finrank ℂ (Fin 0 → ℂ) = 0
  simp

@[simp] theorem degree_add (a b : Code G) : degree (a+b) = degree a + degree b := by
  induction a using Quotient.inductionOn with
  | _ A =>
  induction b using Quotient.inductionOn with
  | _ B =>
  exact Module.finrank_prod

def rank : Code G →+ ℕ := ⟨⟨degree,degree_zero⟩,degree_add⟩

theorem zero_dim (h : A.dim = 0) : A.code = 0 := by
  haveI : Subsingleton A.E := Module.finrank_zero_iff.mp h
  let f := LinearEquiv.ofFinrankEq (R:=ℂ) A.E (zeroRep G).E (h.trans degree_zero.symm)
  exact (show A.code = (zeroRep G).code from code_iff.mpr ⟨⟨f,fun _ _ ↦ Subsingleton.elim _ _⟩⟩)

def compl_iso {U V : Submodule ℂ A.E} (hu : stable A.r U) (hv : stable A.r V) (h : IsCompl U V) :
    Iso ((sub (A:=A) hu).plus (sub (A:=A) hv)) A :=
  ⟨Submodule.prodEquivOfIsCompl U V h, fun g x ↦ (map_add (A.r g) x.1.val x.2.val).symm⟩

theorem compl_code {U V : Submodule ℂ A.E} (hu : stable A.r U) (hv : stable A.r V)
    (h : IsCompl U V) : (sub (A:=A) hu).code + (sub (A:=A) hv).code = A.code :=
  code_iff.mpr ⟨compl_iso (A:=A) hu hv h⟩

variable {I : Type u} [Group I] [TopologicalSpace I] {i : I →* G} {f : G}

theorem plus_good (ha : Good i f A) (hb : Good i f B) : Good i f (A.plus B) := by
  refine ⟨?_,LinearOperators.product ha.ss hb.ss⟩
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp ha.lc x,
    (IsLocallyConstant.iff_eventually_eq _).mp hb.lc x] with y hy he
  exact congrArg₂ LinearMap.prodMap hy he

theorem zero_good : Good i f (zeroRep G) :=
  ⟨IsLocallyConstant.of_constant _ (fun _ _ ↦ rfl),by
    rw [Subsingleton.elim ((zeroRep G).r f) 0]
    exact Module.End.isSemisimple_zero⟩

end Rep

end WD

end BUFM.LLC
end

end
