import CoreBatch10131
import CoreBatch10466
import CoreBatch10155
import CoreBatch00447
import CoreBatch10143
import CoreBatch10079
import CoreBatch10467
import CoreBatch10088
import TTransport
import TChart
import Mathlib.Analysis.SpecialFunctions.Log.Basic


-- PAdmissible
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

variable [TopologicalSpace G] [IsTopologicalGroup G]
  {U : Subgroup G}

theorem graded_finite (hr : LocallyFixed r) (h : Graded r)
    (hs : ∀ (Y : Type u) (_ : AddCommGroup Y) (_ : Module K Y) (p : G →* End K Y),
      Nontrivial Y → LocallyFixed p → Factors.Simple p → FiniteDimensional K (FixSpace (p.comp U.subtype))) :
    FiniteDimensional K (FixSpace (r.comp U.subtype)) := by
  obtain ⟨m,hm⟩ := h
  let X := FixSpace (r.comp U.subtype)
  have hh : ∀ n : ℕ, ∀ C : Submodule K V, Preserved r C → m C ≤ n →
      FiniteDimensional K (↥(C ⊓ X)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro C hC hn
      by_cases he : C = ⊥
      · rw [he,bot_inf_eq]
        infer_instance
      obtain ⟨A,hA,hAC⟩ := previous m hm hC he
      haveI h₁ := ih (m A) ((hm _ _ hA hC hAC.1).trans_le hn) A hA le_rfl
      have hM := hAC.maximal hA hC
      let M := A.comap C.subtype
      let p := quotient hM.1.1
      let Y := FixSpace (p.comp U.subtype)
      haveI hy : FiniteDimensional K Y := hs _ _ _ p (proper hM.1.2)
        (smooth_layer hr hC M hM.1.1) (quotient_simple hM)
      let D := C ⊓ X
      let E := A ⊓ X
      let l := Submodule.inclusion (show D ≤ C from inf_le_left)
      let j := Submodule.inclusion (show E ≤ D from inf_le_inf_right _ hAC.1.le)
      have hu (v : D) : M.mkQ (l v) ∈ Y := by
        intro g
        exact congrArg M.mkQ (show hC.subaction g.val (l v) = l v from Subtype.ext (v.prop.2 g))
      let f := (M.mkQ.comp l).codRestrict Y hu
      obtain ⟨q,hq⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (Submodule.inclusion_injective _))
      apply FiniteDimensional.of_injective (f.prod q)
      apply LinearMap.ker_eq_bot.mp
      apply bot_unique
      intro x hx
      have ha : x.val ∈ A :=
        (Submodule.Quotient.mk_eq_zero M (x:=l x)).mp (show M.mkQ (l x) = 0 from
          congrArg Subtype.val (congrArg Prod.fst (LinearMap.mem_ker.mp hx)))
      let y : E := ⟨x.val,ha,x.prop.2⟩
      have hq' : y = 0 := (show q (j y) = y from LinearMap.congr_fun hq y).symm.trans
        (congrArg Prod.snd (LinearMap.mem_ker.mp hx))
      exact (Submodule.mem_bot _).mpr (Subtype.ext (congrArg (fun z : E ↦ z.val) hq'))
  have hl := hh (m ⊤) ⊤ (fun _ _ _ ↦ trivial) le_rfl
  rw [top_inf_eq] at hl
  exact hl

end Layers

end BUFM.LLC
end

end


-- PStrict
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


open Jacquet Jacquet.Parabolic Jacquet.Factors Filter Topology
namespace Pairings
variable {K G V W Z I : Type u} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
    {B C : Subgroup G}
    {r : G →* End K V} {s : G →* End K W}
    {θ : G ≃* G}

variable (D : Perfect θ r s) {A C : Submodule K W}

variable [TopologicalSpace G] [IsTopologicalGroup G] [CharZero K]
    (hθ : Continuous θ.symm) (hr : LocallyFixed r) (hs : LocallyFixed s)

include hθ hr hs in
theorem perpendicular (hA : Preserved s A) {H : Subgroup G}
    (hH : IsCompact (H : Set G)) (hf : FiniteDimensional K (FixSpace (s.comp H.subtype)))
    {w : W} (hw : w ∈ FixSpace (s.comp H.subtype)) (hn : w ∉ A) :
    ∃ v ∈ ann D A, D.f v w ≠ 0 := by
  let X := FixSpace (s.comp H.subtype)
  let U := A.comap X.subtype
  have hn' : (⟨w,hw⟩ : X) ∉ U := hn
  obtain ⟨f,hf₁,hf₂⟩ := Submodule.exists_dual_map_eq_bot_of_nmem hn' (Module.Free.of_divisionRing _ _)
  obtain ⟨v,hv⟩ := test_surj D X f
  let q := (r.comp θ.symm.toMonoidHom).comp H.subtype
  have hq : Smooth q := (hr.pull θ.symm.toMonoidHom hθ).compact _ hH
  obtain ⟨v',hv',hd⟩ := average_mod hq v
  have he (y : X) : D.f v' y.val = f y := by
    have h (j : H) (z : V) : D.f.flip y.val (q j z) = D.f.flip y.val z := by
      change D.f (r (θ.symm j.val) z) y.val = D.f z y.val
      rw [shift,MulEquiv.apply_symm_apply,show s j.val⁻¹ y.val = y.val from y.prop j⁻¹]
    have hz : D.f (v-v') y.val = 0 := differences_zero (D.f.flip y.val) h hd
    rw [map_sub,LinearMap.sub_apply,sub_eq_zero,hv y] at hz
    exact hz.symm
  refine ⟨v',?_,by simpa only [he ⟨w,hw⟩] using hf₁⟩
  intro z hz
  have hu : LocallyFixed hA.subaction := by
    intro y
    filter_upwards [hs y.val] with g hg using Subtype.ext hg
  obtain ⟨a,ha,hd'⟩ := average_mod (hu.compact H hH) ⟨z,hz⟩
  let b : X := ⟨a.val,fun j ↦ congrArg Subtype.val (ha j)⟩
  have hm : f b = 0 := by
    have hh : f b ∈ U.map f := ⟨b,a.prop,rfl⟩
    rwa [hf₂,Submodule.mem_bot] at hh
  let e := (D.f v').comp A.subtype
  have hh (j : H) (y : A) : e ((hA.subaction.comp H.subtype) j y) = e y := by
    have hh := D.law (θ.symm j.val) v' y.val
    rw [MulEquiv.apply_symm_apply,show r (θ.symm j.val) v' = v' from hv' j] at hh
    exact hh
  have hz' := differences_zero e hh hd'
  rw [map_sub,sub_eq_zero] at hz'
  exact hz'.trans ((he b).trans hm)

include hθ hr hs in
theorem strict_ann [T2Space G] {L : Subgroup G} (hL : Mackey.Chunk ⊤ L)
    (hf : ∀ U : Subgroup G, IsOpen (U : Set G) → FiniteDimensional K (FixSpace (s.comp U.subtype)))
    (hA : Preserved s A) (h : A < C) : ann D C < ann D A := by
  refine ⟨ann_anti D h.le,?_⟩
  intro hh
  obtain ⟨w,hw,hn⟩ := SetLike.exists_of_lt h
  obtain ⟨J,hJ⟩ := hs.open_fix w
  let H := L ⊓ J.toSubgroup
  have ho : IsOpen (H : Set G) := (Mackey.Patches.global_open hL).inter J.isOpen
  have hc : IsCompact (H : Set G) := hL.compact.inter_right J.isClosed
  have hw' : w ∈ FixSpace (s.comp H.subtype) := fun j ↦ hJ _ j.prop.2
  obtain ⟨v,hv,he⟩ := perpendicular D hθ hr hs hA hc (hf _ ho) hw' hn
  exact he (hh hv w hw)

end Pairings

end BUFM.LLC
end

end


-- PSeries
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


open Jacquet Jacquet.Parabolic Jacquet.Factors Filter Topology
namespace Pairings
variable {K G V W Z I : Type u} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
    {B C : Subgroup G}
    {r : G →* End K V} {s : G →* End K W}
    {θ : G ≃* G}

variable (D : Perfect θ r s) {A C : Submodule K W}

variable {t : G →* End K Z} {n : ℕ}

def Stage (s : G →* End K W) (A C : Submodule K W) (t : G →* End K Z) : Prop :=
  ∃ p : W →ₗ[K] Z, (∀ z, ∃ c ∈ C, p c = z) ∧ (∀ c ∈ C, p c = 0 ↔ c ∈ A) ∧
    ∀ g c, c ∈ C → p (s g c) = t g (p c)

theorem stage_of_quotient (hC : Preserved s C) (p : C →ₗ[K] Z) (hp : Function.Surjective p)
    (hz : ∀ c : C, p c = 0 ↔ c.val ∈ A)
    (he : ∀ g c, p (hC.subaction g c) = t g (p c)) :
    Stage s A C t := by
  obtain ⟨f,hf⟩ := p.exists_extend
  have h (x : C) : f x.val = p x := LinearMap.congr_fun hf x
  refine ⟨f,?_,fun c hc ↦ (h ⟨c,hc⟩) ▸ hz ⟨c,hc⟩,?_⟩
  · intro z
    obtain ⟨c,rfl⟩ := hp z
    exact ⟨c.val,c.prop,h c⟩
  intro g c hc
  exact (h (hC.subaction g ⟨c,hc⟩)).trans ((he g ⟨c,hc⟩).trans
    (congrArg (t g) (h ⟨c,hc⟩).symm))

theorem stage_iff_layer (S : StableSeries s n) (i : Fin n) :
    Stage s (S.step i.castSucc) (S.step i.succ) t ↔ S.layer i t := by
  constructor
  · rintro ⟨p,hp,hz,he⟩
    let f := p.comp (S.step i.succ).subtype
    have hf : Function.Surjective f := by
      intro z
      obtain ⟨c,hc,h⟩ := hp z
      exact ⟨⟨c,hc⟩,h⟩
    have hm : S.lower i = LinearMap.ker f :=
      Submodule.ext fun x ↦ (hz x.val x.prop).symm
    let e := (Submodule.quotEquivOfEq _ _ hm).trans (f.quotKerEquivOfSurjective hf)
    have hh (x : S.step i.succ) : e ((S.lower i).mkQ x) = f x := by
      unfold e
      rw [Submodule.mkQ_apply,LinearEquiv.trans_apply,
        Submodule.quotEquivOfEq_mk]
      rfl
    exact ⟨e,fun g x ↦ by rw [hh,hh]; exact he g _ x.prop⟩
  rintro ⟨e,he⟩
  refine stage_of_quotient (S.stable _) (e.toLinearMap.comp (S.lower i).mkQ)
    (e.surjective.comp (S.lower i).mkQ_surjective) ?_ he
  intro x
  exact e.map_eq_zero_iff.trans (Submodule.Quotient.mk_eq_zero _)

def reversed (S : StableSeries s n) : StableSeries r n where
  step i := ann D (S.step i.rev)
  stable i := ann_stable D (S.stable _)
  increasing := fun _ _ h ↦ ann_anti D (S.increasing (Fin.rev_anti h))
  initial := by rw [Fin.rev_zero,S.final,ann_top]
  final := by rw [Fin.rev_last,S.initial,ann_bot]

theorem reversed_layer (S : StableSeries s n) (i : Fin n)
    (h : Stage r (ann D (S.step i.succ)) (ann D (S.step i.castSucc)) t) :
    (reversed D S).layer i.rev t := by
  apply (stage_iff_layer _ _).mp
  simpa only [reversed,Fin.rev_succ,Fin.rev_castSucc,Fin.rev_rev] using h

end Pairings

end BUFM.LLC
end

end


-- PDescent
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


open Jacquet Jacquet.Parabolic Jacquet.Factors Filter Topology
namespace Pairings
variable {K G V W Z I : Type u} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
    {B C : Subgroup G}
    {r : G →* End K V} {s : G →* End K W}
    {θ : G ≃* G}

variable (D : Perfect θ r s) {A C : Submodule K W}

variable {t : G →* End K Z} {n : ℕ}

theorem restrict_dual (hA : Preserved s A) (hC : Preserved s C) (hp : Stage s A C t) :
    ∃ B : ann D A →ₗ[K] Z →ₗ[K] K,
      (∀ x, B x = 0 ↔ x.val ∈ ann D C) ∧
      ∀ g x z, B ((ann_stable D hA).subaction g x) (t (θ g) z) = B x z := by
  obtain ⟨p,hs,hk,he⟩ := hp
  have hq : Function.Surjective (p.comp C.subtype) := by
    intro z
    obtain ⟨y,hy,hh⟩ := hs z
    exact ⟨⟨y,hy⟩,hh⟩
  obtain ⟨q,hq⟩ := (p.comp C.subtype).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hq)
  let f := C.subtype.comp q
  have hm (z : Z) : p (f z) = z := LinearMap.congr_fun hq z
  let B : ann D A →ₗ[K] Z →ₗ[K] K :=
    ((LinearMap.llcomp K _ _ _).flip f).comp (D.f.comp (ann D A).subtype)
  have hB (x : ann D A) (w : W) (hw : w ∈ C) : B x (p w) = D.f x.val w := by
    have h : f (p w)-w ∈ A := (hk (f (p w)-w) (C.sub_mem (q (p w)).prop hw)).mp (by rw [map_sub,hm,sub_self])
    exact sub_eq_zero.mp ((map_sub (D.f x.val) _ _).symm.trans (x.prop _ h))
  refine ⟨B,fun x ↦ ⟨?_,?_⟩,?_⟩
  · intro h w hw
    rw [← hB _ _ hw,h,LinearMap.zero_apply]
  · intro h
    exact LinearMap.ext (fun z ↦ h _ (q z).prop)
  intro g x z
  obtain ⟨w,hw,rfl⟩ := hs z
  rw [← he _ _ hw,hB _ _ (hC _ _ hw),hB _ _ hw]
  exact D.law g x.val w

variable [TopologicalSpace G] [IsTopologicalGroup G]

def SmoothTranspose (θ : G ≃* G) (t : G →* End K Z) : Prop :=
  ∀ {X : Type u} [AddCommGroup X] [Module K X] {q : G →* End K X},
    LocallyFixed q → ∀ B : X →ₗ[K] Z →ₗ[K] K,
      (∀ g x z, B (q g x) (t (θ g) z) = B x z) →
      ∃ p : X →ₗ[K] Z, (∀ x, p x = 0 ↔ B x = 0) ∧ ∀ g x, p (q g x) = t g (p x)

theorem reverse_stage (hA : Preserved s A) (hC : Preserved s C) (hp : Stage s A C t)
    (h : ann D C < ann D A) (hr : LocallyFixed r)
    (ht : Factors.Simple t) (hθ : SmoothTranspose θ t) :
    Stage r (ann D C) (ann D A) t := by
  obtain ⟨B,hk,hB⟩ := restrict_dual D hA hC hp
  let i := ann_stable D hA
  have hi : LocallyFixed i.subaction := by
    intro x
    filter_upwards [hr x.val] with g hg using Subtype.ext hg
  obtain ⟨p,hp,he⟩ := hθ hi B hB
  have hz (x) := (hp x).trans (hk x)
  refine stage_of_quotient i p ?_ hz he
  have hl : Preserved t (LinearMap.range p) := by
    rintro g _ ⟨x,rfl⟩
    exact ⟨_,he g x⟩
  rcases ht _ hl with hh | hh
  · obtain ⟨x,hx,hn⟩ := SetLike.exists_of_lt h
    have hx' := LinearMap.mem_range_self p ⟨x,hx⟩
    rw [hh,Submodule.mem_bot] at hx'
    exact (hn ((hz _).mp hx')).elim
  exact LinearMap.range_eq_top.mp hh

end Pairings

end BUFM.LLC
end

end


-- ZTranspose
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

open Jacquet.Parabolic Filter Topology Pairings
variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CharZero K] 
   {θ : G ≃* G} {L : Subgroup G}

theorem represent (D : Perfect θ t t)
    (hc : Continuous θ.symm) (hL : Mackey.Chunk ⊤ L)
    (ht : LocallyFixed t)
    (hf : ∀ U : Subgroup G, IsOpen (U : Set G) → FiniteDimensional K (FixSpace (t.comp U.subtype)))
    (f : Z →ₗ[K] K) (h : ∀ᶠ g in 𝓝 (1:G), ∀ z, f (t g z) = f z) :
    ∃ v, D.f v = f := by
  let J : Subgroup G := {
    carrier := {g | ∀ z, f (t g z) = f z}
    one_mem' := fun z ↦ by rw [map_one,End.one_apply]
    mul_mem' := fun {g h} hg hh z ↦ by rw [map_mul,End.mul_apply,hg,hh]
    inv_mem' := fun {g} hg z ↦ by
      simpa only [← End.mul_apply,← map_mul,mul_inv_cancel,map_one,End.one_apply]
        using (hg (t g⁻¹ z)).symm }
  have hJ := J.isOpen_of_mem_nhds h
  let H := L ⊓ J
  have ho : IsOpen (H : Set G) := (Mackey.Patches.global_open hL).inter hJ
  have hH : IsCompact (H : Set G) := hL.compact.inter_right (J.isClosed_of_isOpen hJ)
  let X := FixSpace (t.comp H.subtype)
  haveI : FiniteDimensional K X := hf _ ho
  obtain ⟨v,hv⟩ := test_surj D X (f.comp X.subtype)
  let q := (t.comp θ.symm.toMonoidHom).comp H.subtype
  have hq : Smooth q := (ht.pull θ.symm.toMonoidHom hc).compact _ hH
  obtain ⟨v',hv',hd⟩ := average_mod hq v
  have he (y : X) : D.f v' y.val = f y.val := by
    have hh (j : H) (z : Z) : D.f.flip y.val (q j z) = D.f.flip y.val z := by
      change D.f (t (θ.symm j.val) z) y.val = D.f z y.val
      rw [Pairings.shift,MulEquiv.apply_symm_apply,show t j.val⁻¹ y.val = y.val from y.prop j⁻¹]
    have hz : D.f (v-v') y.val = 0 := differences_zero (D.f.flip y.val) hh hd
    rw [map_sub,LinearMap.sub_apply,sub_eq_zero,hv y] at hz
    exact hz.symm
  refine ⟨v',LinearMap.ext fun z ↦ ?_⟩
  obtain ⟨a,ha,hd'⟩ := average_mod (ht.compact H hH) z
  have hh (j : H) (y : Z) : D.f v' ((t.comp H.subtype) j y) = D.f v' y := by
    have hz := D.law (θ.symm j.val) v' y
    rw [MulEquiv.apply_symm_apply,show t (θ.symm j.val) v' = v' from hv' j] at hz
    exact hz
  have hz := differences_zero (D.f v') hh hd'
  have hz' := differences_zero (q:=t.comp H.subtype) f (fun j ↦ j.prop.2) hd'
  rw [map_sub,sub_eq_zero] at hz hz'
  exact hz.trans ((he ⟨a,ha⟩).trans hz'.symm)

theorem transpose (D : Perfect θ t t)
    (hc : Continuous θ.symm) (hL : Mackey.Chunk ⊤ L)
    (ht : LocallyFixed t)
    (hf : ∀ U : Subgroup G, IsOpen (U : Set G) → FiniteDimensional K (FixSpace (t.comp U.subtype))) :
    SmoothTranspose θ t := by
  intro X _ _ q hq B hB
  have hi : Function.Injective D.f := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro z hz
    rw [Submodule.mem_bot]
    by_contra hn
    obtain ⟨y,hy⟩ := D.left _ hn
    exact hy (LinearMap.congr_fun (LinearMap.mem_ker.mp hz) y)
  have hr (x : X) : B x ∈ LinearMap.range D.f := by
    apply represent D hc hL ht hf
    filter_upwards [(hq.pull θ.symm.toMonoidHom hc) x] with g hg
    intro z
    have hh := hB (θ.symm g) x z
    rwa [MulEquiv.apply_symm_apply,show q (θ.symm g) x = x from hg] at hh
  let e := LinearEquiv.ofInjective D.f hi
  let p := e.symm.toLinearMap.comp (B.codRestrict _ hr)
  have hp (x) : D.f (p x) = B x := congrArg Subtype.val (e.apply_symm_apply ⟨_,hr x⟩)
  refine ⟨p,fun x ↦ ?_,fun g x ↦ ?_⟩
  · rw [← (map_eq_zero_iff _ hi),hp]
  apply hi
  apply LinearMap.ext
  intro y
  rw [hp,Pairings.shift,hp]
  simpa only [← End.mul_apply,← map_mul,mul_inv_cancel,map_one,End.one_apply] using
    hB g x (t (θ g)⁻¹ y)

end Layers
end BUFM.LLC
end

end


-- ZCompact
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

open Jacquet.Parabolic Filter Topology Pairings
variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CharZero K] 
   {θ : G ≃* G} {L : Subgroup G}

def BoundedOn (C : Set G) (f : G → K) :=
  ∃ D : Set G, IsCompact D ∧ ∀ g, f g ≠ 0 → ∃ y ∈ D, ∃ z ∈ C, g = y * z

def CompactCoeffs (C : Set G) (t : G →* End K Z) :=
  ∀ (f : Z →ₗ[K] K), (∀ᶠ g in 𝓝 (1:G), ∀ z, f (t g z) = f z) →
    ∀ z, BoundedOn C fun g ↦ f (t g z)

variable {P : Set G}

theorem compact_member (M : Member r t)
    (hc : CompactCoeffs P t) {J : Subgroup G} {ℓ : V →ₗ[K] K}
    (ho : IsOpen (J : Set G)) (hl : DualFixed r J ℓ)
    (hz : ∀ v ∈ M.kernel, ℓ v = 0) (hs : ∀ z, ∃ v ∈ M.A, M.p v = z)
    {x : V} (hx : x ∈ M.A) : BoundedOn P (fun g ↦ ℓ (r g x)) := by
  obtain ⟨f,hf⟩ := through_map M.p ℓ M.A (fun y hy hh ↦ hz y ⟨hy,hh⟩)
  have he (g : G) (y : V) (hy : y ∈ M.A) :
      f (t g (M.p y)) = ℓ (r g y) := by rw [← M.law _ _ hy,hf _ (M.stable _ _ hy)]
  have hh : ∀ᶠ g in 𝓝 (1:G), ∀ z, f (t g z) = f z := by
    filter_upwards [ho.mem_nhds J.one_mem] with g hg
    intro z
    obtain ⟨y,hy,rfl⟩ := hs z
    rw [he _ _ hy,hl _ hg,hf _ hy]
  simpa only [he _ _ hx] using hc f hh (M.p x)

theorem compact_lift (e : K ≃+* ℂ) (hr : LocallyFixed r) (hL : Mackey.Chunk ⊤ L)
    (hz : ∀ z ∈ P, ∀ g, Commute z g) (he : ∀ z ∈ P, ∀ x, r z x = x)
    (hc : CompactCoeffs P t) (M : Member r t)
    (hs : ∀ z, ∃ v ∈ M.A, M.p v = z) :
    ∃ q : Z →ₗ[K] V, (∀ g x, q (t g x) = r g (q x)) ∧ ∃ z, q z ≠ 0 := by
  obtain ⟨x,hx,hn⟩ := SetLike.exists_of_lt M.kernel_lt
  obtain ⟨U,hU⟩ := hr.open_fix x
  let H := L ⊓ U.toSubgroup
  have ho : IsOpen (H : Set G) := (Mackey.Patches.global_open hL).inter U.isOpen
  have hH : IsCompact (H : Set G) := hL.compact.inter_right U.isClosed
  obtain ⟨ℓ,hl,hk,hi⟩ := dual_separate (hr.compact _ hH) M.kernel_stable hn (fun g hg ↦ hU g hg.2)
  let J := pairFix r x ℓ
  have hj : IsOpen (J : Set G) := Subgroup.isOpen_mono
    (show H ≤ J from fun g hg ↦ ⟨hU _ hg.2,hi _ hg⟩) ho
  have hp (z) (h : z ∈ P) : z ∈ J := ⟨he _ h _,fun v ↦ by rw [he _ h]⟩
  have hf : Invariant r J x := fun g hg ↦ hg.1
  have hℓ : DualFixed r J ℓ := fun g hg ↦ hg.2
  have hfin (y) (hy : y ∈ M.A) := compact_member M hc hj hℓ hk hs hy
  have hfor : (Function.support (Coef (J:=J) r ℓ x)).Finite := by
    obtain ⟨D,hD,hd⟩ := hfin x hx
    apply nonzero_support (f:=fun g ↦ ℓ (r g x)) hj hD
    intro g hg
    obtain ⟨y,hy,z,hy',h⟩ := hd g hg
    exact ⟨y,hy,z,hp _ hy',h⟩
  have hb : FiniteBack r J ℓ M.A := by
    intro v hv
    obtain ⟨D,hD,hd⟩ := hfin v hv
    apply nonzero_support (f:=fun g ↦ ℓ (r g⁻¹ v)) hj (hD.image continuous_inv)
    intro g hg
    obtain ⟨y,hy,z,hy',h⟩ := hd g⁻¹ hg
    refine ⟨y⁻¹,⟨y,hy,rfl⟩,_,J.inv_mem (hp _ hy'),?_⟩
    rw [← _root_.mul_inv_rev,(hz _ hy' _).eq,← h,inv_inv]
  obtain ⟨a,ha,hzero,hg,w,hw⟩ := pairing_lifts e M.kernel_stable M.stable hf hℓ hx hl hk hb hfor
  obtain ⟨q,hq⟩ := through_map (M.p.comp M.A.subtype) a ⊤
    (fun v _ hh ↦ hzero _ ⟨v.prop,hh⟩)
  have hm (v : M.A) : q (M.p v.val) = a v := hq v trivial
  refine ⟨q,?_,M.p w.val,fun hh ↦ hw (by rw [← hm,hh]; exact zero_mem _)⟩
  intro g v
  obtain ⟨y,hy,rfl⟩ := hs v
  rw [← M.law _ _ hy,hm ⟨_,M.stable g y hy⟩,hm ⟨_,hy⟩,hg]

end Layers
end BUFM.LLC
end

end


-- PAll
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


open Jacquet Jacquet.Parabolic Jacquet.Factors Filter Topology
namespace Pairings
variable {K G V W Z I : Type u} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
    {B C : Subgroup G}
    {r : G →* End K V} {s : G →* End K W}
    {θ : G ≃* G}

variable (D : Perfect θ r s) {A C : Submodule K W}

variable {t : G →* End K Z} {n : ℕ}

def Perfect.switched (h : Function.Involutive θ) (D : Perfect θ r s) : Perfect θ s r :=
  ⟨D.f.flip,D.right,D.left,fun g w v ↦ by
    simpa only [h g] using D.law (θ g) v w⟩

theorem Stage.strict [Nontrivial Z] (h : Stage s A C t) (hac : A ≤ C) : A < C := by
  obtain ⟨p,hp,hz,_⟩ := h
  obtain ⟨z,hn⟩ := exists_ne (0 : Z)
  obtain ⟨y,hy,rfl⟩ := hp z
  exact ⟨hac,fun h ↦ hn ((hz _ hy).mpr (h hy))⟩

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CharZero K]

theorem reverse_layer {L : Subgroup G} (hL : Mackey.Chunk ⊤ L) (hθ : Continuous θ.symm)
    (hr : LocallyFixed r) (hs : LocallyFixed s)
    (hf : ∀ U : Subgroup G, IsOpen (U : Set G) → FiniteDimensional K (FixSpace (s.comp U.subtype)))
    (S : StableSeries s n) (i : Fin n)
    (ht : Factors.Simple t) (hz : Nontrivial Z) (hp : SmoothTranspose θ t) (h : S.layer i t) :
    (reversed D S).layer i.rev t := by
  have hw := (stage_iff_layer S i).mpr h
  have hc := hw.strict (S.increasing (Fin.castSucc_le_succ i))
  exact reversed_layer D S i (reverse_stage D (S.stable _) (S.stable _) hw
    (strict_ann D hθ hr hs hL hf (S.stable _) hc) hr ht hp)

end Pairings

end BUFM.LLC
end

end


-- TPerfect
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


open Jacquet Jacquet.Parabolic Jacquet.Factors Filter Topology
namespace Pairings
variable {K G V W : Type u} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [TopologicalSpace G] [IsTopologicalGroup G]
    {r : G →* End K V} {s : G →* End K W}
    {θ : G ≃* G}

theorem iso_perfect [Nontrivial V] (D : Perfect θ r s)
    (ht : Function.Involutive θ) (hf : LocallyFixed s)
    (hts : SmoothTranspose θ r) (hs : Simple r) :
    ∃ p : W ≃ₗ[K] V, ∀ g x, p (s g x) = r g (p x) := by
  have hD (g) (x) (z) : D.f.flip (s g x) (r (θ g) z) = D.f.flip x z := by
    have hh := D.law (θ g) z x
    rwa [ht] at hh
  obtain ⟨p,hp,he⟩ := hts hf D.f.flip hD
  have hi : Function.Injective p := by
    apply (injective_iff_map_eq_zero p).mpr
    intro x hx
    apply Classical.byContradiction
    intro hn
    obtain ⟨z,hz⟩ := D.right x hn
    exact hz (LinearMap.congr_fun ((hp _).mp hx) z)
  have hl : Preserved r (LinearMap.range p) := by
    rintro g _ ⟨x,rfl⟩
    exact ⟨_,he g x⟩
  have hu : Function.Surjective p := by
    rcases hs _ hl with hh|hh
    · obtain ⟨v,hv⟩ := exists_ne (0:V)
      obtain ⟨x,hx⟩ := D.left v hv
      have hm := LinearMap.mem_range_self p x
      rw [hh,Submodule.mem_bot] at hm
      exact (hx (LinearMap.congr_fun ((hp _).mp hm) v)).elim
    exact LinearMap.range_eq_top.mp hh
  exact ⟨LinearEquiv.ofBijective p ⟨hi,hu⟩,he⟩

end Pairings
end BUFM.LLC
end

end


-- TCut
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


open Jacquet.Parabolic.Blocks
open Matrix Jacquet Jacquet.Parabolic Jacquet.Factors Control Control.Panel
open PositiveBG.PlaceRing LocalJacquet LocalJacquet.Binary Control.Steinberg
namespace Complementary
variable {P : Panel.Place.{u}} {ι κ : Type u} [Fintype ι] [LinearOrder ι]
    [Fintype κ] [LinearOrder κ] [Nonempty κ] (d : Blocks ι (fun _ : Side.{u} ↦ κ))

def cut : Set ι := {x | d.tag x ≤ α}

theorem cut_left (x : κ) : d.row α x ∈ cut d := by simp [cut]
theorem cut_right (x : κ) : d.row β x ∉ cut d := by
  change ¬d.tag (d.row β x) ≤ α
  rw [d.tag_row]
  decide

theorem cut_proper : ProperCut (cut d) := by
  let x : κ := Classical.arbitrary _
  exact ⟨⟨⟨_,cut_left d x⟩,⟨_,cut_right d x⟩⟩,fun _ _ h₁ h₂ ↦ (d.sorted h₁).trans h₂⟩

theorem cut_unipotent : radical (cut d) P.F ≤ d.unipotentPart P := by
  intro g hg
  apply (d.entry_rule _).mpr
  refine ⟨?_,(rectangular (P:=P) hg).1⟩
  intro c e hce hne
  have hz : c ∉ cut d ∨ e ∈ cut d :=
    or_iff_not_imp_left.mpr fun hc ↦ hce.trans (not_not.mp hc)
  rw [radical_iff.mp hg _ _ hz,Matrix.one_apply_ne hne.symm]

theorem block_mem (m : Grp (cut d) P.F) : block (cut d) P.F m ∈ d.group P := by
  intro i j h
  have ht : ∀ x y : Side.{u}, x < y → x ≤ α ∧ ¬ y ≤ α := by
    rintro ⟨_|_⟩ ⟨_|_⟩ <;> decide
  obtain ⟨hj,hi⟩ := ht _ _ h
  exact valRL (S:=cut d) m ⟨i,hi⟩ ⟨j,hj⟩

def liftBlock (P : Panel.Place.{u}) : Grp (cut d) P.F →* d.group P :=
  (block (cut d) P.F).codRestrict _ (block_mem d)

theorem projection_left :
    d.project P α (liftBlock d P (scale (cut d) P 1)) = 1 := by
  apply Units.ext
  apply Matrix.ext
  intro x y
  let i : ↥(cut d) := ⟨_,cut_left d x⟩
  let j : ↥(cut d) := ⟨_,cut_left d y⟩
  have he : (block (cut d) P.F (scale (cut d) P 1)).val i j =
    (1:Matrix ↥(cut d) ↥(cut d) P.F) i j := valLL _ _ _
  have hh : i = j ↔ x = y :=
    ⟨fun h ↦ (d.row α).injective (congrArg Subtype.val h),fun h ↦ by subst y; rfl⟩
  refine he.trans ?_
  change _ = (1:Matrix κ κ P.F) x y
  simp only [Matrix.one_apply,hh]

theorem projection_right :
    d.project P β (liftBlock d P (scale (cut d) P 1)) = scalarElement κ P.F P.uniformizer := by
  apply Units.ext
  apply Matrix.ext
  intro x y
  let i : ↥(cut d)ᶜ := ⟨_,cut_right d x⟩
  let j : ↥(cut d)ᶜ := ⟨_,cut_right d y⟩
  have he : (block (cut d) P.F (scale (cut d) P 1)).val i j =
    Matrix.scalar _ (P.uniformizer^1).val i j := valRR _ _ _
  have hh : i = j ↔ x = y :=
    ⟨fun h ↦ (d.row β).injective (congrArg Subtype.val h),fun h ↦ by subst y; rfl⟩
  refine he.trans ?_
  change _ = Matrix.scalar _ P.uniformizer.val x y
  simp only [Matrix.scalar_apply,Matrix.diagonal_apply,hh,pow_one]

end Complementary
end BUFM.LLC
end

end


-- TExpansion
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

namespace Complementary
open scoped ComplexConjugate
variable {K V W : Type u} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {e : K ≃+* ℂ}

open Form Jacquet Jacquet.Factors
variable {G : Type u} [Group G] {T : G →* End K V} {A B : Form e V}
    {U : Subgroup G} {x y : V} {p : End K V}

open Orbit
theorem projection_limit (hp : A.Pos) (ha : Valid T A)
    (hy : Orbit.Projects T U x y) : A.diag y ≤ A.diag x := by
  have hl := left_zero (x:=y) ha hy.fixed hy.modif
  have hr := right_zero (x:=y) ha hy.fixed hy.modif
  rw [map_sub,LinearMap.sub_apply,sub_eq_zero] at hl
  rw [map_sub,sub_eq_zero] at hr
  have he : 0 ≤ A.diag (y-x) := by
    by_cases h : y-x = 0
    · simp [h,diag]
    exact (hp _ h).le
  unfold Form.diag at he ⊢
  rw [map_sub A,LinearMap.sub_apply,map_sub (A y),map_sub (A x),← hl,← hr,sub_self,zero_sub,
    map_neg,map_sub,Complex.neg_re,Complex.sub_re] at he
  linarith

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CharZero K]
  (ht : LocallyFixed T) (hu : IsCompact (U : Set G))
include ht hu in
theorem constant_average (p : V →ₗ[K] W) (hx : ∀ u ∈ U, p (T u x) = p x) :
    p (Orbit.project ht hu x) = p x := by
  let S := T.comp U.subtype
  obtain ⟨H,hH,h⟩ := (ht.compact U hu) x
  let N := H.normalCore
  letI := Fintype.ofFinite (U ⧸ N)
  let d := (Fintype.card (U ⧸ N) : K)
  have hd : d ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  let z := d⁻¹ • total S N x
  have hp : Projects T U x z := by
    refine ⟨?_,fun g hg ↦ (FixSpace S).smul_mem _ (average_fixed N
      (fun u hu ↦ h u (H.normalCore_le hu))) ⟨g,hg⟩⟩
    have hv : total S N x - d • x ∈ Delta T U := by
      have eq : d • x = ∑ _ : U ⧸ N, x := by
        rw [Finset.sum_const,Finset.card_univ,Nat.cast_smul_eq_nsmul]
      rw [total,LinearMap.sum_apply,eq,← Finset.sum_sub_distrib]
      exact (Delta T U).sum_mem fun i _ ↦ diff _ i.out.prop _
    have hm := (Delta T U).smul_mem d⁻¹ hv
    rwa [smul_sub,inv_smul_smul₀ hd] at hm
  rw [(projects ht hu x).unique ht hu hp]
  unfold z
  rw [map_smul,total,LinearMap.sum_apply,map_sum]
  have he (g : U) : p (S g x) = p x := hx _ g.prop
  simp only [he,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul K]
  exact inv_smul_smul₀ hd _

include ht hu in
theorem compressed_bound [FiniteDimensional K (FixSpace (T.comp U.subtype))]
    (hp : A.Pos) (ha : Valid T A) (p : V →ₗ[K] W) (g : G) (c : K)
    (hne : p x ≠ 0) (hx : Invariant T U x)
    (he : ∀ y, Invariant T U y → ∀ u ∈ U, p (T u (T g y)) = c • p y) :
    Complex.normSq (e c) ≤ 1 := by
  let D := FixSpace (T.comp U.subtype)
  let q := (Orbit.project ht hu).comp (T g)
  let f : End K D := (q.codRestrict D (fun y u ↦ (projects ht hu (T g y)).fixed _ u.prop)).comp D.subtype
  have hf (y : D) : p (f y).val = c • p y.val := by
    have h (u : G) (hu : u ∈ U) := he y.val (fun k hk ↦ y.prop ⟨k,hk⟩) u hu
    have h₁ := h 1 U.one_mem
    rw [map_one,End.one_apply] at h₁
    exact (constant_average ht hu p (fun u hu ↦ (h u hu).trans h₁.symm)).trans h₁
  have hn : ¬ Function.Surjective (f-c • (1:End K D)) := by
    intro h
    obtain ⟨y,hy⟩ := h ⟨x,fun k ↦ hx k.val k.prop⟩
    have he' : (f y).val - c • y.val = x := congrArg Subtype.val hy
    apply hne
    rw [← he',map_sub,hf,map_smul,sub_self]
  have hne' := mt LinearMap.injective_iff_surjective.mp hn
  obtain ⟨v,hv,hv'⟩ := (Submodule.ne_bot_iff _).mp (mt LinearMap.ker_eq_bot.mp hne')
  change f v - c • v = 0 at hv
  have he' : Orbit.project ht hu (T g v.val) = c • v.val := congrArg Subtype.val (sub_eq_zero.mp hv)
  have h := projection_limit hp ha (projects ht hu (T g v.val))
  rw [he',diag_scale,show A.diag (T g v.val) = A.diag v.val from congrArg
    (fun t ↦ (e t).re) (valid_invariant ha _ _ _)] at h
  exact le_of_mul_le_mul_right (h.trans_eq (one_mul _).symm) (hp _ (fun h ↦ hv' (Subtype.ext h)))

end Complementary
end BUFM.LLC
end

end


-- TBound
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

open Matrix Jacquet Jacquet.Factors Filter Topology Control Control.Panel PositiveBG.PlaceRing Multiplicative
namespace LocalJacquet
variable {ι F K : Type u} [Fintype ι] [LinearOrder ι] [Field F] [Field K]
    {P : Panel.Place.{u}} {j p i a b : ι}

open Control.Steinberg
variable {S : Set ι} (T : PanelTopology P) (d : P.Valuation) (l : Local.Factors P)

variable {V W : Type u} [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [CharZero K]
  {r : GL ι P.F →* End K V}
  {s : Grp S P.F →* End K W}
  {q : V →ₗ[K] W}

open Orbit Mackey Complementary
variable {e : K ≃+* ℂ} {A : Form e V}

include d l in
theorem no_expansion [Nontrivial W] (hc : ProperCut S) (hq : Through S r s q)
    (hr : letI := T.top; letI := T.ring; LocallyFixed r)
    (hf : letI := T.top; ∀ H : Subgroup (GL ι P.F), IsOpen (H : Set (GL ι P.F)) →
      FiniteDimensional K (FixSpace (r.comp H.subtype)))
    (hp : A.Pos) (ha : Valid r A) :
    ∃ n, ∀ m ≥ n, ∀ c : K, (∀ w, s (scale S P m)⁻¹ w = c • w) →
      Complex.normSq (e c) ≤ 1 := by
  letI := T.top
  letI := T.ring
  letI := T.sep
  have hs := smooth T hq hr
  obtain ⟨w,hw⟩ := exists_ne (0:W)
  obtain ⟨x,rfl⟩ := hq.onto w
  obtain ⟨I,J,hi,hj,hI,hJ,_,hh⟩ := levels T {m | s m (q x) = q x} (hs (q x))
  let L := I.prod J
  have hL : IsCompact (L : Set (Grp S P.F)) := hI.prod hJ
  let p := Orbit.project hs hL
  have hpx : p (q x) = q x := (projects hs hL (q x)).unique hs hL
    ⟨by simp,fun g hg ↦ hh hg⟩
  obtain ⟨U,hU⟩ := hr.open_fix x
  obtain ⟨H,hH,hk,hg⟩ := split_near T l hc (J:=L) (hi.prod hj)
  let D := H ⊓ U.toSubgroup
  have hd : IsOpen (D : Set (GL ι P.F)) := hH.inter U.isOpen
  have hD : IsCompact (D : Set (GL ι P.F)) := hk.inter_right U.isClosed
  haveI := hf D hd
  obtain ⟨n,hn⟩ := scale_exists T d S hd
  refine ⟨n,fun m hmn c he ↦ ?_⟩
  let a := scale S P m
  apply compressed_bound hr hD hp ha (p.comp q) (block S P.F a⁻¹) c (x:=x)
    (show p (q x) ≠ 0 by rwa [hpx]) (fun k hk ↦ hU k hk.2)
  intro y hy k hk
  obtain ⟨u,hu,b,hb,v,hv,hv',rfl⟩ := hg _ hk.1
  let z := r (block S P.F a⁻¹) y
  have hvz : r v z = z := by
    have h := congrArg (r (block S P.F a⁻¹)) (hy _ (hn m hmn _ hv hv'))
    simpa only [a,z,map_inv,← End.mul_apply,← map_mul,← mul_assoc,
      inv_mul_cancel,one_mul] using h
  change p (q (r _ z)) = c • p (q y)
  rw [map_mul,End.mul_apply,hvz,map_mul,End.mul_apply,hq.inv _ hu,hq.law,
    show p (s b (q z)) = p (q z) from project_invariant hs hL hb _]
  unfold z a
  rw [hq.law,he,map_smul]

#print axioms no_expansion
end LocalJacquet
end BUFM.LLC
end

end


-- TGrowth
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


namespace Complementary
open Matrix Jacquet Jacquet.Factors Filter Topology Control Control.Panel PositiveBG.PlaceRing Multiplicative
open LocalJacquet
variable {K W ι : Type u} [Field K] [AddCommGroup W] [Module K W]
    {e : K ≃+* ℂ} [LinearOrder ι] [Fintype ι] {P : Panel.Place.{u}} {S : Set ι}
    {s : Grp S P.F →* End K W}

theorem large_rate (e : K ≃+* ℂ) {x : K} (hx : x ≠ 0) {k : ℤ} (hk : 0 < k) :
    ∃ s, 1 < Complex.normSq (e (rate e s k * x)) := by
  let a := ‖e x‖
  have ha : 0 < a := norm_pos_iff.mpr ((map_ne_zero_iff _ e.injective).mpr hx)
  have h : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  refine ⟨Real.log (2 / a) / k,?_⟩
  rw [rate,map_mul,e.apply_symm_apply,div_mul_cancel₀ _ h,Real.exp_log (by positivity),
    Complex.normSq_eq_norm_sq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  change 1 < (2 / a * a)^2
  rw [div_mul_cancel₀ _ ha.ne']
  norm_num

theorem scale_pow {c : K} (h : ∀ w, s (scale S P 1)⁻¹ w = c • w) (n : ℕ) (w : W) :
    s (scale S P (n+1))⁻¹ w = c^(n+1) • w := by
  induction n with
  | zero => rw [zero_add,pow_one,h]
  | succ n ih =>
    rw [← scale_inv_add,map_mul,End.mul_apply,h,map_smul,ih,smul_smul,mul_comm,pow_succ c (n+1)]

theorem growth {c : K} (h : ∀ w, s (scale S P 1)⁻¹ w = c • w)
    (hc : 1 < Complex.normSq (e c)) (n : ℕ)
    (hn : ∀ m ≥ n, ∀ y : K, (∀ w, s (scale S P m)⁻¹ w = y • w) →
      Complex.normSq (e y) ≤ 1) : False := by
  have he := hn (n+1) (Nat.le_succ n) (c^(n+1)) (scale_pow h n)
  rw [map_pow,map_pow] at he
  exact not_le_of_gt (one_lt_pow₀ hc (Nat.succ_ne_zero n)) he

end Complementary
end BUFM.LLC
end

end
