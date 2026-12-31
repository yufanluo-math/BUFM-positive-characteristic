import CoreBatch10466
import CoreBatch10127
import CoreBatch00615
import CoreBatch10130
import CoreBatch10131
import CoreBatch10165
import CoreBatch00639


-- SFinite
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


namespace LocalJacquet
open Jacquet Jacquet.Factors Filter Topology
variable {G K V W : Type u} [Group G] [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {r : G →* End K V}

theorem eventual (E : Submodule K V) [FiniteDimensional K E]
    (f : ℕ → End K V) (h₀ : f 0 = 1)
    (ha : ∀ n m x, f n (f m x) = f (n+m) x) (hi : ∀ n, Function.Injective (f n))
    {x : V} (hx : ∃ n, ∀ m ≥ n, f m x ∈ E) : x ∈ E := by
  let D := ⨅ n : ℕ, E.comap (f n)
  have he : D ≤ E := by
    apply (iInf_le (fun n : ℕ ↦ E.comap (f n)) 0).trans
    rw [h₀]
    exact le_rfl
  haveI := FiniteDimensional.of_injective (Submodule.inclusion he) (Submodule.inclusion_injective he)
  obtain ⟨n,hn⟩ := hx
  have hm (y : V) (hy : y ∈ D) : f n y ∈ D := by
    apply (Submodule.mem_iInf _).mpr
    intro m
    change f m (f n y) ∈ E
    rw [ha]
    exact (Submodule.mem_iInf _).mp hy (m+n)
  let t := (f n).restrict hm
  have ht : Function.Injective t := fun a b h ↦ Subtype.ext
    (hi n (congrArg (fun z : D ↦ z.val) h))
  have hx' : f n x ∈ D := by
    apply (Submodule.mem_iInf _).mpr
    intro m
    change f m (f n x) ∈ E
    rw [ha]
    exact hn _ (Nat.le_add_left _ _)
  obtain ⟨y,hy⟩ := LinearMap.surjective_of_injective ht ⟨_,hx'⟩
  rw [← hi n (show f n y.val = f n x from congrArg Subtype.val hy)]
  exact he y.prop

theorem fixed_lift [CharZero K] (h : Smooth r)
    (q : V →ₗ[K] W) (x : V) (he : ∀ g, q (r g x) = q x) :
    ∃ y ∈ FixSpace r, q y = q x := by
  obtain ⟨H,hf,hx⟩ := h x
  let N := H.normalCore
  letI := Fintype.ofFinite (G ⧸ N)
  let a := (Fintype.card (G ⧸ N) : K)
  have ha : a ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  refine ⟨a⁻¹ • total r N x,(FixSpace r).smul_mem _
    (average_fixed N (fun t ht ↦ hx t (H.normalCore_le ht))),?_⟩
  rw [map_smul,total,LinearMap.sum_apply,map_sum]
  simp only [he,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul K]
  exact inv_smul_smul₀ ha _

end LocalJacquet
end BUFM.LLC
end

end


-- SAdmissible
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

structure Through (S : Set ι) (r : GL ι P.F →* End K V) (s : Grp S P.F →* End K W)
    (q : V →ₗ[K] W) : Prop where
  onto : Function.Surjective q
  inv : ∀ g ∈ radical S P.F, ∀ x, q (r g x) = q x
  law : ∀ m x, q (r (block S P.F m) x) = s m (q x)

theorem scale_inv_add (m n : ℕ) :
    (scale S P m)⁻¹ * (scale S P n)⁻¹ = (scale S P (m+n))⁻¹ := by
  rw [← _root_.mul_inv_rev]
  simp [scale,add_comm m n,pow_add]

theorem injective {G : Type u} [Group G] (t : G →* End K W) (g : G) :
    Function.Injective (t g) := by
  intro x y he
  simpa only [← End.mul_apply,← map_mul,inv_mul_cancel,map_one,End.one_apply] using
    congrArg (t g⁻¹) he

include d l in
theorem quotient_finite (hc : ProperCut S) (hq : Through S r s q)
    (hr : letI := T.top; letI := T.ring; LocallyFixed r)
    (hf : letI := T.top; ∀ H : Subgroup (GL ι P.F), IsOpen (H : Set (GL ι P.F)) →
      FiniteDimensional K (FixSpace (r.comp H.subtype)))
    {J : Subgroup (Grp S P.F)}
    (hj : letI := T.top; IsOpen (J : Set (Grp S P.F)))
    (hk : letI := T.top; IsCompact (J : Set (Grp S P.F))) :
    FiniteDimensional K (FixSpace (s.comp J.subtype)) := by
  letI := T.top
  letI := T.ring
  obtain ⟨H,hH,hK,hh⟩ := split_near T l hc hj
  let E := (FixSpace (r.comp H.subtype)).map q
  letI := hf H hH
  have hle : FixSpace (s.comp J.subtype) ≤ E := by
    intro w hw
    obtain ⟨v,rfl⟩ := hq.onto w
    obtain ⟨x,hx,he⟩ := fixed_lift ((hr.pull (block S P.F) block_cont).compact _ hk) q v
      (fun m ↦ (hq.law _ _).trans (hw m))
    let f (n : ℕ) := s (scale S P n)⁻¹
    have h₀ : f 0 = 1 := by simp [f,scale]
    have hm (i j z) : f i (f j z) = f (i+j) z := by
      unfold f
      rw [← End.mul_apply,← map_mul,scale_inv_add]
    apply eventual E f h₀ hm (fun n ↦ injective s _)
    obtain ⟨U,hU⟩ := hr.open_fix x
    obtain ⟨n,hn⟩ := scale_exists T d S U.isOpen
    refine ⟨n,fun m hmn ↦ ?_⟩
    let a := scale S P m
    let y := r (block S P.F a⁻¹) x
    have hy : q y = f m (q v) := (hq.law _ _).trans (congrArg (f m) he)
    have hi (g : H) : q (r g.val y) = q y := by
      obtain ⟨u,hu,b,hb,c,hc',hc'',hg⟩ := hh _ g.prop
      have hz : r c y = y := by
        have hz := congrArg (r (block S P.F a⁻¹))
          (hU _ (hn m hmn _ hc' hc''))
        simpa only [a,y,map_inv,← End.mul_apply,← map_mul,← mul_assoc,
          inv_mul_cancel,one_mul] using hz
      have ht : r (block S P.F b) y = y := by
        unfold y
        rw [← End.mul_apply,← map_mul,← map_mul,((scale_central m b).inv_left).eq.symm,
          map_mul,map_mul r,End.mul_apply]
        exact congrArg _ (hx ⟨_,hb⟩)
      rw [hg,map_mul,End.mul_apply,hz,map_mul,End.mul_apply,ht,hq.inv _ hu]
    obtain ⟨t,ht,ht'⟩ := fixed_lift (hr.compact H hK) q y hi
    exact ⟨_,ht,ht'.trans hy⟩
  exact FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective _)

#print axioms quotient_finite

end LocalJacquet
end BUFM.LLC
end

end


-- SLevi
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

def levi (S : Set ι) (r : GL ι P.F →* End K V) :
    Grp S P.F →* End K (V ⧸ Delta r (radical S P.F)) :=
  quotient (r:=r.comp (block S P.F)) (fun g _ hx ↦ delta_norm (block_normal g) hx)

theorem through (S : Set ι) (r : GL ι P.F →* End K V) :
    Through S r (levi S r) (Delta r (radical S P.F)).mkQ := by
  refine ⟨Submodule.mkQ_surjective _,fun g hg v ↦ ?_,fun _ _ ↦ rfl⟩
  rw [← sub_eq_zero,← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (diff r hg v)

theorem smooth (hq : Through S r s q)
    (hr : letI := T.top; letI := T.ring; LocallyFixed r) :
    letI := T.top
    letI := T.ring
    LocallyFixed s := by
  letI := T.top
  letI := T.ring
  intro w
  obtain ⟨x,rfl⟩ := hq.onto w
  filter_upwards [(hr.pull (block S P.F) block_cont) x] with g hg
  exact (hq.law _ _).symm.trans (congrArg q hg)

def Admissible {G : Type u} [Group G] [TopologicalSpace G] (r : G →* End K V) :=
  ∀ J : Subgroup G, IsOpen (J : Set G) → IsCompact (J : Set G) →
    FiniteDimensional K (FixSpace (r.comp J.subtype))

include d l in
theorem finite [Nonempty ι] [Uncountable K] [IsAlgClosed K]
    (hc : ProperCut S) (hq : Through S r s q)
    (hr : letI := T.top; letI := T.ring; Panel.Frame.IrreducibleSmooth (P:=P) r) :
    letI := T.top
    Admissible s := by
  letI := T.top
  letI := T.ring
  intro J hj hk
  apply quotient_finite T d l hc hq _ _ hj hk
  · intro x
    obtain ⟨H,hH⟩ := hr.smooth x
    filter_upwards [H.mem_nhds_one] with g hg
    exact hH _ hg
  exact fun _ h ↦ local_admissible T d hr h

theorem descend_form {U Y : Type u} [AddCommGroup U] [Module K U]
    [AddCommGroup Y] [Module K Y] {p : V →ₗ[K] U} {q : W →ₗ[K] Y}
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    {B : V →ₗ[K] W →ₗ[K] K} (hl : ∀ w, LinearMap.ker p ≤ LinearMap.ker (B.flip w))
    (hr : ∀ v, LinearMap.ker q ≤ LinearMap.ker (B v)) :
    ∃ F : U →ₗ[K] Y →ₗ[K] K, ∀ x w, F (p x) (q w) = B x w := by
  obtain ⟨a,ha⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  obtain ⟨b,hb⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hq)
  refine ⟨((B.comp a).flip.comp b).flip,fun x w ↦ ?_⟩
  have hx := LinearMap.mem_ker.mp (hl (b (q w)) (show a (p x)-x ∈ LinearMap.ker p from by
    rw [LinearMap.mem_ker,map_sub,show p (a (p x)) = p x from LinearMap.congr_fun ha _,sub_self]))
  have hw := LinearMap.mem_ker.mp (hr x (show b (q w)-w ∈ LinearMap.ker q from by
    rw [LinearMap.mem_ker,map_sub,show q (b (q w)) = q w from LinearMap.congr_fun hb _,sub_self]))
  rw [map_sub,sub_eq_zero] at hx hw
  exact hx.trans hw

end LocalJacquet
end BUFM.LLC
end

end


-- SProject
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

open Matrix Jacquet Jacquet.Factors Filter Topology
namespace LocalJacquet
open Orbit
variable {G H K V W : Type u} [Group G] [Group H] [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {r : (G × H) →* End K V} {s : (G × H) →* End K W}
    {I : Subgroup G} {J : Subgroup H} {χ : G →* K} {B : V →ₗ[K] W →ₗ[K] K}
    {x : V} {y : W}

section
variable {t : G →* End K V} {A : Submodule K V} {v : V}
  [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  (ht : LocallyFixed t) (hi : IsCompact (I : Set G))

include ht hi in
theorem projects_stable (hz : ∀ g ∈ I, ∀ x ∈ A, t g x ∈ A)
    (hx : x ∈ A) : Orbit.project ht hi x ∈ A := by
  let a := t.comp I.subtype
  let C := orbit a x
  have hC : C ≤ A := Factors.Stable.le (r:=a) (fun g ↦ hz g.val g.prop) hx
  have hc : Smooth a := ht.compact _ hi
  obtain ⟨H,hf,h'⟩ := hc x
  let N := H.normalCore
  letI := Fintype.ofFinite (I ⧸ N)
  let d := (Fintype.card (I ⧸ N) : K)
  have hd : d ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  let z := d⁻¹ • total a N x
  have hz' : z ∈ C := by
    unfold z
    rw [total,LinearMap.sum_apply]
    exact C.smul_mem _ (C.sum_mem (fun _ _ ↦ move _ _ _))
  have hp : Projects t I x z := by
    refine ⟨?_,fun g hg ↦ (FixSpace a).smul_mem _ (average_fixed N
      (fun u hu ↦ h' u (H.normalCore_le hu))) ⟨g,hg⟩⟩
    have hv : total a N x - d • x ∈ Delta t I := by
      have eq : d • x = ∑ _ : I ⧸ N, x := by
        rw [Finset.sum_const,Finset.card_univ,Nat.cast_smul_eq_nsmul]
      rw [total,LinearMap.sum_apply,eq,← Finset.sum_sub_distrib]
      exact (Delta t I).sum_mem fun i _ ↦ diff t i.out.prop x
    have hm := (Delta t I).smul_mem d⁻¹ hv
    rwa [smul_sub,inv_smul_smul₀ hd] at hm
  rw [(projects ht hi x).unique ht hi hp]
  exact hC hz'

include ht hi in
theorem project_invariant {g : G} (hg : g ∈ I) (x : V) :
    Orbit.project ht hi (t g x) = Orbit.project ht hi x := by
  apply (projects ht hi _).unique ht hi
  exact ⟨by simpa using (Delta t I).sub_mem (projects ht hi x).modif (diff _ hg x),
    (projects ht hi x).fixed⟩

include ht hi in
theorem project_value (p : Dual K V) (hp : ∀ g ∈ I, ∀ x, p (t g x) = p x) (x : V) :
    p (Orbit.project ht hi x) = p x := by
  have he : Delta t I ≤ LinearMap.ker p := by
    apply delta_le
    intro g hg x
    rw [LinearMap.mem_ker,map_sub,hp _ hg,sub_self]
  have h := LinearMap.mem_ker.mp (he (projects ht hi x).modif)
  rwa [map_sub,sub_eq_zero] at h

end

end LocalJacquet
end BUFM.LLC
end

end


-- SBalance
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

open Matrix Jacquet Jacquet.Factors Filter Topology
namespace LocalJacquet
open Orbit
variable {G H K V W : Type u} [Group G] [Group H] [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {r : (G × H) →* End K V} {s : (G × H) →* End K W}
    {I : Subgroup G} {J : Subgroup H} {χ : G →* K} {B : V →ₗ[K] W →ₗ[K] K}
    {x : V} {y : W}

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    (hr : LocallyFixed r) (hs : LocallyFixed s)
    (hi : IsCompact (I : Set G)) (hj : IsCompact (J : Set H))

abbrev fixedPt (r : (G × H) →* End K V) (I : Subgroup G) (J : Subgroup H) :=
    FixSpace (r.comp (I.prod J).subtype)

def focus (hr : LocallyFixed r) (hj : IsCompact (J : Set H)) : End K V :=
  Orbit.project (hr.pull (MonoidHom.inr G H) (continuous_const.prodMk continuous_id)) hj

theorem focus_left (g : G) (x : V) :
    focus hr hj (r (g,1) x) = r (g,1) (focus hr hj x) := by
  let t := r.comp (MonoidHom.inr G H)
  have ht : LocallyFixed t := hr.pull _ (continuous_const.prodMk continuous_id)
  have hi' (h : H) (v : V) : r (g,1) (t h v) = t h (r (g,1) v) := by
    change r (g,1) (r (1,h) v) = r (1,h) (r (g,1) v)
    rw [← End.mul_apply,← End.mul_apply,← map_mul,← map_mul]
    simp
  apply (projects ht hj _).unique ht hj
  exact (projects ht hj x).map (r (g,1)) id (fun _ ↦ id) (fun g hg ↦ ⟨_,hg,rfl⟩)
    (fun g _ ↦ hi' g)

theorem focus_right {g : H} (hg : g ∈ J) (x : V) :
    focus hr hj (r (1,g) x) = focus hr hj x :=
  project_invariant (hr.pull (MonoidHom.inr G H) (continuous_const.prodMk continuous_id)) hj hg x

theorem focus_eq (hx : x ∈ fixedPt r I J) : focus hr hj x = x := by
  have ht := hr.pull (MonoidHom.inr G H) (continuous_const.prodMk continuous_id)
  exact (projects ht hj x).unique ht hj
    ⟨by rw [sub_self]; exact zero_mem _,fun g hg ↦ hx ⟨_,I.one_mem,hg⟩⟩

theorem focus_fixed (h : H) (hx : x ∈ fixedPt r I J) :
    focus hr hj (r (1,h) x) ∈ fixedPt r I J := by
  rintro ⟨⟨g,k⟩,hg,hk⟩
  have ht := hr.pull (MonoidHom.inr G H) (continuous_const.prodMk continuous_id)
  let v := r (1,h) x
  have hh : r (g,1) v = v := by
    unfold v
    rw [← End.mul_apply,← map_mul,show (g,(1:H))*(1,h) = (1,h)*(g,1) by simp,
      map_mul,End.mul_apply,show r (g,1) x = x from hx ⟨(g,1),hg,J.one_mem⟩]
  have he : r (1,k) (focus hr hj v) = focus hr hj v := (projects ht hj _).fixed k hk
  change r (g,k) (focus hr hj v) = _
  rw [show (g,k) = (g,1)*(1,k) by simp,map_mul,End.mul_apply,he,← focus_left,hh]

theorem focus_orbit (h : H) (x : V) :
    focus hr hj (r (1,h) x) ∈ orbit r x :=
  projects_stable (hr.pull (MonoidHom.inr G H) (continuous_const.prodMk continuous_id)) hj
    (fun _ _ ↦ stable r x _) (move r x _)

structure Balanced (r : (G × H) →* End K V) (s : (G × H) →* End K W)
    (χ : G →* K) (J : Subgroup H) (B : V →ₗ[K] W →ₗ[K] K) : Prop where
  rule : ∀ g x y, B (r (g,1) x) (s (g,1) y) = χ g * B x y
  left : ∀ h ∈ J, ∀ x y, B (r (1,h) x) y = B x y
  right : ∀ h ∈ J, ∀ x y, B x (s (1,h) y) = B x y

theorem Balanced.flip (hB : Balanced r s χ J B) : Balanced s r χ J B.flip :=
  ⟨fun g x y ↦ hB.rule g y x,fun h hh x y ↦ hB.right h hh y x,fun h hh x y ↦ hB.left h hh y x⟩

include hr hs hj in
theorem balance (hx : x ∈ fixedPt r I J) (hy : y ∈ fixedPt s I J)
    (hn : B x y ≠ 0) (h : ∀ g x y, B (r (g,1) x) (s (g,1) y) = χ g * B x y) :
    ∃ F : V →ₗ[K] W →ₗ[K] K, Balanced r s χ J F ∧ F x y ≠ 0 := by
  let F := ((B.comp (focus hr hj)).flip.comp (focus hs hj)).flip
  have he (x y) : F x y = B (focus hr hj x) (focus hs hj y) := rfl
  refine ⟨F,⟨fun g x y ↦ ?_,fun g hg x y ↦ ?_,fun g hg x y ↦ ?_⟩,?_⟩
  · rw [he,focus_left,focus_left,h,he]
  · rw [he,focus_right _ _ hg,he]
  · rw [he,focus_right _ _ hg,he]
  rwa [he,focus_eq hr hj hx,focus_eq hs hj hy]

end LocalJacquet
end BUFM.LLC
end

end


-- SSelect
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

open Matrix Jacquet Jacquet.Factors Filter Topology
namespace LocalJacquet
open Orbit
variable {G H K V W : Type u} [Group G] [Group H] [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {r : (G × H) →* End K V} {s : (G × H) →* End K W}
    {I : Subgroup G} {J : Subgroup H} {χ : G →* K} {B : V →ₗ[K] W →ₗ[K] K}
    {x : V} {y : W}

def size (r : (G × H) →* End K V) (I : Subgroup G) (J : Subgroup H) (x : V) : ℕ :=
    Module.finrank K (orbit r x ⊓ fixedPt r I J : Submodule K V)

def Detect (r : (G × H) →* End K V) (s : (G × H) →* End K W)
    (I : Subgroup G) (J : Subgroup H) (B : V →ₗ[K] W →ₗ[K] K) (x : V) (y : W) : Prop :=
  ∀ u ∈ orbit r x, u ∈ fixedPt r I J → ∀ v ∈ orbit s y, v ∈ fixedPt s I J →
    B u v ≠ 0 → x ∈ orbit r u

theorem size_lower [FiniteDimensional K (fixedPt r I J)] {u : V} (hu : u ∈ orbit r x) :
    size r I J u ≤ size r I J x ∧
    (x ∈ fixedPt r I J → size r I J x ≤ size r I J u → x ∈ orbit r u) := by
  haveI := FiniteDimensional.of_injective
    (Submodule.inclusion (show orbit r x ⊓ fixedPt r I J ≤ fixedPt r I J from inf_le_right))
    (Submodule.inclusion_injective _)
  have hh := inf_le_inf_right (fixedPt r I J) (Factors.Stable.le (stable r x) hu)
  have h := Submodule.finrank_mono hh
  refine ⟨h,fun hx he ↦ ?_⟩
  have he' := Submodule.eq_of_le_of_finrank_eq hh (le_antisymm h he)
  exact (show x ∈ orbit r u ⊓ fixedPt r I J by rw [he']; exact ⟨here _ _,hx⟩).1

theorem detect [FiniteDimensional K (fixedPt r I J)] [FiniteDimensional K (fixedPt s I J)]
    (hx : x ∈ fixedPt r I J) (hy : y ∈ fixedPt s I J) (hn : B x y ≠ 0) :
    ∃ a b, a ∈ fixedPt r I J ∧ b ∈ fixedPt s I J ∧ B a b ≠ 0 ∧
      Detect r s I J B a b ∧ Detect s r I J B.flip b a := by
  let P (n : ℕ) := ∃ a b, a ∈ fixedPt r I J ∧ b ∈ fixedPt s I J ∧ B a b ≠ 0 ∧
      n = size r I J a + size s I J b
  have h : ∃ n, P n := ⟨_,x,y,hx,hy,hn,rfl⟩
  obtain ⟨a,b,ha,hb,he,hm⟩ := Nat.find_spec h
  refine ⟨a,b,ha,hb,he,?_,?_⟩
  · intro u hu hu' v hv hv' hn'
    have ht := Nat.find_min' h (show P (size r I J u + size s I J v) from
      ⟨u,v,hu',hv',hn',rfl⟩)
    rw [hm] at ht
    have hh := (size_lower (I:=I) (J:=J) hv).1
    exact (size_lower (I:=I) (J:=J) hu).2 ha (by omega)
  intro v hv hv' u hu hu' hn'
  have ht := Nat.find_min' h (show P (size r I J u + size s I J v) from
    ⟨u,v,hu',hv',hn',rfl⟩)
  rw [hm] at ht
  have hh := (size_lower (I:=I) (J:=J) hu).1
  exact (size_lower (I:=I) (J:=J) hv).2 hb (by omega)

end LocalJacquet
end BUFM.LLC
end

end


-- SDetect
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

open Matrix Jacquet Jacquet.Factors Filter Topology
namespace LocalJacquet
open Orbit
variable {G H K V W : Type u} [Group G] [Group H] [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {r : (G × H) →* End K V} {s : (G × H) →* End K W}
    {I : Subgroup G} {J : Subgroup H} {χ : G →* K} {B : V →ₗ[K] W →ₗ[K] K}
    {x : V} {y : W}

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    (hr : LocallyFixed r) (hs : LocallyFixed s)
    (hi : IsCompact (I : Set G)) (hj : IsCompact (J : Set H))

include hr hi hj in
theorem balanced_projection (hB : Balanced r s χ J B)
    (hχ : ∀ g ∈ I, χ g = 1) (hy : y ∈ fixedPt s I J) (x : V) :
    B (Orbit.project (L:=I.prod J) hr (hi.prod hj) x) y = B x y := by
  apply project_value (I:=I.prod J) hr (hi.prod hj) (B.flip y)
  rintro ⟨g,h⟩ ⟨hg,hh⟩ u
  change B (r (g,h) u) y = _
  have he := hB.rule g (r (1,h) u) y
  have hs' : s (g,1) y = y := hy ⟨(g,1),hg,J.one_mem⟩
  rw [hs',hχ g hg,one_mul,hB.left h hh,← End.mul_apply,← map_mul,
    show (g,(1:H)) * (1,h) = (g,h) by simp] at he
  exact he

include hr hs hi hj in
theorem force (hB : Balanced r s χ J B)
    (hχ : ∀ g ∈ I, χ g = 1) (hy : y ∈ fixedPt s I J)
    (he : Detect r s I J B x y)
    {u : V} (hu : u ∈ orbit r x) (hn : x ∉ orbit r u) :
    ∀ v ∈ orbit s y, B u v = 0 := by
  suffices orbit s y ≤ LinearMap.ker (B u) from fun _ h ↦ this h
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨g,h⟩,rfl⟩
  change B u (s (g,h) y) = 0
  let a := r (g⁻¹,1) u
  let b := s (1,h) y
  let p := Orbit.project (L:=I.prod J) hr (hi.prod hj) a
  let q := focus hs hj b
  have hp : p ∈ orbit r u :=
    projects_stable (I:=I.prod J) hr (hi.prod hj) (fun g _ ↦ stable r u g) (move r u _)
  have hp' : p ∈ fixedPt r I J := fun v ↦ (projects (L:=I.prod J) hr (hi.prod hj) a).fixed v.val v.prop
  have hq : q ∈ orbit s y := focus_orbit hs hj _ _
  have hq' : q ∈ fixedPt s I J := focus_fixed hs hj h hy
  have hz : B p q = 0 := by
    by_contra hh
    exact hn ((Factors.Stable.le (stable r u) hp)
      (he _ (Factors.Stable.le (stable r x) hu hp) hp' _ hq hq' hh))
  have hh : B a q = B a b :=
    project_value (hs.pull (MonoidHom.inr G H) (continuous_const.prodMk continuous_id))
      hj (B a) (fun g hg w ↦ hB.right g hg a w) b
  have hz' : B a b = 0 := hh.symm.trans ((balanced_projection hr hi hj hB hχ hq' a).symm.trans hz)
  have ht := hB.rule g a b
  rw [hz',mul_zero] at ht
  have ha : r (g,1) a = u := by
    unfold a
    rw [← End.mul_apply,← map_mul,show (g,(1:H))*(g⁻¹,1) = 1 by simp,map_one,End.one_apply]
  unfold b at ht
  rwa [ha,← End.mul_apply,← map_mul,show (g,(1:H))*(1,h) = (g,h) by simp] at ht

end LocalJacquet
end BUFM.LLC
end

end


-- SExtract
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

open Matrix Jacquet Jacquet.Factors Filter Topology
namespace LocalJacquet
open Orbit
variable {G H K V W : Type u} [Group G] [Group H] [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {r : (G × H) →* End K V} {s : (G × H) →* End K W}
    {I : Subgroup G} {J : Subgroup H} {χ : G →* K} {B : V →ₗ[K] W →ₗ[K] K}
    {x : V} {y : W}

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    (hr : LocallyFixed r) (hs : LocallyFixed s)
    (hi : IsCompact (I : Set G)) (hj : IsCompact (J : Set H))

def invisible (r : (G × H) →* End K V) (B : V →ₗ[K] W →ₗ[K] K) (D : Submodule K W) :
    Submodule K V where
  carrier := {z | ∀ g v, v ∈ D → B (r g z) v = 0}
  zero_mem' := fun _ _ _ ↦ by simp
  add_mem' := fun {_ _} hx hy g v hv ↦ by
    rw [map_add,map_add,LinearMap.add_apply,hx g v hv,hy g v hv,add_zero]
  smul_mem' := fun a _ hx g v hv ↦ by
    rw [map_smul,map_smul,LinearMap.smul_apply,hx g v hv,smul_zero]

open Mackey
include hr in
theorem effective (hn : B x y ≠ 0) (h : ∀ u ∈ orbit r x, x ∉ orbit r u →
      ∀ v ∈ orbit s y, B u v = 0) :
    ∃ (U : Type u) (_ : AddCommGroup U) (_ : Module K U) (t : (G × H) →* End K U),
      Nontrivial U ∧ LocallyFixed t ∧ Simple t ∧ ∃ M : Member r t,
      M.A = orbit r x ∧ ∀ u ∈ M.kernel, ∀ v ∈ orbit s y, B u v = 0 := by
  let C := orbit r x
  let D := orbit s y
  let A := C ⊓ invisible r B D
  have ha : Stable r A := by
    intro g z hz
    refine ⟨stable r x g _ hz.1,fun k v hv ↦ ?_⟩
    rw [← End.mul_apply,← map_mul]
    exact hz.2 (k*g) _ hv
  have he : A < C := by
    refine lt_of_le_of_ne inf_le_left (fun e ↦ hn ?_)
    have hh : x ∈ A := e.symm ▸ here _ _
    simpa using hh.2 1 _ (here s y)
  obtain ⟨U,au,mu,t,nt,ht,it,M,hk,hl⟩ := Layers.interval hr ha (stable r x) he
  obtain ⟨z,hz,hz'⟩ := M.ne
  have hz'' : x ∈ orbit r z := by
    by_contra hx
    have hh : z ∈ A := by
      refine ⟨hl hz,fun g ↦ h _ (stable r x g _ (hl hz)) (fun he ↦ ?_)⟩
      exact hx (Factors.Stable.le (stable r z) (move _ _ _) he)
    exact hz' (hk hh).2
  have hM : M.A = orbit r x := le_antisymm hl
    (Factors.Stable.le M.stable (Factors.Stable.le M.stable hz hz''))
  refine ⟨U,au,mu,t,nt,ht,it,M,hM,fun u hu ↦ h u (hl hu.1) (fun hh ↦ ?_)⟩
  have hx := Factors.Stable.le M.kernel_stable hu hh
  exact hz' (Factors.Stable.le M.kernel_stable hx (hl hz)).2

end LocalJacquet
end BUFM.LLC
end

end


-- SMatch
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

open Matrix Jacquet Jacquet.Factors Filter Topology
namespace LocalJacquet
open Orbit
variable {G H K V W : Type u} [Group G] [Group H] [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {r : (G × H) →* End K V} {s : (G × H) →* End K W}
    {I : Subgroup G} {J : Subgroup H} {χ : G →* K} {B : V →ₗ[K] W →ₗ[K] K}
    {x : V} {y : W}

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    (hr : LocallyFixed r) (hs : LocallyFixed s)
    (hi : IsCompact (I : Set G)) (hj : IsCompact (J : Set H))

open Mackey
variable {U Z : Type u} [AddCommGroup U] [Module K U] [AddCommGroup Z] [Module K Z]
    {t : (G × H) →* End K U} {u : (G × H) →* End K Z}

def Overlap (r : (G × H) →* End K V) (s : (G × H) →* End K W) (χ : G →* K) : Prop :=
  ∃ B : V →ₗ[K] W →ₗ[K] K, B ≠ 0 ∧ ∀ g x y, B (r (g,1) x) (s (g,1) y) = χ g * B x y

theorem matched (hB : Balanced r s χ J B) (hn : B x y ≠ 0)
    (ht : Simple t) (hu : Simple u)
    (M : Member r t) (hM : M.A = orbit r x)
    (hk : ∀ a ∈ M.kernel, ∀ b ∈ orbit s y, B a b = 0)
    (N : Member s u) (hN : N.A = orbit s y)
    (hl : ∀ b ∈ N.kernel, ∀ a ∈ orbit r x, B a b = 0) :
    Overlap t u χ := by
  let p := M.p.comp M.A.subtype
  let q := N.p.comp N.A.subtype
  let F := ((B.comp M.A.subtype).flip.comp N.A.subtype).flip
  have hp : Function.Surjective p := by
    intro v
    obtain ⟨a,ha,rfl⟩ := Layers.surj M ht v
    exact ⟨⟨_,ha⟩,rfl⟩
  have hq : Function.Surjective q := by
    intro v
    obtain ⟨b,hb,rfl⟩ := Layers.surj N hu v
    exact ⟨⟨_,hb⟩,rfl⟩
  have he (b : N.A) : LinearMap.ker p ≤ LinearMap.ker (F.flip b) :=
    fun a ha ↦ hk _ ⟨a.prop,ha⟩ _ (hN ▸ b.prop)
  have hf (a : M.A) : LinearMap.ker q ≤ LinearMap.ker (F a) :=
    fun b hb ↦ hl _ ⟨b.prop,hb⟩ _ (hM ▸ a.prop)
  obtain ⟨D,hD⟩ := descend_form hp hq he hf
  have hd (a) (ha : a ∈ M.A) (b) (hb : b ∈ N.A) : D (M.p a) (N.p b) = B a b :=
    hD ⟨_,ha⟩ ⟨_,hb⟩
  refine ⟨D,fun h ↦ hn ?_,fun g a b ↦ ?_⟩
  · rw [← hd _ (hM.symm ▸ here r x) _ (hN.symm ▸ here s y),h]; rfl
  obtain ⟨a,ha,rfl⟩ := Layers.surj M ht a
  obtain ⟨b,hb,rfl⟩ := Layers.surj N hu b
  rw [← M.law _ _ ha,← N.law _ _ hb,hd _ (M.stable _ _ ha) _ (N.stable _ _ hb),
    hd _ ha _ hb,hB.rule]

include hr hs hi hj in
theorem select_factors
    [FiniteDimensional K (fixedPt r I J)] [FiniteDimensional K (fixedPt s I J)]
    (hχ : ∀ g ∈ I, χ g = 1) (hx : x ∈ fixedPt r I J) (hy : y ∈ fixedPt s I J)
    (hn : B x y ≠ 0) (h : ∀ g x y, B (r (g,1) x) (s (g,1) y) = χ g * B x y) :
    ∃ (U : Type u) (_ : AddCommGroup U) (_ : Module K U) (t : (G × H) →* End K U)
      (Z : Type u) (_ : AddCommGroup Z) (_ : Module K Z) (u : (G × H) →* End K Z),
      Nontrivial U ∧ LocallyFixed t ∧ Simple t ∧ Nonempty (Member r t) ∧
      Nontrivial Z ∧ LocallyFixed u ∧ Simple u ∧ Nonempty (Member s u) ∧ Overlap t u χ := by
  obtain ⟨F,hF,hf⟩ := balance hr hs hj hx hy hn h
  obtain ⟨a,b,ha,hb,he,h₁,h₂⟩ := detect hx hy hf
  obtain ⟨U,au,mu,t,nt,ht,it,M,hM,hk⟩ := effective hr he (fun u ↦ force (u:=u) hr hs hi hj hF hχ hb h₁)
  obtain ⟨Z,az,mz,u,nu,hu,iu,N,hN,hl⟩ := effective hs (B:=F.flip) (x:=b) (y:=a) he
    (fun u ↦ force (u:=u) hs hr hi hj hF.flip hχ ha h₂)
  exact ⟨U,au,mu,t,Z,az,mz,u,nt,ht,it,⟨M⟩,nu,hu,iu,⟨N⟩,
    matched hF he it iu M hM hk N hN hl⟩

#print axioms select_factors

end LocalJacquet
end BUFM.LLC
end

end


-- SReady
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

open Matrix Jacquet Jacquet.Factors Filter Topology
namespace LocalJacquet
open Orbit
variable {G H K V W : Type u} [Group G] [Group H] [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {r : (G × H) →* End K V} {s : (G × H) →* End K W}
    {I : Subgroup G} {J : Subgroup H} {χ : G →* K} {B : V →ₗ[K] W →ₗ[K] K}
    {x : V} {y : W}

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    (hr : LocallyFixed r) (hs : LocallyFixed s)
    (hi : IsCompact (I : Set G)) (hj : IsCompact (J : Set H))

open Mackey Control Control.Panel PositiveBG.PlaceRing

include hr in
theorem admissible_member {t : (G × H) →* End K W} (ha : Admissible r)
    (hs : Simple t) (M : Member r t) : Admissible t := by
  intro J ho hc
  let p := M.p.comp M.A.subtype
  let f : Preserved r M.A := M.stable
  have hh : LocallyFixed f.subaction := by
    intro a
    filter_upwards [hr a.val] with g hg
    exact Subtype.ext hg
  have hle : FixSpace (t.comp J.subtype) ≤ (FixSpace (r.comp J.subtype)).map M.p := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := Layers.surj M hs w
    obtain ⟨a,hf,he⟩ := fixed_lift (hh.compact J hc) p ⟨_,hv⟩
      (fun g ↦ (M.law _ _ hv).trans (hw g))
    exact ⟨_,fun g ↦ congrArg (fun z : M.A ↦ z.val) (hf g),he⟩
  haveI := ha J ho hc
  exact FiniteDimensional.of_injective (Submodule.inclusion hle)
    (Submodule.inclusion_injective _)

variable {ι θ : Type u} [Fintype ι] [LinearOrder ι] [Fintype θ] [LinearOrder θ]
    {P : Panel.Place.{u}} (T : PanelTopology P)

theorem levels (A : Set (GL ι P.F × GL θ P.F))
    (ha : letI := T.top; A ∈ 𝓝 (1:GL ι P.F × GL θ P.F)) :
    letI := T.top
    ∃ I : Subgroup (GL ι P.F), ∃ J : Subgroup (GL θ P.F),
      IsOpen (I : Set (GL ι P.F)) ∧ IsOpen (J : Set (GL θ P.F)) ∧
      IsCompact (I : Set (GL ι P.F)) ∧ IsCompact (J : Set (GL θ P.F)) ∧
      I ≤ P.hyp ι ∧ (I.prod J : Set (GL ι P.F × GL θ P.F)) ⊆ A := by
  letI := T.top
  obtain ⟨U,hu,V,hv,hh⟩ := mem_nhds_prod_iff.mp ha
  have he : IsOpen (P.hyp ι : Set (GL ι P.F)) := (T.open_gl ι).isOpen_range
  obtain ⟨I,hi,hi',hu'⟩ := smaller T (inter_mem hu (he.mem_nhds (P.hyp ι).one_mem))
  obtain ⟨J,hj,hj',hv'⟩ := smaller T hv
  exact ⟨I,J,hi,hj,hi',hj',fun x hx ↦ (hu' hx).2,
    fun g hg ↦ hh ⟨(hu' hg.1).1,hv' hg.2⟩⟩

variable {a : (GL ι P.F × GL θ P.F) →* End K V}
    {b : (GL ι P.F × GL θ P.F) →* End K W}
    {c : GL ι P.F →* K}
theorem match_overlap (ha : letI := T.top; letI := T.ring; LocallyFixed a)
    (hb : letI := T.top; letI := T.ring; LocallyFixed b)
    (hA : letI := T.top; Admissible a) (hB : letI := T.top; Admissible b)
    (hc : ∀ g ∈ P.hyp ι, c g = 1) (h : Overlap a b c) :
    letI := T.top
    letI := T.ring
    ∃ (U : Type u) (_ : AddCommGroup U) (_ : Module K U) (t : (GL ι P.F × GL θ P.F) →* End K U)
      (Z : Type u) (_ : AddCommGroup Z) (_ : Module K Z) (u : (GL ι P.F × GL θ P.F) →* End K Z),
      Nontrivial U ∧ LocallyFixed t ∧ Simple t ∧ Admissible t ∧ Nonempty (Member a t) ∧
      Nontrivial Z ∧ LocallyFixed u ∧ Simple u ∧ Admissible u ∧ Nonempty (Member b u) ∧
      Overlap t u c := by
  letI := T.top
  letI := T.ring
  letI := T.sep
  obtain ⟨D,hn,he⟩ := h
  obtain ⟨x,y,hxy⟩ : ∃ x y, D x y ≠ 0 := by
    by_contra! h
    exact hn (LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ h x y)
  obtain ⟨I,J,hi,hj,hi',hj',hle,hh⟩ := levels T _ (inter_mem (ha x) (hb y))
  have ho : IsOpen (I.prod J : Set (GL ι P.F × GL θ P.F)) := hi.prod hj
  have hk : IsCompact (I.prod J : Set (GL ι P.F × GL θ P.F)) := hi'.prod hj'
  letI := hA (I.prod J) ho hk
  letI := hB (I.prod J) ho hk
  have hx : x ∈ fixedPt a I J := fun g ↦ (hh g.prop).1
  have hy : y ∈ fixedPt b I J := fun g ↦ (hh g.prop).2
  obtain ⟨U,au,mu,t,Z,az,mz,u,nt,ht,it,⟨M⟩,nu,hu,iu,⟨N⟩,h⟩ :=
    select_factors ha hb hi' hj' (fun g hg ↦ hc _ (hle hg)) hx hy hxy he
  exact ⟨U,au,mu,t,Z,az,mz,u,nt,ht,it,admissible_member ha hA it M,⟨M⟩,
    nu,hu,iu,admissible_member hb hB iu N,⟨N⟩,h⟩

#print axioms match_overlap
end LocalJacquet
end BUFM.LLC
end

end


-- SHighest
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
  {s : GL ι P.F →* End K W}
  {q : V →ₗ[K] W}

open Orbit Mackey
variable {ψ : Multiplicative P.F →* Kˣ} {B : V →ₗ[K] W →ₗ[K] K}

theorem first_cut (h : i < j) : ProperCut (initial j) :=
  ⟨⟨⟨i,h⟩,⟨j,lt_irrefl j⟩⟩,fun _ _ e ha ↦ e.trans_lt (show _ < j from ha)⟩

theorem smooth_simple
    (hr : letI := T.top; letI := T.ring; Panel.Frame.IrreducibleSmooth (P:=P) r) :
    letI := T.top
    letI := T.ring
    LocallyFixed r := by
  letI := T.top
  letI := T.ring
  intro x
  obtain ⟨U,hU⟩ := hr.smooth x
  filter_upwards [U.mem_nhds_one] with g hg
  exact hU _ hg

include l in
theorem derivative_overlap [IsAlgClosed K]
    (hψ : Spectral.smooth T ψ) (hn : ψ ≠ 1)
    (hr : letI := T.top; letI := T.ring; LocallyFixed r)
    (hs : letI := T.top; letI := T.ring; LocallyFixed s)
    (hj : Root.Last r ψ j)
    (hi : ∀ g x w, B (r g x) (s g w) = B x w)
    (hB : ∀ x ≠ 0, ∃ w, B x w ≠ 0) :
    Overlap (levi (initial j) r) (levi (initial j) s)
      ((modulus K d : GL (Before j) P.F →* K)^(above j)) := by
  obtain ⟨F,hF,h₁,h₂,h₃⟩ := highest T d l hψ hn hr hs hj hi hB
  let A := Delta r (radical (initial j) P.F)
  let D := Delta s (radical (initial j) P.F)
  obtain ⟨Y,hY⟩ := descend_form (B:=F) A.mkQ_surjective D.mkQ_surjective
    (fun w ↦ by rw [Submodule.ker_mkQ]; exact h₁ w)
    (fun x ↦ by rw [Submodule.ker_mkQ]; exact h₂ x)
  refine ⟨Y,fun h ↦ hF ?_,?_⟩
  · ext x w
    rw [← hY,h]; rfl
  intro g x w
  obtain ⟨x,rfl⟩ := A.mkQ_surjective x
  obtain ⟨w,rfl⟩ := D.mkQ_surjective w
  change Y (A.mkQ (r (frame j P.F g) x)) (D.mkQ (s (frame j P.F g) w)) =
      (modulus K d g) ^ (above j) * Y (A.mkQ x) (D.mkQ w)
  rw [hY,hY,h₃]

include l in
theorem common_factor [Nonempty ι] [IsAlgClosed K] [Uncountable K]
    (hψ : Spectral.smooth T ψ) (hn : ψ ≠ 1)
    (hr : letI := T.top; letI := T.ring; Panel.Frame.IrreducibleSmooth (P:=P) r)
    (hs : letI := T.top; letI := T.ring; Panel.Frame.IrreducibleSmooth (P:=P) s)
    (hj : Root.Last r ψ j) (h : i < j)
    (hi : ∀ g x w, B (r g x) (s g w) = B x w)
    (hB : ∀ x ≠ 0, ∃ w, B x w ≠ 0) :
    letI := T.top
    letI := T.ring
    ∃ (U : Type u) (_ : AddCommGroup U) (_ : Module K U)
      (t : Grp (initial j) P.F →* End K U)
      (Z : Type u) (_ : AddCommGroup Z) (_ : Module K Z) (u : Grp (initial j) P.F →* End K Z),
      Nontrivial U ∧ LocallyFixed t ∧ Simple t ∧ Admissible t ∧ Nonempty (Member (levi (initial j) r) t) ∧
      Nontrivial Z ∧ LocallyFixed u ∧ Simple u ∧ Admissible u ∧ Nonempty (Member (levi (initial j) s) u) ∧
      Overlap t u ((modulus K d : GL (Before j) P.F →* K)^(above j)) := by
  have hr' := smooth_simple T hr
  have hs' := smooth_simple T hs
  have hh := derivative_overlap T d l hψ hn hr' hs' hj hi hB
  have h₁ := through (initial j) r
  have h₂ := through (initial j) s
  apply match_overlap T (smooth T h₁ hr') (smooth T h₂ hs')
    (finite T d l (first_cut h) h₁ hr) (finite T d l (first_cut h) h₂ hs) _ hh
  intro g hg
  rw [MonoidHom.pow_apply,mod_hyp K d hg,one_pow]

#print axioms common_factor

end LocalJacquet
end BUFM.LLC
end

end


-- SBinary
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

open Jacquet.Parabolic Blocks
namespace Binary

abbrev α : Side.{u} := ⟨false⟩
abbrev β : Side.{u} := ⟨true⟩

def coord (S : Set ι) : Side.{u} → Type u
| ⟨false⟩ => ↥S
| ⟨true⟩ => ↥Sᶜ

instance ordered (S : Set ι) (i : Side.{u}) : LinearOrder (coord S i) :=
  match i with
  | ⟨false⟩ => inferInstanceAs (LinearOrder ↥S)
  | ⟨true⟩ => inferInstanceAs (LinearOrder ↥Sᶜ)

instance counted (S : Set ι) (i : Side.{u}) : Fintype (coord S i) :=
  match i with
  | ⟨false⟩ => inferInstanceAs (Fintype ↥S)
  | ⟨true⟩ => inferInstanceAs (Fintype ↥Sᶜ)

theorem pos (hs : ProperCut S) (i : Side.{u}) : Nonempty (coord S i) := by
  rcases i with ⟨_|_⟩
  · obtain ⟨x,hx⟩ := hs.1.1
    exact ⟨(⟨x,hx⟩ : ↥S)⟩
  obtain ⟨x,hx⟩ := hs.1.2
  exact ⟨(⟨x,hx⟩ : ↥Sᶜ)⟩

def repartition (S : Set ι) : (↥S ⊕ ↥Sᶜ) ≃ (Σ t, coord S t) where
  toFun := Sum.elim (fun x ↦ ⟨α,x⟩) (fun x ↦ ⟨β,x⟩)
  invFun := fun t ↦ match t with
    | ⟨⟨false⟩,x⟩ => Sum.inl x
    | ⟨⟨true⟩,x⟩ => Sum.inr x
  left_inv := by rintro (x|x) <;> rfl
  right_inv := by rintro ⟨⟨_|_⟩,x⟩ <;> rfl

def pair (hs : ProperCut S) : Blocks ι (coord S) where
  e := (Equiv.Set.sumCompl S).symm.trans (repartition S)
  sorted := by
    intro a b h
    obtain ⟨i,rfl⟩ := (Equiv.Set.sumCompl S).surjective a
    obtain ⟨j,rfl⟩ := (Equiv.Set.sumCompl S).surjective b
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
    rcases i with i|i <;> rcases j with j|j
    · exact le_rfl
    · exact (show false ≤ true by decide)
    · exact False.elim (i.prop (hs.2 h j.prop))
    exact le_rfl

theorem pair_row (hs : ProperCut S) (i : ↥S) :
    (pair hs).row α i = i.val := rfl

theorem pair_row' (hs : ProperCut S) (i : ↥Sᶜ) :
    (pair hs).row β i = i.val := rfl

theorem detag (hs : ProperCut S) (i : ↥S) : (pair hs).tag i = α :=
  (pair hs).tag_row α i

theorem detag' (hs : ProperCut S) (i : ↥Sᶜ) : (pair hs).tag i = β :=
  (pair hs).tag_row β i

abbrev Parts (S : Set ι) (F : Type u) [Field F] :=
  ∀ i : Side.{u}, GL (coord S i) F

def unpack (S : Set ι) (F : Type u) [Field F] : Parts S F ≃* Grp S F where
  toFun g := (g α,g β)
  invFun g := fun t ↦ match t with
    | ⟨false⟩ => g.1
    | ⟨true⟩ => g.2
  left_inv g := by funext t; rcases t with ⟨_|_⟩ <;> rfl
  right_inv g := rfl
  map_mul' _ _ := rfl

theorem join (hs : ProperCut S) (g : Parts S P.F) :
    ((pair hs).put P g).val = block S P.F (unpack S P.F g) := by
  apply Units.ext
  apply Matrix.ext
  refine split_index (S:=S) ?_ ?_
  · intro i
    refine split_index (S:=S) ?_ ?_
    · intro j
      rw [valLL]
      exact congrArg (fun h ↦ (h : GL (coord S α) P.F).val i j)
        ((pair hs).project_put P g α)
    intro j
    rw [valLR]
    change blockDiagonal' (fun k ↦ (g k).val) ((pair hs).e i) ((pair hs).e j) = 0
    rw [blockDiagonal'_apply]
    exact dif_neg (show (pair hs).tag i ≠ (pair hs).tag j by rw [detag,detag']; decide)
  intro i
  refine split_index (S:=S) ?_ ?_
  · intro j
    rw [valRL]
    change blockDiagonal' (fun k ↦ (g k).val) ((pair hs).e i) ((pair hs).e j) = 0
    rw [blockDiagonal'_apply]
    exact dif_neg (show (pair hs).tag i ≠ (pair hs).tag j by rw [detag',detag]; decide)
  intro j
  rw [valRR]
  exact congrArg (fun h ↦ (h : GL (coord S β) P.F).val i j)
    ((pair hs).project_put P g β)

end Binary
end LocalJacquet
end BUFM.LLC
end

end


-- SCompact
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

open Jacquet.Parabolic Blocks
namespace Binary

variable {V W : Type u} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {r : Grp S P.F →* End K V} {s : Grp S P.F →* End K W}

abbrev both (r : Grp S P.F →* End K V) :=
  r.comp (unpack S P.F).toMonoidHom

theorem slot₀ (r : Grp S P.F →* End K V) (g : GL ↥S P.F) :
    slot (both r) α g = r (g,1) := by
  apply congrArg r
  apply Prod.ext
  · exact Pi.mulSingle_eq_same (f:=fun i ↦ GL (coord S i) P.F) α g
  exact Pi.mulSingle_eq_of_ne (f:=fun i ↦ GL (coord S i) P.F) (show β ≠ α by decide) g

theorem slot₁ (r : Grp S P.F →* End K V) (g : GL ↥Sᶜ P.F) :
    slot (both r) β g = r (1,g) := by
  apply congrArg r
  apply Prod.ext
  · exact Pi.mulSingle_eq_of_ne (f:=fun i ↦ GL (coord S i) P.F) (show α ≠ β by decide) g
  exact Pi.mulSingle_eq_same (f:=fun i ↦ GL (coord S i) P.F) β g

theorem both_simple (h : Simple r) : Simple (both r) := by
  intro A hA
  apply h A
  intro g
  obtain ⟨v,rfl⟩ := (unpack S P.F).surjective g
  exact hA v

theorem both_fixed (hr : letI := T.top; letI := T.ring; LocallyFixed r) :
    letI := T.top
    letI := T.ring
    LocallyFixed (both r) := by
  letI := T.top
  letI := T.ring
  exact hr.pull _ ((continuous_apply α).prodMk (continuous_apply β))

theorem both_finite (h : letI := T.top; Admissible r)
    {U : ∀ i, Subgroup (GL (coord S i) P.F)}
    (ho : letI := T.top; ∀ i, IsOpen (U i : Set (GL (coord S i) P.F)))
    (hk : letI := T.top; ∀ i, IsCompact (U i : Set (GL (coord S i) P.F))) :
    FiniteDimensional K (Factors.fixed (both r) U) := by
  letI := T.top
  let I : Subgroup (GL ↥S P.F) := U α
  let J : Subgroup (GL ↥Sᶜ P.F) := U β
  letI := h (I.prod J) ((ho α).prod (ho β)) ((hk α).prod (hk β))
  refine Submodule.finiteDimensional_of_le (show Factors.fixed (both r) U ≤ fixedPt r I J from ?_)
  intro x hx
  rintro ⟨⟨g,h⟩,hg,hh⟩
  have h₁ := hx α g hg
  have h₂ := hx β h hh
  rw [slot₀] at h₁
  rw [slot₁] at h₂
  change r (g,h) x = x
  rw [show (g,h) = (g,1)*(1,h) by simp,map_mul,End.mul_apply,h₂,h₁]

theorem generator [CharZero K] [IsAlgClosed K] [Nontrivial V]
    (hr : letI := T.top; letI := T.ring; LocallyFixed r)
    (ha : letI := T.top; Admissible r)
    (hs : Simple r) :
    ∃ x : V, x ≠ 0 ∧ ∀ i, ProductFactor.Absolute (inSlot (both r) x i).subaction := by
  letI := T.top
  letI := T.ring
  obtain ⟨x,hx⟩ := exists_ne (0:V)
  have hl (i) := Slot.local_action (D:=coord S) (P:=P) T (both_fixed T hr) i
  choose U ho hk he using fun i ↦ Slot.compact_open (P:=P) T (hl i) x
  obtain ⟨y,hy,h,hh,_⟩ := (both_simple hs).decompose (fun i ↦
    (hl i).compact _ (hk i)) (both_finite T ha ho hk) he hx
  exact ⟨y,hy,h⟩

end Binary
end LocalJacquet
end BUFM.LLC
end

end


-- SBilinear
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

open Jacquet.Parabolic Blocks
namespace Binary

variable {V W : Type u} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {r : Grp S P.F →* End K V} {s : Grp S P.F →* End K W}

def PairedAt {G : Type u} [Group G] (r : G →* End K V) (s : G →* End K W) (χ : G →* K) : Prop :=
  ∃ B : V →ₗ[K] W →ₗ[K] K, B ≠ 0 ∧ ∀ g x y, B (r g x) (s g y) = χ g * B x y

section
variable {G : Type u} [Group G] {a : G →* End K V} {b : G →* End K W}
    {x : V} {y : W}

theorem some_value (ha : Simple a) (hb : Simple b) (hx : x ≠ 0) (hy : y ≠ 0)
    {B : V →ₗ[K] W →ₗ[K] K} (hn : B ≠ 0) : ∃ g h, B (a g x) (b h y) ≠ 0 := by
  by_contra! h
  have he (g : G) : orbit b y ≤ LinearMap.ker (B (a g x)) :=
    Submodule.span_le.mpr (by rintro _ ⟨k,rfl⟩; exact h g k)
  have hh : orbit a x ≤ LinearMap.ker B := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact LinearMap.ext fun w ↦ he g (hb.all hy w)
  exact hn (LinearMap.ext fun z ↦ hh (ha.all hx z))

theorem PairedAt.detect {χ : G →* K} (ha : Simple a)
    {B : V →ₗ[K] W →ₗ[K] K} (hn : B ≠ 0) (h : ∀ g x y, B (a g x) (b g y) = χ g * B x y)
    (hx : x ≠ 0) : ∃ w, B x w ≠ 0 := by
  by_contra! ht
  have he : orbit a x ≤ LinearMap.ker B := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    apply LinearMap.ext
    intro y
    have hh := h g x (b g⁻¹ y)
    rw [ht,mul_zero,← End.mul_apply,← map_mul,mul_inv_cancel,map_one,End.one_apply] at hh
    exact hh
  exact hn (LinearMap.ext fun z ↦ he (ha.all hx z))

end

abbrev component (r : Grp S P.F →* End K V) (x : V) (i : Side.{u}) :=
  (inSlot (both r) x i).subaction

def input (r : Grp S P.F →* End K V) (x : V) (h : GL ↥Sᶜ P.F) :
    orbit (slot (both r) α) x →ₗ[K] V :=
  (r (1,h)).comp (orbit (slot (both r) α) x).subtype

theorem input_action (x : V) (h : GL ↥Sᶜ P.F) (g : GL ↥S P.F) (v) :
    input r x h (component r x α g v) = r (g,1) (input r x h v) := by
  change r (1,h) (slot (both r) α g v.val) = r (g,1) (r (1,h) v.val)
  rw [slot₀,← End.mul_apply,← End.mul_apply,← map_mul,← map_mul]
  simp

theorem input_survives (x : V) (g : Grp S P.F) :
    ∃ z, input r x g.2 z = r g x := by
  refine ⟨⟨_,move (slot (both r) α) x g.1⟩,?_⟩
  change r (1,g.2) (slot (both r) α g.1 x) = _
  rw [slot₀,← End.mul_apply,← map_mul,show ((1:GL ↥S P.F),g.2)*(g.1,1) = g by simp]

theorem paired_at [CharZero K] (hr : Simple r) (hs : Simple s)
    {x : V} {y : W} (hx : x ≠ 0) (hy : y ≠ 0)
    {χ : GL ↥S P.F →* K} (h : Overlap r s χ) :
    PairedAt (component r x α) (component s y α) χ := by
  obtain ⟨B,hn,hB⟩ := h
  obtain ⟨g,k,hg⟩ := some_value hr hs hx hy hn
  obtain ⟨a,ha⟩ := input_survives (r:=r) x g
  obtain ⟨b,hb⟩ := input_survives (r:=s) y k
  let F := ((B.comp (input r x g.2)).flip.comp (input s y k.2)).flip
  have he (u v) : F u v = B (input r x g.2 u) (input s y k.2 v) := rfl
  refine ⟨F,fun hh ↦ hg ?_,fun z u v ↦ ?_⟩
  · rw [← ha,← hb,← he,hh]; rfl
  rw [he,input_action,input_action,hB,he]
  rfl

end Binary
end LocalJacquet
end BUFM.LLC
end

end


-- SBridge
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

open Jacquet.Parabolic Blocks
namespace Binary

variable {V W : Type u} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {r : Grp S P.F →* End K V} {s : Grp S P.F →* End K W}

variable (hc : ProperCut S)
open Nested
def factors (P : Panel.Place.{u}) : (pair hc).group P →* Grp S P.F :=
  (unpack S P.F).toMonoidHom.comp (tuple (pair hc) P)

theorem in_radical {g : GL ι P.F} (h : g ∈ (pair hc).unipotentPart P) :
    g ∈ radical S P.F := by
  have hh := ((pair hc).entry_rule g).mp h
  apply radical_iff.mpr
  intro i j h'
  by_cases he : i=j
  · subst j
    rw [hh.2,Matrix.one_apply_eq]
  have ht : (pair hc).tag j ≤ (pair hc).tag i := by
    rcases h' with hi|hj
    · rw [show (pair hc).tag i = β from detag' hc ⟨i,hi⟩]
      generalize (pair hc).tag j = k
      rcases k with ⟨_|_⟩ <;> decide
    rw [show (pair hc).tag j = α from detag hc ⟨j,hj⟩]
    generalize (pair hc).tag i = k
    rcases k with ⟨_|_⟩ <;> decide
  rw [hh.1 _ _ ht (Ne.symm he),Matrix.one_apply_ne he]

theorem factor_action [CharZero K] {a : GL ι P.F →* End K V}
    (g : (pair hc).group P) (x : V) :
    (Delta a (radical S P.F)).mkQ (a g.val x) =
      levi S a (factors hc P g) ((Delta a (radical S P.F)).mkQ x) := by
  let m := tuple (pair hc) P g
  let v := (pair hc).put P m
  have he : g.val * v.val⁻¹ ∈ (pair hc).unipotentPart P := by
    rw [← Subgroup.coe_inv,← Subgroup.coe_mul]
    apply ((pair hc).mem_unipotentPart (P:=P) _).mpr
    refine ⟨(g*v⁻¹).prop,fun j ↦ ?_⟩
    change (pair hc).project P j (g*v⁻¹) = 1
    rw [map_mul,map_inv,show (pair hc).project P j v = _ from
      (pair hc).project_put P m j]
    exact mul_inv_cancel _
  have h := (through S a).inv _ (in_radical hc he) (a v.val x)
  rw [← End.mul_apply,← map_mul,inv_mul_cancel_right] at h
  rw [h,← (through S a).law]
  exact congrArg (fun y ↦ (Delta a (radical S P.F)).mkQ (a y x)) (join hc m)

theorem as_member [CharZero K] {a : GL ι P.F →* End K W} (M : Member (levi S a) r) :
    Nonempty (Member (a.comp ((pair hc).group P).subtype) ((both r).comp (tuple (pair hc) P))) := by
  let q := (Delta a (radical S P.F)).mkQ
  refine ⟨M.A.comap q,?_,M.p.comp q,?_,?_,fun _ _ ↦ trivial⟩
  · intro g w hw
    change q (a g.val w) ∈ M.A
    rw [show q (a g.val w) = _ from factor_action hc g w]
    exact M.stable _ _ hw
  · intro g w hw
    change M.p (q (a g.val w)) = r (factors hc P g) (M.p (q w))
    rw [show q (a g.val w) = _ from factor_action hc g w]
    exact M.law _ _ hw
  obtain ⟨x,hx,hn⟩ := M.ne
  obtain ⟨w,rfl⟩ := (Delta a (radical S P.F)).mkQ_surjective x
  exact ⟨w,hx,hn⟩

end Binary
end LocalJacquet
end BUFM.LLC
end

end


-- SShift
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

open Jacquet.Parabolic Blocks
namespace Binary

variable {V W : Type u} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {r : Grp S P.F →* End K V} {s : Grp S P.F →* End K W}

def adjust (S : Set ι) (i : Side.{u}) : ℤ :=
  if i=α then (Fintype.card ↥Sᶜ : ℤ) else -(Fintype.card ↥S : ℤ)

theorem degree_zero (S : Set ι) (m : Side.{u} → ℤ) :
    normalizedDegree (fun i ↦ Fintype.card (coord S i)) (adjust S) m = 0 := by
  have hh (f : Side.{u} → ℤ) : (∑ i, f i) = f α + f β := by
    have hu : (Finset.univ : Finset Side.{u}) = {α,β} := by
      ext i
      rcases i with ⟨_|_⟩ <;> decide
    rw [hu,Finset.sum_insert (by decide),Finset.sum_singleton]
  have ht : α < (β : Side.{u}) := by decide
  simp only [normalizedDegree,modulusDegree,hh,lt_self_iff_false,if_false,if_pos ht,
    if_neg (not_lt.mpr ht.le),adjust,if_pos rfl,if_neg ht.ne']
  change (0 + ((Fintype.card ↥S : ℤ) * m β - (Fintype.card ↥Sᶜ : ℤ) * m α) + (0+0)) +
    ((Fintype.card ↥Sᶜ : ℤ)*m α + -(Fintype.card ↥S : ℤ)*m β) = 0
  ring

theorem norm_zero (hc : ProperCut S) (g : (pair hc).group P) :
    (pair hc).normalize P d (adjust S) g = 1 :=
  congrArg ofAdd (degree_zero S _)

open Nested
variable (hc : ProperCut S) (μ : Multiplicative ℤ →* Kˣ)
    (L : ∀ i, CompactModule K (P.hyp (coord S i)))
    (a : ∀ i, GL (coord S i) P.F →* End K (L i).space)
    {t : GL ι P.F →* End K W} {x : V}
open scoped TensorProduct

theorem realized [CharZero K] (M : Member (levi S t) r) (hr : Simple r) (hx : x ≠ 0)
    (ha : ∀ i, ProductFactor.Absolute (component r x i))
    (f : ∀ i, ↥(orbit (slot (both r) i) x) ≃ₗ[K] (L i).space)
    (he : ∀ i g v, f i (component r x i g v) = a i g (f i v)) :
    Nonempty (Member (t.comp ((pair hc).group P).subtype)
      ((pair hc).tensor L a ((pair hc).normalize P d (adjust S)) μ)) := by
  obtain ⟨N⟩ := as_member hc M
  obtain ⟨e,hi,h⟩ := factor (both_simple hr) hx ha
  let p := PiTensorProduct.congr f
  refine ⟨N.A,N.stable,p.toLinearMap.comp (e.comp N.p),?_,?_,N.prop⟩
  · intro g v hv
    let z := tuple (pair hc) P g
    change p (e (N.p (_))) = (μ ((pair hc).normalize P d (adjust S) g)).val •
      PiTensorProduct.map (fun i ↦ a i (z i)) (p (e (N.p v)))
    rw [norm_zero,map_one,Units.val_one,one_smul,N.law _ _ hv,MonoidHom.comp_apply,h]
    generalize e (N.p v) = y
    induction y using PiTensorProduct.induction_on with
    | smul_tprod c u =>
      simp only [p,PiTensorProduct.map_tprod,map_smul,PiTensorProduct.congr_tprod]
      exact congrArg (c • ·) (congrArg (PiTensorProduct.tprod K) (funext fun i ↦ he i (z i) _))
    | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  obtain ⟨v,hv,hv'⟩ := N.ne
  exact ⟨v,hv,p.map_ne_zero_iff.mpr (fun h ↦ hv' (hi (h.trans (map_zero _).symm)))⟩

end Binary
end LocalJacquet
end BUFM.LLC
end

end
