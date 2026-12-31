import CoreBatch10099
import CoreBatch10131
import CoreBatch10102
import CoreBatch10118


-- JKernelCell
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

variable {M N : Subgroup G} {x y z : smoothVectors t}

variable [CharZero K] [T2Space G]

variable {L₀ : Subgroup G} {v v' : V}

variable (F : Geometry t U L₀)
include F

variable [U.Normal] {τ : G →* End K W}

theorem exact_kernel (p : Projection B U)
    (h : ∀ g : G, ∃ b ∈ B, ∃ u ∈ U, g = b*u)
    (hτ : ∀ u ∈ U, τ u = 1) (hs : Jacquet.Factors.Simple t)
    (M : Member (translate t) τ (fun x ↦ Bounded B x.val)) :
    M.kernel ≤ Delta (translate t) U := by
  obtain ⟨q,hq⟩ := linear_value F p M.prop
  have hh (b : B) (x) (hx : x ∈ M.A) :
      q (translate t b.val x) = transfer (K:=K) F.closed F.start b • t b (q x) :=
    (hq _ (M.stable _ _ hx)).unique F ((hq _ hx).shift F b)
  have hg : Stable t (M.kernel.map q) := by
    rintro b _ ⟨x,hx,rfl⟩
    have hn : transfer (K:=K) F.closed F.start b ≠ 0 :=
      Chunk.mass_ne F.closed (F.start.carry b.val) F.start
    apply (Submodule.smul_mem_iff _ hn).mp
    exact ⟨_,M.kernel_stable b.val x hx,hh b x hx.1⟩
  have he (x) (hx : x ∈ M.A) (hz : q x = 0) : x ∈ Delta (translate t) U :=
    zero_value F h (hz ▸ hq _ hx)
  rcases hs _ hg with h₀|h₁
  · intro x hx
    exact he _ hx.1 (show q x ∈ (⊥ : Submodule K V) by rw [← h₀]; exact ⟨_,hx,rfl⟩)
  obtain ⟨x,hx,hx'⟩ := M.ne
  obtain ⟨y,hy,hy'⟩ := show q x ∈ M.kernel.map q from h₁.symm ▸ Submodule.mem_top
  have hz := M.A.sub_mem hx hy.1
  have hw := member_vanish (loc_elliptic F.bounded) (induction_fixed _) hτ M _ hz
    (he _ hz (by rw [map_sub,hy',sub_self]))
  rw [map_sub,show M.p y = 0 from hy.2,sub_zero] at hw
  exact (hx' hw).elim

end Mackey

end BUFM.LLC
end

end


-- JSelect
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

theorem Member.pass_formula {D : V → Prop} {E : W → Prop} (M : Member r t D)
    (L : V →ₗ[K] W) (hl : ∀ g x, x ∈ M.A → L (r g x) = s g (L x))
    (hs : ∀ x ∈ M.A, E (L x)) (h : ∀ x ∈ M.A, L x = 0 → M.p x = 0)
    {x : V} (hx : x ∈ M.A) : (M.pass L hl hs h).p (L x) = M.p x :=
  (through_map L M.p M.A h).choose_spec x hx

end

open Jacquet Jacquet.Parabolic Filter Topology
namespace Mackey
variable {K G V W Z I : Type u} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
    [TopologicalSpace G] [IsTopologicalGroup G]
    {B N : Subgroup G} {w : G} {t : B →* End K V}

namespace Cells

variable (C : Cells G I) {σ : C.B →* End K V} {ρ : C.N →* End K Z}

def Stratum (M : Member ((translate σ).comp C.N.subtype) ρ) :=
  ∃ i, ∃ D : Set G, C.stable D ∧
    ∃ A : Member (translate (σ.comp (move C.B C.N (C.w i)))) ρ
      (fun x ↦ Bounded (cross C.B C.N (C.w i)) x.val),
      A.A = (M.A ⊓ away σ D).map (restrictAt C.N (C.w i) σ) ∧
      ∀ x ∈ M.A ⊓ away σ D, A.p (restrictAt C.N (C.w i) σ x) = M.p x

theorem stratum [T2Space G] [LocallyCompactSpace G] [Fintype I]
    (hB : Rect.CompactMod C.B)
    (M : Member ((translate σ).comp C.N.subtype) ρ) : C.Stratum M := by
  by_contra h
  have he := C.reduce_by_orbits
    (fun R _ ↦ (∀ x ∈ M.A, x ∈ away σ R → M.p x = 0) → False)
    (fun _ hz ↦ by
      obtain ⟨x,hx,hx'⟩ := M.ne
      exact hx' (hz x hx (away_iff.mpr (by simp))))
    (fun R _ i _ hr hs hb ih hz ↦ by
      apply ih
      intro x hx ha
      by_contra hn
      apply h
      let D := R \ C.orbit i
      have hd : C.stable D := C.remove hs i
      let A := M.narrow (away σ D) (C.stable_away hd) ⟨x,⟨hx,ha⟩,hn⟩
      have hi : C.orbit i ⊆ R := by
        have he : x ∉ away σ R := fun hx' ↦ hn (hz x hx hx')
        rw [away_iff] at he
        push_neg at he
        obtain ⟨g,hg,hg'⟩ := he
        have hm : g ∈ C.orbit i := by
          by_contra hh
          exact hg' (away_iff.mp ha g ⟨hg,hh⟩)
        intro y hy
        obtain ⟨b,hb,n,hn,rfl⟩ := C.transitive hm hy
        exact hs _ hb _ hn g hg
      have hk (x) (hx : x ∈ A.A) (hz' : restrictAt C.N (C.w i) σ x = 0) :
          A.p x = 0 := by
        apply hz x hx.1
        apply away_iff.mpr
        intro g hg
        by_cases hg' : g ∈ C.orbit i
        · exact restrict_zero _ _ x hz' _ hg'
        exact away_iff.mp hx.2 _ ⟨hg,hg'⟩
      exact ⟨i,D,hd,A.pass (restrictAt C.N (C.w i) σ)
        (fun q x _ ↦ restrict_action _ _ _ _) (fun x hx ↦ C.bounded hB hr hs hb x hx.2 hi)
        hk,rfl,fun _ hx ↦ A.pass_formula _ _ _ _ hx⟩)
  apply he
  intro x _ hx
  have hz : x = 0 := Subtype.ext (funext fun g ↦ away_iff.mp hx g (Set.mem_univ _))
  rw [hz,map_zero]

end Cells
end Mackey

end BUFM.LLC
end

end


-- XSplit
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
theorem split_depth (h : Depth r t A n) :
    ∃ i j, n = i+j ∧ Depth r t (A ⊓ LinearMap.ker p) i ∧ Depth s t (A.map p) j := by
  induction h with
  | zero A => exact ⟨0,0,rfl,.zero _,.zero _⟩
  | @next B k M hm hh ih =>
    obtain ⟨i,j,hij,hi,hj⟩ := ih (fun g x hx ↦ hp g x (hm hx.1))
    have hk : Stable r (M.A ⊓ LinearMap.ker p) := by
      intro g x hx
      refine ⟨M.stable _ _ hx.1,?_⟩
      change p (r g x) = 0
      rw [hp _ _ (hm hx.1),show p x = 0 from hx.2,map_zero]
    by_cases h : ∃ x ∈ M.A ⊓ LinearMap.ker p, M.p x ≠ 0
    · let N := M.narrow (M.A ⊓ LinearMap.ker p) hk (by
        obtain ⟨x,hx,h'⟩ := h
        exact ⟨x,⟨hx.1,hx⟩,h'⟩)
      refine ⟨i+1,j,by omega,.next N ?_ (hi.mono ?_),hj.mono ?_⟩
      · exact fun x hx ↦ ⟨hm hx.1,hx.2.2⟩
      · exact fun x hx ↦ ⟨⟨hx.1.1,⟨hx.1.1,hx.2⟩⟩,hx.1.2⟩
      exact Submodule.map_mono (M.kernel_lt.le.trans hm)
    push_neg at h
    let N := M.pass (s:=s) (E:=fun _ ↦ True) p (fun g x hx ↦ hp g x (hm hx))
      (fun _ _ ↦ trivial) (fun x hx he ↦ h x ⟨hx,he⟩)
    refine ⟨i,j+1,by omega,hi.mono (inf_le_inf_right _ ?_),.next N ?_ (hj.mono ?_)⟩
    · exact (M.kernel_lt.le.trans hm)
    · exact Submodule.map_mono hm
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨⟨x,hx.1,rfl⟩,?_⟩
    change N.p (p x) = 0
    exact (M.pass_formula _ _ _ _ hx.1).trans hx.2

end Layers
end BUFM.LLC
end

end


-- XAdd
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
theorem exact_add (ha : Stable r A) (hi : Exactly r t (A ⊓ LinearMap.ker p) m)
    (hj : Exactly s t (A.map p) n) : Exactly r t A (m+n) := by
  refine ⟨join_depth p hp ha hi.1 hj.1,fun h ↦ ?_⟩
  obtain ⟨i,j,hij,hi',hj'⟩ := split_depth p hp h
  have h₁ := hi.le hi'
  have h₂ := hj.le hj'
  omega

include hp in
theorem exact_parts (ha : Stable r A) (h : Exactly r t A n) :
    ∃ i j, n = i+j ∧ Exactly r t (A ⊓ LinearMap.ker p) i ∧ Exactly s t (A.map p) j := by
  obtain ⟨i,j,hij,hi,hj⟩ := split_depth p hp h.1
  refine ⟨i,j,hij,⟨hi,?_⟩,hj,?_⟩
  · intro h'
    have hl := h.le (join_depth p hp ha h' hj)
    omega
  intro h'
  have hl := h.le (join_depth p hp ha hi h')
  omega

theorem exact_zero (h : ∀ M : Member r t, ¬ M.A ≤ A) : Exactly r t A 0 := by
  refine ⟨.zero _,?_⟩
  intro hx
  cases hx with
  | next M hm _ => exact h _ hm

theorem exact_bot : Exactly r t ⊥ 0 := by
  exact exact_zero fun M hm ↦ not_le_of_gt M.kernel_lt (hm.trans bot_le)

include hp in
theorem exact_injection (ha : Stable r A) (hi : ∀ x ∈ A, p x = 0 → x = 0) :
    Exactly r t A n ↔ Exactly s t (A.map p) n := by
  have he : A ⊓ LinearMap.ker p = ⊥ :=
    bot_unique fun x hx ↦ hi x hx.1 hx.2
  constructor
  · intro h
    obtain ⟨i,j,hij,hi',hj⟩ := exact_parts p hp ha h
    rw [he] at hi'
    rw [hij,hi'.unique exact_bot,zero_add]
    exact hj
  intro h
  simpa only [zero_add] using exact_add p hp ha (show Exactly r t (A ⊓ LinearMap.ker p) 0 by
    rw [he]; exact exact_bot) h

end Layers
end BUFM.LLC
end

end


-- XNormal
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

open Mackey
include hp in
theorem exact_surj (ha : Stable r A) (h : ∀ M : Member r t, M.A ≤ A → M.A ≤ LinearMap.ker p → False) :
    Exactly r t A n ↔ Exactly s t (A.map p) n := by
  have h₀ : Exactly r t (A ⊓ LinearMap.ker p) 0 :=
    exact_zero fun M hm ↦ h M (hm.trans inf_le_left) (hm.trans inf_le_right)
  constructor
  · intro h'
    obtain ⟨i,j,hij,hi',hj⟩ := exact_parts p hp ha h'
    rw [hij,hi'.unique h₀,zero_add]
    exact hj
  intro h'
  simpa only [zero_add] using exact_add p hp ha h₀ h'

variable [CharZero K] [TopologicalSpace G] [IsTopologicalGroup G]
    {U : Subgroup G}

include hp in
theorem exact_delta (ha : Stable r A) (hU : Elliptic U) (hr : LocallyFixed r)
    (ht : ∀ u ∈ U, t u = 1) (hk : LinearMap.ker p ≤ Delta r U) :
    Exactly r t A n ↔ Exactly s t (A.map p) n := by
  apply exact_surj p hp ha
  intro M _ hm
  obtain ⟨x,hx,hn⟩ := M.ne
  exact hn (member_vanish hU hr ht M x hx (hk (hm hx)))

end Layers
end BUFM.LLC
end

end


-- JKeys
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

abbrev Key (ι : Type u) := Set (ι × ι) × Equiv.Perm ι × Set (Equiv.Perm ι)

def describes (R : Set (ι × ι)) (Q U : Subgroup (GL ι P.F)) :=
  (∀ g, g ∈ Q ↔ ∀ i j, (j,i) ∈ R → g.val i j = 0) ∧
  (∀ g, g ∈ U ↔ (∀ i j, (i,j) ∉ R → j ≠ i → g.val i j = 0) ∧ ∀ i, g.val i i = 1)

def code (c : Blocks ι E) := {p : ι × ι | c.tag p.1 < c.tag p.2}

theorem described (P : Panel.Place.{u}) :
    describes (code c) (c.group P) (c.unipotentPart P) := by
  refine ⟨fun _ ↦ ⟨fun h _ _ e ↦ h e,fun h _ _ e ↦ h _ _ e⟩,fun g ↦ ?_⟩
  rw [c.entry_rule]
  simp only [code,Set.mem_setOf_eq,not_lt]

theorem unique {R : Set (ι × ι)} {Q U Q' U' : Subgroup (GL ι P.F)}
    (h : describes R Q U) (h' : describes R Q' U') : Q = Q' ∧ U = U' :=
  ⟨Subgroup.ext (fun g ↦ (h.1 g).trans (h'.1 g).symm),
    Subgroup.ext (fun g ↦ (h.2 g).trans (h'.2 g).symm)⟩

def zone (B Q : Subgroup (GL ι P.F)) (D : Set (Equiv.Perm ι)) :=
  {x : GL ι P.F | ∃ w ∈ D, ∃ b ∈ B, ∃ q ∈ Q, x = b * Cells.weyl w * q}

theorem is_zone (T : PanelTopology P) (d : P.Valuation) {D : Set (GL ι P.F)}
    (h : letI := T.top; (parabolic_cells T d b c).stable D) :
    zone (b.group P) (c.group P) {w | Cells.weyl w ∈ D} = D := by
  letI := T.top
  ext g
  constructor
  · rintro ⟨w,hw,p,hp,q,hq,rfl⟩
    exact h _ hp _ hq _ hw
  intro hg
  obtain ⟨w,p,hp,q,hq,he⟩ := (parabolic_cells T d b c).cover g
  refine ⟨w,?_,p,hp,q,hq,he⟩
  have hh := h p⁻¹ ((b.group P).inv_mem hp) q⁻¹ ((c.group P).inv_mem hq) g hg
  change Cells.weyl w ∈ D
  change g = p * Cells.weyl w * q at he
  rwa [he,← mul_assoc,inv_mul_cancel_left,mul_inv_cancel_right] at hh

variable {B : Subgroup (GL ι P.F)} {t : B →* End K V}
    [TopologicalSpace P.F] [IsTopologicalRing P.F]

def alive (Q U : Subgroup (GL ι P.F)) (σ : Equiv.Perm ι)
    (D : Set (GL ι P.F)) (A : Submodule K (smoothVectors t)) : Prop :=
  ∃ x ∈ A ⊓ away t D, restrictAt Q (Cells.weyl σ) t x ∉
    Delta (translate (t.comp (move B Q (Cells.weyl σ)))) (U.subgroupOf Q)

def test (k : Key ι) (A : Submodule K (smoothVectors t)) : Prop :=
  ∃ Q U : Subgroup (GL ι P.F), describes k.1 Q U ∧ alive Q U k.2.1 (zone B Q k.2.2) A

theorem test_mono {A C : Submodule K (smoothVectors t)} (h : A ≤ C) {k : Key ι}
    (ht : test k A) : test k C := by
  obtain ⟨Q,U,hm,x,hx,hn⟩ := ht
  exact ⟨Q,U,hm,x,⟨h hx.1,hx.2⟩,hn⟩

end Layers

end BUFM.LLC
end

end


-- ZCentral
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

def Measured (r : G →* End K V) (t : G →* End K Z) :=
  ∃ n, Exactly r t ⊤ (n+1)

theorem Measured.member (h : Measured r t) : Nonempty (Member r t) := by
  obtain ⟨_,h,_⟩ := h
  cases h with
  | next M _ _ => exact ⟨M⟩

theorem bound_inside (h : Exactly r t ⊤ n) (A : Submodule K V) :
    ∃ k, Exactly r t A k :=
  exactly_of_bound n fun _ h' ↦ h.le (h'.mono le_top)

theorem Measured.quotient (h : Measured r t)
    (p : End K V) (hp : ∀ g x, p (r g x) = r g (p x))
    (hk : ∀ M : Member r t, M.A.map p ≤ M.kernel)
    (hs : Stable r (LinearMap.range p)) :
    Measured (Factors.quotient hs) t := by
  obtain ⟨M⟩ := h.member
  obtain ⟨n,hn⟩ := h
  obtain ⟨i,j,hij,hi,hj⟩ := exact_parts (A:=⊤) p (fun g x _ ↦ hp g x)
    (fun _ _ _ ↦ trivial) hn
  have hpos : i ≠ 0 := by
    intro hz
    have he : ∀ N : Member r t, N.A ≤ M.A → N.A ≤ LinearMap.ker p → False := by
      intro N _ hh
      apply hi.2
      rw [hz]
      exact .next N (le_inf le_top hh) (.zero _)
    obtain ⟨k,hk'⟩ := bound_inside hn M.A
    have hh := (exact_surj p (fun g x _ ↦ hp g x) M.stable he).mp hk'
    exact hk'.2 (.next M le_rfl (hh.1.mono (hk M)))
  let D := LinearMap.range p
  obtain ⟨a,b,hab,ha,hb⟩ := exact_parts (A:=⊤) (s:=Factors.quotient hs) D.mkQ
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ trivial) hn
  rw [top_inf_eq,Submodule.ker_mkQ] at ha
  rw [Submodule.map_top] at hj
  rw [Submodule.map_top,LinearMap.range_eq_top.mpr D.mkQ_surjective] at hb
  have hj' := ha.unique hj
  cases b with
  | zero => omega
  | succ b => exact ⟨b,hb⟩

variable {g : G} {a : K}
theorem Measured.remove (h : Measured r t) (hg : ∀ x, Commute x g)
    (ha : ∀ y, t g y = a • y) :
    ∃ D : Submodule K V, ∃ hd : Stable r D, Measured (Factors.quotient hd) t ∧
      ∀ v, Factors.quotient hd g v = a • v := by
  let p : End K V := r g - a • LinearMap.id
  have hp (x y) : p (r x y) = r x (p y) := by
    change r g (r x y) - a • r x y = r x (r g y - a • y)
    rw [map_sub,map_smul,← End.mul_apply,← End.mul_apply,← map_mul,← map_mul,(hg x).eq]
  have hs : Stable r (LinearMap.range p) := by
    rintro x _ ⟨y,rfl⟩
    exact ⟨r x y,hp x y⟩
  have hk (M : Member r t) : M.A.map p ≤ M.kernel := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨M.A.sub_mem (M.stable g _ hx) (M.A.smul_mem a hx),?_⟩
    change M.p (r g x - a • x) = 0
    rw [map_sub,map_smul,M.law _ _ hx,ha,sub_self]
  refine ⟨_,hs,h.quotient p hp hk hs,fun v ↦ ?_⟩
  obtain ⟨x,rfl⟩ := (LinearMap.range p).mkQ_surjective v
  change (LinearMap.range p).mkQ (r g x) = a • (LinearMap.range p).mkQ x
  rw [← map_smul,← sub_eq_zero,← map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact ⟨x,rfl⟩

end Layers
end BUFM.LLC
end

end


-- JBlockKernel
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

theorem overlap_full (ha : Aligns b c σ.symm) (x : b.group P) :
    ∃ y : overlap b c σ P, twistCross b c σ P y = clipping b P x := by
  let w : GL ι P.F := Cells.weyl σ
  have h : w⁻¹ * (clipping b P x).val * w ∈ c.group P := by
    change Cells.weyl σ.symm * (clipping b P x).val * (Cells.weyl σ.symm)⁻¹ ∈ c.group P
    intro i j he
    obtain ⟨i,rfl⟩ := σ.symm.surjective i
    obtain ⟨j,rfl⟩ := σ.symm.surjective j
    have hn : b.tag i ≠ b.tag j := fun h ↦ he.ne' (tag_compatible b c σ.symm ha h)
    rw [Cells.weyl_conjugate,clipping_val,if_neg hn]
  let y : c.group P := ⟨_,h⟩
  have he : w*y.val*w⁻¹ = (clipping b P x).val := by
    change w * (w⁻¹ * (clipping b P x).val * w) * w⁻¹ = _
    group
  have hy : y ∈ overlap b c σ P := by
    change w*y.val*w⁻¹ ∈ b.group P
    rw [he]; exact (clipping b P x).prop
  exact ⟨⟨y,hy⟩,Subtype.ext he⟩

theorem simple_at_overlap {t : b.group P →* End K V}
    (hs : Factors.Simple t) (hu : ∀ x ∈ radicalIn b P, t x = 1)
    (ha : Aligns b c σ.symm) : Factors.Simple (t.comp (twistCross b c σ P)) := by
  intro A hA
  apply hs
  intro g x hx
  obtain ⟨y,hy⟩ := overlap_full b c σ ha g
  have hh : (clipping b P g)⁻¹*g ∈ radicalIn b P := by
    apply (b.mem_unipotentPart (P:=P) _).mpr
    refine ⟨((clipping b P g)⁻¹*g).prop,fun j ↦ ?_⟩
    change b.project P j ((clipping b P g)⁻¹*g) = 1
    rw [map_mul,map_inv,clipping_corner,inv_mul_cancel]
  have he : t (twistCross b c σ P y) = t g := by
    rw [hy]
    simpa only [← map_mul,mul_inv_cancel_left,mul_one] using
      (congrArg (t (clipping b P g) * ·) (hu _ hh)).symm
  rw [← he]
  exact hA _ x hx

end Layers

end BUFM.LLC
end

end


-- ZMulti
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


variable {I : Type v} {z : I → G} {a : I → K}

theorem Measured.finite (h : Measured r t) (hz : ∀ i x, Commute x (z i))
    (ha : ∀ i y, t (z i) y = a i • y) (E : Finset I) :
    ∃ (Y : Type u) (_ : AddCommGroup Y) (_ : Module K Y)
      (s : G →* End K Y) (p : V →ₗ[K] Y), Function.Surjective p ∧
      (∀ g x, p (r g x) = s g (p x)) ∧ Measured s t ∧
      ∀ i ∈ E, ∀ y, s (z i) y = a i • y := by
  induction E using Finset.induction_on generalizing V with
  | empty =>
    exact ⟨V,inferInstance,inferInstance,r,LinearMap.id,Function.surjective_id,
      fun _ _ ↦ rfl,h,by simp⟩
  | @insert i E _ ih =>
    obtain ⟨D,hd,hm,he⟩ := h.remove (hz i) (ha i)
    obtain ⟨Y,_,_,s,p,hp,hg,hs,hE⟩ := ih hm
    refine ⟨Y,inferInstance,inferInstance,s,p.comp D.mkQ,hp.comp D.mkQ_surjective,
      fun g x ↦ hg g (D.mkQ x),hs,fun j hj y ↦ ?_⟩
    rcases Finset.mem_insert.mp hj with h | h
    · subst j
      obtain ⟨x,rfl⟩ := hp y
      rw [← hg,he,map_smul]
    exact hE _ h y

end Layers
end BUFM.LLC
end

end


-- JNumber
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

variable {B : Subgroup (GL ι P.F)} {t : B →* End K V}
    [TopologicalSpace P.F] [IsTopologicalRing P.F]

def tests (A : Submodule K (smoothVectors t)) : Finset (Key ι) :=
  Finset.univ.filter fun k ↦ test k A

def count (A : Submodule K (smoothVectors t)) : ℕ :=
  (tests A).card

theorem count_bound (A : Submodule K (smoothVectors t)) :
    count A ≤ Fintype.card (Key ι) :=
  Finset.card_le_univ _

theorem count_lt {A C : Submodule K (smoothVectors t)} (h : A ≤ C)
    (ht : ∃ k : Key ι, test k C ∧ ¬ test k A) : count A < count C := by
  apply Finset.card_lt_card
  obtain ⟨k,hk,hn⟩ := ht
  constructor
  · intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,test_mono h (Finset.mem_filter.mp hz).2⟩
  intro hh
  exact hn (Finset.mem_filter.mp (hh (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩))).2

end Layers

end BUFM.LLC
end

end


-- UCuts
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
namespace Mackey.Cells
variable {G I : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (C : Mackey.Cells G I)

def Ordered (R : Set G) (p : Set (I × Set G)) : Prop :=
  (∀ a ∈ p, C.w a.1 ∈ R) ∧
    (∀ a ∈ p, ∀ b ∈ p, C.orbit a.1 = C.orbit b.1 → a = b)

def Access (R : Set G) (p : Set (I × Set G)) : Prop :=
  ∀ {K V Z : Type u} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup Z] [Module K Z] {σ : C.B →* End K V} {ρ : C.N →* End K Z}
    (M : Member ((translate σ).comp C.N.subtype) ρ),
    (∀ x ∈ M.A, x ∈ away σ R → M.p x = 0) →
    ∃ i, ∃ D : Set G, (i,D) ∈ p ∧ C.stable D ∧
    ∃ A : Member (translate (σ.comp (move C.B C.N (C.w i)))) ρ
      (fun x ↦ Bounded (cross C.B C.N (C.w i)) x.val),
      A.A = (M.A ⊓ away σ D).map (restrictAt C.N (C.w i) σ) ∧
      ∀ x ∈ M.A ⊓ away σ D, A.p (restrictAt C.N (C.w i) σ x) = M.p x

theorem point_orbit (i : I) : C.w i ∈ C.orbit i :=
  ⟨1,C.B.one_mem,1,C.N.one_mem,by rw [one_mul,mul_one]⟩

theorem append_cut {R : Set G} {i : I} {p : Set (I × Set G)}
    (h : C.Ordered (R \ C.orbit i) p) (hi : C.w i ∈ R) :
    C.Ordered R (insert (i,R \ C.orbit i) p) := by
  have hn (a : I × Set G) (ha : a ∈ p) : C.orbit a.1 ≠ C.orbit i := by
    intro he
    exact (h.1 a ha).2 (he ▸ C.point_orbit a.1)
  constructor
  · intro a ha
    rcases Set.mem_insert_iff.mp ha with rfl|ha
    · exact hi
    exact (h.1 a ha).1
  intro a ha b hb he
  rcases Set.mem_insert_iff.mp ha with rfl|ha <;> rcases Set.mem_insert_iff.mp hb with rfl|hb
  · rfl
  · exact (hn b hb he.symm).elim
  · exact (hn a ha he).elim
  exact h.2 _ ha _ hb he

theorem access_step {R : Set G} {i : I} {p : Set (I × Set G)}
    (hB : Rect.CompactMod C.B) (hr : IsClosed R) (hs : C.stable R) (hb : C.boundedAt R i)
    (ih : C.Access (R \ C.orbit i) p) :
    C.Access R (insert (i,R \ C.orbit i) p) := by
  intro K V Z _ _ _ _ _ σ ρ M hz
  by_cases h : ∀ x ∈ M.A, x ∈ away σ (R \ C.orbit i) → M.p x = 0
  · obtain ⟨j,D,hD,h'⟩ := ih M h
    exact ⟨j,D,Set.mem_insert_of_mem _ hD,h'⟩
  push_neg at h
  obtain ⟨x,hx,ha,hn⟩ := h
  let D := R \ C.orbit i
  have hd : C.stable D := C.remove hs i
  let A := M.narrow (away σ D) (C.stable_away hd) ⟨x,⟨hx,ha⟩,hn⟩
  have hi : C.orbit i ⊆ R := by
    have he : x ∉ away σ R := fun hx' ↦ hn (hz x hx hx')
    rw [away_iff] at he
    push_neg at he
    obtain ⟨g,hg,hg'⟩ := he
    have hm : g ∈ C.orbit i := by
      by_contra hh
      exact hg' (away_iff.mp ha g ⟨hg,hh⟩)
    intro y hy
    obtain ⟨b,hb,n,hn,rfl⟩ := C.transitive hm hy
    exact hs _ hb _ hn g hg
  have hk (x) (hx : x ∈ A.A) (hz' : restrictAt C.N (C.w i) σ x = 0) :
      A.p x = 0 := by
    apply hz x hx.1
    apply away_iff.mpr
    intro g hg
    by_cases hg' : g ∈ C.orbit i
    · exact restrict_zero _ _ x hz' _ hg'
    exact away_iff.mp hx.2 _ ⟨hg,hg'⟩
  exact ⟨i,D,Set.mem_insert _ _,hd,A.pass (restrictAt C.N (C.w i) σ)
    (fun q x _ ↦ restrict_action _ _ _ _) (fun x hx ↦ C.bounded hB hr hs hb x hx.2 hi)
    hk,rfl,fun _ hx ↦ A.pass_formula _ _ _ _ hx⟩

end Mackey.Cells
end BUFM.LLC
end

end


-- UCensus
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
namespace Mackey.Cells
variable {G I : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (C : Mackey.Cells G I)
    [T2Space G] [LocallyCompactSpace G] [Fintype I] (hB : Rect.CompactMod C.B)

include hB in
theorem cutting : ∃ p, C.Ordered Set.univ p ∧ C.Access Set.univ p := by
  refine C.reduce_by_orbits (fun R _ ↦ ∃ p, C.Ordered R p ∧ C.Access R p) ?_ ?_
  · intro s
    refine ⟨∅,⟨fun _ h ↦ h.elim,fun _ h ↦ h.elim⟩,?_⟩
    intro K V Z _ _ _ _ _ σ ρ M hz
    obtain ⟨x,hx,hx'⟩ := M.ne
    exact (hx' (hz x hx (away_iff.mpr (by simp)))).elim
  intro R s i _ hr hs hb ih
  by_cases hi : C.w i ∈ R
  · obtain ⟨p,hp,ha⟩ := ih
    exact ⟨_,C.append_cut hp hi,C.access_step hB hr hs hb ha⟩
  have he : R \ C.orbit i = R := by
    refine Set.Subset.antisymm Set.diff_subset (fun x hx ↦ ⟨hx,?_⟩)
    intro h
    obtain ⟨b,hb,n,hn,e⟩ := C.transitive h (C.point_orbit i)
    exact hi (e.symm ▸ hs _ hb _ hn x hx)
  rwa [he] at ih

def slice : Set (I × Set G) := (C.cutting hB).choose

include hB in
theorem chosen {K V Z : Type u} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup Z] [Module K Z] {σ : C.B →* End K V} {ρ : C.N →* End K Z}
    (M : Member ((translate σ).comp C.N.subtype) ρ) :
    ∃ i, ∃ D : Set G, (i,D) ∈ C.slice hB ∧ C.stable D ∧
    ∃ A : Member (translate (σ.comp (move C.B C.N (C.w i)))) ρ
      (fun x ↦ Bounded (cross C.B C.N (C.w i)) x.val),
      A.A = (M.A ⊓ away σ D).map (restrictAt C.N (C.w i) σ) ∧
      ∀ x ∈ M.A ⊓ away σ D, A.p (restrictAt C.N (C.w i) σ x) = M.p x := by
  apply (C.cutting hB).choose_spec.2 M
  intro x _ hx
  have hz : x = 0 := Subtype.ext (funext fun g ↦ away_iff.mp hx g (Set.mem_univ _))
  rw [hz,map_zero]

end Mackey.Cells
end BUFM.LLC
end

end


-- UEquality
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

variable {J' : Type u} [LinearOrder J'] [Fintype J']
    {E' : J' → Type u} [∀ j, LinearOrder (E' j)] [∀ j, Fintype (E' j)]
    (c' : Blocks ι E') (τ : Equiv.Perm ι)
    (m : Reorders b c σ) (n : Reorders b c' τ)

theorem same_cells (T : PanelTopology P) (h : c.group P = c'.group P) :
    letI := T.top
    parabolic_cells T d b c = parabolic_cells T d b c' := by
  letI := T.top
  letI := T.ring
  letI := matrix_local_compact T ι
  letI := matrix_sigma T d ι
  unfold parabolic_cells
  congr 1

theorem own_block (P : Panel.Place.{u}) (h : ∀ i, b.tag (σ i) = b.tag (τ i)) :
    Cells.weyl σ * (Cells.weyl τ)⁻¹ ∈ b.group P := by
  intro i j hij
  change (Cells.permutation (F:=P.F) σ * Cells.permutation (F:=P.F) τ.symm) i j = (0 : P.F)
  rw [Cells.right_permutation,Cells.permutation,Matrix.of_apply]
  refine if_neg (fun he ↦ lt_irrefl (b.tag j) ?_)
  rwa [he,h,τ.apply_symm_apply] at hij

theorem orbit_sub (T : PanelTopology P) (h : ∀ i, b.tag (σ i) = b.tag (τ i)) :
    letI := T.top
    (parabolic_cells T d b c).orbit σ ⊆ (parabolic_cells T d b c).orbit τ := by
  rintro _ ⟨z,hz,k,hk,rfl⟩
  refine ⟨z * (Cells.weyl σ * (Cells.weyl τ)⁻¹),(b.group P).mul_mem hz (own_block b σ τ P h),
    k,hk,?_⟩
  change z * Cells.weyl σ * k = z * (Cells.weyl σ * (Cells.weyl τ)⁻¹) * Cells.weyl τ * k
  rw [mul_assoc z _ (Cells.weyl τ),inv_mul_cancel_right]

def selected (T : PanelTopology P) :
    Set (Equiv.Perm ι × Set (GL ι P.F)) := by
  letI := T.top
  letI := T.ring
  letI := T.sep
  letI := matrix_local_compact T ι
  exact (parabolic_cells T d b c).slice (block_compact b T d)

theorem selected_unique (T : PanelTopology P)
    (h : c.group P = c'.group P) (ht : ∀ i, b.tag (σ i) = b.tag (τ i))
    {D D' : Set (GL ι P.F)}
    (hm : (σ,D) ∈ selected b d c T) (hn : (τ,D') ∈ selected b d c' T) :
    σ = τ ∧ D = D' := by
  letI := T.top
  letI := T.ring
  letI := T.sep
  letI := matrix_local_compact T ι
  have he : selected b d c T = selected b d c' T := by
    have hh (C C' : Mackey.Cells (GL ι P.F) (Equiv.Perm ι)) (i : Rect.CompactMod C.B)
        (j : Rect.CompactMod C'.B) (he : C = C') : C.slice i = C'.slice j := by subst C'; rfl
    exact hh _ _ (block_compact b T d) (block_compact b T d) (same_cells b d c c' T h)
  rw [← he] at hn
  have hp := (Mackey.Cells.cutting (parabolic_cells T d b c) (block_compact b T d)).choose_spec.1
  exact Prod.mk.inj (hp.2 (σ,D) hm (τ,D') hn (Set.Subset.antisymm
    (orbit_sub b d c σ τ T ht) (orbit_sub b d c τ σ T (fun i ↦ (ht i).symm))))

end Layers
end BUFM.LLC
end

end


-- UOrder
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

variable {J' : Type u} [LinearOrder J'] [Fintype J']
    {E' : J' → Type u} [∀ j, LinearOrder (E' j)] [∀ j, Fintype (E' j)]
    (c' : Blocks ι E') (τ : Equiv.Perm ι)
    (m : Reorders b c σ) (n : Reorders b c' τ)

theorem sorted_le {f g : ι → J} (hf : Monotone f) (hg : Monotone g)
    (e : Equiv.Perm ι) (he : ∀ i, g (e i) = f i) (x : ι) : g x ≤ f x := by
  by_contra h
  have hs (i : Set.Iic x) : e i < x := by
    by_contra hh
    exact h ((hg (le_of_not_gt hh)).trans ((he _).le.trans (hf i.prop)))
  let p : Set.Iic x → Set.Iic x := fun i ↦ ⟨_,(hs i).le⟩
  have hi : Function.Injective p := fun i j h ↦ Subtype.ext (e.injective (congrArg Subtype.val h))
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective hi ⟨x,le_rfl⟩
  exact (hs i).ne (congrArg Subtype.val hi)

theorem sorted_equal {f g : ι → J} (hf : Monotone f) (hg : Monotone g)
    (e : Equiv.Perm ι) (he : ∀ i, g (e i) = f i) (x : ι) : f x = g x := by
  exact le_antisymm
    (sorted_le hg hf e.symm (fun i ↦ by rw [← he,e.apply_symm_apply]) x)
    (sorted_le hf hg e he x)

variable {b c c' σ τ}
def position (m : Reorders b c σ) : J ≃o Fin (Fintype.card I) :=
  (Fintype.orderIsoFinOfCardEq _ (Fintype.card_congr m.perm)).symm

def label (m : Reorders b c σ) : Fin (Fintype.card I) ≃ I :=
  (position m).symm.toEquiv.trans m.perm

theorem same_label (h : label m = label n) :
    code c = code c' ∧ ∀ x, b.tag (σ x) = b.tag (τ x) := by
  let e := (position m).trans (position n).symm
  have he (j : J) : m.perm j = n.perm (e j) := by
    have hh := DFunLike.congr_fun h (position m j)
    change m.perm ((position m).symm (position m j)) = n.perm (e j) at hh
    rwa [OrderIso.symm_apply_apply] at hh
  have hs (x : ι) : e (c.tag x) = c'.tag x := by
    apply sorted_equal (f:=e ∘ c.tag) (g:=c'.tag) (e.monotone.comp c.sorted) c'.sorted
      (σ.trans τ.symm) _ x
    intro i
    apply n.perm.injective
    change n.perm (c'.tag (τ.symm (σ i))) = n.perm (e (c.tag i))
    rw [← he,← m.tag,← n.tag,τ.apply_symm_apply]
  constructor
  · ext x
    change c.tag x.1 < c.tag x.2 ↔ c'.tag x.1 < c'.tag x.2
    rw [← hs,← hs,OrderIso.lt_iff_lt]
  intro x
  rw [m.tag,n.tag,he,hs]

end Layers
end BUFM.LLC
end

end


-- UMark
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

variable {J' : Type u} [LinearOrder J'] [Fintype J']
    {E' : J' → Type u} [∀ j, LinearOrder (E' j)] [∀ j, Fintype (E' j)]
    (c' : Blocks ι E') (τ : Equiv.Perm ι)
    (m : Reorders b c σ) (n : Reorders b c' τ)

variable (T : PanelTopology P) {t : b.group P →* End K V}
abbrev Index (I : Type u) [Fintype I] := Fin (Fintype.card I) ≃ I

def mark (i : Index I) :
    letI := T.top
    letI := T.ring
    Submodule K (smoothVectors t) → Prop := by
  letI := T.top
  letI := T.ring
  exact fun A ↦ ∃ (J : Type u) (_ : LinearOrder J) (_ : Fintype J) (E : J → Type u)
    (_ : ∀ j, LinearOrder (E j)) (_ : ∀ j, Fintype (E j)) (c : Blocks ι E) (σ : Equiv.Perm ι)
    (m : Reorders b c σ), label m = i ∧
    ∃ R, (σ,R) ∈ selected b d c T ∧ alive (c.group P) (c.unipotentPart P) σ R A

theorem mark_of (i : Index I) :
    letI := T.top
    letI := T.ring
    ∀ {A C : Submodule K (smoothVectors t)}, A ≤ C → mark b d T i A → mark b d T i C := by
  letI := T.top
  letI := T.ring
  rintro A C h ⟨J,l,f,E,o,a,c,σ,m,e,R,hR,x,hx,hn⟩
  exact ⟨J,l,f,E,o,a,c,σ,m,e,R,hR,x,⟨h hx.1,hx.2⟩,hn⟩

theorem read_mark {R : Set (GL ι P.F)} (hr : (σ,R) ∈ selected b d c T) :
    letI := T.top
    letI := T.ring
    ∀ A : Submodule K (smoothVectors t), mark b d T (label m) A →
      alive (c.group P) (c.unipotentPart P) σ R A := by
  letI := T.top
  letI := T.ring
  rintro A ⟨J',l',f',E',o',a',c',τ,n,e,R',hR',hz⟩
  obtain ⟨hc,ht⟩ := same_label m n e.symm
  obtain ⟨hg,hu⟩ := unique (described c P) (hc.symm ▸ described c' P)
  obtain ⟨rfl,rfl⟩ := selected_unique b d c σ c' τ T hg ht hr hR'
  rw [hg,hu]
  exact hz

end Layers
end BUFM.LLC
end

end


-- USeparation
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

theorem mark_separation [∀ j, Nonempty (E j)] [∀ i, Nonempty (D i)] [CharZero K]
    (e : K ≃+* ℂ) (T : PanelTopology P) (l : Local.Factors P)
    (hs : letI := T.top; letI := T.ring; ∀ i, LocallyFixed (s i))
    (hc : ∀ i, Factors.Cuspidal P (s i))
    (hi : Factors.Simple (b.tensor L s (b.normalize P d a) μ))
    {τ : c.group P →* End K V} (hτ : letI := T.top; letI := T.ring; LocallyFixed τ)
    (hu : ∀ x ∈ radicalIn c P, τ x = 1)
    (hd : ∀ j : J, ∀ S : Set (E j), ProperSet S →
      Delta (τ.comp (c.insert P j)) (radical S P.F) = ⊤) :
    letI := T.top
    letI := T.ring
    let t := b.tensor L s (b.normalize P d a) μ
    ∀ M : Member ((translate t).comp (c.group P).subtype) τ,
    ∃ (σ : Equiv.Perm ι) (m : Reorders b c σ), mark b d T (label m) M.A ∧
      (¬ mark b d T (label m) M.kernel) ∧ Nonempty (Member (reweight b c σ T m t) τ) := by
  letI := T.top
  letI := T.ring
  letI := T.sep
  letI := matrix_local_compact T ι
  letI := normal_unipotent (P:=P) c
  intro t M
  let C := parabolic_cells T d b c
  obtain ⟨σ,D,hR,_,N,he,hp⟩ := C.chosen (σ:=t) (ρ:=τ) (block_compact b T d) M
  have ht : ∀ u ∈ radicalIn b P, t u = 1 := fun u hu ↦
    tensor_on_radical b L s d a μ ⟨u.val,hu⟩
  have hU := inside_bound (unipotent_bounded c T l) (c.contained P)
  have hl : Aligns b c σ.symm := by
    apply aligned_first b L s d a μ c σ hc
    exact fibre_not_zero hU (move_fixed _ _ (tensor_fixed b L s d a μ T hs))
      (cross_closed (block_closed T b) _ _) hu N
  have hr := aligned_second b d c σ e T l hτ hu hd ht N
  obtain ⟨m⟩ := reordered b c σ hl hr
  have F : Geometry (t.comp (twistCross b c σ P)) (radicalIn c P) (lattice c P) :=
    ⟨cross_closed (block_closed T b) _ _,hU,integral_chunk c T,
      left_trivial b L s d a μ c σ hl⟩
  have hker := exact_kernel F (clippingProj b c σ P) m.factor hu
    (simple_at_overlap b c σ hi ht hl) N
  refine ⟨σ,m,?_,?_,reordered_member b L s d a μ c σ T l m hu N⟩
  · obtain ⟨y,hy,hn⟩ := N.ne
    rw [he] at hy
    obtain ⟨x,hx,rfl⟩ := hy
    exact ⟨J,_,_,E,_,_,c,σ,m,rfl,D,hR,x,hx,fun hh ↦ hn (member_vanish (loc_elliptic hU)
      (induction_fixed _) hu N _ (by rw [he]; exact ⟨_,hx,rfl⟩) hh)⟩
  intro hm
  obtain ⟨x,hx,hn⟩ := read_mark b d c σ m T (R:=D) hR M.kernel hm
  have hx' : x ∈ M.A ⊓ away t D := ⟨hx.1.1,hx.2⟩
  apply hn
  apply hker
  exact ⟨by rw [he]; exact ⟨_,hx',rfl⟩,(hp x hx').trans hx.1.2⟩

#print axioms mark_separation

end Layers

end BUFM.LLC
end

end
