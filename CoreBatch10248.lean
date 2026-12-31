import KDCurry
import CoreBatch10239
import CoreBatch10233
import CoreBatch10112


-- KDFiberOne
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
namespace Fiber
open Vector
variable {T : Type u} [AddCommGroup T] {D : Action G (T →+ M)}
variable {p : ℕ} [Fact p.Prime]
variable (A) (hD : ∀ g (f : T →+ M) t, D g f t = A g (f t))
include hD

def fromOne (hD : ∀ g (f : T →+ M) t, D g f t = A g (f t)) : cocycles D →+ (T →+ Segment.HOne A) where
  toFun z := (qOne _).comp (atOne A hD z)
  map_zero' := AddMonoidHom.ext fun _ => map_zero (qOne A)
  map_add' z y := AddMonoidHom.ext fun t => map_add (qOne A) (atOne A hD z t) (atOne A hD y t)

def one (hD : ∀ g (f : T →+ M) t, D g f t = A g (f t)) : Segment.HOne D →+ (T →+ Segment.HOne A) :=
  descent (qOne _) (onto _ _) (fromOne A hD) (by
    intro z hz
    obtain ⟨f,hf⟩ := (zero_iff _).mp hz
    apply AddMonoidHom.ext
    intro t
    change qOne A (atOne A hD z t) = 0
    apply (zero_iff (atOne A hD z t)).mpr
    refine ⟨f t,funext fun g => ?_⟩
    change A g (f t) - f t = z.val g t
    rw [← hf]
    change _ = D g f t - f t
    rw [hD])

lemma one_apply (z : cocycles D) (t : T) :
    one A hD (qOne _ z) t = qOne _ (atOne A hD z t) :=
  by unfold one; rw [descent_apply]; rfl

lemma one_bij [Finite T] (hm : Killed p M) : Function.Bijective (one A hD) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro y
    obtain ⟨z,rfl⟩ := onto _ _ y
    intro h
    let a : T →+ G → M := (cocycles A).subtype.comp (atOne A hD z)
    have ha (t : T) : a t ∈ (dZero A).range :=
      (zero_iff _).mp ((one_apply A hD z t).symm.trans (DFunLike.congr_fun h t))
    obtain ⟨m,hm⟩ := lift_post (dZero A) hm a ha
    apply (zero_iff _).mpr
    refine ⟨m,funext fun g => AddMonoidHom.ext fun t => ?_⟩
    change D g m t - m t = z.val g t
    rw [hD]
    exact congrFun (hm t) g
  · intro a
    have hc : Killed p (cocycles A) := fun z =>
      Subtype.ext (funext fun _ => hm _)
    obtain ⟨b,hb⟩ := lift_post (qOne A) hc a (fun t => onto _ _ _)
    exact ⟨qOne _ (liftOne A hD b),AddMonoidHom.ext fun t =>
      (one_apply A hD _ t).trans (hb t)⟩
end Fiber
end BUFM.PositiveBG.Signed
end

end


-- KDFiberTwo
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
namespace Fiber
open Vector
variable {T : Type u} [AddCommGroup T] {D : Action G (T →+ M)}
variable {p : ℕ} [Fact p.Prime]
variable (A) (hD : ∀ g (f : T →+ M) t, D g f t = A g (f t))
include hD

def fromTwo (hD : ∀ g (f : T →+ M) t, D g f t = A g (f t)) : ZTwo D →+ (T →+ HTwo A) where
  toFun z := (qTwo _).comp (atTwo A hD z)
  map_zero' := AddMonoidHom.ext fun _ => map_zero (qTwo A)
  map_add' z y := AddMonoidHom.ext fun t => map_add (qTwo A) (atTwo A hD z t) (atTwo A hD y t)

def two (hD : ∀ g (f : T →+ M) t, D g f t = A g (f t)) : HTwo D →+ (T →+ HTwo A) :=
  descent (qTwo _) (onto _ _) (fromTwo A hD) (by
    intro z hz
    apply AddMonoidHom.ext
    intro t
    change qTwo A (push (at_point A hD t) z) = 0
    rw [← down_apply,hz,map_zero])

lemma two_apply (z : ZTwo D) (t : T) :
    two A hD (qTwo _ z) t = qTwo _ (atTwo A hD z t) := by
  unfold two
  rw [descent_apply]
  rfl

def lc (G M : Type u) [TopologicalSpace G] [AddCommGroup M] : AddSubgroup (G → M) where
  carrier := {f | IsLocallyConstant f}
  zero_mem' := IsLocallyConstant.const 0
  add_mem' := fun {_ _} ha hb => IsLocallyConstant.add ha hb
  neg_mem' := fun {_} ha => IsLocallyConstant.neg ha

omit hD in
def cob : lc G M →+ (G → G → M) :=
  AddMonoidHom.mk' (fun f => d₁ A f.val) (fun a b => by
    funext g h
    change a.val g + b.val g + A g (a.val h + b.val h) - (a.val (g*h) + b.val (g*h)) = d₁ A a.val g h + d₁ A b.val g h
    rw [map_add]
    unfold d₁
    abel)

lemma two_bij [Finite T] (hm : Killed p M) : Function.Bijective (two A hD) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro y
    obtain ⟨z,rfl⟩ := onto _ _ y
    intro h
    let a : T →+ G → G → M := (ZTwo A).subtype.comp (atTwo A hD z)
    have ha (t : T) : a t ∈ (cob A).range := by
      obtain ⟨f,hf,e⟩ := (zero_iff _).mp ((two_apply A hD z t).symm.trans (DFunLike.congr_fun h t))
      exact ⟨⟨f,hf⟩,e.symm⟩
    have hk : Killed p (lc G M) :=
      fun f => Subtype.ext (funext fun g => hm (f.val g))
    obtain ⟨b,hb⟩ := lift_post (cob A) hk a ha
    let r := fun g => AddMonoidHom.mk' (fun t => (b t).val g)
      (fun x y => congrFun (congrArg Subtype.val (b.map_add x y)) g)
    apply (zero_iff _).mpr
    refine ⟨r,lc_hom r (fun t => (b t).property),?_⟩
    funext g k
    apply AddMonoidHom.ext
    intro t
    change z.val g k t = (b t).val g + D g (r k) t - (b t).val (g*k)
    rw [hD]
    exact (congrFun (congrFun (hb t) g) k).symm
  · intro a
    have hc : Killed p (ZTwo A) := fun z =>
      Subtype.ext (funext fun _ => funext fun _ => hm _)
    obtain ⟨b,hb⟩ := lift_post (qTwo A) hc a (fun t => onto _ _ _)
    exact ⟨qTwo _ (liftTwo A hD b),AddMonoidHom.ext fun t =>
      (two_apply A hD _ t).trans (hb t)⟩
end Fiber
end BUFM.PositiveBG.Signed
end

end


-- KDFiberOrder
section




set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 35000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
namespace Tunnel
open Vector
variable {E : Type u} [Group E] (π : G →* E) (A : Action G M)

variable {T : Type u} [AddCommGroup T] (d : Action E T)

lemma res_trivial (g : π.ker) (f : T →+ M) (t : T) :
    res π (dual (d.comp π) A) g f t = res π A g (f t) := by
  change A g.val (f (d (π g.val⁻¹) t)) = _
  rw [map_inv,show π g.val = 1 from g.property,inv_one,map_one,AddMonoid.End.one_apply]
  rfl

abbrev evOne := Fiber.one (res π A) (res_trivial π A d)
abbrev evTwo := Fiber.two (res π A) (res_trivial π A d)

lemma evOne_eq : LocalRank.Equivariant (oneAct π (dual (d.comp π) A))
    (dual (d.comp π) (oneAct π A)) (evOne π A d) := by
  intro g z
  obtain ⟨w,rfl⟩ := onto _ _ z
  apply AddMonoidHom.ext
  intro t
  change evOne π A d (oneAct π (dual (d.comp π) A) g (qOne _ w)) t =
    oneAct π A g (evOne π A d (qOne _ w) (d (π g⁻¹) t))
  unfold evOne
  rw [one_apply,Fiber.one_apply,Fiber.one_apply,one_apply]
  rfl

lemma evTwo_eq : LocalRank.Equivariant (twoAct π (dual (d.comp π) A))
    (dual (d.comp π) (twoAct π A)) (evTwo π A d) := by
  intro g z
  obtain ⟨w,rfl⟩ := onto _ _ z
  apply AddMonoidHom.ext
  intro t
  change evTwo π A d (twoAct π (dual (d.comp π) A) g (qTwo _ w)) t =
    twoAct π A g (evTwo π A d (qTwo _ w) (d (π g⁻¹) t))
  unfold evTwo
  rw [two_apply,Fiber.two_apply,Fiber.two_apply,two_apply]
  rfl

def fixedIso {A : Action G M} {B : Action G N} {i : M →+ N}
    (e : LocalRank.Equivariant A B i) (h : Function.Bijective i) :
    invariants A ≃ invariants B := by
  have t (x : M) : i x ∈ invariants B ↔ x ∈ invariants A := by
    rw [mem_invariants,mem_invariants]
    exact forall_congr' fun g => by rw [← e,h.1.eq_iff]
  let f : invariants A → invariants B := fun m => ⟨i m.val,(t _).mpr m.property⟩
  refine Equiv.ofBijective f ⟨fun _ _ h' => Subtype.ext (h.1 (congrArg Subtype.val h')),?_⟩
  rintro ⟨x,hx⟩
  obtain ⟨y,rfl⟩ := h.2 x
  exact ⟨⟨y,(t y).mp hx⟩,rfl⟩

lemma fixed_over (hs : Function.Surjective π) (B : Action E M) :
    invariants (B.comp π) = invariants B := by
  ext m
  rw [mem_invariants,mem_invariants]
  exact ⟨fun h g => by obtain ⟨g,rfl⟩ := hs g; exact h g,fun h g => h (π g)⟩

lemma pull_dual (B : Action E M) : dual (d.comp π) (B.comp π) = (dual d B).comp π := by
  apply MonoidHom.ext
  intro g
  apply AddMonoidHom.ext
  intro f
  apply AddMonoidHom.ext
  intro t
  change B (π g) (f (d (π g⁻¹) t)) = _
  rw [map_inv]
  rfl

variable {p : ℕ} [Fact p.Prime] [Finite T] [Finite (X₀ π.ker)]
variable (ho : IsOpen (π.ker : Set G)) (hp : p.Coprime π.ker.index)
    (hm : Killed p M) (hs : Function.Surjective π)
include ho hp hm hs

lemma order_one {B : Action E (Segment.HOne (res π A))} (hb : B.comp π = oneAct π A) :
    h₁ (dual (d.comp π) A) = Nat.card (invariants (dual d B)) := by
  have e := fixedIso (evOne_eq π A d) (Fiber.one_bij (res π A) (res_trivial π A d) hm)
  rw [← fixed_over π hs (dual d B),← pull_dual,hb]
  exact Nat.card_congr ((first π (dual (d.comp π) A) ho hp (maps_killed hm)).toEquiv.trans e)

lemma order_two {C : Action E (HTwo (res π A))} (hc : C.comp π = twoAct π A) :
    h₂ (dual (d.comp π) A) = Nat.card (invariants (dual d C)) := by
  have e := fixedIso (evTwo_eq π A d) (Fiber.two_bij (res π A) (res_trivial π A d) hm)
  rw [← fixed_over π hs (dual d C),← pull_dual,hc,← two_order]
  exact Nat.card_congr ((second π (dual (d.comp π) A) ho hp (maps_killed hm)).toEquiv.trans e)
end Tunnel
end BUFM.PositiveBG.Signed
end

end


-- KDCoiso
section




set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
namespace Mirror
variable {i : M →+ N} {j : N →+ M}

def hMap (e : LocalRank.Equivariant A B i) : Segment.HOne A →+ Segment.HOne B :=
  descent (qOne _) (onto _ _) ((qOne B).comp (oneMap e)) (by
    intro z hz
    obtain ⟨m,hm⟩ := (zero_iff _).mp hz
    apply (zero_iff _).mpr
    refine ⟨i m,funext fun g => ?_⟩
    change B g (i m) - i m = i (z.val g)
    rw [← hm,← e,← map_sub]
    rfl)

lemma hMap_apply (e : LocalRank.Equivariant A B i) (z : cocycles A) :
    hMap e (qOne _ z) = qOne _ (oneMap e z) := descent_apply _ _ _ _ _

lemma hMap_inv (e : LocalRank.Equivariant A B i) (f : LocalRank.Equivariant B A j)
    (h : ∀ x, j (i x) = x) (y : Segment.HOne A) : hMap f (hMap e y) = y := by
  obtain ⟨z,rfl⟩ := onto _ _ y
  rw [hMap_apply,hMap_apply]
  exact congrArg (qOne A) (Subtype.ext (funext fun _ => h _))

lemma down_inv (e : LocalRank.Equivariant A B i) (f : LocalRank.Equivariant B A j)
    (h : ∀ x, j (i x) = x) (y : HTwo A) : down f (down e y) = y := by
  obtain ⟨z,rfl⟩ := onto _ _ y
  rw [down_apply,down_apply]
  exact congrArg (qTwo A) (Subtype.ext (funext fun _ => funext fun _ => h _))

lemma orders (e : LocalRank.Equivariant A B i) (h : Function.Bijective i) :
    h₀ A = h₀ B ∧ h₁ A = h₁ B ∧ h₂ A = h₂ B := by
  let j := (AddEquiv.ofBijective i h).symm.toAddMonoidHom
  have hj (x : M) : j (i x) = x := (AddEquiv.ofBijective i h).symm_apply_apply _
  have hi (x : N) : i (j x) = x := (AddEquiv.ofBijective i h).apply_symm_apply _
  have f : LocalRank.Equivariant B A j := fun g m => h.1 (by rw [hi,e,hi])
  refine ⟨Nat.card_congr (Tunnel.fixedIso e h),Nat.card_congr
    ⟨hMap e,hMap f,hMap_inv e f hj,hMap_inv f e hi⟩,?_⟩
  rw [← two_order,← two_order]
  exact Nat.card_congr ⟨down e,down f,down_inv e f hj,down_inv f e hi⟩

lemma ratio_of_orders [Finite M] (ha : IsLocallyConstant A) {x y z : ℚ}
    (hx : (h₀ A : ℚ) = x) (hy : (h₁ A : ℚ) = y) (hz : (h₂ A : ℚ) = z)
    (hp : 0 < y) (hq : 0 < z) : Bounded A ∧ ratio A = x * z / y := by
  rw [← hy,Nat.cast_pos] at hp
  rw [← hz,Nat.cast_pos] at hq
  have b := of_orders ha hp hq
  exact ⟨b,by rw [ratio_eq ha b,hx,hy,hz]⟩
end Mirror
end BUFM.PositiveBG.Signed
end

end


-- KDKummer
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
open Slice
variable {n : ℕ}

structure Kummer (n : ℕ) (A : Action G M) : Prop where
  smooth : ∀ m, IsLocallyConstant (fun g => A g m)
  divide : ∀ m : M, ∃ x : M, n • x = m
  hilbert : ∀ f, Z₁ A f → ∃ b, f = d₀ A b

namespace Kummer

lemma d_lc (e : Kummer n A) {f : G → M} (h : IsLocallyConstant f) : LC₂ (d₁ A f) := by
  have ha : IsLocallyConstant (fun z : G × G => A z.1 (f z.2)) := by
    rw [IsLocallyConstant.iff_exists_open]
    rintro ⟨g,k⟩
    refine ⟨{x | A x (f k) = A g (f k)} ×ˢ {x | f x = f k},(e.smooth (f k)).isOpen_fiber (A g (f k)) |>.prod (h.isOpen_fiber (f k)),
      ⟨rfl,rfl⟩,?_⟩
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    change A x (f y) = A g (f k)
    rw [show f y = f k from hy]
    exact hx
  exact ((h.comp_continuous continuous_fst).add ha).sub (h.comp_continuous continuous_mul)

lemma inclusion (A : Action G M) (n : ℕ) :
    LocalRank.Equivariant (tor n A) A (tors n M).subtype := fun _ _ => rfl

lemma kill_two (n : ℕ) (w : HTwo (tor n A)) : n • w = 0 :=
  Tunnel.two_killed _ (tors_k n) _

lemma mult_d1 (n : ℕ) (f : G → M) (x y : G) :
    d₁ A (fun g => n • f g) x y = n • d₁ A f x y := by
  simp only [d₁,nsmul_sub,nsmul_add,map_nsmul]

lemma injective (e : Kummer n A) : Function.Injective (down (inclusion A n)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro w
  obtain ⟨z,rfl⟩ := onto _ _ w
  rw [down_apply]
  intro hz
  obtain ⟨b,hb,he⟩ := (zero_iff _).mp hz
  have hc : Z₁ A (fun g => n • b g) := by
    refine ⟨hb.comp (fun x => n • x),?_⟩
    intro g h
    rw [mult_d1,← he]
    exact (z.val g h).property
  obtain ⟨m,hm⟩ := e.hilbert _ hc
  obtain ⟨r,rfl⟩ := e.divide m
  let t := fun g => b g - d₀ A r g
  have ht (g : G) : n • t g = 0 := by
    have h : n • b g = A g (n • r) - n • r := congrFun hm g
    unfold t
    rw [nsmul_sub,h,d₀,nsmul_sub,map_nsmul,sub_self]
  let f : G → tors n M := fun g => ⟨_,ht g⟩
  have hf : IsLocallyConstant f := IsLocallyConstant.desc _ Subtype.val
    (hb.sub ((e.smooth r).sub (IsLocallyConstant.const r))) Subtype.val_injective
  apply (zero_iff _).mpr
  refine ⟨f,hf,funext fun x => funext fun y => Subtype.ext ?_⟩
  change (z.val x y).val = d₁ A t x y
  have hy : (z.val x y).val = d₁ A b x y := congrFun (congrFun he x) y
  have h := d₁_d₀ A r x y
  rw [hy,← sub_eq_zero]
  simp only [d₁,t,map_sub] at h ⊢
  exact Eq.trans (by abel) h

lemma range (e : Kummer n A) (w : HTwo A) (hw : n • w = 0) :
    w ∈ (down (inclusion A n)).range := by
  obtain ⟨z,rfl⟩ := onto _ _ w
  rw [← map_nsmul] at hw
  obtain ⟨b,hb,he⟩ := (zero_iff _).mp hw
  choose r hr using e.divide
  let f := r ∘ b
  have hf := e.d_lc (hb.comp r)
  let y : ZTwo A := ⟨d₁ A f,hf,d₂_d₁ A _⟩
  have h (g k : G) : ∃ x : tors n M, (tors n M).subtype x = (z-y).val g k := by
    refine ⟨⟨_,?_⟩,rfl⟩
    change n • (z.val g k - d₁ A f g k) = 0
    have ht : n • z.val g k = d₁ A b g k := congrFun (congrFun he g) k
    rw [nsmul_sub,ht,← mult_d1]
    simp only [f,Function.comp_apply,hr,sub_self]
  obtain ⟨v,hv⟩ := pull_cycle (inclusion A n) Subtype.val_injective (z-y) h
  refine ⟨qTwo _ v,?_⟩
  have hy : qTwo A y = 0 := (zero_iff _).mpr ⟨f,hb.comp r,rfl⟩
  rw [down_apply,hv,map_sub,hy,sub_zero]

def second (e : Kummer n A) : HTwo (tor n A) ≃+ tors n (HTwo A) :=
  AddEquiv.ofBijective
    ((down (inclusion A n)).codRestrict _ fun x => show n • down (inclusion A n) x = 0 by
      rw [← map_nsmul,kill_two,map_zero])
    ⟨fun _ _ h => e.injective (congrArg Subtype.val h),fun x => by
      obtain ⟨y,hy⟩ := e.range _ x.property
      exact ⟨y,Subtype.ext hy⟩⟩
end Kummer
end BUFM.PositiveBG.Signed
end

end


-- KDKummerOne
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
open Slice
variable {n : ℕ}
namespace Kummer
variable (e : Kummer n A)

def delta (x : invariants A) (b : M) (hb : n • b = x.val) : cocycles (tor n A) := by
  have ht (g : G) : n • d₀ A b g = 0 := by
    rw [d₀,nsmul_sub,← map_nsmul,hb,(mem_invariants _).mp x.property,sub_self]
  let f : G → tors n M := fun g => ⟨_,ht g⟩
  have hf : IsLocallyConstant f := IsLocallyConstant.desc _ Subtype.val
    ((e.smooth b).sub (IsLocallyConstant.const b)) Subtype.val_injective
  exact ⟨f,hf,fun g k => Subtype.ext (d₁_d₀ A b g k)⟩

lemma delta_val (x : invariants A) (b : M) (hb : n • b = x.val) (g : G) :
    ((e.delta x b hb).val g).val = A g b - b := rfl

lemma independent (x : invariants A) (b c : M) (hb : n • b = x.val) (hc : n • c = x.val) :
    qOne _ (e.delta x b hb) = qOne _ (e.delta x c hc) := by
  apply (same_iff _ _).mpr
  have h : n • (b-c) = 0 := by rw [nsmul_sub,hb,hc,sub_self]
  refine ⟨⟨_,h⟩,funext fun g => Subtype.ext ?_⟩
  change A g (b-c) - (b-c) = (A g b - b) - (A g c - c)
  rw [map_sub]
  abel

def root (x : invariants A) := (e.divide x.val).choose
lemma root_eq (x : invariants A) : n • e.root x = x.val := (e.divide x.val).choose_spec

def encode : invariants A →+ Segment.HOne (tor n A) :=
  AddMonoidHom.mk' (fun x => qOne _ (e.delta x (e.root x) (e.root_eq x))) (by
    intro x y
    have h : n • (e.root x + e.root y) = (x+y).val := by rw [nsmul_add,root_eq,root_eq];rfl
    dsimp only
    rw [e.independent (x+y) _ _ (e.root_eq _) h,← map_add]
    refine congrArg (qOne _) (Subtype.ext (funext fun g => Subtype.ext ?_))
    change A g (e.root x + e.root y) - (e.root x + e.root y) =
      (A g (e.root x) - e.root x) + (A g (e.root y) - e.root y)
    rw [map_add]
    abel)

lemma encode_eq (x : invariants A) (b : M) (hb : n • b = x.val) :
    e.encode x = qOne _ (e.delta x b hb) := e.independent x _ _ (e.root_eq _) hb

lemma encode_zero (x : invariants A) : e.encode x = 0 ↔ ∃ y, n • y = x := by
  constructor
  · rw [encode_eq e x _ (e.root_eq x)]
    intro h
    obtain ⟨m,hm⟩ := (zero_iff _).mp h
    have ht : e.root x - m.val ∈ invariants A := by
      rw [mem_invariants]
      intro g
      have h' : A g m.val - m.val = A g (e.root x) - e.root x :=
        congrArg Subtype.val (congrFun hm g)
      rw [map_sub,← sub_eq_zero]
      rw [← sub_eq_zero] at h'
      exact Eq.trans (by abel) (neg_eq_zero.mpr h')
    refine ⟨⟨_,ht⟩,Subtype.ext ?_⟩
    change n • (e.root x - m.val) = x.val
    rw [nsmul_sub,root_eq,show n • m.val = 0 from m.property,sub_zero]
  · rintro ⟨y,rfl⟩
    rw [encode_eq e _ y.val rfl]
    have h : e.delta (n • y) y.val rfl = 0 := Subtype.ext (funext fun g =>
      Subtype.ext (sub_eq_zero.mpr ((mem_invariants _).mp y.property g)))
    rw [h,map_zero]

lemma encode_onto : Function.Surjective e.encode := by
  intro w
  obtain ⟨z,rfl⟩ := onto _ _ w
  obtain ⟨b,hb⟩ := e.hilbert _ (oneMap (inclusion A n) z).property
  have he (g : G) : (z.val g).val = A g b - b := congrFun hb g
  have ht : n • b ∈ invariants A := by
    rw [mem_invariants]
    intro g
    rw [map_nsmul,← sub_eq_zero,← nsmul_sub,← he]
    exact (z.val g).property
  refine ⟨⟨_,ht⟩,?_⟩
  rw [encode_eq e _ b rfl]
  exact congrArg (qOne _) (Subtype.ext (funext fun g => Subtype.ext (he g).symm))

def first : mod n (invariants A) ≃+ Segment.HOne (tor n A) := by
  let f := descent (take n (invariants A)) (take_surj _) e.encode
    (fun x h => (e.encode_zero x).mpr ((take_eq _ _).mp h))
  have h (x : invariants A) : f (take n _ x) = e.encode x := descent_apply _ _ _ _ _
  refine AddEquiv.ofBijective f ⟨(injective_iff_map_eq_zero _).mpr ?_,?_⟩
  · intro x
    obtain ⟨y,rfl⟩ := take_surj n x
    rw [h,e.encode_zero,take_eq]
    exact id
  · intro y
    obtain ⟨x,rfl⟩ := e.encode_onto y
    exact ⟨_,h x⟩
lemma first_take (x : invariants A) : e.first (take n _ x) = e.encode x :=
  descent_apply (take n (invariants A)) (take_surj _) e.encode
    (fun y h => (e.encode_zero y).mpr ((take_eq _ _).mp h)) x
end Kummer
end BUFM.PositiveBG.Signed
end

end


-- KDTameRatio
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
open Vector Tunnel
variable {p : ℕ} [Fact p.Prime] {E : Type u} [Group E] [Finite E] {π : G →* E}
variable {D : Action E M} {W : Action E N}

abbrev charge (hp : p.Coprime (Nat.card E)) [Finite M] [Finite N]
    (D : Action E M) (W : Action E N) : Mass E p :=
  letI := finite_maps (T:=M) (M:=N)
  (Fixed.mass hp).post (dual D W)

abbrev H₁ (π : G →* E) (W : Action E N) :=
  Segment.HOne (res π (W.comp π))
abbrev H₂ (π : G →* E) (W : Action E N) :=
  HTwo (res π (W.comp π))

structure Cohomology (π : G →* E) (W : Action E N) where
  first : Action E (H₁ π W)
  second : Action E (H₂ π W)
  left : first.comp π = oneAct π (W.comp π)
  right : second.comp π = twoAct π (W.comp π)

def cohomology (hs : Function.Surjective π) (W : Action E N) : Cohomology π W where
  first := ((factors1 π (A:=W.comp π)).model hs).choose
  second := ((factors2 π (A:=W.comp π)).model hs).choose
  left := ((factors1 π (A:=W.comp π)).model hs).choose_spec
  right := ((factors2 π (A:=W.comp π)).model hs).choose_spec

def Mass.euler (F : Mass E p) {π : G →* E} {W : Action E N} (s : Cohomology π W) : ℚ :=
  F.value W * F.value s.second / F.value s.first

lemma rate [Finite M] [Finite N] (hp : p.Coprime (Nat.card E)) (hs : Function.Surjective π)
    (hc : IsLocallyConstant π) (hm : Killed p M) (hw : Nat.card N = p)
    (s : Cohomology π W) (b : Bounded (res π (W.comp π))) (D : Action E M) :
    Bounded (D.comp π) ∧ ratio (D.comp π) = (charge hp D W).euler s := by
  haveI := b.one
  haveI := b.two
  haveI : Finite (H₁ π W) := classes_finite _ _
  haveI := finite_maps (M:=N) (T:=M)
  haveI : Finite (X₀ π.ker) :=
    Finite.of_injective _ (QuotientGroup.quotientKerEquivOfSurjective π hs).injective
  have hp' : p.Coprime π.ker.index := by
    rw [Subgroup.index_eq_card,Nat.card_congr
      (QuotientGroup.quotientKerEquivOfSurjective π hs).toEquiv]
    exact hp
  have hW := Mirror.scalar_k hw
  have ho : IsOpen (π.ker : Set G) := hc.isOpen_fiber 1
  let F := charge hp D W
  let d := dual D W
  have e : LocalRank.Equivariant (D.comp π) (dual (d.comp π) (W.comp π))
      (Mirror.evaluation M N) := by
    rw [pull_dual]
    exact fun g => Mirror.eq D W (π g)
  obtain ⟨e₀,e₁,e₂⟩ := Mirror.orders e (Mirror.perfect hm hw)
  have t₁ := order_one π (W.comp π) d ho hp' hW hs s.left
  have t₂ := order_two π (W.comp π) d ho hp' hW hs s.right
  have t₀ : h₀ (dual (d.comp π) (W.comp π)) = Nat.card (invariants (dual d W)) := by
    rw [pull_dual]
    exact congrArg (fun H : AddSubgroup _ => Nat.card H) (fixed_over π hs _)
  apply Mirror.ratio_of_orders (x:=F.value W) (y:=F.value s.first) (z:=F.value s.second) (hc.comp D)
  · exact congrArg Nat.cast (e₀.trans t₀)
  · exact congrArg Nat.cast (e₁.trans t₁)
  · exact congrArg Nat.cast (e₂.trans t₂)
  · exact F.pos _ (one_killed _ hW)
  · exact F.pos _ (two_killed _ hW)
#print axioms rate
end BUFM.PositiveBG.Signed
end

end


-- KDKummerAction
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
namespace Tunnel
open Vector
variable {E : Type u} [Group E] (π : G →* E) (A : Action G M)
open Slice
def fixed : Action G (invariants (res π A)) :=
  subAct (A:=A) (fun g m hm => (mem_invariants _).mpr fun t => by
    rw [pull_act,(mem_invariants _).mp hm])

lemma fixed_apply (g : G) (m : invariants (res π A)) :
    (fixed π A g m).val = A g m.val := rfl

lemma factors_fixed : Factors π (fixed π A) := by
  intro g hg
  apply AddMonoidHom.ext
  intro x
  exact Subtype.ext ((mem_invariants _).mp x.property ⟨g,hg⟩)

def field (hs : Function.Surjective π) := ((factors_fixed π A).model hs).choose
lemma field_eq (hs : Function.Surjective π) : (field π A hs).comp π = fixed π A :=
  ((factors_fixed π A).model hs).choose_spec

variable {n : ℕ}
lemma k_one (e : Kummer n (res π A)) : LocalRank.Equivariant (rem n (fixed π A))
    (oneAct π (tor n A)) e.first.toAddMonoidHom := by
  intro g x
  obtain ⟨m,rfl⟩ := take_surj n x
  let b := e.root m
  have hb : n • b = m.val := e.root_eq m
  have hh : n • A g b = (fixed π A g m).val := by rw [← map_nsmul,hb,fixed_apply]
  change e.first (rem n (fixed π A) g (take n _ m)) = oneAct π (tor n A) g (e.first (take n _ m))
  rw [rem_take,
    Kummer.first_take,Kummer.first_take,e.encode_eq _ b hb,e.encode_eq _ (A g b) hh]
  refine Eq.trans ?_ (one_apply π (tor n A) g (e.delta m b hb)).symm
  refine congrArg (qOne _) (Subtype.ext (funext fun t => Subtype.ext ?_))
  change res π A t (A g b) - A g b = A g (res π A (pull π g t) b - b)
  rw [pull_act,map_sub]

lemma k_equiv (hs : Function.Surjective π) (e : Kummer n (res π A))
    {B : Action G (tors n M)} (hb : B = tor n A)
    {C : Action E (Segment.HOne (res π B))} (hc : C.comp π = oneAct π B) :
    ∃ i : mod n (invariants (res π A)) →+ Segment.HOne (res π B),
      Function.Bijective i ∧ LocalRank.Equivariant (rem n (field π A hs)) C i := by
  subst B
  refine ⟨e.first.toAddMonoidHom,e.first.bijective,?_⟩
  intro g x
  obtain ⟨g,rfl⟩ := hs g
  have h : rem n (field π A hs) (π g) = rem n (fixed π A) g := by
    rw [← field_eq π A hs]
    rfl
  rw [h,show C (π g) = _ from DFunLike.congr_fun hc g]
  exact k_one π A e g x
end Tunnel
end BUFM.PositiveBG.Signed
end

end


-- KDKummerValue
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
namespace Tunnel
open Vector
variable {E : Type u} [Group E] (π : G →* E) (A : Action G M)
open Slice
variable {p : ℕ} [Fact p.Prime] (hs : Function.Surjective π)
variable {W : Action E (tors p M)} (hw : W.comp π = tor p A)
variable (e : Kummer p (res π A))

def unpack : tors p (invariants (res π A)) →+ tors p M :=
  tmap p (invariants (res π A)).subtype

include hw in
lemma unpack_bij : Function.Bijective (unpack π A (p:=p)) := by
  refine ⟨tmap_inj _ _ Subtype.val_injective,?_⟩
  intro x
  have hi : x.val ∈ invariants (res π A) := by
    rw [mem_invariants]
    intro t
    have h : tor p A t.val x = x := by
      rw [← hw,MonoidHom.comp_apply,show π t.val = 1 from t.property,map_one,AddMonoid.End.one_apply]
    exact congrArg Subtype.val h
  exact ⟨⟨⟨_,hi⟩,Subtype.ext (show p • x.val = 0 from x.property)⟩,rfl⟩

include hw in
lemma unpack_eq : LocalRank.Equivariant (tor p (field π A hs)) W (unpack π A) := by
  intro g x
  obtain ⟨g,rfl⟩ := hs g
  change unpack π A (tor p (field π A hs) (π g) x) = W.comp π g (unpack π A x)
  rw [hw]
  apply Subtype.ext
  change ((field π A hs).comp π g x.val).val = A g x.val.val
  rw [field_eq]
  rfl

variable [Finite (tors p M)] (F : Mass E p) (c : Cohomology π W)
    (hf : Parts p (invariants (res π A)))

include hw e hf hs in
lemma count_first :
    Finite (H₁ π W) ∧ F.norm (field π A hs) = F.value c.first / F.value W := by
  obtain ⟨i,hi,h⟩ := k_equiv π A hs e hw c.left
  haveI := hf.left
  haveI := hf.right
  haveI := Finite.of_surjective _ hi.2
  refine ⟨inferInstance,?_⟩
  rw [Mass.norm,F.iso (tors_k _) (unpack_eq π A hs hw) (unpack_bij π A hw),
    F.iso (one_killed (res π (W.comp π)) (tors_k p)) h hi]

variable [Finite (X₀ π.ker)] (hp : p.Coprime π.ker.index)
include hs hp in
lemma two_trivial (B : Action G N) (hn : Killed p N)
    (a : Nat.card (HTwo B) = p) (b : Nat.card (HTwo (res π B)) = p)
    (ho : IsOpen (π.ker:Set G)) {C : Action E (HTwo (res π B))}
    (hc : C.comp π = twoAct π B) : C = LocalRank.trivial _ _ := by
  have h : 0 < p := (Fact.out : p.Prime).pos
  haveI : Finite (HTwo (res π B)) := Nat.finite_of_card_ne_zero (by rw [b]; exact h.ne')
  have he := (Nat.bijective_iff_injective_and_card (dTwo π B)).mpr
    ⟨inject_two π B ho hp hn,a.trans b.symm⟩
  apply MonoidHom.ext
  intro g
  obtain ⟨x,rfl⟩ := hs g
  apply AddMonoidHom.ext
  intro m
  obtain ⟨z,rfl⟩ := he.2 m
  rw [show C (π x) = _ from DFunLike.congr_fun hc x]
  exact (mem_invariants _).mp (dTwo_fixed π B z) x
end Tunnel
end BUFM.PositiveBG.Signed
end

end


-- KDKummerLaw
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
namespace Tunnel
open Vector
variable {E : Type u} [Group E] (π : G →* E) (A : Action G M)
open Slice
variable {p : ℕ} [Fact p.Prime] [Finite E]
    (hs : Function.Surjective π) (hc : IsLocallyConstant π) (hp : p.Coprime (Nat.card E))
    {W : Action E (tors p M)} (hw : W.comp π = tor p A)
    (e : Kummer p (res π A))
    (hM : Nat.card (tors p M) = p) (hf : Parts p (invariants (res π A)))
    (b : Nat.card (HTwo (tor p A)) = p) (k : Nat.card (HTwo (tor p (res π A))) = p)
    {Z : Type u} [AddCommGroup Z] (hz : Nat.card Z = p)

lemma trivial_value (F : Mass E p) {V : Type u} [AddCommGroup V]
    (hv : Nat.card V = p) (hz : Nat.card Z = p) :
    F.value (LocalRank.trivial E V) = F.value (LocalRank.trivial E Z) := by
  haveI : Finite V := Nat.finite_of_card_ne_zero (hv.symm ▸ (Fact.out : p.Prime).ne_zero)
  haveI : Finite Z := Nat.finite_of_card_ne_zero (hz.symm ▸ (Fact.out : p.Prime).ne_zero)
  let i := (Mirror.basis hv).trans (Mirror.basis hz).symm
  exact F.iso (Mirror.scalar_k hz) (i:=i.toAddMonoidHom) (fun _ _ => rfl) i.bijective

include hs hc hp hw e hM hf b k hz in
lemma law (F : Mass E p) (s : Cohomology π W) :
    Bounded (res π (W.comp π)) ∧ F.euler s = F.value (LocalRank.trivial E Z) /
      F.norm (field π A hs) := by
  haveI : Finite (tors p M) := Nat.finite_of_card_ne_zero
    (hM.symm ▸ (Fact.out : p.Prime).ne_zero)
  haveI : Finite (X₀ π.ker) :=
    Finite.of_injective _ (QuotientGroup.quotientKerEquivOfSurjective π hs).injective
  have hp' : p.Coprime π.ker.index := by
    rw [Subgroup.index_eq_card,Nat.card_congr
      (QuotientGroup.quotientKerEquivOfSurjective π hs).toEquiv]
    exact hp
  have ho : IsOpen (π.ker : Set G) := hc.isOpen_fiber 1
  have a : Nat.card (HTwo (W.comp π)) = p := by rw [hw]; exact b
  have y : Nat.card (H₂ π W) = p := by unfold H₂; rw [hw]; exact k
  have ht := two_trivial π hs hp' (W.comp π) (tors_k p) a y ho s.right
  obtain ⟨f,h⟩ := count_first π A hs hw e F s hf
  constructor
  · have h₁ : 0 < h₁ (res π (W.comp π)) := Nat.card_pos (α:=H₁ π W)
    have h₂ : 0 < h₂ (res π (W.comp π)) := by
      rw [← two_order,y]
      exact (Fact.out : p.Prime).pos
    exact of_orders ((hc.comp W).comp_continuous continuous_subtype_val) h₁ h₂
  · rw [Mass.euler,h,ht,trivial_value F y hz,div_div_eq_mul_div,mul_comm (F.value W)]

include hs hc hp hw e hM hf b k hz in
theorem local_rate [Finite N] (D : Action E N) (hn : Killed p N) :
    Bounded (D.comp π) ∧
    ∀ (ht : Finite (tors p M)), letI := ht
    ratio (D.comp π) = (charge hp D W).value (LocalRank.trivial E Z) /
      (charge hp D W).norm (field π A hs) := by
  haveI ht : Finite (tors p M) := Nat.finite_of_card_ne_zero
    (hM.symm ▸ (Fact.out : p.Prime).ne_zero)
  let F := charge hp D W
  let s := cohomology hs W
  obtain ⟨a,c⟩ := law π A hs hc hp hw e hM hf b k hz F s
  obtain ⟨u,v⟩ := rate hp hs hc hn hM s a D
  exact ⟨u,fun _ => v.trans c⟩
#print axioms local_rate
end Tunnel
end BUFM.PositiveBG.Signed
end

end


-- KDDeep
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
namespace Dvr
open Slice IsLocalRing
variable {R : Type u} [CommRing R]
open Polynomial

lemma quadratic (u : R) (n : ℕ) :
    ∃ f : R[X], ∀ x : R, (1+u*x)^n = 1 + n*(u*x) + (u*x)^2 * f.eval x := by
  induction n with
  | zero => exact ⟨0,fun _ => by simp⟩
  | succ n ih =>
    obtain ⟨f,hf⟩ := ih
    refine ⟨Polynomial.C (n:R) + (1 + Polynomial.C u * X) * f, fun x => ?_⟩
    rw [pow_succ,hf,Nat.cast_succ,eval_add,eval_C,eval_mul,eval_add,eval_one,eval_mul,eval_C,eval_X]
    ring

def depth (p : ℕ) (t : R) := (p:R)^2 * t
lemma expansion (p : ℕ) (t : R) :
    ∃ f : R[X], ∀ x : R, (1+depth p t*x)^p =
      1 + (p:R) * depth p t * (x + t * ((p:R) * x^2 * f.eval x)) := by
  obtain ⟨f,h⟩ := quadratic (depth p t) p
  refine ⟨f,fun x => ?_⟩
  rw [h]
  unfold depth
  ring

variable [IsLocalRing R] {t : R}

lemma unit (ht : t ∈ maximalIdeal R) (x : R) : IsUnit (1+t*x) := by
  have he : -(t*x) ∈ maximalIdeal R :=
    (maximalIdeal R).neg_mem (Ideal.mul_mem_right _ _ ht)
  simpa using isUnit_one_sub_self_of_mem_nonunits _ he

lemma deep_mem (p : ℕ) (ht : t ∈ maximalIdeal R) : depth p t ∈ maximalIdeal R :=
  Ideal.mul_mem_left _ _ ht

lemma fill [IsAdicComplete (maximalIdeal R) R] (p : ℕ) (ht : t ∈ maximalIdeal R) (y : R) :
    ∃ x : R, (1+depth p t*x)^p = 1 + (p:R) * depth p t * y := by
  obtain ⟨f,hf⟩ := expansion p t
  obtain ⟨x,hx⟩ := ProPresentation.solve_complete _ _ ht (Polynomial.C (p:R) * X^2 * f) y
  rw [eval_mul,eval_mul,eval_C,eval_pow,eval_X] at hx
  exact ⟨x,by rw [hf,hx]⟩

variable [IsDomain R] [CharZero R] {p : ℕ} [NeZero p]

lemma depth_ne (p : ℕ) [NeZero p] (ht : t ≠ 0) : depth p t ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne p))) ht

lemma power_one (ht : t ∈ maximalIdeal R) (hn : t ≠ 0) {x : R}
    (hx : (1+depth p t*x)^p = 1) : x = 0 := by
  obtain ⟨f,hf⟩ := expansion p t
  rw [hf,add_eq_left] at hx
  have h := (mul_eq_zero.mp hx).resolve_left
    (mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne p)) (depth_ne p hn))
  have e : x * (1+t*((p:R)*x*f.eval x)) = 0 := by
    exact Eq.trans (by ring) h
  exact (mul_eq_zero.mp e).resolve_right (unit ht _).ne_zero
end Dvr
end BUFM.PositiveBG.Signed
end

end


-- KDResidue
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
namespace Dvr
open Slice IsLocalRing
variable {R : Type u} [CommRing R]
abbrev ideal (x : R) := Ideal.span ({x} : Set R)
variable (R : Type u) [CommRing R]

def red (p : ℕ) : R →+ (R ⧸ ideal (p:R)) :=
  (Ideal.Quotient.mk (ideal (p:R))).toAddMonoidHom

lemma residue_zero (p : ℕ) (x : R) :
    red R p x = 0 ↔ ∃ y : R, p • y = x := by
  change Ideal.Quotient.mk (ideal (p:R)) x = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem,ideal,Ideal.mem_span_singleton]
  exact ⟨fun ⟨y,h⟩ => ⟨y,by rw [nsmul_eq_mul,← h]⟩,
    fun ⟨y,h⟩ => ⟨y,by rw [← h,nsmul_eq_mul]⟩⟩

def residue (p : ℕ) : mod p R ≃+ (R ⧸ ideal (p:R)) := by
  let f := QuotientAddGroup.lift (Slice.times p R).range (red R p)
    (fun x hx => (residue_zero R p x).mpr hx)
  refine AddEquiv.ofBijective f ⟨(injective_iff_map_eq_zero _).mpr ?_,?_⟩
  · intro x
    obtain ⟨x,rfl⟩ := take_surj p x
    exact fun h => (take_eq _ _).mpr ((residue_zero _ _ _).mp h)
  · intro x
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨take p _ x,rfl⟩

variable {R}
abbrev units (R : Type u) [CommRing R] := Additive (Rˣ)

def reduce (a : R) : units R →+ units (R ⧸ ideal a) :=
  (Units.map (Ideal.Quotient.mk (ideal a)).toMonoidHom).toAdditive

abbrev congruence (a : R) := (reduce a).ker

lemma congruence_iff (a : R) (x : units R) :
    x ∈ congruence a ↔ ∃ z : R, x.toMul.val = 1+a*z := by
  change Units.map (Ideal.Quotient.mk _).toMonoidHom x.toMul = 1 ↔ _
  rw [Units.ext_iff]
  change Ideal.Quotient.mk (ideal a) x.toMul.val = 1 ↔ _
  rw [← map_one (Ideal.Quotient.mk _),Ideal.Quotient.eq,ideal,Ideal.mem_span_singleton]
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z,by rw [← hz];ring⟩
  · rintro ⟨z,hz⟩
    exact ⟨z,by rw [hz];ring⟩

variable [IsDomain R] [IsDiscreteValuationRing R] [Finite (ResidueField R)]
lemma trunc_finite {a : R} (h : a ≠ 0) : Finite (R ⧸ ideal a) := by
  obtain ⟨u,hu⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨n,e⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible
    (show ideal a ≠ ⊥ from by rw [ideal,Ne,Ideal.span_singleton_eq_bot]; exact h) hu
  rw [e,← Ideal.span_singleton_pow,← hu.maximalIdeal_eq]
  haveI : Finite (R ⧸ maximalIdeal R) := ‹Finite (ResidueField R)›
  exact Ideal.finite_quotient_pow (IsNoetherian.noetherian (maximalIdeal R)) n

lemma congruence_finite {a : R} (h : a ≠ 0) : Finite (units R ⧸ congruence a) := by
  haveI := trunc_finite h
  exact Finite.of_injective _ (QuotientAddGroup.quotientKerEquivRange (reduce a)).injective

variable (R) [CharZero R]
lemma ring_tor (p : ℕ) [NeZero p] : Subsingleton (tors p R) := by
  refine ⟨fun x y => Subtype.ext ?_⟩
  have h : p • x.val = p • y.val :=
    (show p • x.val = 0 from x.property).trans (show p • y.val = 0 from y.property).symm
  rw [nsmul_eq_mul,nsmul_eq_mul] at h
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne p)) h

lemma ring_parts (p : ℕ) [NeZero p] : Parts p R := by
  haveI := ring_tor R p
  haveI := trunc_finite (Nat.cast_ne_zero (R:=R) |>.mpr (NeZero.ne p))
  exact ⟨inferInstance,Finite.of_injective _ (residue R p).injective⟩
end Dvr
end BUFM.PositiveBG.Signed
end

end


-- KDPrincipal
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
namespace Dvr
open Slice IsLocalRing
variable {R : Type u} [CommRing R]
variable {a : R} {p : ℕ} {t : R}
def coord (x : congruence a) := ((congruence_iff _ _).mp x.property).choose
lemma coordinate (x : congruence a) : x.val.toMul.val = 1+a*coord x :=
  ((congruence_iff _ _).mp x.property).choose_spec

variable [IsDomain R] [CharZero R] [IsLocalRing R]
lemma detect (ha : a ≠ 0) (x : congruence a) {r : R} (hr : x.val.toMul.val = 1+a*r) :
    coord x = r := mul_left_cancel₀ ha (add_left_cancel ((coordinate x).symm.trans hr))

lemma coord_add (ha : a ≠ 0) (x y : congruence a) :
    coord (x+y) = coord x + coord y + a*coord x*coord y := by
  apply detect ha
  change x.val.toMul.val * y.val.toMul.val = _
  rw [coordinate,coordinate]
  ring

variable (p : ℕ) [NeZero p] (hn : t ≠ 0)
def linear (hn : t ≠ 0) : congruence (depth p t) →+ mod p R :=
  AddMonoidHom.mk' (fun x => take p R (coord x)) (by
    intro x y
    dsimp only
    rw [coord_add (depth_ne p hn),map_add,map_add]
    have h : take p R (depth p t * coord x * coord y) = 0 :=
      (take_eq _ _).mpr ⟨p * t * coord x * coord y,by rw [nsmul_eq_mul];unfold depth;ring⟩
    rw [h,add_zero])

variable (ht : t ∈ maximalIdeal R)
def lift (ht : t ∈ maximalIdeal R) (x : R) : congruence (depth p t) :=
  ⟨Additive.ofMul (unit (deep_mem p ht) x).unit,(congruence_iff _ _).mpr ⟨x,rfl⟩⟩

include hn ht
lemma deep_tors : Subsingleton (tors p (congruence (depth p t))) := by
  have h (x : tors p (congruence (depth p t))) : x = 0 := by
    have e : x.val.val.toMul.val ^ p = 1 := by
      rw [← Units.val_pow_eq_pow_val,← toMul_nsmul]
      exact congrArg (fun y : congruence (depth p t) => y.val.toMul.val)
        (show p • x.val = 0 from x.property)
    rw [coordinate] at e
    apply Subtype.ext
    apply Subtype.ext
    apply Additive.toMul.injective
    apply Units.ext
    change x.val.val.toMul.val = 1
    rw [coordinate,power_one ht hn e,mul_zero,add_zero]
  exact ⟨fun x y => (h x).trans (h y).symm⟩

lemma linear_surj : Function.Surjective (linear p hn) := by
  intro z
  obtain ⟨x,rfl⟩ := take_surj p z
  exact ⟨lift p ht x,congrArg (take p R) (detect (depth_ne _ hn) _ rfl)⟩

variable [IsAdicComplete (maximalIdeal R) R]
lemma linear_ker (x : congruence (depth p t)) :
    linear p hn x = 0 ↔ ∃ y, p • y = x := by
  constructor
  · intro h
    obtain ⟨y,hy⟩ := (take_eq _ (coord x)).mp h
    obtain ⟨z,hz⟩ := fill p ht y
    refine ⟨lift p ht z,Subtype.ext (Additive.toMul.injective (Units.ext ?_))⟩
    change ((1+depth p t*z) ^ p) = x.val.toMul.val
    rw [coordinate,← hy,nsmul_eq_mul,hz]
    ring
  · rintro ⟨y,rfl⟩
    rw [map_nsmul,mod_k]

def principal (hn : t ≠ 0) (ht : t ∈ maximalIdeal R) : mod p (congruence (depth p t)) ≃+ mod p R := by
  let f := QuotientAddGroup.lift (Slice.times p _).range (linear p hn)
    (fun x hx => (linear_ker p hn ht x).mpr hx)
  refine AddEquiv.ofBijective f ⟨(injective_iff_map_eq_zero _).mpr ?_,?_⟩
  · intro x
    obtain ⟨x,rfl⟩ := take_surj p x
    exact fun h => (take_eq _ _).mpr ((linear_ker p hn ht x).mp h)
  · intro x
    obtain ⟨y,rfl⟩ := linear_surj p hn ht x
    exact ⟨take p _ y,rfl⟩

lemma principal_take (x : congruence (depth p t)) :
    principal p hn ht (take p _ x) = take p R (coord x) := rfl
end Dvr
end BUFM.PositiveBG.Signed
end

end


-- KDUnitAction
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
namespace Dvr
open Slice IsLocalRing
variable {R : Type u} [CommRing R]
variable (σ : G →* RingAut R)
def ringAction : Action G R where
  toFun g := (σ g).toAddMonoidHom
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

def unitAction : Action G (units R) where
  toFun g := (Units.map (σ g).toMonoidHom).toAdditive
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

lemma unit_val (g : G) (x : units R) :
    (unitAction σ g x).toMul.val = σ g x.toMul.val := rfl

variable {t : R} (fix : ∀ g, σ g t = t)

include fix in
lemma congruent (g : G) (x : units R) (h : x ∈ congruence t) :
    unitAction σ g x ∈ congruence t := by
  rw [congruence_iff] at h ⊢
  obtain ⟨y,hy⟩ := h
  exact ⟨σ g y,by rw [unit_val,hy,map_add,map_one,map_mul,fix]⟩

def unitSub (fix : ∀ g, σ g t = t) := subAct (A:=unitAction σ) (congruent σ fix)

lemma unitSub_eq : LocalRank.Equivariant (unitSub σ fix) (unitAction σ) (congruence t).subtype :=
  fun _ _ => rfl

variable [IsDomain R] [IsDiscreteValuationRing R] [CharZero R]
variable [Finite (ResidueField R)] [IsAdicComplete (maximalIdeal R) R]
variable {p : ℕ} [Fact p.Prime]
include fix
lemma principal_eq (ht : t ∈ maximalIdeal R) (hn : t ≠ 0) :
    let s : ∀ g, σ g (depth p t) = depth p t := fun g => by simp [depth,fix]
    LocalRank.Equivariant (rem p (unitSub σ s)) (rem p (ringAction σ))
      (principal p hn ht).toAddMonoidHom := by
  intro s g x
  obtain ⟨x,rfl⟩ := take_surj p x
  change take p R (coord (unitSub σ s g x)) = take p R (σ g (coord x))
  apply congrArg (take p R)
  apply detect (depth_ne p hn)
  change σ g x.val.toMul.val = _
  rw [coordinate,map_add,map_one,map_mul,s]

lemma ring_norm (F : Mass G p) (ht : t ∈ maximalIdeal R) (hn : t ≠ 0) :
    Parts p (units R) ∧ F.norm (unitAction σ) = F.norm (ringAction σ) := by
  have s : ∀ g, σ g (depth p t) = depth p t := fun g => by simp [depth,fix]
  let B := unitSub σ s
  have he := unitSub_eq σ s
  have hf := ring_parts R p
  haveI := hf.right
  haveI := deep_tors p hn ht
  haveI : Finite (mod p (congruence (depth p t))) := Finite.of_injective _ (principal p hn ht).injective
  have hB : Parts p (congruence (depth p t)) := ⟨inferInstance,inferInstance⟩
  haveI : Finite (units R ⧸ (congruence (depth p t)).subtype.range) := by
    rw [AddSubgroup.range_subtype]
    exact congruence_finite (depth_ne p hn)
  refine ⟨(exact_range he Subtype.val_injective).middle hB (finite_parts _ _),?_⟩
  haveI := ring_tor R p
  rw [← F.norm_embed he Subtype.val_injective hB,Mass.norm,Mass.norm,
    F.one (A:=tor p B),F.one (A:=tor p (ringAction σ))]
  rw [F.iso (mod_k p) (principal_eq σ fix ht hn) (principal p hn ht).bijective]
end Dvr
end BUFM.PositiveBG.Signed
end

end


-- KDValued
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
namespace Dvr
open Slice IsLocalRing
variable {R : Type u} [CommRing R]
open IsDiscreteValuationRing
variable [IsDomain R] [IsDiscreteValuationRing R]
variable (R) (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
abbrev incline : units R →+ units K :=
  (Units.map (algebraMap R K).toMonoidHom).toAdditive
lemma incline_inj : Function.Injective (incline R K) :=
  fun _ _ h => Additive.toMul.injective (Units.ext <| IsFractionRing.injective R K
    (congrArg (fun u : units K => u.toMul.val) h))

abbrev index := units K ⧸ (incline R K).range
abbrev project := QuotientAddGroup.mk' (incline R K).range

variable {R} {a : R}
def factor (ha : a ≠ 0) : units K := Additive.ofMul (Units.mk0 (algebraMap R K a)
  ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr ha))

lemma factor_mul {x y : R} {h : x*y ≠ 0} (hx : x ≠ 0) (hy : y ≠ 0) :
    factor K h = factor K hx + factor K hy :=
  Additive.toMul.injective (Units.ext (map_mul _ _ _))

lemma factor_pow (ha : a ≠ 0) (n : ℕ) (h : a^n ≠ 0) : factor K h = n • factor K ha :=
  Additive.toMul.injective (Units.ext (by
    rw [toMul_nsmul,Units.val_pow_eq_pow_val]
    exact map_pow _ _ _))

lemma project_units (u : Rˣ) : project R K (factor K u.ne_zero) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr ⟨Additive.ofMul u,Additive.toMul.injective (Units.ext rfl)⟩

lemma project_ord (ha : Irreducible a) {x : R} (hx : x ≠ 0) :
    ∃ n : ℕ, project R K (factor K hx) = n • project R K (factor K ha.ne_zero) := by
  obtain ⟨n,u,rfl⟩ := eq_unit_mul_pow_irreducible hx ha
  refine ⟨n,?_⟩
  rw [factor_mul K u.ne_zero (pow_ne_zero _ ha.ne_zero),factor_pow K ha.ne_zero,
    map_add,project_units,map_nsmul]
  exact zero_add (n • project R K (factor K ha.ne_zero))

lemma fraction_decomp (x : units K) :
    ∃ a b : R, ∃ ha : a ≠ 0, ∃ hb : b ≠ 0, x = factor K ha - factor K hb := by
  obtain ⟨a,b,hb,h⟩ := IsFractionRing.div_surjective (A:=R) x.toMul.val
  have ha : a ≠ 0 := by
    intro e
    exact x.toMul.ne_zero (h.symm.trans (by rw [e,map_zero,zero_div]))
  refine ⟨a,b,ha,nonZeroDivisors.ne_zero hb,Additive.toMul.injective (Units.ext ?_)⟩
  rw [toMul_sub,Units.val_div_eq_div_val]
  exact h.symm

def basis (ha : Irreducible a) : ℤ →+ index R K :=
  AddMonoidHom.mk' (fun n => n • project R K (factor K ha.ne_zero)) (fun _ _ => add_zsmul _ _ _)

lemma basis_surj (ha : Irreducible a) : Function.Surjective (basis K ha) := by
  intro y
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective _ y
  obtain ⟨u,v,hu,hv,rfl⟩ := fraction_decomp (R:=R) K x
  obtain ⟨n,hn⟩ := project_ord K ha hu
  obtain ⟨m,hm⟩ := project_ord K ha hv
  refine ⟨(n : ℤ) - m,?_⟩
  change ((n:ℤ) - m) • project R K (factor K ha.ne_zero) = project R K (factor K hu - factor K hv)
  rw [sub_zsmul,natCast_zsmul,natCast_zsmul,map_sub,hn,hm]
  exact (sub_eq_add_neg (n • project R K (factor K ha.ne_zero)) (m • project R K (factor K ha.ne_zero))).symm

lemma basis_zero (ha : Irreducible a) {n : ℕ}
    (h : basis K ha n = 0) : n = 0 := by
  change (n:ℤ) • project R K (factor K ha.ne_zero) = 0 at h
  rw [natCast_zsmul,← map_nsmul,← factor_pow K ha.ne_zero n (pow_ne_zero n ha.ne_zero)] at h
  obtain ⟨u,hu⟩ := (QuotientAddGroup.eq_zero_iff _).mp h
  have e : u.toMul.val = a^n := IsFractionRing.injective R K
    (congrArg (fun v : units K => v.toMul.val) hu)
  by_contra hn
  exact ha.not_isUnit ((isUnit_pow_iff hn).mp (by rw [← e]; exact Units.isUnit _))

def generator (ha : Irreducible a) : ℤ ≃+ index R K :=
  AddEquiv.ofBijective (basis K ha)
    ⟨(injective_iff_map_eq_zero _).mpr fun n h => by
      have h' : basis K ha n.natAbs = 0 := by
        rw [Int.natCast_natAbs,abs_eq_max_neg]
        rcases le_total n (-n) with hl|hl
        · rw [max_eq_right hl,map_neg,h]; exact neg_zero (G:=index R K)
        · rw [max_eq_left hl,h]
      exact Int.natAbs_eq_zero.mp (basis_zero K ha h'),basis_surj K ha⟩
end Dvr
end BUFM.PositiveBG.Signed
end

end


-- KDOrder
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.Signed
open CompactSupport CompactSupport.Segment
open LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4000
variable {G M N L : Type u} [Group G]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    {A : Action G M} {B : Action G N} {C : Action G L}
namespace Dvr
open Slice IsLocalRing
variable {R : Type u} [CommRing R]
open IsDiscreteValuationRing
variable [IsDomain R] [IsDiscreteValuationRing R] {K : Type u}
    [Field K] [Algebra R K] [IsFractionRing R K]
variable (σ : G →* RingAut R) (τ : G →* RingAut K)
    (c : ∀ g x, τ g (algebraMap R K x) = algebraMap R K (σ g x))

include c in
lemma incline_eq : LocalRank.Equivariant (unitAction σ) (unitAction τ) (incline R K) :=
  fun g x => Additive.toMul.injective (Units.ext (c g x.toMul.val).symm)

variable {a : R} (ha : Irreducible a)
include c in
lemma same_degree (g : G) (x : units K) :
    project R K (unitAction τ g x) = project R K x := by
  have h (r : R) (hr : r ≠ 0) :
      project R K (unitAction τ g (factor K hr)) = project R K (factor K hr) := by
    obtain ⟨π,hπ⟩ := exists_irreducible R
    obtain ⟨n,u,rfl⟩ := eq_unit_mul_pow_irreducible hr hπ
    have hf : project R K (unitAction τ g (factor K hπ.ne_zero)) =
        project R K (factor K hπ.ne_zero) := by
      have hσ : Irreducible (σ g π) := hπ.map (σ g)
      obtain ⟨v,hv⟩ := associated_of_irreducible R hπ hσ
      have e : unitAction τ g (factor K hπ.ne_zero) =
          factor K hπ.ne_zero + factor K v.ne_zero := by
        apply Additive.toMul.injective
        apply Units.ext
        change τ g (algebraMap R K π) = algebraMap R K π * algebraMap R K v.val
        rw [c,← map_mul,hv]
      rw [e,map_add,project_units]
      exact add_zero (project R K _)
    have hu : project R K (unitAction τ g (factor K u.ne_zero)) = 0 := by
      have hu' : factor K u.ne_zero = incline R K (Additive.ofMul u) :=
        Additive.toMul.injective (Units.ext rfl)
      rw [hu',← incline_eq σ τ c]
      exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨_,rfl⟩
    rw [factor_mul K u.ne_zero (pow_ne_zero _ hπ.ne_zero),factor_pow K hπ.ne_zero,
      map_add,map_add,hu,map_nsmul,map_nsmul,hf,map_add,project_units,map_nsmul]
  obtain ⟨a,b,ha,hb,rfl⟩ := fraction_decomp (R:=R) K x
  rw [map_sub,map_sub,h a,h b,map_sub]

abbrev Integer := PUnit.{u+1} → ℤ
def valuation (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K] (ha : Irreducible a) :
    units K →+ Integer.{u} :=
  AddMonoidHom.mk' (fun x _ => (generator K ha).symm (project R K x))
    fun x y => funext fun _ => by dsimp only [Pi.add_apply]; rw [map_add,map_add]

include c in
lemma valuation_exact (ha : Irreducible a) :
    Exact (unitAction σ) (unitAction τ) (LocalRank.trivial G Integer.{u}) (incline R K)
      (valuation K ha) := by
  refine ⟨incline_eq σ τ c,?_,incline_inj R K,?_,?_⟩
  · intro g x
    funext _
    exact congrArg (generator K ha).symm (same_degree σ τ c g x)
  · intro z
    obtain ⟨x,hx⟩ := QuotientAddGroup.mk'_surjective _ (generator K ha (z .unit))
    refine ⟨x,funext fun y => ?_⟩
    change (generator K ha).symm (project R K x) = z y
    rw [show project R K x = _ from hx,AddEquiv.symm_apply_apply]
  · intro x
    have he : (generator K ha).symm (project R K x) = 0 ↔ project R K x = 0 := by
      have h0 : (generator K ha).symm 0 = 0 := map_zero _
      exact ⟨fun h => (generator K ha).symm.injective (h.trans h0.symm),fun h => h.symm ▸ h0⟩
    constructor
    · intro h
      have hx : (generator K ha).symm (project R K x) = 0 := congrFun h .unit
      exact (QuotientAddGroup.eq_zero_iff _).mp (he.mp hx)
    · rintro ⟨u,rfl⟩
      exact funext fun _ => he.mpr ((QuotientAddGroup.eq_zero_iff _).mpr ⟨_,rfl⟩)
end Dvr
end BUFM.PositiveBG.Signed
end

end
