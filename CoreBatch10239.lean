import CoreBatch10234
import CoreBatch10233
import CoreBatch00381


-- KDFinite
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
variable {p : ℕ} [Fact p.Prime] {Z : Type} [Group Z] [Finite Z]
    {W : Marks G} {s : G →* Z}
    {E : Type u} [Group E] {i : M →+ N} {q : N →+ L}

omit [TopologicalSpace G] [IsTopologicalGroup G] in
lemma Exact.pull (π : E →* G) (a : Exact A B C i q) :
    Exact (A.comp π) (B.comp π) (C.comp π) i q :=
  ⟨fun g => a.first (π g),fun g => a.last (π g),a.inj,a.sur,a.exact⟩

lemma Exact.coind {H : Subgroup G} {U : Action H M} {V : Action H N} {T : Action H L}
    (a : Exact U V T i q) : Exact (Vector.act U) (Vector.act V) (Vector.act T)
      (i.compLeft (G ⧸ H)) (q.compLeft (G ⧸ H)) := by
  refine ⟨fun g m => funext fun x => a.first _ _,fun g m => funext fun x => a.last _ _,
    fun _ _ e => funext fun x => a.inj (congrFun e _),?_,?_⟩
  · intro z
    choose y hy using fun x => a.sur (z x)
    exact ⟨y,funext hy⟩
  · intro y
    constructor
    · intro h
      choose z hz using fun x => (a.exact (y x)).mp (congrFun h x)
      exact ⟨z,funext hz⟩
    · rintro ⟨z,rfl⟩
      exact funext fun _ => a.zero _

namespace Subfields
variable (R : Subfields W p 1 s) (o : Marked W p 1)

include R in
lemma positive [Finite M] (ha : IsLocallyConstant A) (hm : Killed p M) :
    0 < W.weight A := W.weight_pos (R.bounded ha (by simpa using hm))

include R o in
lemma multiply [Finite M] [Finite N] [Finite L] (a : Exact A B C i q)
    (ha : IsLocallyConstant A) (hb : IsLocallyConstant B) (hc : IsLocallyConstant C)
    (hn : Killed p N) : W.weight B = W.weight A * W.weight C := by
  have t : Sequence A B C i q := ⟨a.first,a.last,a.inj,a.sur,a.exact,hb⟩
  have hm : ∀ m : M, p^1 • m = 0 := by simpa using a.first_killed hn
  have hl : ∀ m : L, p^1 • m = 0 := by simpa using a.last_killed hn
  exact t.weight_of_lift W (R.bounded ha hm) (R.bounded hc hl)
    (R.lift t (by simpa using hn)) (o _ _ hc hl)

include R o in
lemma same [Finite M] [Finite N] (ha : IsLocallyConstant A) (hb : IsLocallyConstant B)
    (hn : Killed p N) (e : LocalRank.Equivariant A B i) (he : Function.Bijective i) :
    W.weight A = W.weight B := by
  let D : Action G PUnit.{u+1} := trivial _ _
  have t : Exact A B D i 0 :=
    ⟨e,fun _ _ => Subsingleton.elim _ _,he.1,fun _ => ⟨0,Subsingleton.elim _ _⟩,
      fun _ => ⟨fun _ => he.2 _,fun _ => Subsingleton.elim _ _⟩⟩
  have hd := zero_correct W D
  rw [R.multiply o t ha hb (IsLocallyConstant.const 1) hn,(W.correct_iff hd.1).mp hd,mul_one]

def finiteMass {π : G →* E} (hπ : IsLocallyConstant π) : Mass E p where
  value D := W.weight (D.comp π)
  pos := fun {_ _ _} D h => R.positive (hπ.comp D) h
  add := fun {_ _ _ _ _ _ _ _ _ U V T _ _} a h =>
    R.multiply o (a.pull π) (hπ.comp U) (hπ.comp V) (hπ.comp T) h

def inducedMass {H : Subgroup G} [Finite (G ⧸ H)] (ho : IsOpen (H:Set G))
    {π : H →* E} (hπ : IsLocallyConstant π) : Mass E p where
  value D := W.weight (Vector.act (D.comp π))
  pos := fun {_ _ _} D h => R.positive (Vector.act_lc _ ho (hπ.comp D)) (Orbit.twist_k _ h)
  add := fun {_ _ _ _ _ _ _ _ _ U V T _ _} a h =>
    R.multiply o (a.pull π).coind (Vector.act_lc _ ho (hπ.comp U))
      (Vector.act_lc _ ho (hπ.comp V)) (Vector.act_lc _ ho (hπ.comp T)) (Orbit.twist_k _ h)
end Subfields
end BUFM.PositiveBG.Signed
end

end


-- KDArtin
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
open Vector Orbit
variable {p : ℕ} [Fact p.Prime] {Z : Type} [Group Z] [Finite Z]
    {W : Marks G} {s : G →* Z} {E : Type u} [Group E] [Finite E]

def TameAt (W : Marks G) (p : ℕ) : Prop :=
  ∀ (H : Subgroup G) [Finite (G ⧸ H)], IsOpen (H:Set G) →
  ∀ (Q : Type u) [Group Q] [Finite Q] (π : H →* Q),
    IsLocallyConstant π → Function.Surjective π → p.Coprime (Nat.card Q) →
  ∀ (T : Type u) [AddCommGroup T] [Finite T] (D : Action Q T),
    Killed p T → W.Correct (Vector.act (D.comp π))

namespace Subfields
variable (R : Subfields W p 1 s) (o : Marked W p 1) (t : TameAt W p)
include R o t

lemma cyclic {H : Subgroup G} [Finite (G ⧸ H)] (ho : IsOpen (H:Set G))
    {π : H →* E} (hc : IsLocallyConstant π) (hs : Function.Surjective π)
    [IsCyclic E] [Finite M] (D : Action E M) (hm : Killed p M) :
    W.weight (act (D.comp π)) = 1 := by
  letI : CommGroup E := IsCyclic.commGroup
  apply (R.inducedMass o ho hc).tame _ D hm
  intro Q _ _ f hf hq T _ _ D hd
  have h := t H ho _ (f.comp π) (hc.comp f) (hf.comp hs) hq T D hd
  exact (W.correct_iff h.1).mp h

lemma twisted {π : G →* E} (hc : IsLocallyConstant π) (hs : Function.Surjective π)
    (P : Subgroup E) [IsCyclic P] (X : Type u) [MulAction E X] [Finite X] [Finite M]
    (D : Action E M) (hm : Killed p M) :
    W.weight ((twist ((E ⧸ P) × X) D).comp π) = 1 := by
  let H := P.comap π
  haveI : Finite (G ⧸ H) := Finite.of_injective _ (correspond hs P).injective
  have ho : IsOpen (H:Set G) := hc (P:Set E)
  let u : H →* P := (π.comp H.subtype).codRestrict P (fun x => x.property)
  have hu : IsLocallyConstant u :=
    IsLocallyConstant.desc _ Subtype.val (hc.comp_continuous continuous_subtype_val)
      Subtype.val_injective
  have he : Function.Surjective u := by
    rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := hs y
    exact ⟨⟨x,hy⟩,rfl⟩
  let B := (twist X D).comp π
  let V := twist (G ⧸ H) B
  have hv : IsLocallyConstant V := by
    letI : MulAction E (E ⧸ P) := inferInstance
    rw [IsLocallyConstant.iff_exists_open]
    intro g
    refine ⟨_,hc.isOpen_fiber (π g),rfl,?_⟩
    intro k hk
    apply AddMonoidHom.ext
    intro v
    funext x
    have e : k⁻¹ • x = g⁻¹ • x := by
      apply (correspond hs P).injective
      rw [correspond_smul,correspond_smul,map_inv,map_inv,show π k = π g from hk]
    change twist X D (π k) (v (k⁻¹ • x)) = twist X D (π g) (v (g⁻¹ • x))
    rw [e,show π k = π g from hk]
  have hb : IsLocallyConstant B := hc.comp (twist X D)
  have hn := twist_k (G ⧸ H) (twist_k X hm)
  rw [R.same o (hc.comp (twist ((E ⧸ P) × X) D)) hv hn (weave_eq hs P X D) (weave_iso hs P X),
    ← R.same o (act_lc _ ho (hb.comp_continuous continuous_subtype_val))
      hv hn (rotate_eq H B) (rotate_iso H B)]
  exact R.cyclic o t ho hu he ((twist X D).comp P.subtype) (twist_k X hm)

lemma modulo : All W p 1 := by
  intro M _ _ A ha hm
  have h : Killed p M := by simpa using hm
  let π := A.toHomUnits.rangeRestrict
  haveI : Finite (AddMonoid.End M) := Finite.of_injective
    (fun f : AddMonoid.End M => (f : M → M)) DFunLike.coe_injective
  have hc : IsLocallyConstant π := IsLocallyConstant.desc _ Subtype.val
    (Polar.units_constant A ha) Subtype.val_injective
  let D : Action A.toHomUnits.range M := (Units.coeHom _).comp A.toHomUnits.range.subtype
  rw [W.correct_iff (R.bounded ha hm)]
  apply Orbit.cyclic_reduce (R.finiteMass o hc) _ (A:=D) h
  intro g X T _ _ _ _ V hv
  haveI : IsCyclic (Subgroup.zpowers g) := (Subgroup.isCyclic_iff_exists_zpowers_eq_top _).mpr ⟨g,rfl⟩
  exact R.twisted o t hc A.toHomUnits.rangeRestrict_surjective (Subgroup.zpowers g) X V hv

theorem euler [CompactSpace G] {b : ℕ} (hb : 0 < b) : All W p b ∧ AllHigh W p b := by
  have h : AllHigh W p 1 := fun _ _ _ _ => R.high
  exact ⟨primary o h (R.modulo o t) hb,higher o h hb⟩
end Subfields
#print axioms Subfields.euler
end BUFM.PositiveBG.Signed
end

end


-- KDDrag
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

abbrev res := A.comp π.ker.subtype

def pull (g : G) : π.ker →* π.ker where
  toFun h := ⟨g⁻¹ * h.val * g,by
    rw [MonoidHom.mem_ker,map_mul,map_mul,map_inv,show π h.val = 1 from h.property,
      mul_one,inv_mul_cancel]⟩
  map_one' := Subtype.ext (by change g⁻¹ * 1 * g = 1; simp)
  map_mul' x y := Subtype.ext (by change g⁻¹ * (x.val*y.val) * g = (g⁻¹*x.val*g)*(g⁻¹*y.val*g); group)

lemma pull_cont (g : G) : Continuous (pull π g) :=
  Continuous.subtype_mk ((continuous_const.mul continuous_subtype_val).mul continuous_const) _

lemma pull_one (x : π.ker) : pull π 1 x = x :=
  Subtype.ext (by change (1:G)⁻¹ * x.val * 1 = _; simp)
lemma pull_mul (g h : G) (x : π.ker) : pull π (g*h) x = pull π h (pull π g x) :=
  Subtype.ext (by change (g*h)⁻¹ * x.val * (g*h) = h⁻¹ * (g⁻¹ * x.val * g) * h; group)
lemma pull_exchange (g : G) (x : π.ker) : g * (pull π g x).val = x.val * g := by
  change g * (g⁻¹ * x.val * g) = _
  rw [← mul_assoc,mul_inv_cancel_left]

lemma pull_act (g : G) (x : π.ker) (m : M) :
    res π A x (A g m) = A g (res π A (pull π g x) m) := by
  change A x.val (A g m) = A g (A (pull π g x).val m)
  rw [← act_mul,← act_mul,pull_exchange]

def rollOne (g : G) : cocycles (res π A) →+ cocycles (res π A) where
  toFun z := ⟨fun h => A g (z.val (pull π g h)),
    (z.property.1.comp_continuous (pull_cont π g)).comp (A g),by
      intro x y
      simp only [d₁,pull_act,map_mul,← map_add,← map_sub]
      exact (congrArg (A g) (z.property.2 _ _)).trans (map_zero _)⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)

def rollTwo (g : G) : ZTwo (res π A) →+ ZTwo (res π A) where
  toFun z := ⟨fun h k => A g (z.val (pull π g h) (pull π g k)),
    (z.property.1.comp_continuous (((pull_cont π g).comp continuous_fst).prodMk
      ((pull_cont π g).comp continuous_snd))).comp (A g),by
      intro x y t
      simp only [d₂,pull_act,map_mul,← map_add,← map_sub]
      exact (congrArg (A g) (z.property.2 _ _ _)).trans (map_zero _)⟩
  map_zero' := Subtype.ext (funext fun _ => funext fun _ => map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ => funext fun _ => map_add _ _ _)

def swingOne (g : G) : Segment.HOne (res π A) →+ Segment.HOne (res π A) :=
  descent (qOne _) (onto _ _) ((qOne _).comp (rollOne π A g)) (by
    intro z hz
    obtain ⟨m,hm⟩ := (zero_iff _).mp hz
    apply (zero_iff _).mpr
    refine ⟨A g m,?_⟩
    funext h
    change res π A h (A g m) - A g m = A g (z.val _)
    rw [pull_act,← map_sub,← hm]
    rfl)

def swingTwo (g : G) : HTwo (res π A) →+ HTwo (res π A) :=
  descent (qTwo _) (onto _ _) ((qTwo _).comp (rollTwo π A g)) (by
    intro z hz
    obtain ⟨m,hm,e⟩ := (zero_iff _).mp hz
    apply (zero_iff _).mpr
    refine ⟨fun h => A g (m (pull π g h)), (hm.comp_continuous
      (pull_cont π g)).comp (A g),?_⟩
    funext h k
    change A g (z.val _ _) = _
    rw [e]
    simp only [d₁,pull_act,map_mul,map_add,map_sub])

lemma swingOne_apply (g : G) (z : cocycles (res π A)) :
    swingOne π A g (qOne _ z) = qOne _ (rollOne π A g z) :=
  descent_apply _ _ _ _ _

lemma swingTwo_apply (g : G) (z : ZTwo (res π A)) :
    swingTwo π A g (qTwo _ z) = qTwo _ (rollTwo π A g z) :=
  descent_apply _ _ _ _ _
end Tunnel
end BUFM.PositiveBG.Signed
end

end


-- KDPull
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
def oneAct : Action G (Segment.HOne (res π A)) where
  toFun := swingOne π A
  map_one' := by
    apply AddMonoidHom.ext
    intro w
    obtain ⟨z,rfl⟩ := onto _ _ w
    rw [swingOne_apply]
    refine congrArg (qOne _) (Subtype.ext (funext fun x => ?_))
    change A 1 (z.val (pull π 1 x)) = _
    rw [map_one,AddMonoid.End.one_apply,pull_one]
  map_mul' g h := by
    apply AddMonoidHom.ext
    intro w
    obtain ⟨z,rfl⟩ := onto _ _ w
    change swingOne π A (g*h) _ = swingOne π A g (swingOne π A h _)
    rw [swingOne_apply,swingOne_apply,swingOne_apply]
    refine congrArg (qOne _) (Subtype.ext (funext fun x => ?_))
    change A (g*h) (z.val (pull π (g*h) x)) = _
    rw [act_mul,pull_mul]
    rfl

def twoAct : Action G (HTwo (res π A)) where
  toFun := swingTwo π A
  map_one' := by
    apply AddMonoidHom.ext
    intro w
    obtain ⟨z,rfl⟩ := onto _ _ w
    rw [swingTwo_apply]
    refine congrArg (qTwo _) (Subtype.ext (funext fun x => funext fun y => ?_))
    change A 1 (z.val (pull π 1 x) (pull π 1 y)) = _
    rw [map_one,AddMonoid.End.one_apply,pull_one,pull_one]
  map_mul' g h := by
    apply AddMonoidHom.ext
    intro w
    obtain ⟨z,rfl⟩ := onto _ _ w
    change swingTwo π A (g*h) _ = swingTwo π A g (swingTwo π A h _)
    rw [swingTwo_apply,swingTwo_apply,swingTwo_apply]
    refine congrArg (qTwo _) (Subtype.ext (funext fun x => funext fun y => ?_))
    change A (g*h) (z.val (pull π (g*h) x) (pull π (g*h) y)) = _
    rw [act_mul,pull_mul,pull_mul]
    rfl

lemma one_apply (g : G) (z : cocycles (res π A)) :
    oneAct π A g (qOne _ z) = qOne _ (rollOne π A g z) := swingOne_apply _ _ _ _
lemma two_apply (g : G) (z : ZTwo (res π A)) :
    twoAct π A g (qTwo _ z) = qTwo _ (rollTwo π A g z) := swingTwo_apply _ _ _ _

variable {A}
lemma inner1 (z : cocycles A) {g x X : G} (h : g * X = x * g) :
    A g (z.val X) - z.val x = A x (z.val g) - z.val g := by
  have e := congrArg z.val h
  rw [Z₁.rule z.property,Z₁.rule z.property,← sub_eq_zero] at e
  rw [← sub_eq_zero]
  exact Eq.trans (by abel) e

lemma inner2 (z : ZTwo A) {g x y X Y : G} (h : g * X = x * g) (k : g * Y = y * g) :
    A g (z.val X Y) - z.val x y =
      z.val g X - z.val x g + A x (z.val g Y - z.val y g) -
        (z.val g (X*Y) - z.val (x*y) g) := by
  have e₁ := z.property.2 g X Y
  have e₂ := z.property.2 x g Y
  have e₃ := z.property.2 x y g
  simp only [d₂,h,k] at e₁ e₂ e₃
  rw [map_sub,← sub_eq_zero]
  have e : _ = (0 : M) :=
    (congrArg₂ (· + ·) (congrArg₂ (· - ·) e₁ e₂) e₃).trans (by simp)
  dsimp only at e
  exact Eq.trans (by abel) e

lemma factors1 : Factors π (oneAct π A) := by
  intro g hg
  let t : π.ker := ⟨g,hg⟩
  apply AddMonoidHom.ext
  intro y
  obtain ⟨z,rfl⟩ := onto _ _ y
  rw [one_apply,AddMonoid.End.one_apply]
  apply (same_iff _ _).mpr
  exact ⟨z.val t,funext fun x => (inner1 z (X:=pull π g x) (g:=t) (x:=x)
    (Subtype.ext (pull_exchange _ _ _))).symm⟩

lemma factors2 : Factors π (twoAct π A) := by
  intro g hg
  let t : π.ker := ⟨g,hg⟩
  apply AddMonoidHom.ext
  intro y
  obtain ⟨z,rfl⟩ := onto _ _ y
  rw [two_apply,AddMonoid.End.one_apply]
  apply (same_iff _ _).mpr
  refine ⟨fun h => z.val t (pull π g h) - z.val h t,
    (z.property.1.comp_continuous (continuous_const.prodMk (pull_cont π g))).sub
      (z.property.1.comp_continuous (continuous_id.prodMk continuous_const)),?_⟩
  funext x y
  simp only [d₁,map_mul]
  exact inner2 z (X:=pull π g x) (Y:=pull π g y) (g:=t) (x:=x) (y:=y)
    (Subtype.ext (pull_exchange _ _ _)) (Subtype.ext (pull_exchange _ _ _))
end Tunnel
end BUFM.PositiveBG.Signed
end

end


-- KDRestriction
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

def rOne : cocycles A →+ cocycles (res π A) :=
  readOne.comp (oneMap (unit_eq π.ker A))

lemma rOne_apply (z : cocycles A) (x : π.ker) :
    (rOne π A z).val x = z.val x.val := unit_at _ _ _

def rTwo : ZTwo A →+ ZTwo (res π A) where
  toFun z := ⟨fun x y => z.val x.val y.val,
    z.property.1.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)),
    fun g h k => z.property.2 g.val h.val k.val⟩
  map_zero' := rfl
  map_add' _ _ := by rfl

lemma rTwo_apply (z : ZTwo A) (x y : π.ker) :
    (rTwo π A z).val x y = z.val x.val y.val := rfl

lemma rTwo_eq [Finite (X₀ π.ker)] (z : ZTwo A) : rTwo π A z = restrict π.ker z :=
  Subtype.ext (funext fun x => funext fun y => (restrict_val (H:=π.ker) z x y).symm)

def dOne : Segment.HOne A →+ Segment.HOne (res π A) :=
  descent (qOne _) (onto _ _) ((qOne _).comp (rOne π A)) (by
    intro z hz
    obtain ⟨m,hm⟩ := (zero_iff _).mp hz
    exact (zero_iff _).mpr ⟨m,funext fun g =>
      (congrFun hm g.val).trans (rOne_apply π A z g).symm⟩)

def dTwo : HTwo A →+ HTwo (res π A) :=
  descent (qTwo _) (onto _ _) ((qTwo _).comp (rTwo π A)) (by
    intro z hz
    obtain ⟨m,hm,e⟩ := (zero_iff _).mp hz
    exact (zero_iff _).mpr ⟨fun h => m h.val,hm.comp_continuous continuous_subtype_val,
      funext fun h => funext fun k => (rTwo_apply π A z h k).trans
        (congrFun (congrFun e h.val) k.val)⟩)

lemma dOne_apply (z : cocycles A) : dOne π A (qOne _ z) = qOne _ (rOne π A z) :=
  descent_apply _ _ _ _ _

lemma dTwo_apply (z : ZTwo A) : dTwo π A (qTwo _ z) = qTwo _ (rTwo π A z) :=
  descent_apply _ _ _ _ _

lemma dOne_fixed (w : Segment.HOne A) : dOne π A w ∈ invariants (oneAct π A) := by
  rw [mem_invariants]
  intro g
  obtain ⟨z,rfl⟩ := onto _ _ w
  rw [dOne_apply,one_apply]
  apply (same_iff _ _).mpr
  refine ⟨z.val g,funext fun x => ?_⟩
  change A x.val (z.val g) - z.val g =
    A g ((rOne π A z).val (pull π g x)) - (rOne π A z).val x
  rw [rOne_apply,rOne_apply]
  exact (inner1 z (pull_exchange _ _ _)).symm

lemma dTwo_fixed (w : HTwo A) : dTwo π A w ∈ invariants (twoAct π A) := by
  rw [mem_invariants]
  intro g
  obtain ⟨z,rfl⟩ := onto _ _ w
  rw [dTwo_apply,two_apply]
  apply (same_iff _ _).mpr
  refine ⟨fun x => z.val g (pull π g x).val - z.val x.val g,
    (z.property.1.comp_continuous (continuous_const.prodMk
      (continuous_subtype_val.comp (pull_cont π g)))).sub
      (z.property.1.comp_continuous (continuous_subtype_val.prodMk continuous_const)),?_⟩
  funext x y
  change A g ((rTwo π A z).val (pull π g x) (pull π g y)) - (rTwo π A z).val x y = _
  simp only [rTwo_apply,d₁,map_mul,Subgroup.coe_mul]
  exact inner2 z (pull_exchange _ _ _) (pull_exchange _ _ _)

variable {p n : ℕ}
lemma cop_zero (h : p.Coprime n) {x : M} (a : p • x = 0) (b : n • x = 0) : x = 0 := by
  have hd := Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr a)
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr b)
  rw [h.gcd_eq_one] at hd
  simpa using addOrderOf_dvd_iff_nsmul_eq_zero.mp hd

lemma cop_lift (h : p.Coprime n) (S : AddSubgroup M) {x : M} (a : p • x = 0)
    (b : n • x ∈ S) : x ∈ S := by
  apply (QuotientAddGroup.eq_zero_iff _).mp
  change QuotientAddGroup.mk' S x = 0
  apply cop_zero h
  · rw [← map_nsmul,a,map_zero]
  · rw [← map_nsmul]
    exact (QuotientAddGroup.eq_zero_iff _).mpr b

lemma one_killed (h : Killed p M) : Killed p (Segment.HOne A) := by
  intro w
  obtain ⟨z,rfl⟩ := onto _ _ w
  rw [← map_nsmul,show p • z = 0 from Subtype.ext (funext fun _ => h _),map_zero]
lemma two_killed (h : Killed p M) : Killed p (HTwo A) := by
  intro w
  obtain ⟨z,rfl⟩ := onto _ _ w
  rw [← map_nsmul,show p • z = 0 from
    Subtype.ext (funext fun _ => funext fun _ => h _),map_zero]
end Tunnel
end BUFM.PositiveBG.Signed
end

end


-- KDTransfer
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
variable {p : ℕ} [Finite (X₀ π.ker)] (ho : IsOpen (π.ker : Set G))
    (hp : p.Coprime π.ker.index) (hm : Killed p M)

lemma f_pull (h : π.ker) (x : X₀ π.ker) : f π.ker h.val x = pull π (rep π.ker x) h := by
  apply Subtype.ext
  change (rep π.ker (h.val • x))⁻¹ * (h.val * rep π.ker x) = (rep π.ker x)⁻¹ * h.val * rep π.ker x
  rw [through_move _ _ h.property,mul_assoc]

lemma back_one (z : cocycles (res π A)) :
    letI := Fintype.ofFinite (X₀ π.ker)
    rOne π A (oneMap (counit_eq π.ker A) (expand₁ ho z)) =
      ∑ x, rollOne π A (rep π.ker x) z := by
  letI := Fintype.ofFinite (X₀ π.ker)
  apply Subtype.ext
  funext h
  rw [rOne_apply]
  change (∑ x, A (rep π.ker x) (z.val (f π.ker h.val (h.val⁻¹ • x)))) =
    (cocycles (res π A)).subtype (∑ x, rollOne π A (rep π.ker x) z) h
  rw [map_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro x _
  rw [through_move x _ (by rw [map_inv,show π h.val = 1 from h.property,inv_one]),f_pull]
  rfl

lemma back_two (z : ZTwo (res π A)) :
    letI := Fintype.ofFinite (X₀ π.ker)
    rTwo π A (core (C:=A) ho z) = ∑ x, rollTwo π A (rep π.ker x) z := by
  letI := Fintype.ofFinite (X₀ π.ker)
  apply Subtype.ext
  funext h k
  rw [rTwo_apply]
  change (∑ x, A (rep π.ker x) (z.val (f π.ker h.val (h.val⁻¹ • x))
    (f π.ker k.val ((h.val*k.val)⁻¹ • x)))) =
    (ZTwo (res π A)).subtype (∑ x, rollTwo π A (rep π.ker x) z) h k
  rw [map_sum,Finset.sum_apply,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro x _
  rw [through_move x _ (by rw [map_inv,show π h.val = 1 from h.property,inv_one]),
    through_move x _ (by rw [map_inv,map_mul,show π h.val = 1 from h.property,
      show π k.val = 1 from k.property,one_mul,inv_one]),f_pull,f_pull]
  rfl

include hp hm
lemma inject_one : Function.Injective (dOne π A) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro w hw
  apply cop_zero hp (one_killed A hm _)
  obtain ⟨z,rfl⟩ := onto _ _ w
  rw [dOne_apply] at hw
  have h := (read_one_zero (oneMap (unit_eq π.ker A) z)).mp hw
  obtain ⟨m,e⟩ := (zero_iff _).mp h
  rw [← map_nsmul]
  apply (zero_iff _).mpr
  refine ⟨counit π.ker A m,funext fun g => ?_⟩
  change A g (counit _ _ m) - counit _ _ m = π.ker.index • z.val g
  rw [← counit_eq,← map_sub]
  change counit π.ker A (dZero _ m g) = _
  rw [e]
  exact counit_unit _ _ _

include ho
lemma inject_two : Function.Injective (dTwo π A) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro w hw
  apply cop_zero hp (two_killed A hm _)
  obtain ⟨z,rfl⟩ := onto _ _ w
  rw [dTwo_apply,rTwo_eq] at hw
  rw [← core_restrict ho,core_eq ho _ 0 (hw.trans (map_zero _).symm)]
  have h : expand₂ (D:=res π A) ho 0 = 0 := rfl
  rw [core,h]
  have hz : push (counit_eq π.ker A) 0 = 0 :=
    Subtype.ext (funext fun _ => funext fun _ => map_zero _)
  rw [hz,map_zero]
end Tunnel
end BUFM.PositiveBG.Signed
end

end


-- KDFixed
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
variable {p : ℕ} [Finite (X₀ π.ker)] (ho : IsOpen (π.ker : Set G))
    (hp : p.Coprime π.ker.index) (hm : Killed p M)
include ho hp hm

lemma surj_one (w : Segment.HOne (res π A)) (hw : w ∈ invariants (oneAct π A)) :
    w ∈ (dOne π A).range := by
  letI := Fintype.ofFinite (X₀ π.ker)
  apply cop_lift hp _ (one_killed (res π A) hm w)
  obtain ⟨z,rfl⟩ := onto _ _ w
  refine ⟨qOne _ (oneMap (counit_eq π.ker A) (expand₁ ho z)),?_⟩
  rw [dOne_apply,back_one,map_sum]
  have h (x : X₀ π.ker) : qOne _ (rollOne π A (rep π.ker x) z) = qOne _ z :=
    (one_apply _ _ _ _).symm.trans ((mem_invariants _).mp hw _)
  simp only [h,Finset.sum_const,Finset.card_univ,Subgroup.index_eq_card,Nat.card_eq_fintype_card]

lemma surj_two (w : HTwo (res π A)) (hw : w ∈ invariants (twoAct π A)) :
    w ∈ (dTwo π A).range := by
  letI := Fintype.ofFinite (X₀ π.ker)
  apply cop_lift hp _ (two_killed (res π A) hm w)
  obtain ⟨z,rfl⟩ := onto _ _ w
  refine ⟨qTwo _ (core ho z),?_⟩
  rw [dTwo_apply,back_two,map_sum]
  have h (x : X₀ π.ker) : qTwo _ (rollTwo π A (rep π.ker x) z) = qTwo _ z :=
    (two_apply _ _ _ _).symm.trans ((mem_invariants _).mp hw _)
  simp only [h,Finset.sum_const,Finset.card_univ,Subgroup.index_eq_card,Nat.card_eq_fintype_card]

def first : Segment.HOne A ≃+ invariants (oneAct π A) :=
  AddEquiv.ofBijective ((dOne π A).codRestrict _ (dOne_fixed π A))
    ⟨fun _ _ e => inject_one π A hp hm (congrArg Subtype.val e),fun w => by
      obtain ⟨z,h⟩ := surj_one π A ho hp hm _ w.property
      exact ⟨z,Subtype.ext h⟩⟩

def second : HTwo A ≃+ invariants (twoAct π A) :=
  AddEquiv.ofBijective ((dTwo π A).codRestrict _ (dTwo_fixed π A))
    ⟨fun _ _ e => inject_two π A ho hp hm (congrArg Subtype.val e),fun w => by
      obtain ⟨z,h⟩ := surj_two π A ho hp hm _ w.property
      exact ⟨z,Subtype.ext h⟩⟩
end Tunnel
end BUFM.PositiveBG.Signed
end

end


-- KDInvariant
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
namespace Fixed
variable {i : M →+ N} {q : N →+ L} {p : ℕ}

def map (e : LocalRank.Equivariant A B i) : invariants A →+ invariants B :=
  (i.comp (invariants A).subtype).codRestrict _ (fun m => (mem_invariants _).mpr fun g =>
    (e g _).symm.trans (congrArg i ((mem_invariants _).mp m.property g)))

variable [Finite G] (hp : p.Coprime (Nat.card G))
include hp

lemma onto (e : LocalRank.Equivariant A B i) (h : Function.Surjective i) (hk : Killed p N) :
    Function.Surjective (map e) := by
  letI := Fintype.ofFinite G
  intro y
  change y ∈ (map e).range
  apply Tunnel.cop_lift hp _ (Subtype.ext (hk y.val))
  obtain ⟨x,hx⟩ := h y.val
  have h1 : ∑ g, A g x ∈ invariants A := by
    rw [mem_invariants]
    intro k
    rw [map_sum]
    simp only [← act_mul]
    exact Equiv.sum_comp (Equiv.mulLeft k) (fun g => A g x)
  refine ⟨⟨_,h1⟩,Subtype.ext ?_⟩
  change i (∑ g, A g x) = Nat.card G • y.val
  rw [map_sum]
  simp only [e _ _,hx,(mem_invariants _).mp y.property,Finset.sum_const,Finset.card_univ,
    Nat.card_eq_fintype_card]

lemma count (a : Exact A B C i q) (hk : Killed p N) :
    Nat.card (invariants B) = Nat.card (invariants A) * Nat.card (invariants C) := by
  have he : (map a.last).ker = (map a.first).range := by
    ext y
    constructor
    · intro h
      obtain ⟨x,hx⟩ := (a.exact y.val).mp (congrArg Subtype.val
        (show (map a.last) y = 0 from h))
      have hs : x ∈ invariants A := (mem_invariants _).mpr fun g => a.inj
        (by rw [a.first,hx,(mem_invariants _).mp y.property])
      exact ⟨⟨_,hs⟩,Subtype.ext hx⟩
    · rintro ⟨x,rfl⟩
      exact Subtype.ext (a.zero _)
  have hi : Function.Injective (map a.first) :=
    fun _ _ h => Subtype.ext (a.inj (congrArg Subtype.val h))
  rw [card_surj _ (onto hp a.last a.sur (a.last_killed hk)),he,card_range _ hi,mul_comm]

def mass (hp : p.Coprime (Nat.card G)) : Mass G p where
  value A := Nat.card (invariants A)
  pos := fun _ _ => Nat.cast_pos.mpr Nat.card_pos
  add := fun a h => by rw [count hp a h,Nat.cast_mul]
end Fixed
end BUFM.PositiveBG.Signed
end

end


-- KDTameEnlarge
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
variable {p : ℕ} [Fact p.Prime] {E : Type u} [Group E] [Finite E]
    [Finite M]

lemma small_units (hm : Nat.card M = p) (A : Action G M) :
    p.Coprime (Nat.card A.toHomUnits.range) := by
  haveI : Finite (AddMonoid.End M) := Finite.of_injective
    (fun f : AddMonoid.End M => (f : M → M)) DFunLike.coe_injective
  letI := Fintype.ofFinite A.toHomUnits.range
  letI := Fintype.ofFinite M
  haveI := isAddCyclic_of_prime_card hm
  obtain ⟨m,h⟩ := IsAddCyclic.exists_generator (α:=M)
  have hm' : m ≠ 0 := by
    intro e
    haveI : Subsingleton M := ⟨fun x y => by
      obtain ⟨a,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp (h x)
      obtain ⟨b,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp (h y)
      simp [e]⟩
    exact (Fact.out : p.Prime).ne_one (hm.symm.trans (Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩))
  let f : A.toHomUnits.range → M := fun g => g.val.val m
  have hi : Function.Injective f := by
    intro g k he
    apply Subtype.ext
    apply Units.ext
    apply AddMonoidHom.ext
    intro x
    obtain ⟨a,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp (h x)
    rw [map_zsmul,map_zsmul,show g.val.val m = k.val.val m from he]
  have hs : ¬ Function.Surjective f := by
    intro h'
    obtain ⟨g,hg⟩ := h' 0
    obtain ⟨g,rfl⟩ := A.toHomUnits.rangeRestrict_surjective g
    apply hm'
    have he : A g m = 0 := hg
    have ht := congrArg (A g⁻¹) he
    rwa [← act_mul,inv_mul_cancel,map_one,AddMonoid.End.one_apply,map_zero] at ht
  apply (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
  intro he
  have hl := Nat.le_of_dvd (Nat.card_pos (α:=A.toHomUnits.range)) he
  rw [← hm,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at hl
  exact (not_lt_of_ge hl) (Fintype.card_lt_of_injective_not_surjective f hi hs)

lemma enlarge (hm : Nat.card M = p) (A : Action G M) (ha : IsLocallyConstant A)
    (π : G →* E) (hc : IsLocallyConstant π) (hp : p.Coprime (Nat.card E)) :
    ∃ (Q : Type u) (_ : Group Q) (_ : Finite Q) (r : G →* Q)
      (j : Q →* E) (W : Action Q M), IsLocallyConstant r ∧ Function.Surjective r ∧
       p.Coprime (Nat.card Q) ∧ j.comp r = π ∧ W.comp r = A := by
  haveI : Finite (AddMonoid.End M) := Finite.of_injective
    (fun f : AddMonoid.End M => (f : M → M)) DFunLike.coe_injective
  let a := A.toHomUnits.rangeRestrict
  have h : IsLocallyConstant a := IsLocallyConstant.desc _ Subtype.val
    (Polar.units_constant A ha) Subtype.val_injective
  let b := π.prod a
  let j := (MonoidHom.fst _ _).comp b.range.subtype
  let k := (MonoidHom.snd _ _).comp b.range.subtype
  let W : Action b.range M := (Units.coeHom _).comp (A.toHomUnits.range.subtype.comp k)
  refine ⟨b.range,inferInstance,inferInstance,b.rangeRestrict,j,W,
    IsLocallyConstant.desc _ Subtype.val (hc.prodMk h) Subtype.val_injective,
    b.rangeRestrict_surjective,?_,rfl,rfl⟩
  apply Nat.Coprime.of_dvd_right (Subgroup.card_subgroup_dvd_card b.range)
  rw [Nat.card_prod]
  exact hp.mul_right (small_units hm A)
end BUFM.PositiveBG.Signed
end

end


-- KDLocalChart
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
open Vector

lemma along {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [Finite M] (e : H ≃ₜ* G) (hc : IsLocallyConstant A) (a : Bounded (A.comp e.toMonoidHom)) :
    Bounded A ∧ ratio A = ratio (A.comp e.toMonoidHom) := by
  have hx := a.h₁_pos
  have hy := a.h₂_pos
  rw [CompactSupport.Chart.first_count] at hx
  rw [CompactSupport.Chart.second_count] at hy
  have h := of_orders hc hx hy
  exact ⟨h,by
    rw [ratio_eq hc h,ratio_eq (A:=A.comp e.toMonoidHom) (hc.comp_continuous e.continuous) a,
      CompactSupport.Chart.fixed_count,CompactSupport.Chart.first_count,
      CompactSupport.Chart.second_count]⟩

def nesting [T2Space G] (H : Subgroup G) (J : Subgroup H) [CompactSpace J] :
    J ≃ₜ* J.map H.subtype := by
  let f := (H.subtype.comp J.subtype).codRestrict (J.map H.subtype)
    (fun x => ⟨x.val,x.property,rfl⟩)
  have hf : Function.Bijective f := by
    refine ⟨fun g k h => Subtype.ext (Subtype.ext (congrArg (fun z : J.map H.subtype => z.val) h)),?_⟩
    rintro ⟨x,y,hy,rfl⟩
    exact ⟨⟨y,hy⟩,rfl⟩
  let E := MulEquiv.ofBijective f hf
  have hc : Continuous E := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  exact ⟨E,hc,(Continuous.homeoOfEquivCompactToT2 (f:=E.toEquiv) hc).continuous_invFun⟩

namespace Complete
def marks (G : Type u) [Group G] (n : ℕ) : Marks G where
  Y := PEmpty
  t := PEmpty.elim
  sq := fun y => nomatch y
  degree := n

lemma marked (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (n p b : ℕ) : Marked (marks G n) p b := by
  intro M _ _ A _ _ _
  exact ⟨0,fun y => nomatch y⟩

lemma score (n : ℕ) (A : Action G M) :
    (marks G n).score A = 1 / (Nat.card M : ℚ)^n := by
  simp [Marks.score,marks]

lemma induce {n : ℕ} {H : Subgroup G} [Finite (G ⧸ H)] (ho : IsOpen (H:Set G))
    [Finite M] {D : Action H M} (hD : IsLocallyConstant D)
    (a : Bounded D) (e : ratio D = 1 / (Nat.card M:ℚ)^(n * H.index)) :
    (marks G n).Correct (act D) := by
  obtain ⟨h,r⟩ := Vector.transfer ho hD a
  refine ⟨h,?_⟩
  rw [r,e,score,X₀,Nat.card_fun,Nat.cast_pow,← pow_mul,Subgroup.index_eq_card,
    mul_comm n]
end Complete
end BUFM.PositiveBG.Signed
end

end
