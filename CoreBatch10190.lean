import CoreBatch10151
import CoreBatch10139
import BUFM.FinitePontryagin
import Mathlib.GroupTheory.Solvable
import CoreBatch00331


-- KDInduced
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
namespace Vector
variable {H : Subgroup G} (D : Action H M)

def act : Action G (X₀ H → M) where
  toFun g :=
    { toFun := fun m x => D (f H g (g⁻¹ • x)) (m (g⁻¹ • x))
      map_zero' := funext fun _ => map_zero _
      map_add' := fun _ _ => funext fun _ => map_add _ _ _ }
  map_one' := by
    apply AddMonoidHom.ext
    intro m
    funext x
    change D (f H 1 ((1:G)⁻¹ • x)) (m ((1:G)⁻¹ • x)) = m x
    rw [f_one,inv_one,one_smul,map_one,AddMonoid.End.one_apply]
  map_mul' g k := by
    apply AddMonoidHom.ext
    intro m
    funext x
    change D (f H (g*k) ((g*k)⁻¹ • x)) (m ((g*k)⁻¹ • x)) =
      D (f H g (g⁻¹ • x)) (D (f H k (k⁻¹ • g⁻¹ • x)) (m (k⁻¹ • g⁻¹ • x)))
    rw [mul_inv_rev,mul_smul,f_mul,smul_inv_smul,act_mul]

lemma step (g : G) (x : X₀ H) (m : X₀ H → M) :
    act D g m (g • x) = D (f H g x) (m x) := by
  change D (f H g (g⁻¹ • g • x)) (m (g⁻¹ • g • x)) = _
  rw [inv_smul_smul]

lemma step_base (g : H) (m : X₀ H → M) :
    act D g.val m (origin H) = D g (m (origin H)) := by
  have h := step D g.val (origin H) m
  rwa [stabilizer,f_origin] at h

lemma anchor (x : X₀ H) (m : X₀ H → M) :
    act D (rep H x) m x = m (origin H) := by
  have h := step D (rep H x) (origin H) m
  have hy : f H (rep H x) (origin H) = 1 := by
    apply Subtype.ext
    have h' := mul_f H (rep H x) (origin H)
    rw [reaches,rep_origin,mul_one] at h'
    exact mul_eq_left.mp h'
  rwa [reaches,hy,map_one,AddMonoid.End.one_apply] at h

lemma act_lc [Finite (X₀ H)] (ho : IsOpen (H:Set G)) (hD : IsLocallyConstant D) :
    IsLocallyConstant (act D) := by
  let a : G → X₀ H → AddMonoid.End M := fun g x => D (f H g (g⁻¹ • x))
  let b : G → X₀ H → X₀ H := fun g x => g⁻¹ • x
  have ha : IsLocallyConstant a := lc_pi fun x => hD.comp_continuous (f_inv_cont ho x)
  have hb : IsLocallyConstant b :=
    lc_pi fun x => (Cosets.move_lc ho x).comp_continuous continuous_inv
  exact IsLocallyConstant.desc _ (fun z : AddMonoid.End (X₀ H → M) => (z : _ → _))
    (show IsLocallyConstant (fun g => (act D g : (X₀ H → M) → (X₀ H → M))) from
      ha.comp₂ hb (fun e y (m : X₀ H → M) x => e x (m (y x)))) DFunLike.coe_injective

def fixedEquiv : invariants (act D) ≃ invariants D where
  toFun x := ⟨x.val (origin H),(mem_invariants _).mpr fun g =>
    (step_base D g x.val).symm.trans
      (congrFun ((mem_invariants _).mp x.property g.val) (origin H))⟩
  invFun m := ⟨fun _ => m.val,(mem_invariants _).mpr fun g =>
    funext fun x => (mem_invariants _).mp m.property (f H g (g⁻¹ • x))⟩
  left_inv x := Subtype.ext (funext fun y => (anchor D y x.val).symm.trans
    (congrFun ((mem_invariants _).mp x.property (rep H y)) y))
  right_inv _ := rfl

end Vector
end BUFM.PositiveBG.Signed
end

end


-- KDExpand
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
namespace Vector
variable {H : Subgroup G} {D : Action H M}

def readTwo : ZTwo (act D) →+ ZTwo D where
  toFun z := ⟨fun g h => z.val g.val h.val (origin H),
    (z.property.1.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).comp (fun m => m (origin H)),by
    intro g h k
    change D g (z.val h.val k.val (origin H)) - z.val (g.val*h.val) k.val (origin H) +
      z.val g.val (h.val*k.val) (origin H) - z.val g.val h.val (origin H) = 0
    rw [← step_base]
    exact congrFun (z.property.2 g.val h.val k.val) (origin H)⟩
  map_add' _ _ := rfl
  map_zero' := rfl

lemma f_next (ho : IsOpen (H:Set G)) (x : X₀ H) :
    Continuous (fun a : G × G => f H a.2 ((a.1*a.2)⁻¹ • x)) := by
  have he (g k : G) : f H k ((g*k)⁻¹ • x) =
      (f H g (g⁻¹ • x))⁻¹ * f H (g*k) ((g*k)⁻¹ • x) := by
    rw [f_mul,mul_inv_rev,mul_smul,smul_inv_smul,inv_mul_cancel_left]
  simp_rw [he]
  exact ((f_inv_cont ho x).comp continuous_fst).inv.mul
    ((f_inv_cont ho x).comp (continuous_fst.mul continuous_snd))

def expand₂ [Finite (X₀ H)] (ho : IsOpen (H:Set G)) (z : ZTwo D) :
    ZTwo (act D) := by
  let y := fun (g k : G) (x : X₀ H) =>
    z.val (f H g (g⁻¹ • x)) (f H k ((g*k)⁻¹ • x))
  have h (g k : G) (x : X₀ H) :
      y g k (g • k • x) = z.val (f H g (k • x)) (f H k x) := by
    simp only [y,mul_inv_rev,mul_smul,inv_smul_smul]
  have hc : LC₂ y := lc_pi fun x =>
    z.property.1.comp_continuous (((f_inv_cont ho x).comp continuous_fst).prodMk (f_next ho x))
  refine ⟨y,hc,?_⟩
  intro g k l
  funext x
  obtain ⟨x,rfl⟩ := MulAction.surjective (g*(k*l)) x
  change act D g (y k l) ((g*(k*l)) • x) - y (g*k) l ((g*(k*l)) • x) +
    y g (k*l) ((g*(k*l)) • x) - y g k ((g*(k*l)) • x) = 0
  rw [mul_smul,h,mul_smul,step,h,h,← mul_smul g k,h,f_mul,f_mul]
  exact z.property.2 _ _ _

lemma read_expand₂ [Finite (X₀ H)] (ho : IsOpen (H:Set G)) (z : ZTwo D) :
    readTwo (expand₂ ho z) = z := by
  apply Subtype.ext
  funext g h
  change z.val (f H g.val (g.val⁻¹ • origin H))
    (f H h.val ((g.val*h.val)⁻¹ • origin H)) = z.val g h
  rw [← Subgroup.coe_mul,← Subgroup.coe_inv,← Subgroup.coe_inv,stabilizer,stabilizer,
    f_origin,f_origin]

end Vector
end BUFM.PositiveBG.Signed
end

end


-- KDShapiroOne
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
namespace Vector
variable {H : Subgroup G} {D : Action H M}

def readOne : cocycles (act D) →+ cocycles D where
  toFun z := ⟨fun g => z.val g.val (origin H),
    (z.property.1.comp_continuous continuous_subtype_val).comp (fun m => m (origin H)),by
      intro g h
      change z.val g.val (origin H) + D g (z.val h.val (origin H)) -
        z.val (g.val*h.val) (origin H) = 0
      rw [← step_base]
      exact congrFun (z.property.2 g.val h.val) (origin H)⟩
  map_add' _ _ := rfl
  map_zero' := rfl

def expand₁ [Finite (X₀ H)] (ho : IsOpen (H:Set G)) (z : cocycles D) :
    cocycles (act D) := by
  let y := fun (g : G) (x : X₀ H) => z.val (f H g (g⁻¹ • x))
  have h (g : G) (x : X₀ H) : y g (g • x) = z.val (f H g x) := by
    simp only [y,inv_smul_smul]
  refine ⟨y,lc_pi (fun x => z.property.1.comp_continuous (f_inv_cont ho x)),?_⟩
  intro g k
  funext x
  obtain ⟨x,rfl⟩ := MulAction.surjective (g*k) x
  change y g ((g*k) • x) + act D g (y k) ((g*k) • x) - y (g*k) ((g*k) • x) = 0
  rw [h,mul_smul,h,step,h,f_mul]
  exact z.property.2 _ _

lemma read_expand₁ [Finite (X₀ H)] (ho : IsOpen (H:Set G)) (z : cocycles D) :
    readOne (expand₁ ho z) = z := by
  apply Subtype.ext
  funext g
  change z.val (f H g.val (g.val⁻¹ • origin H)) = z.val g
  rw [← Subgroup.coe_inv,stabilizer,f_origin]

lemma read_one_zero (z : cocycles (act D)) :
    qOne _ (readOne z) = 0 ↔ qOne _ z = 0 := by
  constructor
  · intro he
    obtain ⟨m,hm⟩ := (zero_iff _).mp he
    let s := fun x => m - z.val (rep H x) x
    apply (zero_iff _).mpr
    refine ⟨s,?_⟩
    funext g x
    obtain ⟨x,rfl⟩ := MulAction.surjective g x
    have hh : z.val (f H g x).val (origin H) = D (f H g x) m - m :=
      (congrFun hm (f H g x)).symm
    have e := congrArg (fun y => z.val y (g • x)) (mul_f H g x)
    change z.val (rep H (g • x) * (f H g x).val) (g • x) =
      z.val (g * rep H x) (g • x) at e
    rw [Z₁.rule z.property,Z₁.rule z.property,Pi.add_apply,Pi.add_apply,anchor,hh,step] at e
    symm
    change z.val g (g • x) = act D g s (g • x) - s (g • x)
    rw [step]
    simp only [s,map_sub]
    rw [← sub_eq_zero] at e ⊢
    exact Eq.trans (by abel) ((neg_eq_zero.mpr e))
  · intro he
    obtain ⟨s,hs⟩ := (zero_iff _).mp he
    refine (zero_iff _).mpr ⟨s (origin H),?_⟩
    funext g
    symm
    change z.val g.val (origin H) = D g (s (origin H)) - s (origin H)
    rw [← step_base]
    exact (congrFun (congrFun hs g.val) (origin H)).symm

def shapiro₁ [Finite (X₀ H)] (ho : IsOpen (H:Set G)) (D : Action H M) :
    Segment.HOne (act D) ≃+ Segment.HOne D := by
  let e := descent (qOne (act D)) (onto _ _) ((qOne D).comp readOne)
    (fun z => (read_one_zero z).mpr)
  have h (z : cocycles (act D)) : e (qOne _ z) = qOne _ (readOne z) :=
    descent_apply _ _ _ _ _
  refine AddEquiv.ofBijective e ⟨(injective_iff_map_eq_zero _).mpr ?_,?_⟩
  · intro a
    obtain ⟨z,rfl⟩ := onto _ _ a
    rw [h]
    exact (read_one_zero z).mp
  · intro a
    obtain ⟨z,rfl⟩ := onto _ _ a
    exact ⟨qOne _ (expand₁ ho z), by rw [h,read_expand₁]⟩

end Vector
end BUFM.PositiveBG.Signed
end

end


-- KDShapiroTwo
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
namespace Vector
variable {H : Subgroup G} {D : Action H M}

def primitive (z : ZTwo (act D)) (b : H → M) (g : G) (x : X₀ H) : M :=
  z.val g (rep H (g⁻¹ • x)) x - z.val (rep H x) (f H g (g⁻¹ • x)).val x +
    b (f H g (g⁻¹ • x))

lemma primitive_lc [Finite (X₀ H)] (ho : IsOpen (H:Set G)) (z : ZTwo (act D))
    {b : H → M} (hb : IsLocallyConstant b) : IsLocallyConstant (primitive z b) := by
  apply lc_pi
  intro x
  have hm := ((Cosets.move_lc ho x).comp_continuous continuous_inv).comp (rep H)
  have hf := f_inv_cont ho x
  exact (((z.property.1.comp_continuous (continuous_id.prodMk hm.continuous)).sub
    (z.property.1.comp_continuous (continuous_const.prodMk hf.subtype_val))).comp
      (fun t => t x)).add (hb.comp_continuous hf)

lemma primitive_diff (z : ZTwo (act D)) {b : H → M}
    (hb : ∀ g h : H, z.val g.val h.val (origin H) = d₁ D b g h) :
    z.val = d₁ (act D) (primitive z b) := by
  funext g h x
  obtain ⟨x,rfl⟩ := MulAction.surjective (g*h) x
  let u := f H g (h • x)
  let v := f H h x
  let y := rep H (g • h • x)
  let s := rep H (h • x)
  have hu : y * u.val = g * s := mul_f H g _
  have hv : s * v.val = h * rep H x := mul_f H h _
  have e₁ := congrFun (z.property.2 g h (rep H x)) (g • h • x)
  have e₂ := congrFun (z.property.2 g s v.val) (g • h • x)
  have e₃ := congrFun (z.property.2 y u.val v.val) (g • h • x)
  simp only [d₂,Pi.sub_apply,Pi.add_apply,Pi.zero_apply,step] at e₁ e₂
  simp only [d₂,Pi.sub_apply,Pi.add_apply,Pi.zero_apply] at e₃
  rw [hv] at e₂
  rw [show act D y (z.val u.val v.val) (g • h • x) =
      z.val u.val v.val (origin H) from anchor _ _ _,hb,hu,d₁] at e₃
  change z.val g h ((g*h) • x) = primitive z b g ((g*h) • x) +
    act D g (primitive z b h) ((g*h) • x) - primitive z b (g*h) ((g*h) • x)
  rw [mul_smul,step]
  simp only [primitive,mul_inv_rev,mul_smul,inv_smul_smul,f_mul,Subgroup.coe_mul,map_add,map_sub]
  have e := congrArg₂ (· + ·) (congrArg₂ (· - ·) e₁ e₂) e₃
  simp only [sub_zero,add_zero] at e
  dsimp only [u,v,s,y] at e
  rw [← sub_eq_zero]
  exact Eq.trans (by abel) (neg_eq_zero.mpr e)

lemma read_two_zero [Finite (X₀ H)] (ho : IsOpen (H:Set G)) (z : ZTwo (act D)) :
    qTwo _ (readTwo z) = 0 ↔ qTwo _ z = 0 := by
  constructor
  · intro he
    obtain ⟨b,hb,eb⟩ := (zero_iff _).mp he
    exact (zero_iff _).mpr ⟨_,primitive_lc ho z hb,
      primitive_diff z (fun g h => congrFun (congrFun eb g) h)⟩
  · intro he
    obtain ⟨a,ha,ea⟩ := (zero_iff _).mp he
    refine (zero_iff _).mpr ⟨fun g => a g.val (origin H),
      (ha.comp_continuous continuous_subtype_val).comp (fun t => t (origin H)),?_⟩
    funext g h
    change z.val g.val h.val (origin H) = a g.val (origin H) +
      D g (a h.val (origin H)) - a (g.val*h.val) (origin H)
    rw [← step_base]
    exact congrFun (congrFun (congrFun ea g.val) h.val) (origin H)

def shapiro₂ [Finite (X₀ H)] (ho : IsOpen (H:Set G)) (D : Action H M) :
    HTwo (act D) ≃+ HTwo D := by
  let e := descent (qTwo (act D)) (onto _ _) ((qTwo D).comp readTwo)
    (fun z => (read_two_zero ho z).mpr)
  have h (z : ZTwo (act D)) : e (qTwo _ z) = qTwo _ (readTwo z) :=
    descent_apply _ _ _ _ _
  refine AddEquiv.ofBijective e ⟨(injective_iff_map_eq_zero _).mpr ?_,?_⟩
  · intro a
    obtain ⟨z,rfl⟩ := onto _ _ a
    rw [h]
    exact (read_two_zero ho z).mp
  · intro a
    obtain ⟨z,rfl⟩ := onto _ _ a
    exact ⟨qTwo _ (expand₂ ho z), by rw [h,read_expand₂]⟩

end Vector
end BUFM.PositiveBG.Signed
end

end


-- RedDSplit
section

/-! # Splitting a continuous factor set over an open subgroup -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.LocalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {G M : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] {A : Action G M} {H : Subgroup G}

def Split (z : ZTwo A) (H : Subgroup G) : Prop :=
  ∃ b : H → M, IsLocallyConstant b ∧ ∀ g h : H,
    z.val g.val h.val = d₁ (A.comp H.subtype) b g h

def Smooth (A : Action G M) : Prop := ∀ m, IsLocallyConstant fun g ↦ A g m

theorem Smooth.boundary (ha : Smooth A) {b : G → M} (hb : IsLocallyConstant b) :
    LC₂ (d₁ A b) := by
  have hl : IsLocallyConstant fun x : G × G ↦ A x.1 (b x.2) := by
    rw [IsLocallyConstant.iff_exists_open]
    intro x
    obtain ⟨U,hU,hu,eu⟩ := (IsLocallyConstant.iff_exists_open _).mp (ha (b x.2)) x.1
    obtain ⟨V,hV,hv,ev⟩ := (IsLocallyConstant.iff_exists_open _).mp hb x.2
    refine ⟨U ×ˢ V, hU.prod hV, ⟨hu,hv⟩,fun y hy ↦ ?_⟩
    change A y.1 (b y.2) = A x.1 (b x.2)
    rw [ev _ hy.2]
    exact eu _ hy.1
  exact ((hb.comp_continuous continuous_fst).add hl).sub
    (hb.comp_continuous (continuous_fst.mul continuous_snd))

def boundary (ha : Smooth A) {b : G → M} (hb : IsLocallyConstant b) : ZTwo A :=
  ⟨d₁ A b, ha.boundary hb, d₂_d₁ _ _⟩

theorem boundary_zero (ha : Smooth A) {b : G → M} (hb : IsLocallyConstant b) :
    qTwo A (boundary ha hb) = 0 :=
  (zero_iff _).mpr ⟨b,hb,rfl⟩

omit [IsTopologicalGroup G] in
theorem Split.smaller {z : ZTwo A} (hs : Split z H) {U : Subgroup G} (hu : U ≤ H) :
    Split z U := by
  obtain ⟨b,hb,he⟩ := hs
  exact ⟨b ∘ Subgroup.inclusion hu, hb.comp_continuous (continuous_subtype_val.subtype_mk _),
    fun g h ↦ he (Subgroup.inclusion hu g) (Subgroup.inclusion hu h)⟩

omit [IsTopologicalGroup G] in
theorem Split.tweak {z z' : ZTwo A} (hs : Split z H)
    (he : qTwo A z' = qTwo A z) : Split z' H := by
  obtain ⟨b,hb,h⟩ := hs
  have ht : qTwo A (z' - z) = 0 := by rw [map_sub,he,sub_self]
  obtain ⟨w,hw,ew⟩ := (zero_iff _).mp ht
  refine ⟨(w ∘ H.subtype) + b,(hw.comp_continuous continuous_subtype_val).add hb,fun g k ↦ ?_⟩
  have e : z'.val g.val k.val - z.val g.val k.val = d₁ A w g.val k.val :=
    congrFun (congrFun ew _) _
  rw [sub_eq_iff_eq_add.mp e,h]
  simp only [d₁, Pi.add_apply, Function.comp_apply, MonoidHom.comp_apply, Subgroup.subtype_apply,
    map_add, Subgroup.coe_mul]
  abel

theorem Split.relative {z : ZTwo A} (hs : Split z H) (ho : IsOpen (H : Set G))
    (ha : Smooth A) :
    ∃ z' : ZTwo A, qTwo A z' = qTwo A z ∧ ∀ g h, h ∈ H → z'.val g h = 0 := by
  obtain ⟨b,hb,he⟩ := hs
  let x : G ⧸ H := ↑(1:G)
  have hw := Cosets.primitive_lc ho z hb x
  refine ⟨z - boundary ha hw,by rw [map_sub,boundary_zero,sub_zero],fun g h hh ↦ ?_⟩
  have hx : h • x = x := by
    change h • (↑(1:G) : G ⧸ H) = ↑(1:G)
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
    exact Eq.symm (QuotientGroup.eq.mpr (by simpa using hh))
  have h₁ := Cosets.primitive_diff z he g h x
  rw [hx] at h₁
  exact sub_eq_zero.mpr h₁.symm

end BUFM.PositiveBG.LocalBrauer
end

end


-- RedDRelative
section

/-! # Normalizing both coordinates by a vanishing first cohomology group -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.LocalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {G M : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] {A : Action G M} {H : Subgroup G}

def HOneZero (A : Action G M) (H : Subgroup G) : Prop :=
  ∀ b, Z₁ (A.comp H.subtype) b → ∃ x, b = d₀ (A.comp H.subtype) x

structure Relative (z : ZTwo A) (H : Subgroup G) : Prop where
  right : ∀ g h, h ∈ H → z.val g h = 0
  left : ∀ h g, h ∈ H → z.val h g = 0

variable {z : ZTwo A}
omit [IsTopologicalGroup G] in
theorem right_coset (hr : ∀ g h, h ∈ H → z.val g h = 0) (g : G) {s t : G}
    (he : (↑s : G ⧸ H) = ↑t) : z.val g s = z.val g t := by
  have hh := QuotientGroup.eq.mp he
  have h := z.property.2 g s (s⁻¹ * t)
  rw [d₂, hr _ _ hh, hr _ _ hh, map_zero, sub_zero, zero_add, mul_inv_cancel_left,
    sub_eq_zero] at h
  exact h.symm

variable [H.Normal]

omit [IsTopologicalGroup G] in
theorem left_mul (hr : ∀ g h, h ∈ H → z.val g h = 0)
    (g k s : G) (hk : k ∈ H) : z.val g (k*s) = z.val g s :=
  right_coset hr g (by
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff k).mpr hk, one_mul])

theorem left_cochain (hr : ∀ g h, h ∈ H → z.val g h = 0)
    (ho : IsOpen (H : Set G)) (hh : HOneZero A H) :
    ∃ b : G → M, IsLocallyConstant b ∧
      (∀ h, h ∈ H → b h = 0) ∧
      (∀ g h, h ∈ H → b (g*h) = b g ∧ b (h*g) = b g) ∧
      ∀ g h, h ∈ H → z.val h g = A h (b g) - b g := by
  have ex (q : G ⧸ H) : ∃ a, (q = 1 → a = 0) ∧ ∀ k, k ∈ H →
      z.val k q.out = A k a - a := by
    by_cases hq : q = 1
    · have ht : q.out ∈ H := (QuotientGroup.eq_one_iff _).mp ((Quotient.out_eq q).trans hq)
      exact ⟨0,fun _ ↦ rfl,fun k _ ↦ by rw [hr _ _ ht,map_zero,sub_zero]⟩
    have hc : Z₁ (A.comp H.subtype) fun h : H ↦ z.val h.val q.out := by
      refine ⟨z.property.1.comp_continuous (continuous_subtype_val.prodMk continuous_const),?_⟩
      intro g h
      have he := z.property.2 g.val h.val q.out
      rw [d₂, hr _ _ h.property, left_mul hr _ _ _ h.property, sub_zero,
        sub_add_eq_add_sub, add_comm] at he
      exact he
    obtain ⟨x,hx⟩ := hh _ hc
    exact ⟨x,fun h ↦ (hq h).elim,fun k hk ↦ congrFun hx ⟨k,hk⟩⟩
  choose u hu he using ex
  let π := QuotientGroup.mk' H
  have hl : IsLocallyConstant π := by
    have ht := Cosets.move_lc ho (↑(1 : G) : G ⧸ H)
    simpa only [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one] using ht
  refine ⟨u ∘ π,hl.comp u,?_,?_,?_⟩
  · exact fun h hh ↦ hu _ ((QuotientGroup.eq_one_iff h).mpr hh)
  · intro g h hh
    have h₀ : π h = 1 := (QuotientGroup.eq_one_iff h).mpr hh
    simp only [Function.comp_apply,map_mul,h₀,mul_one,one_mul,and_self]
  intro g h hh
  exact (right_coset hr h (Quotient.out_eq (π g))).symm.trans (he (π g) _ hh)

theorem Split.normalize (hs : Split z H) (ho : IsOpen (H : Set G)) (ha : Smooth A)
    (hh : HOneZero A H) :
    ∃ z' : ZTwo A, qTwo A z' = qTwo A z ∧ Relative z' H := by
  obtain ⟨y,hy,hr⟩ := hs.relative ho ha
  obtain ⟨b,hb,hz,h₁,h₂⟩ := left_cochain hr ho hh
  refine ⟨y - boundary ha hb,by rw [map_sub,boundary_zero,sub_zero,hy],⟨?_,?_⟩⟩
  · intro g h hh
    change y.val g h - d₁ A b g h = 0
    rw [hr _ _ hh,d₁,hz _ hh,map_zero,add_zero,(h₁ _ _ hh).1,sub_self,sub_zero]
  intro h g hh
  change y.val h g - d₁ A b h g = 0
  rw [h₂ _ _ hh,d₁,hz _ hh,zero_add,(h₁ _ _ hh).2,sub_self]

end BUFM.PositiveBG.LocalBrauer
end

end


-- RedDNormPrimitive
section

/-! # Descent of a primitive for a coboundary inflated from a finite quotient -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.LocalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {G M : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] {A : Action G M} {H : Subgroup G}

omit [IsTopologicalGroup G] in
theorem Relative.primitive {z : ZTwo A} [H.Normal] (hz : Relative z H)
    (hh : HOneZero A H) (hv : qTwo A z = 0) :
    ∃ b : G → M, (∀ g h, z.val g h = d₁ A b g h) ∧ (∀ h, h ∈ H → b h = 0) ∧
      ∀ g h, h ∈ H → A h (b g) = b g := by
  obtain ⟨a,ha,ea⟩ := (zero_iff _).mp hv
  have hc : Z₁ (A.comp H.subtype) (a ∘ H.subtype) := by
    refine ⟨ha.comp_continuous continuous_subtype_val,fun g h ↦ ?_⟩
    exact (congrFun (congrFun ea g.val) h.val).symm.trans (hz.right _ _ h.property)
  obtain ⟨c,hc⟩ := hh _ hc
  let b := fun g ↦ a g - d₀ A c g
  have he (g h : G) : z.val g h = d₁ A b g h := by
    simp only [ea,b,d₁,d₀,map_sub,← act_mul]
    abel
  have h₀ (h) (hm : h ∈ H) : b h = 0 := sub_eq_zero.mpr (congrFun hc ⟨h,hm⟩)
  refine ⟨b,he,h₀,fun g h hm ↦ ?_⟩
  have hl := he h g
  have hm' : g⁻¹*h*g ∈ H := (inferInstance : H.Normal).conj_mem' _ hm _
  have hr := he g (g⁻¹*h*g)
  rw [hz.left _ _ hm,d₁,h₀ _ hm,zero_add,eq_comm,sub_eq_zero] at hl
  rw [hz.right _ _ hm',d₁,h₀ _ hm',map_zero,add_zero,←mul_assoc,mul_inv_cancel_left,
    eq_comm,sub_eq_zero] at hr
  exact hl.trans hr.symm

end BUFM.PositiveBG.LocalBrauer
end

end


-- RedDThicken
section



/-! # Open enlargements and descent along a cyclic subquotient -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.LocalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {G M : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] {A : Action G M} {H : Subgroup G}

variable {I U V : Subgroup G} {z : ZTwo A}

def Along (z : ZTwo A) (I U : Subgroup G) : Prop :=
  ∃ V : Subgroup G, IsOpen (V : Set G) ∧ V ≤ U ∧ I ⊓ U ≤ V ∧ Split z V

def Descent (z : ZTwo A) (I : Subgroup G) : Prop :=
  ∀ U : Subgroup G, IsOpen (U : Set G) →
    ∀ n : ℕ, [NeZero n] → ∀ χ : U →* Multiplicative (ZMod n),
      IsLocallyConstant χ → Function.Surjective χ → Split z (χ.ker.map U.subtype) →
        Along z I U

variable [CompactSpace G] [TotallyDisconnectedSpace G]

theorem thicken (I : Subgroup G) (ho : IsOpen (V : Set G)) (hv : V ≤ H) (hh : H ≤ U)
    (hi : I ⊓ H ≤ V) :
    ∃ L : Subgroup G, IsOpen (L : Set G) ∧ L ≤ U ∧ I ⊓ U ≤ L ∧ L ⊓ H ≤ V := by
  obtain ⟨N,hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhd_of_one ho V.one_mem
  let q := QuotientGroup.mk' N.toSubgroup
  let L := ((I ⊓ U).map q).comap q
  have h₁ : N.toSubgroup ≤ L := by
    intro g hg
    exact ⟨1,Subgroup.one_mem _, (map_one _).trans ((QuotientGroup.eq_one_iff g).mpr hg).symm⟩
  have aux (g : G) (hg : g ∈ L) : ∃ a ∈ I ⊓ U, a⁻¹*g ∈ V := by
    obtain ⟨a,ha,he⟩ := hg
    exact ⟨a,ha,hN (QuotientGroup.eq.mp he)⟩
  refine ⟨L,L.isOpen_of_openSubgroup (U:=N.toOpenSubgroup) h₁,?_,?_,?_⟩
  · intro g hg
    obtain ⟨a,ha,hv'⟩ := aux _ hg
    simpa only [mul_inv_cancel_left] using U.mul_mem ha.2 (hh (hv hv'))
  · exact fun g hg ↦ ⟨g,hg,rfl⟩
  intro g hg
  obtain ⟨a,ha,hv'⟩ := aux _ hg.1
  have ha' : a ∈ H := by
    simpa only [mul_inv_rev,inv_inv,mul_inv_cancel_left] using H.mul_mem hg.2 (H.inv_mem (hv hv'))
  simpa only [mul_inv_cancel_left] using V.mul_mem (hi ⟨ha.1,ha'⟩) hv'

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
theorem along_trans (hu : U ≤ V) (he : I ⊓ V ≤ U) (h : Along z I U) : Along z I V := by
  obtain ⟨L,ho,hl,h₁,hs⟩ := h
  exact ⟨L,ho,hl.trans hu,(le_inf inf_le_left he).trans h₁,hs⟩

end BUFM.PositiveBG.LocalBrauer
end

end


-- RedDCharacters
section

/-! # A cyclic character on each nontrivial finite soluble quotient -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.LocalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

universe v
theorem soluble_character {T : Type v} [Group T] [Finite T] [IsSolvable T] [Nontrivial T] :
    ∃ n : ℕ, ∃ _ : NeZero n, ∃ θ : T →* Multiplicative (ZMod n), ∃ a, θ a ≠ 1 := by
  obtain ⟨x,_,hx⟩ := SetLike.exists_of_lt (IsSolvable.commutator_lt_top_of_nontrivial T)
  have ht : Abelianization.of x ≠ 1 := mt (QuotientGroup.eq_one_iff x).mp hx
  letI : NeZero (Monoid.exponent (Abelianization T) : (AlgebraicClosure ℚ)) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨ψ,hψ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity _ (AlgebraicClosure ℚ) ht
  let h := ψ.comp Abelianization.of
  haveI : Finite h.range := Set.finite_range h
  let j := (zmodCyclicMulEquiv (show IsCyclic (h.range) from inferInstance)).symm
  refine ⟨_,⟨Nat.card_pos.ne'⟩,j.toMonoidHom.comp h.rangeRestrict,x,?_⟩
  intro he
  apply hψ
  exact congrArg Subtype.val (j.injective (he.trans j.map_one.symm))

theorem lc_codomain {X Y : Type*} [TopologicalSpace X] {f : X → Y} (hf : IsLocallyConstant f)
    {P : Y → Prop} (hp : ∀ x, P (f x)) :
    IsLocallyConstant (fun x ↦ (⟨f x,hp x⟩ : Subtype P)) := by
  rw [IsLocallyConstant.iff_exists_open] at hf ⊢
  intro x
  obtain ⟨U,hU,hx,he⟩ := hf x
  exact ⟨U,hU,hx,fun y hy ↦ Subtype.ext (he y hy)⟩

variable {G M : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] {A : Action G M} {H : Subgroup G}

variable {I U V : Subgroup G} {z : ZTwo A}

omit [IsTopologicalGroup G] in
theorem Descent.cyclic (hd : Descent z I) (ho : IsOpen (U : Set G))
    {T : Type v} [Group T] [Finite T] [IsCyclic T] (χ : U →* T)
    (hl : IsLocallyConstant χ) (hs : Split z (χ.ker.map U.subtype)) : Along z I U := by
  let e := (zmodCyclicMulEquiv (show IsCyclic χ.range from inferInstance)).symm
  haveI : NeZero (Nat.card χ.range) := ⟨Nat.card_pos.ne'⟩
  let f := e.toMonoidHom.comp χ.rangeRestrict
  have hf : IsLocallyConstant χ.rangeRestrict :=
    lc_codomain hl (P:=fun y ↦ y ∈ χ.range) (fun g ↦ ⟨g,rfl⟩)
  refine hd U ho _ f (hf.comp e) (e.surjective.comp χ.rangeRestrict_surjective)
    (hs.smaller (Subgroup.map_mono ?_))
  intro g hg
  exact congrArg Subtype.val (e.injective ((MonoidHom.mem_ker.mp hg).trans e.map_one.symm))

variable [CompactSpace G] [TotallyDisconnectedSpace G]
theorem Descent.step (hd : Descent z I) {T : Type v} [Group T] [Finite T] [IsCyclic T]
    (χ : U →* T) (hl : IsLocallyConstant χ)
    (h : Along z I (χ.ker.map U.subtype)) : Along z I U := by
  obtain ⟨V,ho,hv,hi,hs⟩ := h
  have hh : χ.ker.map U.subtype ≤ U := by rintro _ ⟨g,_,rfl⟩;exact g.property
  obtain ⟨L,ho',hl',he,hle⟩ := thicken I ho hv hh hi
  let j := Subgroup.inclusion hl'
  refine along_trans hl' he (hd.cyclic ho' (χ.comp j)
    (hl.comp_continuous (continuous_subtype_val.subtype_mk _)) (hs.smaller ?_))
  rintro _ ⟨g,hg,rfl⟩
  exact hle ⟨g.property,j g,hg,rfl⟩

end BUFM.PositiveBG.LocalBrauer
end

end


-- RedDSoluble
section

/-! # Descent along all finite soluble quotients -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.LocalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {G M : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] {A : Action G M} {H : Subgroup G}

universe v
variable {I U : Subgroup G} {z : ZTwo A}
    [CompactSpace G] [TotallyDisconnectedSpace G]

theorem Descent.soluble (hd : Descent z I) {T : Type v} [Group T] [Finite T] [IsSolvable T]
    (f : G →* T) (hf : IsLocallyConstant f) (hs : Split z f.ker)
    (ho : IsOpen (U : Set G)) : Along z I U := by
  suffices h : ∀ S : Subgroup T, ∀ B : Subgroup G, B.map f = S →
      IsOpen (B : Set G) → Along z I B from h _ _ rfl ho
  intro S
  induction S using WellFoundedLT.induction with
  | ind S ih =>
    intro B hb ho
    subst S
    by_cases he : B.map f = ⊥
    · refine ⟨B,ho,le_rfl,inf_le_right,hs.smaller ?_⟩
      intro g hg
      have h : f g ∈ B.map f := ⟨g,hg,rfl⟩
      rw [he] at h
      exact h
    haveI : Nontrivial (B.map f) := (Subgroup.nontrivial_iff_ne_bot _).mpr he
    obtain ⟨n,hn,θ,x,hx⟩ := soluble_character (T:=B.map f)
    let r : B →* B.map f := (f.comp B.subtype).codRestrict _ (fun b ↦ ⟨b.val,b.property,rfl⟩)
    let χ := θ.comp r
    have hr : IsLocallyConstant r := lc_codomain (hf.comp_continuous continuous_subtype_val)
      (P:=fun y ↦ y ∈ B.map f) (fun b ↦ ⟨b.val,b.property,rfl⟩)
    have hl : IsLocallyConstant χ := hr.comp θ
    let C := χ.ker.map B.subtype
    have hlt : C.map f < B.map f := by
      refine ⟨Subgroup.map_mono ?_,?_⟩
      · rintro _ ⟨g,_,rfl⟩
        exact g.property
      intro e
      obtain ⟨g,⟨a,ha,rfl⟩,hg⟩ := e x.property
      apply hx
      rw [← show r a = x from Subtype.ext hg]
      exact ha
    have hc : IsOpen (C : Set G) :=
      (ho.isOpenMap_subtype_val) _ (hl.isOpen_fiber 1)
    exact hd.step χ hl (ih _ hlt C rfl hc)

theorem split_normal (z : ZTwo A) :
    ∃ N : OpenNormalSubgroup G, Split z N.toSubgroup := by
  have hl : IsLocallyConstant (fun x : G × G ↦ z.val x.1 x.2) := z.property.1
  obtain ⟨V,hV,h₁,he⟩ := (IsLocallyConstant.iff_exists_open _).mp hl (1,1)
  obtain ⟨S,T,hs,ht,hs₁,ht₁,hv⟩ := isOpen_prod_iff.mp hV 1 1 h₁
  obtain ⟨N,hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhd_of_one
    (hs.inter ht) (show (1:G) ∈ S ∩ T from ⟨hs₁,ht₁⟩)
  refine ⟨N,fun _ ↦ z.val 1 1,IsLocallyConstant.const _,fun g h ↦ ?_⟩
  have h₀ (a b : N.toSubgroup) : z.val a.val b.val = z.val 1 1 :=
    he (a.val,b.val) (hv ⟨(hN a.property).1,(hN b.property).2⟩)
  change z.val g.val h.val = z.val 1 1 + A g.val (z.val 1 1) - z.val 1 1
  have e := z.property.2 g.val 1 1
  rw [d₂,mul_one,one_mul,sub_add_cancel,sub_eq_zero] at e
  rw [e,add_sub_cancel_left,h₀]
  exact (h₀ g 1).symm

end BUFM.PositiveBG.LocalBrauer
end

end


-- RedDTransport
section

/-! # Pulling back factors and descending primitives along an open embedding -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.LocalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {G J M N : Type u} [Group G] [TopologicalSpace G]
    [Group J] [TopologicalSpace J] [AddCommGroup M] [AddCommGroup N]
    {A : Action G M} {B : Action J N} {H U : Subgroup G} {V : Subgroup J}
    {f : J →* G} {e : M ≃+ N}

def Change (A : Action G M) (B : Action J N) (f : J →* G) (e : M ≃+ N) : Prop :=
  ∀ g x, e (A (f g) x) = B g (e x)

def pull (hf : Continuous f) (hc : Change A B f e) (z : ZTwo A) : ZTwo B := by
  refine ⟨fun g h ↦ e (z.val (f g) (f h)),
    (z.property.1.comp_continuous ((hf.comp continuous_fst).prodMk (hf.comp continuous_snd))).comp e,?_⟩
  intro g h k
  have he : d₂ A z.val (f g) (f h) (f k) = 0 := z.property.2 _ _ _
  simpa only [d₂,map_mul,map_sub,map_add,hc g _,map_zero] using congrArg e he

variable {z : ZTwo A} {hf : Continuous f} {hc : Change A B f e}

theorem Split.restrict (hs : Split z H) (hf : Continuous f) (hc : Change A B f e)
    (hv : ∀ v ∈ V, f v ∈ H) :
    Split (pull hf hc z) V := by
  obtain ⟨b,hb,he⟩ := hs
  let t := (f.comp V.subtype).codRestrict H (fun v ↦ hv v.val v.property)
  have ht : Continuous t := (hf.comp continuous_subtype_val).subtype_mk _
  refine ⟨e ∘ b ∘ t,(hb.comp_continuous ht).comp e,fun g h ↦ ?_⟩
  have h₀ := congrArg e (he (t g) (t h))
  change e (z.val (f g.val) (f h.val)) =
    e (b (t g) + A (f g.val) (b (t h)) - b (t g*t h)) at h₀
  rw [map_sub,map_add,hc,← map_mul] at h₀
  exact h₀

theorem Split.descend [CompactSpace J] [T2Space G] [IsTopologicalGroup J]
    (hs : Split (pull hf hc z) V) (hi : Function.Injective f) (ho : IsOpen (V : Set J)) :
    Split z (V.map f) := by
  obtain ⟨b,hb,he⟩ := hs
  let t := (f.comp V.subtype).codRestrict (V.map f) (fun v ↦ ⟨v.val,v.property,rfl⟩)
  have ht : Continuous t := (hf.comp continuous_subtype_val).subtype_mk _
  have hti : Function.Bijective t := by
    refine ⟨fun _ _ h ↦ Subtype.ext (hi (congrArg Subtype.val h)),?_⟩
    rintro ⟨_,x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  let a := MulEquiv.ofBijective t hti
  haveI : CompactSpace V := isCompact_iff_compactSpace.mp (V.isClosed_of_isOpen ho).isCompact
  have ha : Continuous a.symm :=
    (Continuous.homeoOfEquivCompactToT2 (f:=a.toEquiv) ht).continuous_invFun
  refine ⟨e.symm ∘ b ∘ a.symm,(hb.comp_continuous ha).comp e.symm,fun x y ↦ ?_⟩
  obtain ⟨g,rfl⟩ := a.surjective x
  obtain ⟨h,rfl⟩ := a.surjective y
  simp only [d₁,Function.comp_apply,←map_mul,a.symm_apply_apply]
  apply e.injective
  rw [map_sub,map_add,e.apply_symm_apply,e.apply_symm_apply]
  change e (z.val (f g.val) (f h.val)) = b g + e (A (f g.val) (e.symm (b h))) - b (g*h)
  rw [hc,e.apply_symm_apply]
  exact he g h

end BUFM.PositiveBG.LocalBrauer
end

end


-- RedDOpenTransfer
section

/-! # Transporting the cyclic splitting criterion to an open subgroup -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.LocalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {G J M N : Type u} [Group G] [TopologicalSpace G] [T2Space G]
    [Group J] [TopologicalSpace J] [IsTopologicalGroup J] [CompactSpace J]
    [AddCommGroup M] [AddCommGroup N]
    {A : Action G M} {B : Action J N} {I U : Subgroup G} {V : Subgroup J}
    {f : J →* G} {e : M ≃+ N}

theorem of_open (z : ZTwo A) (ho : IsOpen (U : Set G))
    (hf : Continuous f) (hi : Function.Injective f) (hr : f.range = U) (hc : Change A B f e)
    (h : ∀ n : ℕ, [NeZero n] → ∀ χ : J →* Multiplicative (ZMod n),
      IsLocallyConstant χ → Function.Surjective χ → Split (pull hf hc z) χ.ker →
      ∃ V : Subgroup J, IsOpen (V : Set J) ∧ (∀ g, f g ∈ I → g ∈ V) ∧ Split (pull hf hc z) V)
    (n : ℕ) [NeZero n] (χ : U →* Multiplicative (ZMod n))
    (hl : IsLocallyConstant χ) (hu : Function.Surjective χ) (hs : Split z (χ.ker.map U.subtype)) :
    Along z I U := by
  let a := f.codRestrict U (fun g ↦ hr.le ⟨g,rfl⟩)
  have ha : Function.Surjective a := by
    intro y
    obtain ⟨g,hg⟩ := hr.ge y.property
    exact ⟨g,Subtype.ext hg⟩
  have hai : Function.Injective a := fun _ _ h ↦ hi (congrArg Subtype.val h)
  have hac : Continuous a := hf.subtype_mk _
  obtain ⟨V,hv,hI,hg⟩ := h n (χ.comp a) (hl.comp_continuous hac) (hu.comp ha)
    (hs.restrict hf hc (fun g hm ↦ ⟨a g,hm,rfl⟩))
  refine ⟨V.map f,?_,(Subgroup.map_le_range f V).trans hr.le,?_,hg.descend hi hv⟩
  · let E := MulEquiv.ofBijective a ⟨hai,ha⟩
    have he : IsOpenMap a := (Continuous.homeoOfEquivCompactToT2 (f:=E.toEquiv) hac).isOpenMap
    have hm := ho.isOpenMap_subtype_val _ (he _ hv)
    rw [Set.image_image] at hm
    exact hm
  intro x hx
  obtain ⟨g,hg⟩ := hr.ge hx.2
  exact ⟨g,hI _ (hg.symm ▸ hx.1),hg⟩

end BUFM.PositiveBG.LocalBrauer
end

end


-- RedDMonogenic
section

/-! # Finite quotients of the dense Frobenius subgroup -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.LocalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {G D : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group D] [TopologicalSpace D] [T2Space D] {π : G →* D} {t : G}

theorem same_power (hπ : Continuous π) (hd : Dense (Subgroup.zpowers (π t) : Set D))
    {T : Type*} [Group T] (q : G →* T) (hq : IsLocallyConstant q) (hk : π.ker ≤ q.ker)
    (g : G) : ∃ j : ℤ, q t ^ j = q g := by
  let V := (Subgroup.zpowers (q t)).comap q
  have hv : IsOpen (V : Set G) := hq (Subgroup.zpowers (q t) : Set T)
  have hc : IsClosed (π '' (V : Set G)) := ((V.isClosed_of_isOpen hv).isCompact.image hπ).isClosed
  have ha : (Subgroup.zpowers (π t) : Set D) ⊆ π '' (V : Set G) := by
    intro y hy
    obtain ⟨m,rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    exact ⟨t^m,show q (t^m) ∈ Subgroup.zpowers (q t) from
      Subgroup.mem_zpowers_iff.mpr ⟨m,(map_zpow _ _ _).symm⟩,map_zpow _ _ _⟩
  obtain ⟨x,hx,he⟩ := closure_minimal ha hc (hd (π g))
  have h : x⁻¹*g ∈ π.ker := by rw [MonoidHom.mem_ker,map_mul,map_inv,he,inv_mul_cancel]
  have he' := MonoidHom.mem_ker.mp (hk h)
  rw [map_mul,map_inv,inv_mul_eq_one] at he'
  rw [←he']
  exact Subgroup.mem_zpowers_iff.mp hx

variable [TotallyDisconnectedSpace G]

theorem cyclic_quotient (hπ : Continuous π) (hd : Dense (Subgroup.zpowers (π t) : Set D))
    {V : Subgroup G} (ho : IsOpen (V : Set G)) (ha : π.ker ≤ V) :
    ∃ n : ℕ, ∃ _ : NeZero n, ∃ χ : G →* Multiplicative (ZMod n),
      IsLocallyConstant χ ∧ Function.Surjective χ ∧ π.ker ≤ χ.ker ∧ χ.ker ≤ V := by
  obtain ⟨N,hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhd_of_one ho V.one_mem
  let B := π.ker ⊔ N.toSubgroup
  haveI : B.Normal := by unfold B; infer_instance
  have hb : IsOpen (B : Set G) := B.isOpen_of_openSubgroup (U:=N.toOpenSubgroup) le_sup_right
  haveI : Finite (G ⧸ B) := B.quotient_finite_of_isOpen hb
  let q := QuotientGroup.mk' B
  have hk : π.ker ≤ q.ker := by rw [QuotientGroup.ker_mk'];exact le_sup_left
  have hl : IsLocallyConstant q := by
    rw [IsLocallyConstant.iff_isOpen_fiber]
    intro y
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective B y
    have e : q ⁻¹' {q x} = (fun g ↦ g⁻¹*x) ⁻¹' B := Set.ext fun _ ↦ QuotientGroup.eq
    rw [e]
    exact hb.preimage (continuous_id.inv.mul continuous_const)
  have hc : IsCyclic (G ⧸ B) := by
    refine ⟨q t,fun y ↦ ?_⟩
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective B y
    exact Subgroup.mem_zpowers_iff.mpr (same_power hπ hd q hl hk g)
  let e := (zmodCyclicMulEquiv hc).symm
  let χ := e.toMonoidHom.comp q
  have hr : χ.ker = B := by
    ext x
    exact (show e (q x) = 1 ↔ q x = 1 from map_eq_one_iff e e.injective).trans
       (QuotientGroup.eq_one_iff _)
  refine ⟨_,⟨Nat.card_pos.ne'⟩,χ,hl.comp e,e.surjective.comp (QuotientGroup.mk'_surjective _),?_⟩
  rw [hr]
  exact ⟨le_sup_left,sup_le ha hN⟩

end BUFM.PositiveBG.LocalBrauer
end

end


-- LocalGroupRedDGraph
section


/-! # Rational circle coordinates and the graph of an additive isomorphism -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.LocalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

universe v
variable {B C : Type*} [AddCommGroup B] [AddCommGroup C]

theorem graph_iso (R : B → C → Prop)
    (total : ∀ b, ∃ c, R b c) (onto : ∀ c, ∃ b, R b c)
    (sub : ∀ {b b' c c'}, R b c → R b' c' → R (b-b') (c-c'))
    (zero : ∀ {b c}, R b c → (b = 0 ↔ c = 0)) :
    ∃ e : B ≃+ C, ∀ b c, R b c → e b = c := by
  choose f hf using total
  have he (b c) (h : R b c) : f b = c :=
    sub_eq_zero.mp ((zero (sub (hf b) h)).mp (sub_self b))
  have hi : Function.Injective f :=
    fun b b' h ↦ sub_eq_zero.mp ((zero (sub (hf b) (hf b'))).mpr (sub_eq_zero.mpr h))
  have hu : Function.Surjective f := by
    intro c
    obtain ⟨b,hb⟩ := onto c
    exact ⟨b,he _ _ hb⟩
  refine ⟨{ Equiv.ofBijective f ⟨hi,hu⟩ with map_add' := ?_ },he⟩
  intro x y
  have h := he _ _ (sub (hf (x+y)) (hf y))
  rw [add_sub_cancel_right] at h
  exact (eq_sub_iff_add_eq.mp h).symm

open Primes.NormSymbol
variable {n m d : ℕ} [NeZero n] [NeZero m] [NeZero d]
theorem reciprocal (n : ℕ) [NeZero n] :
    fraction n 1 = ((1 / (n:ℚ) : ℚ) : CompactSupport.Circle) := by
  have e : ((ZMod.lift n).symm (fraction n)).val =
      zmultiplesHom CompactSupport.Circle ((1/(n : ℚ) : ℚ) : CompactSupport.Circle) := by
    unfold fraction
    rw [Equiv.symm_apply_apply]
  have h := DFunLike.congr_fun e (1:ℤ)
  change fraction n ((1:ℤ) : ZMod n) = (1:ℤ) •
    ((1 / (n:ℚ) : ℚ) : CompactSupport.Circle) at h
  simpa using h

omit [NeZero m] in
theorem extend_frac (h : d = n*m) :
    m • fraction d 1 = fraction n 1 := by
  subst d
  rw [reciprocal,reciprocal,←AddCircle.coe_nsmul,nsmul_eq_mul,Nat.cast_mul]
  have hn : (n:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hm : (m:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (right_ne_zero_of_mul (NeZero.ne (n*m)))
  congr 1
  field_simp
  exact mul_comm _ _

theorem fraction_surjective (x : CompactSupport.Circle) :
    ∃ n : ℕ, ∃ _ : NeZero n, ∃ j : ℤ, x = j • fraction n 1 := by
  induction x using QuotientAddGroup.induction_on with
  | _ a =>
    refine ⟨a.den,⟨a.den_ne_zero⟩,a.num,?_⟩
    rw [reciprocal,← AddCircle.coe_zsmul,zsmul_eq_mul,←mul_div_assoc,mul_one,Rat.num_div_den]

end BUFM.PositiveBG.LocalBrauer
end

end
