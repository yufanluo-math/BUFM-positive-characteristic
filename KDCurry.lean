import CoreBatch10239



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

private lemma split_surj [Module (ZMod p) M] [Module (ZMod p) N]
    (f : M →ₗ[ZMod p] N) (hs : Function.Surjective f) :
    ∃ r : N →+ M, ∀ y, f (r y) = y := by
  obtain ⟨r,hr⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  exact ⟨r.toAddMonoidHom, fun y => DFunLike.congr_fun hr y⟩

lemma lift_post (f : M →+ N) (h : Killed p M) (a : T →+ N)
    (ha : ∀ x, a x ∈ f.range) : ∃ b : T →+ M, ∀ x, f (b x) = a x := by
  let g := f.rangeRestrict
  let t := a.codRestrict _ ha
  letI : Module (ZMod p) M := AddCommGroup.zmodModule h
  have hk : Killed p f.range := quotient_primary g f.rangeRestrict_surjective h
  letI : Module (ZMod p) f.range := AddCommGroup.zmodModule hk
  obtain ⟨r,hr⟩ := split_surj (g.toZModLinearMap p)
    (by simpa only [AddMonoidHom.coe_toZModLinearMap] using f.rangeRestrict_surjective)
  exact ⟨r.comp t,fun x => congrArg Subtype.val (hr (t x))⟩

lemma lc_hom {X : Type u} [TopologicalSpace X] [Finite T] (a : X → T →+ M)
    (h : ∀ t, IsLocallyConstant (fun x => a x t)) : IsLocallyConstant a :=
  IsLocallyConstant.desc _ (fun f : T →+ M => (f : T → M))
    (lc_pi (f:=fun x t => a x t) h) DFunLike.coe_injective

def byPoint (t : T) : (T →+ M) →+ M :=
  AddMonoidHom.mk' (fun f => f t) (fun _ _ => rfl)
variable (A) (hD : ∀ g (f : T →+ M) t, D g f t = A g (f t))
include hD
lemma at_point (t : T) : LocalRank.Equivariant D A (byPoint t) := by
  intro g f
  exact hD g f t

def atOne (z : cocycles D) : T →+ cocycles A where
  toFun t := oneMap (at_point A hD t) z
  map_zero' := Subtype.ext (funext fun g => (z.val g).map_zero)
  map_add' x y := Subtype.ext (funext fun g => (z.val g).map_add x y)

def atTwo (z : ZTwo D) : T →+ ZTwo A where
  toFun t := push (at_point A hD t) z
  map_zero' := Subtype.ext (funext fun g => funext fun h => (z.val g h).map_zero)
  map_add' x y := Subtype.ext (funext fun g => funext fun h => (z.val g h).map_add x y)

def liftOne [Finite T] (a : T →+ cocycles A) : cocycles D := by
  let z := fun g => AddMonoidHom.mk' (fun t => (a t).val g)
    (fun x y => congrFun (congrArg Subtype.val (a.map_add x y)) g)
  refine ⟨z,lc_hom z (fun t => (a t).property.1),?_⟩
  intro g h
  apply AddMonoidHom.ext
  intro t
  change (a t).val g + D g (z h) t - (a t).val (g*h) = 0
  rw [hD]
  exact (a t).property.2 _ _

def liftTwo [Finite T] (a : T →+ ZTwo A) : ZTwo D := by
  let z := fun g h => AddMonoidHom.mk' (fun t => (a t).val g h)
    (fun x y => congrFun (congrFun (congrArg Subtype.val (a.map_add x y)) g) h)
  refine ⟨z,lc_hom (fun s : G × G => z s.1 s.2) (fun t => (a t).property.1),?_⟩
  intro g h k
  apply AddMonoidHom.ext
  intro t
  change D g (z h k) t - (a t).val (g*h) k +
    (a t).val g (h*k) - (a t).val g h = 0
  rw [hD]
  exact (a t).property.2 _ _ _
end Fiber
end BUFM.PositiveBG.Signed
end
