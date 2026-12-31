import KDMaps
import Mathlib.LinearAlgebra.Dual.Lemmas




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
namespace Orbit
variable (p : ℕ)

abbrev dualSpace (M : Type u) [AddCommGroup M] := M →+ ZMod p
lemma dual_fin (M : Type u) [AddCommGroup M] [Finite M] [NeZero p] : Finite (dualSpace p M) :=
  Finite.of_injective (fun f : M →+ ZMod p => (f : M → ZMod p)) DFunLike.coe_injective

lemma dual_k : Killed p (dualSpace p M) := by
  intro f
  ext x
  change p • f x = 0
  simp [nsmul_eq_mul]

def chi (A : Action G M) : Action G (dualSpace p M) where
  toFun g := AddMonoidHom.mk' (fun f => f.comp (A g⁻¹)) (fun _ _ => rfl)
  map_one' := by
    apply AddMonoidHom.ext
    intro f
    ext x
    change f (A (1:G)⁻¹ x) = f x
    rw [inv_one,map_one,AddMonoid.End.one_apply]
  map_mul' g h := by
    apply AddMonoidHom.ext
    intro f
    ext x
    change f (A (g*h)⁻¹ x) = f (A h⁻¹ (A g⁻¹ x))
    rw [mul_inv_rev,act_mul]

def eval : M →+ dualSpace p (dualSpace p M) :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun f => f x) fun _ _ => rfl) fun x y =>
    AddMonoidHom.ext fun f => f.map_add x y

lemma evaluate (A : Action G M) :
    LocalRank.Equivariant A (chi p (chi p A)) (eval p) := by
  intro g x
  ext f
  change f (A g x) = f (A g⁻¹⁻¹ x)
  rw [inv_inv]

private lemma reflexive_aux [Fact p.Prime] [Finite M] [Module (ZMod p) M] :
    Function.Bijective (eval p (M:=M)) := by
  haveI : Module.Finite (ZMod p) M := .of_finite
  let d := Module.evalEquiv (ZMod p) M
  let e : (Module.Dual (ZMod p) M) ≃+ dualSpace p M :=
    (AddMonoidHom.toZModLinearMapEquiv p).symm
  constructor
  · intro x y t
    apply d.injective
    exact LinearMap.ext fun f => DFunLike.congr_fun t (e f)
  · intro f
    let g : Module.Dual (ZMod p) (Module.Dual (ZMod p) M) :=
      (f.comp e.toAddMonoidHom).toZModLinearMap p
    obtain ⟨x,hx⟩ := d.surjective g
    refine ⟨x,AddMonoidHom.ext fun f' => ?_⟩
    obtain ⟨u,rfl⟩ := e.surjective f'
    exact DFunLike.congr_fun hx u
lemma reflexive [Fact p.Prime] [Finite M] (h : Killed p M) :
    Function.Bijective (eval p (M:=M)) := by
  letI : Module (ZMod p) M := AddCommGroup.zmodModule h
  exact reflexive_aux p
end Orbit
end BUFM.PositiveBG.Signed
end
