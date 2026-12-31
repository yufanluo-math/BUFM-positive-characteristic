import CoreBatch10475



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
variable {p : ℕ} [Fact p.Prime]

lemma scalar_card (p : ℕ) [Fact p.Prime] (M : Type u) [AddCommGroup M]
    [Finite M] [Module (ZMod p) M] : Nat.card M = p ^ Module.finrank (ZMod p) M := by
  letI := Fintype.ofFinite M
  rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K:=ZMod p),ZMod.card]

private lemma hom_order_aux (p : ℕ) [Fact p.Prime] (M N : Type u) [AddCommGroup M]
    [AddCommGroup N] [Finite M] [Finite N] [Module (ZMod p) M] [Module (ZMod p) N]
    {d : ℕ} (h : Nat.card N = p^d) : Nat.card (M →+ N) = Nat.card M ^ d := by
  haveI : Module.Finite (ZMod p) M := .of_finite
  haveI : Module.Finite (ZMod p) N := .of_finite
  let e : (M →+ N) ≃+ (M →ₗ[ZMod p] N) := AddMonoidHom.toZModLinearMapEquiv p
  haveI := finite_maps (M:=N) (T:=M)
  haveI : Finite (M →ₗ[ZMod p] N) := Finite.of_surjective e e.surjective
  have he := (Nat.pow_right_inj (Fact.out : p.Prime).two_le).mp
    ((scalar_card p N).symm.trans h)
  rw [Nat.card_congr e.toEquiv,scalar_card p,Module.finrank_linearMap,he,pow_mul,
    ← scalar_card p M]

lemma hom_order [Finite M] [Finite N] (hm : Killed p M) (hn : Killed p N)
    {d : ℕ} (h : Nat.card N = p^d) : Nat.card (M →+ N) = Nat.card M ^ d := by
  letI : Module (ZMod p) M := AddCommGroup.zmodModule hm
  letI : Module (ZMod p) N := AddCommGroup.zmodModule hn
  exact hom_order_aux p M N h

def regular (D : Action G M) (N : Type u) [AddCommGroup N] :
    invariants (dual D (Orbit.base G G N)) ≃ (M →+ N) where
  toFun f := AddMonoidHom.mk' (fun m => f.val m 1)
    (fun a b => congrFun (f.val.map_add a b) 1)
  invFun b := ⟨AddMonoidHom.mk' (fun m g => b (D g⁻¹ m)) (by
    intro x y
    funext g
    exact (congrArg b (map_add _ _ _)).trans (map_add _ _ _)),
    (mem_invariants _).mpr fun g => by
      apply AddMonoidHom.ext
      intro m
      funext k
      change b (D (g⁻¹*k)⁻¹ (D g⁻¹ m)) = b (D k⁻¹ m)
      rw [← act_mul,mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel,mul_one]⟩
  left_inv f := by
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro m
    funext g
    have h := congrFun (DFunLike.congr_fun ((mem_invariants _).mp f.property g) m) g
    change f.val (D g⁻¹ m) (g⁻¹*g) = f.val m g at h
    rw [inv_mul_cancel] at h
    exact h
  right_inv b := by
    apply AddMonoidHom.ext
    intro m
    change b (D 1⁻¹ m) = b m
    rw [inv_one,map_one,AddMonoid.End.one_apply]

variable [Finite G] [Finite M] [Finite N] (hp : p.Coprime (Nat.card G))
    (A : Action G M) (B : Action G N)

lemma regular_charge [Finite L] (hm : Killed p M) (hn : Nat.card N = p)
    (hl : Killed p L) {d : ℕ} (h : Nat.card L = p^d) :
    (charge hp A B).value (Orbit.base G G L) = (Nat.card M:ℚ)^d := by
  change (Nat.card (invariants (dual (dual A B) (Orbit.base G G L))) : ℚ) = _
  haveI := finite_maps (T:=M) (M:=N)
  have hw := Mirror.scalar_k hn
  rw [Nat.card_congr (regular _ _),hom_order (maps_killed hw) hl h,
    hom_order hm hw (show Nat.card N = p^1 by rw [pow_one,hn]),pow_one,Nat.cast_pow]
end Dvr
end BUFM.PositiveBG.Signed
end
