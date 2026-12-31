import CoreBatch10532
import CoreBatch10234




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
namespace Mirror
open Fibres
variable {p : ℕ} [Fact p.Prime] [Finite M] [Finite N]

abbrev opposite (A : Action G M) (B : Action G N) :=
  dual (dual A B) (LocalRank.trivial G N)

lemma reverse [Finite G] (h : p.Coprime (Nat.card G)) (A : Action G M) (B : Action G N)
    (hn : Nat.card N = p) (X : Type u) [MulAction G X] [Finite X] :
    (charge h A B).norm (Orbit.plain G X) =
      (Nat.card (sectionSet X (opposite A B)) : ℚ) := by
  rw [Orbit.scalar,← charge_sections h A B N]
  symm
  let f := (basis hn).toAddMonoidHom.compLeft X
  have e : LocalRank.Equivariant (Orbit.base G X N) (Orbit.base G X (ZMod p)) f := fun _ _ => rfl
  exact (charge h A B).iso (Orbit.base_k X) e
    ⟨fun x y he => funext fun i => (basis hn).injective (congrFun he i),
      fun x => ⟨fun i => (basis hn).symm (x i),funext fun _ => (basis hn).apply_symm_apply _⟩⟩

abbrev stable (A : Action G M) (g : G) := {m : M // A g m = m}

lemma identity (A : Action G M) : Nat.card (stable A 1) = Nat.card M :=
  Nat.card_congr (Equiv.subtypeUnivEquiv fun m => by rw [map_one];rfl)

lemma card (hm : Killed p M) (hn : Nat.card N = p) :
    Nat.card ((M →+ N) →+ N) = Nat.card M :=
  (Nat.card_congr (Equiv.ofBijective _ (perfect hm hn))).symm

lemma reflected (hm : Killed p M) (hn : Nat.card N = p) (A : Action G M) (B : Action G N)
    {g : G} (hg : g * g = 1) (hb : ∀ n, B g n = -n) :
    Nat.card (stable (opposite A B) g) = Nat.card {m : M // A g m = -m} := by
  let e := Equiv.ofBijective _ (perfect hm hn)
  symm
  refine Nat.card_congr (e.subtypeEquiv fun m => ?_)
  have he : opposite A B g (e m) = evaluation M N (-(A g m)) := by
    apply AddMonoidHom.ext
    intro f
    change B g⁻¹ (f (A g⁻¹⁻¹ m)) = f (-(A g m))
    rw [inv_inv,inv_eq_of_mul_eq_one_right hg,hb,map_neg]
  change A g m = -m ↔ opposite A B g (e m) = e m
  rw [he]
  exact ⟨fun h => by rw [h,neg_neg];rfl,fun h => neg_eq_iff_eq_neg.mp (e.injective h)⟩

lemma split_card (hm : Killed p M) (hp : p ≠ 2) (A : Action G M)
    {g : G} (hg : g*g = 1) :
    Nat.card (stable A g) * Nat.card {m : M // A g m = -m} = Nat.card M := by
  let f : (stable A g) × {m : M // A g m = -m} → M := fun x => x.1.val + x.2.val
  have hi : Function.Injective (fun x : M => x+x) := by
    intro x y h
    apply sub_eq_zero.mp
    change x+x=y+y at h
    exact Tunnel.cop_zero ((Nat.coprime_primes (Fact.out : p.Prime) Nat.prime_two).mpr hp)
      (hm _) (by rw [two_smul,sub_add_sub_comm,h,sub_self])
  rw [← Nat.card_prod]
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_,?_⟩)
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩ ⟨⟨c,hc⟩,⟨d,hd⟩⟩ e
    change a+b = c+d at e
    have e' := congrArg (A g) e
    rw [map_add,map_add,ha,hb,hc,hd] at e'
    have h : a = c := by
      apply hi
      calc
        _ = (a+b) + (a + -b) := by abel
        _ = (c+d) + (c + -d) := by rw [e,e']
        _ = _ := by abel
    subst c
    exact Prod.ext rfl (Subtype.ext (add_left_cancel e))
  · intro x
    obtain ⟨y,rfl⟩ := Finite.surjective_of_injective hi x
    refine ⟨(⟨y+A g y,?_⟩,⟨y-A g y,?_⟩),?_⟩
    · rw [map_add,← act_mul,hg,map_one,AddMonoid.End.one_apply,add_comm]
    · rw [map_sub,← act_mul,hg,map_one,AddMonoid.End.one_apply,neg_sub]
    change (y + A g y) + (y - A g y) = y + y
    abel
end Mirror
end BUFM.PositiveBG.Signed
end
