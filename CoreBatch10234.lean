import CoreBatch10223
import KDBidual
import CoreBatch10205
import CoreBatch10190


-- KDTensor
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
namespace Orbit
open Slice
variable {p : ℕ} [Fact p.Prime] (F : Mass G p)
variable (X : Type u) [MulAction G X] [Finite X]
lemma base_k : Killed p (X → ZMod p) := by
  intro x
  funext i
  simp [Pi.smul_apply,nsmul_eq_mul]

lemma scalar : F.norm (plain G X) = F.value (base G X (ZMod p)) := by
  haveI := (integer_parts X p).right
  haveI := integer_tor X p
  rw [Mass.norm,F.one (A:=tor p _),div_one]
  exact F.iso (base_k X) (rez_equiv X p G) (rez_bij X p)

def curry (p : ℕ) (X M : Type u) [AddCommGroup M] :
    (M →+ X → ZMod p) →+ (X → dualSpace p M) where
  toFun f x := AddMonoidHom.mk' (fun m => f m x) fun a b => congrFun (f.map_add a b) x
  map_zero' := rfl
  map_add' _ _ := rfl

lemma curry_bij : Function.Bijective (curry p X M) :=
  ⟨fun f g h => AddMonoidHom.ext fun m => funext fun x => DFunLike.congr_fun (congrFun h x) m,
    fun f => ⟨AddMonoidHom.mk' (fun m x => f x m) (fun a b => funext fun x => (f x).map_add _ _),rfl⟩⟩

lemma twist_k (h : Killed p M) : Killed p (X → M) :=
  fun f => funext fun i => h (f i)

lemma tensor [Finite M] (A : Action G M) :
    (F.post A).norm (plain G X) = F.value (twist X (chi p A)) := by
  haveI := dual_fin p M
  haveI := finite_maps (T:=M) (M:=X → ZMod p)
  rw [scalar]
  change F.value (dual A (base G X (ZMod p))) = _
  exact F.iso (twist_k X (dual_k p)) (i:=curry p X M) (fun _ _ => rfl) (curry_bij X)

def trivialSet (G : Type u) [Group G] : MulAction G PUnit.{u+1} where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

attribute [local instance] trivialSet
lemma singleton [Finite M] (h : Killed p M) :
    F.value A = F.value (twist PUnit.{u+1} A) := by
  let i : M →+ (PUnit.{u+1} → M) := AddMonoidHom.mk' (fun m _ => m) (fun _ _ => rfl)
  exact F.iso (twist_k _ h) (i:=i) (fun _ _ => rfl)
    ⟨fun a b h => congrFun h PUnit.unit,fun y => ⟨y PUnit.unit,rfl⟩⟩

lemma cyclic_reduce [Finite G]
    (h : ∀ (g : G) (X T : Type u) [MulAction G X] [Finite X] [AddCommGroup T] [Finite T]
      (D : Action G T), Killed p T → F.value (twist ((G ⧸ Subgroup.zpowers g) × X) D) = 1)
    [Finite M] (hm : Killed p M) : F.value A = 1 := by
  haveI := dual_fin p M
  haveI := dual_fin p (dualSpace p M)
  have ht (g : G) (X : Type u) [MulAction G X] [Finite X] :
      (F.post (chi p A)).norm (plain G ((G ⧸ Subgroup.zpowers g) × X)) = 1 := by
    rw [tensor,h _ _ _ _ (dual_k p)]
  rw [F.iso (dual_k p) (evaluate p A) (reflexive p hm),singleton F (dual_k p),← tensor]
  exact artin _ ht _
end Orbit
end BUFM.PositiveBG.Signed
end

end


-- KDTame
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
namespace Mass
variable {p : ℕ} [Fact p.Prime]
variable {E : Type u} [CommGroup E] [Finite E] (F : Mass E p)

lemma fixed (P : Subgroup E) (A : Action E M) (g : E) :
    ∀ m ∈ invariants (A.comp P.subtype), A g m ∈ invariants (A.comp P.subtype) := by
  intro m hm
  rw [mem_invariants] at hm ⊢
  intro t
  change A t.val (A g m) = _
  rw [← act_mul,mul_comm,act_mul]
  exact congrArg _ (hm t)

lemma tame_step (P : Subgroup E) (hp : IsPGroup p P)
    (h : ∀ (T : Type u) [AddCommGroup T] [Finite T] (D : Action E T),
      Killed p T → Factors (QuotientGroup.mk' P) D → F.value D = 1)
    [Finite M] (A : Action E M) (hm : Killed p M) : F.value A = 1 := by
  suffices he : ∀ n, ∀ (T : Type u) [AddCommGroup T] [Finite T], Nat.card T = n →
      ∀ D : Action E T, Killed p T → F.value D = 1 from he _ M rfl A hm
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro T _ _ ht D hd
    subst n
    rcases subsingleton_or_nontrivial T with hs|hs
    · exact F.one
    let I := invariants (D.comp P.subtype)
    let B := subAct (A:=D) (fixed P D)
    have f : Factors (QuotientGroup.mk' P) B := by
      intro g hg
      have hg' : g ∈ P := QuotientGroup.eq_one_iff _ |>.mp hg
      apply AddMonoidHom.ext
      intro m
      exact Subtype.ext ((mem_invariants _).mp m.property ⟨g,hg'⟩)
    have e : LocalRank.Equivariant B D I.subtype := fun _ _ => rfl
    have t := exact_range e Subtype.val_injective
    have hne : 1 < Nat.card I.subtype.range := by
      obtain ⟨L,hL,hl⟩ := fixed_primary (b:=1) hp (D.comp P.subtype) (by simpa using hd)
      have hs : L ≤ I.subtype.range := by
        intro x hx
        exact ⟨⟨x,(mem_invariants _).mpr (fun g => hl g ⟨x,hx⟩)⟩,rfl⟩
      exact lt_of_lt_of_le (by rw [hL]; exact (Fact.out : p.Prime).one_lt)
        (Nat.card_le_card_of_injective _ (AddSubgroup.inclusion_injective hs))
    have hlt : Nat.card (T ⧸ I.subtype.range) < Nat.card T := by
      rw [I.subtype.range.card_eq_card_quotient_mul_card_addSubgroup]
      exact lt_mul_of_one_lt_right Nat.card_pos hne
    rw [F.add t hd,h _ _ (t.first_killed hd) f,one_mul]
    exact ih _ hlt _ rfl _ (t.last_killed hd)

theorem tame
    (h : ∀ (Q : Type u) [Group Q] [Finite Q] (π : E →* Q),
      Function.Surjective π → p.Coprime (Nat.card Q) →
      ∀ (T : Type u) [AddCommGroup T] [Finite T] (D : Action Q T),
        Killed p T → F.value (D.comp π) = 1)
    [Finite M] (A : Action E M) (hm : Killed p M) : F.value A = 1 := by
  let P : Sylow p E := Classical.arbitrary _
  let H := P.toSubgroup
  have hc : p.Coprime (Nat.card (E ⧸ H)) := by
    rw [← Subgroup.index_eq_card,(Fact.out : p.Prime).coprime_iff_not_dvd]
    exact P.not_dvd_index
  apply F.tame_step H P.isPGroup' _ A hm
  intro T _ _ D hd f
  letI : TopologicalSpace E := ⊥
  letI : DiscreteTopology E := ⟨rfl⟩
  letI : IsTopologicalGroup E := { continuous_mul := continuous_of_discreteTopology }
  obtain ⟨D,rfl⟩ := f.model (QuotientGroup.mk'_surjective H)
  exact h _ _ (QuotientGroup.mk'_surjective _) hc _ D hd
end Mass
end BUFM.PositiveBG.Signed
end

end


-- KDWeave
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
variable (H : Subgroup G) (A : Action G M)

def rotate : (X₀ H → M) →+ (X₀ H → M) := AddMonoidHom.mk'
  (fun v x => A (rep H x) (v x)) (fun _ _ => funext fun _ => map_add _ _ _)

lemma rotate_iso : Function.Bijective (rotate H A) := by
  let f := fun (v : X₀ H → M) x => A (rep H x)⁻¹ (v x)
  have h : Function.LeftInverse f (rotate H A) := by
    intro v
    funext x
    change A (rep H x)⁻¹ (A (rep H x) (v x)) = v x
    rw [← act_mul,inv_mul_cancel,map_one,AddMonoid.End.one_apply]
  have k : Function.RightInverse f (rotate H A) := by
    intro v
    funext x
    change A (rep H x) (A (rep H x)⁻¹ (v x)) = v x
    rw [← act_mul,mul_inv_cancel,map_one,AddMonoid.End.one_apply]
  exact ⟨h.injective,k.surjective⟩

lemma rotate_eq : LocalRank.Equivariant (act (A.comp H.subtype))
    (Orbit.twist (X₀ H) A) (rotate H A) := by
  intro g v
  funext x
  obtain ⟨y,rfl⟩ := (MulAction.bijective g).surjective x
  change A (rep H (g • y)) (act _ g v (g • y)) = A g (A (rep H (g⁻¹ • g • y)) (v (g⁻¹ • g • y)))
  rw [step,inv_smul_smul,MonoidHom.comp_apply,Subgroup.subtype_apply,← act_mul,mul_f,act_mul]
end Vector

namespace Orbit
open Vector
variable {E : Type u} [Group E] {π : G →* E} (hπ : Function.Surjective π) (P : Subgroup E)
include hπ
def correspond : X₀ (P.comap π) ≃ X₀ P := by
  let f := fun x : X₀ (P.comap π) => (↑(π (rep (P.comap π) x)) : X₀ P)
  have e (a b : G) : (↑(π a) : X₀ P) = ↑(π b) ↔ (↑a : X₀ (P.comap π)) = ↑b := by
    rw [QuotientGroup.eq,QuotientGroup.eq,Subgroup.mem_comap,map_mul,map_inv]
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro x y h
    simpa only [rep_mk] using (e _ _).mp h
  · intro y
    obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨a,rfl⟩ := hπ b
    exact ⟨↑a,(e _ _).mpr (rep_mk _ _)⟩

lemma correspond_mk (g : G) : correspond hπ P ↑g = ↑(π g) := by
  apply QuotientGroup.eq.mpr
  rw [← map_inv,← map_mul]
  exact (show _ ∈ P.comap π from QuotientGroup.eq.mp (rep_mk (P.comap π) ↑g))

lemma correspond_smul (g : G) (x : X₀ (P.comap π)) :
    correspond hπ P (g • x) = π g • correspond hπ P x := by
  obtain ⟨v,rfl⟩ := QuotientGroup.mk_surjective x
  rw [MulAction.Quotient.smul_mk,smul_eq_mul,correspond_mk,correspond_mk,map_mul,
    MulAction.Quotient.smul_mk,smul_eq_mul]

variable (X : Type u) [MulAction E X]
def weave (M : Type u) [AddCommGroup M] :
    (X₀ P × X → M) →+ (X₀ (P.comap π) → X → M) :=
  AddMonoidHom.mk' (fun v x y => v (correspond hπ P x,y)) fun _ _ => rfl

lemma weave_iso : Function.Bijective (weave hπ P X M) := by
  constructor
  · intro u v h
    funext z
    obtain ⟨x,y⟩ := z
    obtain ⟨w,rfl⟩ := (correspond hπ P).surjective x
    exact congrFun (congrFun h w) y
  · intro u
    refine ⟨fun z => u ((correspond hπ P).symm z.1) z.2,?_⟩
    funext x y
    exact congrArg (fun t => u t y) ((correspond hπ P).symm_apply_apply _)

lemma weave_eq (D : Action E M) : LocalRank.Equivariant
    ((twist (X₀ P × X) D).comp π) (twist (X₀ (P.comap π)) ((twist X D).comp π))
    (weave hπ P X M) := by
  intro g v
  funext x y
  change D (π g) (v ((π g)⁻¹ • correspond hπ P x,(π g)⁻¹ • y)) =
    D (π g) (v (correspond hπ P (g⁻¹ • x),(π g)⁻¹ • y))
  rw [correspond_smul,map_inv]
end Orbit
end BUFM.PositiveBG.Signed
end

end
