import CoreBatch10205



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
variable {i : M →+ N} {q : N →+ L} {b : G → G → N} {c : G → G → G → M}
namespace Sequence
variable (s : Sequence A B C i q)
include s

lemma delta_eq (he : ∀ g h k, d₂ B b g h k = i (c g h k)) {t : G} (ht : t*t = 1) :
    i (Delta c t) = B t (b t t - B t (b 1 1)) - (b t t - B t (b 1 1)) := by
  rw [delta_bound B t ht]
  simp only [Delta,he,map_add]

lemma class_obstruction (z : ZTwo C) :
    ∃ (b : G → G → N) (c : G → G → G → M), LC₂ b ∧ (∀ g h, q (b g h) = z.val g h) ∧
      LC₃ c ∧ (∀ g h k l, d₃ A c g h k l = 0) ∧ ∀ g h k, d₂ B b g h k = i (c g h k) := by
  choose r hr using s.sur
  let b := fun g h => r (z.val g h)
  have hb : LC₂ b := z.property.1.comp r
  let j := Function.invFun i
  let c := fun g h k => j (d₂ B b g h k)
  have hc : LC₃ c := (d_two_lc s.lc hb).comp j
  have he (g h k : G) : i (c g h k) = d₂ B b g h k := by
    apply Function.invFun_eq
    apply (s.seq _).mp
    simp only [d₂,map_sub,map_add,s.right _ _,b,hr]
    exact z.property.2 g h k
  refine ⟨b,c,hb,fun _ _ => hr _,hc,?_,fun g h k => (he g h k).symm⟩
  intro g h k l
  apply s.inj
  simp only [d₃,map_sub,map_add,map_zero,s.left _ _,he]
  exact d₃_d₂ B b g h k l

lemma vanishes_high (W : Marks G) (z : ZTwo C) (hz : ∀ g h, q (b g h) = z.val g h)
    (he : ∀ g h k, d₂ B b g h k = i (c g h k)) (y : W.Y)
    (n : W.plus B y) (hn : q n.val = (W.eval y z).val) : VanishesAt A c (W.t y) := by
  let t := W.t y
  let a := b t t - B t (b 1 1)
  have hx : q (a - n.val) = 0 := by
    rw [map_sub,hn]
    unfold a
    rw [map_sub,s.right,hz,hz]
    exact sub_self _
  obtain ⟨m,hm⟩ := (s.seq _).mp hx
  refine ⟨m,s.inj ?_⟩
  rw [map_sub,s.left,hm,s.delta_eq he (W.sq y),map_sub,(W.plus_iff _ _ _).mp n.property]
  unfold a t
  abel

lemma lift_of_high (W : Marks G) (h : High W A) : Liftable W s := by
  intro z hz
  obtain ⟨b,c,hb,eb,hc,ec,he⟩ := s.class_obstruction z
  obtain ⟨a,ha,ea⟩ := h c hc ec fun y => by
    obtain ⟨n,hn⟩ := hz y
    exact s.vanishes_high W z eb he y n hn
  let f := fun g h => b g h - i (a g h)
  have hf : LC₂ f := hb.sub (ha.comp i)
  have he' (g h k : G) : d₂ B f g h k = 0 := by
    have e := he g h k
    rw [← ea,← sub_eq_zero] at e
    simp only [d₂,f,map_add,map_sub,s.left _ _] at e ⊢
    exact Eq.trans (by abel) e
  let x : ZTwo B := ⟨f,hf,he'⟩
  have he'' : push s.right x = z := by
    refine Subtype.ext (funext fun g => funext fun h => ?_)
    change q (b g h - i (a g h)) = z.val g h
    rw [map_sub,s.zero,sub_zero,eb]
  exact ⟨qTwo _ x,by rw [down_apply,he'']⟩

end Sequence
end BUFM.PositiveBG.Signed
end
