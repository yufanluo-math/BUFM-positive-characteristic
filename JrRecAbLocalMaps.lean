import CoreBatch18112
import CoreBatch18118




/-! Independence of all choices of embeddings in the sum of Brauer invariants. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Journal
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes Reduction NormSymbol
open Primes.Catalogue PlaceRing PlaceRing.DirectArtin
open CompactSecond.FiniteRing CompactSecond.FiniteRing.Detection CompactSecond
open CompactFirst Infinite CompactDual.Bar
open scoped Classical
universe u
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 130000
namespace Residue
open NumberField Sites

section Homotopy
variable {G H M : Type u} [Group G] [Group H] [TopologicalSpace G]
  [TopologicalSpace H] [AddCommGroup M] {A : Action G M}
  (c : ZTwo A) (i j : H →* G) (s : G)

/-- The degree-two inner-action homotopy on continuous, possibly
unnormalized inhomogeneous cochains. -/
theorem inner (hi : Continuous i) (hj : Continuous j)
    (hs : ∀ g, i g * s = s * j g) :
    ∃ b : H → M, IsLocallyConstant b ∧
    ∀ g h, c.val (i g) (i h) - A s (c.val (j g) (j h)) = d₁ (A.comp i) b g h := by
  let b : H → M := fun x ↦ c.val (i x) s - c.val s (j x)
  have hc : Continuous (fun _ : H ↦ s) := continuous_const
  have hb : IsLocallyConstant b :=
    (c.property.1.comp_continuous (hi.prodMk hc)).sub
      (c.property.1.comp_continuous (hc.prodMk hj))
  refine ⟨b,hb,?_⟩
  intro g h
  have e₁ : d₂ A c.val (i g) (i h) s = 0 := c.property.2 _ _ _
  have e₂ : d₂ A c.val (i g) s (j h) = 0 := c.property.2 _ _ _
  have e₃ : d₂ A c.val s (j g) (j h) = 0 := c.property.2 _ _ _
  calc
    _ = d₁ (A.comp i) b g h -
        (d₂ A c.val (i g) (i h) s - d₂ A c.val (i g) s (j h) +
          d₂ A c.val s (j g) (j h)) := by
      simp only [d₁,d₂,b,MonoidHom.comp_apply,map_sub,map_mul i,map_mul j,hs]
      abel
    _ = _ := by rw [e₁,e₂,e₃,sub_zero,add_zero,sub_zero]

theorem inner_map {N : Type u} [AddCommGroup N] (B : Action H N)
    (r t : M →+ N) (hi : Continuous i) (hj : Continuous j)
    (hs : ∀ g, i g * s = s * j g) (ht : ∀ x, r (A s x) = t x)
    (hr : ∀ g x, r (A (i g) x) = B g (r x))
    (x y : ZTwo B)
    (hx : ∀ g h, x.val g h = r (c.val (i g) (i h)))
    (hy : ∀ g h, y.val g h = t (c.val (j g) (j h))) :
    qTwo B x = qTwo B y := by
  obtain ⟨b,hb,hb'⟩ := inner c i j s hi hj hs
  apply (same_iff _ _).mpr
  refine ⟨fun g ↦ r (b g),hb.comp r,?_⟩
  funext g h
  change x.val g h - y.val g h = _
  rw [hx,hy,←ht,←map_sub,hb' g h]
  simp only [d₁,MonoidHom.comp_apply,map_sub,map_add,hr]

theorem inner_equal {N : Type u} [AddCommGroup N] (B : Action H N)
    (r t : M →+ N) (hi : Continuous i) (hj : Continuous j)
    (hs : ∀ g, i g * s = s * j g) (ht : ∀ x, r (A s x) = t x)
    (hr : ∀ g x, r (A (i g) x) = B g (r x))
    {u v : HTwo A →+ HTwo B}
    (hx : ∀ z : ZTwo A, ∃ a : ZTwo B, u (qTwo _ z) = qTwo _ a ∧
      ∀ g h, a.val g h = r (z.val (i g) (i h)))
    (hy : ∀ z : ZTwo A, ∃ b : ZTwo B, v (qTwo _ z) = qTwo _ b ∧
      ∀ g h, b.val g h = t (z.val (j g) (j h))) : u = v := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨z,rfl⟩ := onto (twoBoundaries A) (ZTwo A) x
  obtain ⟨a,ha,ha'⟩ := hx z
  obtain ⟨b,hb,hb'⟩ := hy z
  exact ha.trans ((inner_map z i j s B r t hi hj hs ht hr a b ha' hb').trans hb.symm)

end Homotopy

theorem explicit_push {K F T : Type u} [Field K] [Field F] [Group T] [TopologicalSpace T]
    (H : Subgroup (GK K)) (r : T →* GK F)
    (j : AlgebraicClosure K →+* AlgebraicClosure F) (e : T ≃ₜ* H)
    (hc : ∀ (g : T) x, actOn (r g) (j x) = j (actOn (H.subtype (e g)) x))
    (z : ZTwo (Global K)) :
    ∃ a : ZTwo (algebraic r),
      ((ScalarMap.extension (l:=H.subtype) (r:=r) (e:=e) j hc).comp
        (localize H)) (qTwo _ z) = qTwo _ a ∧
      ∀ g l : T, a.val g l = ScalarMap.push j (z.val (e g).val (e l).val) := by
  let f := ScalarMap.extension (l:=H.subtype) (r:=r) (e:=e) j hc
  have he := ScalarMap.formula (l:=H.subtype) (r:=r) (e:=e) j hc (rest H z)
  exact ⟨_,(congrArg f (localize_apply H z)).trans he,fun _ _ ↦ rfl⟩


open AlgebraicUnits AlgebraicUnits.Chart
variable {K : Type u} [Field K] [NumberField K]
    {v : Place K} {w w' : RootIdeal K}

section Finite

def restrictAt (h : Above w v) (C : AlgebraicUnits.Chart v w) :
    HTwo (Global K) →+ HTwo (algebraic (AtCompletion.identity v)) :=
  (ScalarMap.extension (l:=(decomp w).subtype) (r:=AtCompletion.identity v)
    (e:=C.onto h) C.i (C.compatibility h)).comp (localize (decomp w))


theorem chart_pair (C : AlgebraicUnits.Chart v w) (D : AlgebraicUnits.Chart v w') :
    ∃ s : GK K, (∀ g : Loc v, C.ρ g * s = s * D.ρ g) ∧
    (∀ x : Scalars K, ScalarMap.push C.i (Global K s x) = ScalarMap.push D.i x) := by
  obtain ⟨s,hs⟩ := Maximal.compare_embeddings C.i D.i
    (fun a ↦ (C.onK a).trans (D.onK a).symm)
  refine ⟨s,?_,fun x ↦ sc_injective (hs (valSc x))⟩
  intro g
  apply AlgEquiv.ext
  intro x
  apply C.i.injective
  change C.i (actOn (C.ρ g) (actOn s x)) = C.i (actOn s (actOn (D.ρ g) x))
  exact (C.ρ_apply _ _).symm.trans ((congrArg g (hs x)).trans
    ((D.ρ_apply g x).trans (hs _).symm))

theorem chart_equivariant (h : Above w v) (C : AlgebraicUnits.Chart v w)
    (g : Loc v) (x : Scalars K) : ScalarMap.push C.i (Global K (C.ρ g) x) =
    algebraic (AtCompletion.identity v) g (ScalarMap.push C.i x) :=
  ScalarMap.equivariant (l:=(decomp w).subtype) (r:=AtCompletion.identity v)
    (e:=C.onto h) C.i (C.compatibility h) g x

theorem restrictAt_explicit (h : Above w v) (C : AlgebraicUnits.Chart v w)
    (z : ZTwo (Global K)) :
    ∃ a : ZTwo (algebraic (AtCompletion.identity v)), restrictAt h C (qTwo _ z) = qTwo _ a ∧
      ∀ g l : Loc v, a.val g l = ScalarMap.push C.i (z.val (C.ρ g) (C.ρ l)) :=
  explicit_push (decomp w) (AtCompletion.identity v) C.i (C.onto h) (C.compatibility h) z

theorem finite_independent (h : Above w v) (C : AlgebraicUnits.Chart v w)
    (k : Above w' v) (D : AlgebraicUnits.Chart v w') : restrictAt h C = restrictAt k D :=
  (chart_pair C D).elim fun s hs ↦
    inner_equal (A:=Global K) C.ρ D.ρ s (algebraic (AtCompletion.identity v))
      (ScalarMap.push C.i) (ScalarMap.push D.i) C.cont D.cont hs.1 hs.2
      (chart_equivariant h C) (u:=restrictAt h C) (v:=restrictAt k D)
      (restrictAt_explicit h C) (restrictAt_explicit k D)

end Finite

section Real

variable {σ : K →+* ℂ} {c t : GK K}

omit [NumberField K] in
theorem real_conjugate (h : RealLift σ c) (k : RealLift σ t) :
    ∃ s : GK K, c * s = s * t := by
  obtain ⟨i,hi,hi'⟩ := h.lift
  obtain ⟨j,hj,hj'⟩ := k.lift
  let f := (ULift.ringEquiv : ULift.{u} ℂ ≃+* ℂ).symm.toRingHom
  obtain ⟨s,hs⟩ := Maximal.compare_embeddings (f.comp i) (f.comp j)
    (fun a ↦ congrArg f ((hi a).trans (hj a).symm))
  have he (x : AlgebraicClosure K) : i (actOn s x) = j x := f.injective (hs x)
  refine ⟨s,?_⟩
  apply AlgEquiv.ext
  intro x
  apply i.injective
  change i (actOn c (actOn s x)) = i (actOn s (actOn t x))
  change ∀ y, i (actOn c y) = _ at hi'
  change ∀ y, j (actOn t y) = _ at hj'
  rw [hi',he,he,hj']

omit [NumberField K] in
theorem zero_real (h : RealLift σ c) (k : RealLift σ t) (x : HTwo (Global K))
    (hk : localize k.subgroup x = 0) : localize h.subgroup x = 0 := by
  obtain ⟨s,hs⟩ := real_conjugate h k
  let β : h.subgroup →* GK K := {
    toFun g := s⁻¹ * g.val * s
    map_one' := by simp
    map_mul' := by intro g l; simp [mul_assoc] }
  have hm (g : h.subgroup) : h.subgroup.subtype g * s = s * β g := by
    change g.val * s = s * (s⁻¹ * g.val * s)
    simp [mul_assoc]
  have hb (g : h.subgroup) : β g ∈ k.subgroup := by
    rcases h.cases g with rfl|rfl
    · exact Or.inl (map_one β)
    change β h.generator = 1 ∨ β h.generator = t
    exact Or.inr (mul_left_cancel (((hm h.generator).symm).trans hs))
  let j := β.codRestrict k.subgroup hb
  haveI : DiscreteTopology h.subgroup := discrete_real h
  have hj : Continuous j := continuous_of_discreteTopology
  have ha (g : h.subgroup) (y : Scalars K) :
      algebraic h.subgroup.subtype g (Global K s y) =
      Global K s (algebraic k.subgroup.subtype (j g) y) := by
    change Global K (h.subgroup.subtype g) (Global K s y) =
      Global K s (Global K (β g) y)
    rw [←CompactSupport.act_mul,hm,CompactSupport.act_mul]
  obtain ⟨z,rfl⟩ := onto (twoBoundaries (Global K)) (ZTwo (Global K)) x
  rw [localize_apply] at hk ⊢
  obtain ⟨f,hf,he⟩ := (zero_iff _).mp hk
  obtain ⟨b,hb',hb''⟩ := inner z h.subgroup.subtype β s continuous_subtype_val
    continuous_of_discreteTopology hm
  apply (zero_iff _).mpr
  refine ⟨fun g ↦ b g + Global K s (f (j g)),hb'.add ((hf.comp_continuous hj).comp (Global K s)),?_⟩
  funext g l
  have hz : z.val (β g) (β l) = d₁ (algebraic k.subgroup.subtype) f (j g) (j l) :=
    congrFun (congrFun he (j g)) (j l)
  change z.val (h.subgroup.subtype g) (h.subgroup.subtype l) = _
  rw [sub_eq_iff_eq_add.mp (hb'' g l),hz]
  simp only [d₁,map_add,map_sub,map_mul j,ha]
  change b g + algebraic h.subgroup.subtype g (b l) - b (g*l) + _ = _
  abel

theorem real_independent (h : RealLift σ c) (k : RealLift σ t) (x : HTwo (Global K)) :
    AtReal.brauer h (localize h.subgroup x) = AtReal.brauer k (localize k.subgroup x) := by
  change (if localize h.subgroup x = 0 then 0 else AtReal.midpoint) =
    (if localize k.subgroup x = 0 then 0 else AtReal.midpoint)
  have he : localize h.subgroup x = 0 ↔ localize k.subgroup x = 0 :=
    ⟨zero_real k h x,zero_real h k x⟩
  exact if_congr he rfl rfl

end Real

/-- One extension of the given embedding into an algebraic closure of
the completion. No decomposition group is part of this datum. -/
structure CompletionEmbedding (v : Place K) where
  i : AlgebraicClosure K →+* Ω v
  extendsK : ∀ x, i (algebraMap K (AlgebraicClosure K) x) = ground v x

def CompletionEmbedding.chart (a : CompletionEmbedding v) : AlgebraicUnits.Chart v (AlgebraicUnits.prime a.i) :=
  ⟨a.i,a.extendsK,fun _ ↦ Iff.rfl⟩

def CompletionEmbedding.restriction (a : CompletionEmbedding v) :
    HTwo (Global K) →+ HTwo (algebraic (AtCompletion.identity v)) :=
  restrictAt (AlgebraicUnits.above a.i a.extendsK) a.chart

variable (I : ∀ v : Place K, RelativeInvariant v)
    (a : ∀ v : Place K, CompletionEmbedding v)
    {r : InfinitePlace K → GK K} (hr : ∀ v : InfinitePlace K, RealLift v.embedding (r v))

def classValues (x : HTwo (Global K)) :
    Place K ⊕ InfinitePlace K → CompactSupport.Circle
  | .inl v => (I v).iso ((a v).restriction x)
  | .inr v => AtReal.brauer (hr v) (localize (hr v).subgroup x)

/-- Brauer reciprocity obtained for a single embedding at each place. -/
def InvariantSum : Prop :=
  (∀ v : InfinitePlace K, v.IsReal) →
  ∃ a : ∀ v : Place K, CompletionEmbedding v, ∃ r : InfinitePlace K → GK K,
    ∃ hr : ∀ v : InfinitePlace K, RealLift v.embedding (r v), ∀ x : HTwo (Global K),
      ∑ᶠ i, classValues I a hr x i = 0

theorem unique_value (x : HTwo (Global K))
    {i : Place K ⊕ InfinitePlace K} {u : CompactSupport.Circle}
    (h : Value (fun v ↦ (I v).absolute) x i u) : classValues I a hr x i = u := by
  cases h with
  | @finite v w h C =>
    exact congrArg (I v).iso (DFunLike.congr_fun
      (finite_independent (AlgebraicUnits.above (a v).i (a v).extendsK) (a v).chart h C) x)
  | @real v g h => exact real_independent (hr v) h x

theorem InvariantSum.reciprocity (h : InvariantSum I) :
    Reciprocity (fun v ↦ (I v).absolute) := by
  intro hR x t ht _
  obtain ⟨a,r,hr,h⟩ := h hR
  have he : classValues I a hr x = t := funext fun i ↦ unique_value I a hr x (ht i)
  rw [←he]
  exact h x

end Residue
end BUFM.PositiveBG.Journal
end





