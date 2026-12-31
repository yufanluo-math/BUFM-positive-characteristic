import CoreBatch16196


-- JrRecBrauerKummer
section


/-! A Brauer class killed by m has a continuous m-torsion cocycle. -/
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
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 440000
namespace Residue
variable {G M N : Type u} [Group G] [TopologicalSpace G] [AddCommGroup M] [AddCommGroup N]
    {A : Action G M} {B : Action G N} {p b : ℕ} [Fact p.Prime]

variable {K : Type u} [Field K] {l : G →* GK K}

theorem mixed {f : G → M} (hf : IsLocallyConstant f)
    (ha : ∀ x, IsLocallyConstant (fun g ↦ A g x)) :
    IsLocallyConstant (fun z : G × G ↦ A z.1 (f z.2)) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro z
  have hd := (IsLocallyConstant.iff_eventually_eq _).mp (hf.comp_continuous
    (continuous_snd (X:=G) (Y:=G))) z
  have hb := (IsLocallyConstant.iff_eventually_eq _).mp ((ha (f z.2)).comp_continuous
    (continuous_fst (X:=G) (Y:=G))) z
  exact (hd.and hb).mono (fun y h ↦ (congrArg (A y.1) h.1).trans h.2)

variable [IsTopologicalGroup G]

theorem orbit_one (hl : Continuous l) {f : G → Scalars K} (hf : IsLocallyConstant f) :
    LC₂ (d₁ (algebraic l) f) := by
  have ha (x : Scalars K) : IsLocallyConstant (fun g ↦ algebraic l g x) :=
    sc_lc ((radical_lc (valSc x)).comp_continuous hl)
  exact ((hf.comp_continuous continuous_fst).add (mixed hf ha)).sub
    (hf.comp_continuous (continuous_fst.mul continuous_snd))

theorem kummer (hl : Continuous l) {m : ℕ} (hm : 0 < m)
    (x : HTwo (algebraic l)) (hx : m • x = 0) :
    ∃ c : ZTwo (algebraic l), qTwo _ c = x ∧ ∀ g k, m • c.val g k = 0 := by
  obtain ⟨z,rfl⟩ := onto _ _ x
  rw [← map_nsmul] at hx
  obtain ⟨f,hf,he⟩ := (zero_iff _).mp hx
  choose root hr using fun y : Scalars K ↦ divide_scalars y hm
  let u := root ∘ f
  let b : ZTwo (algebraic l) := ⟨d₁ _ u, orbit_one hl (hf.comp root),d₂_d₁ _ _⟩
  have hb : qTwo _ b = 0 := (zero_iff _).mpr ⟨u,hf.comp root,rfl⟩
  refine ⟨z-b,by rw [map_sub,hb,sub_zero],?_⟩
  intro g k
  change m • (z.val g k - d₁ _ u g k) = 0
  have hz : m • z.val g k = d₁ _ f g k := congrFun (congrFun he g) k
  rw [nsmul_sub,hz,d₁,d₁,nsmul_sub,nsmul_add,← map_nsmul]
  simp only [u,Function.comp_apply,hr,sub_self]

theorem small_class (i : HTwo (algebraic l) ≃+ CompactSupport.Circle)
    (hl : Continuous l) {m : ℕ} (hm : 1 < m) :
    ∃ c : ZTwo (algebraic l), i (qTwo _ c) ≠ 0 ∧ ∀ g k, m • c.val g k = 0 := by
  haveI : Fact (1 < m) := ⟨hm⟩
  haveI : NeZero m := ⟨by omega⟩
  let x := i.symm (fraction m 1)
  have hx : m • x = 0 := by
    unfold x
    rw [← map_nsmul,← map_nsmul,nsmul_one,ZMod.natCast_self,map_zero,map_zero]
  obtain ⟨c,hc,he⟩ := kummer hl (by omega) x hx
  refine ⟨c,?_,he⟩
  rw [hc,show x = i.symm _ from rfl,i.apply_symm_apply]
  exact fun e ↦ one_ne_zero (fraction_injective m (e.trans (map_zero _).symm))

end Residue
end BUFM.PositiveBG.Journal
end




end


-- JrRecBrauerDetection
section


/-! Local detection by the image of each nonzero character, without a duality hypothesis. -/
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
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 440000
namespace Residue
variable {G M N : Type u} [Group G] [TopologicalSpace G] [AddCommGroup M] [AddCommGroup N]
    {A : Action G M} {B : Action G N} {p b : ℕ} [Fact p.Prime]

variable {K : Type u} [Field K] {l : G →* GK K}

theorem powers (x : Scalars K) (n : ℕ) : valSc (n • x) = (valSc x)^n := by
  rw [valSc,toMul_nsmul,Units.val_pow_eq_pow_val]; rfl

omit [Group G] [TopologicalSpace G] in
theorem inside_range [Finite M] (j : M →+ Scalars K) (hn : j ≠ 0) :
    ∃ n : ℕ, 1 < n ∧ ∀ x : Scalars K, n • x = 0 → x ∈ j.range := by
  obtain ⟨a,ha⟩ : ∃ a, j a ≠ 0 := by
    by_contra! h
    exact hn (AddMonoidHom.ext h)
  let t := valSc (j a)
  let m := orderOf t
  have hr : t ^ addOrderOf a = 1 := by
    change (valSc (j a))^_ = _
    rw [← powers,← map_nsmul,addOrderOf_nsmul_eq_zero,map_zero]; rfl
  have hm : 0 < m :=
    Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one hr) (addOrderOf_pos a)
  haveI : NeZero m := ⟨hm.ne'⟩
  refine ⟨m,?_,?_⟩
  · by_contra! h
    have he : m = 1 := by omega
    have hh : t^m = 1 := pow_orderOf_eq_one _
    rw [he,pow_one] at hh
    exact ha (sc_injective hh)
  intro x hx
  have ht : IsPrimitiveRoot t m := IsPrimitiveRoot.orderOf _
  have hx' : (valSc x)^m = 1 := by rw [←powers,hx]; rfl
  obtain ⟨i,_,hi⟩ := ht.eq_pow_of_pow_eq_one hx'
  exact ⟨i • a, sc_injective (by rw [map_nsmul,powers]; exact hi)⟩

variable [IsTopologicalGroup G]

theorem local_detection [Finite M]
    (i : HTwo (algebraic l) ≃+ CompactSupport.Circle) (hl : Continuous l)
    (hA : IsLocallyConstant A) (j : M →+ Scalars K) (hn : j ≠ 0)
    (hj : ∀ g x, j (A g x) = algebraic l g (j x))
    (h : Poitou.NoThree (subaction j hj)) :
    ∃ (z : ZTwo A) (c : ZTwo (algebraic l)),
      i (qTwo _ c) ≠ 0 ∧ ∀ g k, j (z.val g k) = c.val g k := by
  obtain ⟨m,hm,he⟩ := inside_range j hn
  obtain ⟨c,hc,hc'⟩ := small_class i hl hm
  obtain ⟨z,hz⟩ := obstruction j hj hA h c (fun g k ↦ he _ (hc' g k))
  exact ⟨z,c,hc,hz⟩

end Residue
end BUFM.PositiveBG.Journal
end




end


-- JrRecBrauerChart
section


/-! Transport local detection through the specified embedding of algebraic closures. -/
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
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 440000
namespace Residue
variable {G M N : Type u} [Group G] [TopologicalSpace G] [AddCommGroup M] [AddCommGroup N]
    {A : Action G M} {B : Action G N} {p b : ℕ} [Fact p.Prime]
open AlgebraicUnits AlgebraicUnits.Chart
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {I : ∀ v : Place K, Poitou.LocalInvariant v} {R : Infinity K}

def finiteInvariant (I : ∀ v : Place K, Poitou.LocalInvariant v)
    (h : Above w v) (C : AlgebraicUnits.Chart v w) : Invariant (decomp w).subtype :=
  (I v).iso.toAddMonoidHom.comp
    (ScalarMap.extension (l:=(decomp w).subtype) (r:=AtCompletion.identity v)
      (e:=C.onto h) C.i (C.compatibility h))

omit [Fact p.Prime] in
theorem at_finite (I : ∀ v : Place K, Poitou.LocalInvariant v)
    (H : Poitou.LocalDimension K p) (hb : 0 < b) (h : Above w v)
    (C : AlgebraicUnits.Chart v w)
    [Finite M] (hm : ∀ x : M, p^b • x = 0)
    (L : Action (decomp w) M) (hL : IsLocallyConstant L)
    (j : M →+ Scalars K) (hn : j ≠ 0)
    (hj : ∀ g x, j (L g x) = algebraic (decomp w).subtype g (j x)) :
    ∃ z : ZTwo L, ∀ c : ZTwo (algebraic (decomp w).subtype),
      (∀ g k, c.val g k = j (z.val g k)) → finiteInvariant I h C (qTwo _ c) ≠ 0 := by
  let e := C.onto h
  let A := L.comp e.toMonoidHom
  let y := (ScalarMap.push C.i).comp j
  have hA : IsLocallyConstant A := hL.comp_continuous e.continuous
  have hy : y ≠ 0 := by
    intro he
    apply hn
    apply AddMonoidHom.ext
    intro x
    apply ScalarMap.injective C.i
    rw [AddMonoidHom.zero_apply,map_zero]
    exact DFunLike.congr_fun he x
  have heq (g : Loc v) (x : M) :
      y (A g x) = algebraic (AtCompletion.identity v) g (y x) := by
    change ScalarMap.push C.i (j (L (e g) x)) = _
    rw [hj]
    exact ScalarMap.equivariant (l:=(decomp w).subtype) (r:=AtCompletion.identity v)
      (e:=e) C.i (C.compatibility h) g _
  have he := H v b hb _ (subaction y heq) (sub_lc y heq hA)
    (fun x ↦ Subtype.ext (show p^b • x.val = 0 from hm _))
  obtain ⟨u,c,hc,hu⟩ := local_detection (I v).iso continuous_id hA y hy heq he
  have tr (g : decomp w) (x : M) : AddMonoidHom.id M (A (e.symm g) x) =
      L g (AddMonoidHom.id M x) := by
    change L (e (e.symm g)) x = _
    rw [e.apply_symm_apply]; rfl
  refine ⟨Descent.onCycles (e:=e.symm) tr u,?_⟩
  intro a ha
  rw [finiteInvariant,AddMonoidHom.comp_apply,ScalarMap.formula]
  refine ((congrArg (fun z : ZTwo (algebraic (AtCompletion.identity v)) ↦
    (I v).iso (qTwo _ z)) ?_)).trans_ne hc
  apply Subtype.ext
  funext g k
  change ScalarMap.push C.i (a.val (e g) (e k)) = c.val g k
  rw [ha]
  change y (u.val (e.symm (e g)) (e.symm (e k))) = c.val g k
  rw [e.symm_apply_apply,e.symm_apply_apply,hu]

end Residue
end BUFM.PositiveBG.Journal
end



end


-- JrRecBrauerOrders
section


/-! Counting the range using a separating pairing and a finite ambient group. -/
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
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 440000
namespace Residue
theorem onto_of_detects {X Y : Type u} [AddCommGroup X] [AddCommGroup Y] [Finite Y]
    (f : X →+ (Y →+ CompactSupport.Circle))
    (h : ∀ y : Y, y ≠ 0 → ∃ x, f x y ≠ 0) :
    Function.Surjective f := by
  haveI : Finite (Y →+ CompactSupport.Circle) :=
    Nat.finite_of_card_ne_zero ((dual_order Y).trans_ne Nat.card_pos.ne')
  haveI : Finite (f.range →+ CompactSupport.Circle) :=
    Nat.finite_of_card_ne_zero ((dual_order f.range).trans_ne Nat.card_pos.ne')
  let r : Y → (f.range →+ CompactSupport.Circle) := fun y ↦ (Segment.evaluate y).comp f.range.subtype
  have hr : Function.Injective r := by
    intro x y e
    by_contra hxy
    obtain ⟨a,ha⟩ := h (x-y) (sub_ne_zero.mpr hxy)
    apply ha
    rw [map_sub,sub_eq_zero]
    exact DFunLike.congr_fun e (f.rangeRestrict a)
  have hl : Nat.card (Y →+ CompactSupport.Circle) ≤ Nat.card f.range := by
    have h := Nat.card_le_card_of_injective r hr
    rw [dual_order] at h ⊢
    exact h
  have hc := Nat.card_le_card_of_injective f.range.subtype Subtype.val_injective
  have hi := (Nat.bijective_iff_injective_and_card f.range.subtype).mpr
    ⟨Subtype.val_injective,le_antisymm hc hl⟩
  intro x
  obtain ⟨a,rfl⟩ := hi.2 x
  exact a.property

theorem ker_eq_of_detects {X Y H : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup H]
    [Finite Y] (f : X →+ H) (t : X →+ Y)
    (hl : f.ker ≤ t.ker) (hs : Function.Surjective t) (e : H ≃+ Y) :
    f.ker = t.ker := by
  haveI : Finite H := Finite.of_injective e e.injective
  have hk : f.rangeRestrict.ker ≤ t.ker := by
    intro a ha
    exact hl (show a ∈ f.ker from congrArg Subtype.val
      (show f.rangeRestrict a = 0 from ha))
  let a := AddMonoidHom.liftOfSurjective f.rangeRestrict f.rangeRestrict_surjective ⟨t,hk⟩
  have he (x) : a (f.rangeRestrict x) = t x := by simp [a]
  have ha : Function.Surjective a := by
    intro y
    obtain ⟨x,rfl⟩ := hs y
    exact ⟨_,he x⟩
  have hh := Nat.card_le_card_of_injective (e ∘ f.range.subtype)
    (e.injective.comp Subtype.val_injective)
  have hi := (Nat.bijective_iff_surjective_and_card a).mpr
    ⟨ha,le_antisymm hh (Nat.card_le_card_of_surjective a ha)⟩
  refine le_antisymm hl ?_
  intro x hx
  have hx' : f.rangeRestrict x = 0 := hi.1 (by rw [he,map_zero]; exact hx)
  exact congrArg Subtype.val hx'

end Residue
end BUFM.PositiveBG.Journal
end




end


-- JrRecBrauerSurj
section


/-! A single finite completion detects all global invariant characters. -/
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
set_option maxHeartbeats 860000
set_option synthInstance.maxHeartbeats 440000
namespace Residue
variable {G M N : Type u} [Group G] [TopologicalSpace G] [AddCommGroup M] [AddCommGroup N]
    {A : Action G M} {B : Action G N} {p b : ℕ} [Fact p.Prime]
open AlgebraicUnits AlgebraicUnits.Chart
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {I : ∀ v : Place K, Poitou.LocalInvariant v} {R : Infinity K}

variable {U : Type u} [Fintype U] {d : U → Subgroup (GK K)}
  {φ : ∀ i, Invariant (d i).subtype} {π : GK K →* G} {D : Action G (Mu K p b)}
  (hπ : Continuous π) (hD : NormSymbol.Compatible (D.comp π) (MonoidHom.id (GK K)))

omit [Fact p.Prime] in
theorem at_index (H : Poitou.LocalDimension K p) (hb : 0 < b)
    {W : Subgroup (GK K)} {t : Invariant W.subtype}
    (h : Poitou.At I R (.inl v) W t)
    [Finite M] (hm : ∀ x : M, p^b • x = 0)
    (L : Action W M) (hL : IsLocallyConstant L)
    (j : M →+ Scalars K) (hn : j ≠ 0)
    (hj : ∀ g x, j (L g x) = algebraic W.subtype g (j x)) :
    ∃ z : ZTwo L, ∀ c : ZTwo (algebraic W.subtype),
      (∀ g k, c.val g k = j (z.val g k)) → t (qTwo _ c) ≠ 0 := by
  cases h with
  | finite _ _ hw C => exact at_finite I H hb hw C hm L hL j hn hj

omit [Fact p.Prime] in
theorem surjective (H : Poitou.LocalDimension K p) (hb : 0 < b) (i : U)
    (hi : Poitou.At I R (.inl v) (d i) (φ i))
    [Finite M] [Finite (Mu K p b)] (ha : IsLocallyConstant A)
    (hm : ∀ x : M, p^b • x = 0) :
    let Ω := collection d hπ
    let t := localSum (S:=Ω) (i:=fun i ↦ (d i).subtype) (T:=D) (Poitou.Ces.at_prime hD d hπ) φ
    Function.Surjective (FinalArrow.pairing t A) := by
  intro Ω t
  haveI : Finite (M →+ Mu K p b) := Finite.of_injective
    (fun f : M →+ Mu K p b ↦ (f : M → Mu K p b)) DFunLike.coe_injective
  apply onto_of_detects
  intro y hy
  let j := (Mu K p b).subtype.comp y.val
  have hn : j ≠ 0 := by
    intro he
    exact hy (Subtype.ext (AddMonoidHom.ext fun x ↦ Subtype.ext (DFunLike.congr_fun he x)))
  have hL : IsLocallyConstant (A.comp (Ω.i i)) := ha.comp_continuous (Ω.cont i)
  have hj (g : d i) (x : M) : j (A.comp (Ω.i i) g x) = algebraic (d i).subtype g (j x) := by
    change (y.val (A (Ω.i i g) x)).val = _
    rw [inv_equivariant]
    exact (Poitou.Ces.at_prime hD d hπ i).acts g (y.val x)
  obtain ⟨z,hz⟩ := at_index H hb hi hm (A.comp (Ω.i i)) hL j hn hj
  let x : LTwo A Ω := Pi.single i (qTwo _ z)
  refine ⟨x,?_⟩
  rw [FinalArrow.pairing_apply]
  change ∑ k, φ k (brauer (Poitou.Ces.at_prime hD d hπ k)
    (FinalArrow.onClasses y Ω k (x k))) ≠ 0
  rw [Finset.sum_eq_single i]
  · rw [show x i = qTwo _ z from Pi.single_eq_same _ _]
    let b' := brauer (Poitou.Ces.at_prime hD d hπ i)
    have e₁ := congrArg b' (FinalArrow.onClasses_mk (Ω:=Ω) y i z)
    have e₂ := brauer_value (Poitou.Ces.at_prime hD d hπ i) (FinalArrow.onCycles y Ω i z)
    exact (congrArg (φ i) (e₁.trans e₂)).trans_ne (hz _ (fun _ _ ↦ rfl))
  · intro k _ hk
    rw [show x k = 0 from Pi.single_eq_of_ne hk _,map_zero,map_zero,map_zero]
  · simp

end Residue
end BUFM.PositiveBG.Journal
end




end


-- JrRecBrauerFinite
section


/-! Finite quotients controlling locally constant inertially trivial functions. -/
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
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 440000
namespace Residue
variable {G M N : Type u} [Group G] [TopologicalSpace G] [AddCommGroup M] [AddCommGroup N]
    {A : Action G M} {B : Action G N} {p b : ℕ} [Fact p.Prime]
open AtCoefficient.Demushkin.Primary
variable {I : Subgroup G} {z : G} {X : Type u} {f : G → X}

omit [Group G] in
theorem rows {Y : Type u} [TopologicalSpace Y] [CompactSpace Y]
    {F : G × Y → X} (h : IsLocallyConstant F) :
    IsLocallyConstant (fun g y ↦ F (g,y)) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro g
  let n : Set (G × Y) := {a | F a = F (g,a.2)}
  have hn : IsOpen n := by
    let d := fun t : X × X ↦ t.1 = t.2
    have hd := (h.prodMk (h.comp_continuous ((continuous_const (y:=g)).prodMk continuous_snd))).comp d
    have e : n = {a | d (F a,F (g,a.2)) = True} := by ext; simp [n,d]
    rw [e]
    exact hd.isOpen_fiber True
  have hs : ({g} : Set G) ×ˢ (Set.univ : Set Y) ⊆ n := by
    rintro ⟨x,y⟩ ⟨hx,_⟩
    change x = g at hx
    rw [hx]; rfl
  obtain ⟨U,V,ho,_,hu,hv,hn⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ hn hs
  exact ⟨U,ho,hu rfl,fun x hx ↦ funext fun y ↦ hn ⟨hx,hv (Set.mem_univ y)⟩⟩

def respects (I : Subgroup G) (f : G → X) : Prop :=
  ∀ i ∈ I, ∀ a b, f (a*i*b) = f (a*b)

def core (f : G → X) : Subgroup G where
  carrier := {i | ∀ a b, f (a*i*b) = f (a*b)}
  one_mem' := by intro a b; rw [mul_one]
  mul_mem' := by
    intro i j hi hj a b
    change ∀ a b, f (a*j*b) = f (a*b) at hj
    rw [← mul_assoc,hj]
    exact hi a b
  inv_mem' := by
    intro i hi a b
    simpa only [inv_mul_cancel_right] using (hi (a*i⁻¹) b).symm

instance (f : G → X) : (core f).Normal where
  conj_mem i hi x := by
    intro a b
    simpa only [mul_assoc, mul_inv_cancel_left] using hi (a*x) (x⁻¹*b)

variable [IsTopologicalGroup G] [CompactSpace G]

theorem control (hf : IsLocallyConstant f) :
    IsLocallyConstant (QuotientGroup.mk' (core f)) := by
  have ht : IsLocallyConstant (fun p : G × G × G ↦ f (p.2.1*p.1*p.2.2)) :=
    hf.comp_continuous ((continuous_snd.fst.mul continuous_fst).mul continuous_snd.snd)
  apply lc_of_factor (rows ht)
  intro g k e
  apply QuotientGroup.eq.mpr
  intro a b
  simpa only [inv_mul_cancel_left,mul_assoc] using
    (congrFun e (a*g⁻¹,b)).symm

theorem control_finite (hf : IsLocallyConstant f) : Finite (G ⧸ core f) :=
  Set.finite_univ_iff.mp ((QuotientGroup.mk'_surjective (core f)).range_eq ▸
    (control hf).range_finite)

theorem values (hf : IsLocallyConstant f) (hi : respects I f) (h : UnramifiedMaps I z)
    (g : G) : ∃ n : ℕ, f (z^n) = f g := by
  let q := QuotientGroup.mk' (core f)
  haveI := control_finite hf
  have he : I ≤ q.ker := fun x hx ↦ (QuotientGroup.eq_one_iff x).mpr (hi x hx)
  obtain ⟨n,hn⟩ := Submonoid.mem_powers_iff _ _ |>.mp
    ((isOfFinOrder_of_finite (q z)).mem_powers_iff_mem_zpowers.mpr (h.power q (control hf) he g))
  have ht : (z^n)⁻¹ * g ∈ core f := QuotientGroup.eq.mp
    (show q (z^n) = q g by rw [map_pow,hn])
  exact ⟨n,by simpa only [mul_inv_cancel_left,mul_one] using (ht (z^n) 1).symm⟩

end Residue
end BUFM.PositiveBG.Journal
end




end


-- JrRecBrauerPeriodic
section


/-! Integrating a bounded periodic function on a larger finite cyclic group. -/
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
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 440000
namespace Residue
variable {G M N : Type u} [Group G] [TopologicalSpace G] [AddCommGroup M] [AddCommGroup N]
    {A : Action G M} {B : Action G N} {p b : ℕ} [Fact p.Prime]

def integrate (f : ℕ → M) : ℕ → M
  | 0 => f 0
  | n+1 => integrate f n - f n

variable {m r : ℕ} {F : ℕ → M}

theorem shift_sum (h : Function.Periodic F m) (n : ℕ) :
    integrate F (m+n) = integrate F n + (integrate F m - F 0) := by
  induction n with
  | zero => rw [Nat.add_zero,integrate]; abel
  | succ n ih =>
    rw [←Nat.add_assoc,integrate,integrate,ih,Nat.add_comm m n,h n]; abel

theorem turns (h : Function.Periodic F m) (a n : ℕ) :
    integrate F (m*a+n) = integrate F n + a • (integrate F m - F 0) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.mul_succ,Nat.add_comm (m*a),Nat.add_assoc,shift_sum h,ih,add_smul,one_smul,add_assoc]

theorem at_remainder (h : Function.Periodic F m) (hr : ∀ x : M, r • x = 0) (n : ℕ) :
    integrate F (n%(m*r)) = integrate F n := by
  have he := turns h (r*(n/(m*r))) (n%(m*r))
  rw [←Nat.mul_assoc,Nat.add_comm, Nat.mod_add_div, mul_smul, hr, add_zero] at he
  exact he.symm

theorem digits {H : Type u} [Group H] [TopologicalSpace H]
    {I : Subgroup H} {z : H} (U : AtCoefficient.Demushkin.Primary.UnramifiedMaps I z)
    (m : ℕ) (hm : 0 < m) :
    ∃ f : H → ZMod m, IsLocallyConstant f ∧ (∀ i ∈ I, ∀ a b, f (a*i*b) = f (a*b)) ∧ ∀ n : ℕ, f (z^n) = n := by
  letI : NeZero m := ⟨hm.ne'⟩
  let a : Multiplicative (ULift.{u} (ZMod m)) := .ofAdd (.up 1)
  obtain ⟨f,⟨hf,hi,he⟩,_⟩ := U _ a
  refine ⟨fun x ↦ (f x).toAdd.down,hf.comp (fun y ↦ y.toAdd.down),?_,?_⟩
  · intro x hx g k
    have h : f (g*x*k) = f (g*k) := by
      rw [map_mul,map_mul,MonoidHom.mem_ker.mp (hi hx),mul_one,map_mul]
    dsimp only
    rw [h]
  · intro n
    dsimp only
    induction n with
    | zero => rw [pow_zero,map_one,Nat.cast_zero]; rfl
    | succ n ih =>
      rw [pow_succ,map_mul,he,Nat.cast_succ]
      change (f (z^n)).toAdd.down + 1 = _
      rw [ih]

end Residue
end BUFM.PositiveBG.Journal
end




end


-- JrRecBrauerPrimitive
section


/-! A continuous primitive in the Frobenius direction of an unramified quotient. -/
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
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 440000
namespace Residue
variable {G M N : Type u} [Group G] [TopologicalSpace G] [AddCommGroup M] [AddCommGroup N]
    {A : Action G M} {B : Action G N} {p b : ℕ} [Fact p.Prime]
open AtCoefficient.Demushkin.Primary
variable {I : Subgroup G} {z : G} {X : Type u} {f : G → X}

variable [IsTopologicalGroup G] [CompactSpace G]

theorem primitive {r : ℕ} (hr : 0 < r) (hM : ∀ x : M, r • x = 0)
    (U : UnramifiedMaps I z) (f : G → M) (hf : IsLocallyConstant f) (hi : respects I f) :
    ∃ b : G → M, IsLocallyConstant b ∧ respects I b ∧ b z = 0 ∧
      ∀ g, b (g*z) = b g - f g := by
  let F := fun n : ℕ ↦ f (z^n)
  let q := QuotientGroup.mk' (core f)
  let m := orderOf (q z)
  haveI := control_finite hf
  have hm : 0 < m := orderOf_pos _
  have ht : z^m ∈ core f := (QuotientGroup.eq_one_iff _).mp
    ((map_pow q z m).trans (pow_orderOf_eq_one _))
  have hF : Function.Periodic F m := by
    intro n
    unfold F
    rw [pow_add]
    simpa only [mul_one] using ht (z^n) 1
  haveI : NeZero (m*r) := ⟨(Nat.mul_pos hm hr).ne'⟩
  obtain ⟨c,hc,ci,hc'⟩ := digits U _ (Nat.mul_pos hm hr)
  let b := fun g ↦ integrate F (c g).val
  have hb : IsLocallyConstant b := hc.comp (fun y ↦ integrate F y.val)
  have bi : respects I b := by
    intro i hi a k
    unfold b
    rw [ci i hi]
  have he (n : ℕ) : b (z^n) = integrate F n := by
    unfold b
    rw [hc',ZMod.val_natCast,at_remainder hF hM]
  refine ⟨b,hb,bi,?_,?_⟩
  · simpa only [pow_one,integrate,sub_self] using he 1
  intro g
  let T := fun x ↦ b (x*z) - b x + f x
  have hT : IsLocallyConstant T :=
    ((hb.comp_continuous (continuous_id.mul continuous_const)).sub hb).add hf
  have ti : respects I T := by
    intro i ht a k
    unfold T
    rw [mul_assoc (a*i),bi i ht,bi i ht,hi i ht,mul_assoc a]
  obtain ⟨n,hn⟩ := values hT ti U g
  have hz : T (z^n) = 0 := by
    unfold T
    rw [←pow_succ,he,he,integrate]
    unfold F
    abel
  have hg := hn.symm.trans hz
  unfold T at hg
  apply sub_eq_zero.mp
  rw [←hg]
  abel

end Residue
end BUFM.PositiveBG.Journal
end



end


-- JrRecBrauerVanish
section


/-! Continuous second cohomology vanishes on unramified cochains. No choice of normalization is required. -/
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
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 440000
namespace Residue
variable {G M N : Type u} [Group G] [TopologicalSpace G] [AddCommGroup M] [AddCommGroup N]
    {A : Action G M} {B : Action G N} {p b : ℕ} [Fact p.Prime]
open AtCoefficient.Demushkin.Primary
variable {I : Subgroup G} {z : G} {X : Type u} {f : G → X}

variable [IsTopologicalGroup G] [CompactSpace G]

theorem unramified_zero {r : ℕ} (hr : 0 < r) (hM : ∀ x : M, r • x = 0)
    (U : UnramifiedMaps I z) (c : ZTwo A)
    (h₁ : ∀ h, respects I (fun g ↦ c.val g h))
    (h₂ : ∀ g, respects I (c.val g)) : qTwo A c = 0 := by
  have hf : IsLocallyConstant (fun g ↦ c.val g z) :=
    c.property.1.comp_continuous (continuous_id.prodMk continuous_const)
  obtain ⟨b,hb,bi,bz,be⟩ := primitive hr hM U _ hf (h₁ z)
  let T := c.val - d₁ A b
  have hz (g : G) : T g z = 0 := by
    change c.val g z - (b g + A g (b z) - b (g*z)) = 0
    rw [bz,map_zero,be]
    abel
  have hd (g k l : G) : d₂ A T g k l = 0 := by
    have he : d₂ A T g k l = d₂ A c.val g k l - d₂ A (d₁ A b) g k l := by
      simp only [d₂,T,Pi.sub_apply,map_sub]; abel
    rw [he,c.property.2 g k l,d₂_d₁,sub_zero]
  have ht (g k : G) : T g (k*z) = T g k := by
    have hg := hd g k z
    rw [d₂,hz,hz,map_zero,sub_zero,zero_add,sub_eq_zero] at hg
    exact hg
  have hn (g : G) (n : ℕ) : T g (z^n) = 0 := by
    induction n with
    | zero => rw [pow_zero,← ht g 1,one_mul,hz]
    | succ n ih => rw [pow_succ,ht,ih]
  apply (zero_iff c).mpr
  refine ⟨b,hb,?_⟩
  funext g k
  have hl : IsLocallyConstant (T g) :=
    (c.property.1.comp_continuous (continuous_const.prodMk continuous_id)).sub
      (((IsLocallyConstant.const (b g)).add (hb.comp (A g))).sub
        (hb.comp_continuous (continuous_const.mul continuous_id)))
  have hi : respects I (T g) := by
    intro i hi a s
    change c.val g (a*i*s) - (b g + A g (b (a*i*s)) - b (g*(a*i*s))) =
      c.val g (a*s) - (b g + A g (b (a*s)) - b (g*(a*s)))
    rw [h₂ g i hi,bi i hi,← mul_assoc g (a*i),← mul_assoc g a,bi i hi,mul_assoc]
  obtain ⟨n,e⟩ := values hl hi U k
  exact sub_eq_zero.mp (e.symm.trans (hn g n))

end Residue
end BUFM.PositiveBG.Journal
end



end


-- JrRecBrauerAtPrime
section


/-! The local unramified generator and vanishing outside the support. -/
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
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 440000
namespace Residue
variable {G M N : Type u} [Group G] [TopologicalSpace G] [AddCommGroup M] [AddCommGroup N]
    {A : Action G M} {B : Action G N} {p b : ℕ} [Fact p.Prime]
open AlgebraicUnits AlgebraicUnits.Chart
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {I : ∀ v : Place K, Poitou.LocalInvariant v} {R : Infinity K}

open AtCoefficient.Demushkin.Primary

theorem generator (h : Above w v) : ∃ z : decomp w, UnramifiedMaps (I₀ w) z := by
  obtain ⟨a,ha⟩ := IntegralLevels.frobenius v w h
  obtain ⟨r,hr,hv⟩ : ∃ r : ℕ, r.Prime ∧ Primes.below v ≠ r := by
    by_cases h : Primes.below v = 2
    · exact ⟨3,Nat.prime_three,by rw [h]; decide⟩
    exact ⟨2,Nat.prime_two,h⟩
  obtain ⟨y,⟨U⟩⟩ :=
    (Published.deriveTame.localTame.quotients K r hr).presentation ⟨v,w,a,ha⟩ hv
  exact ⟨_,AtCoefficient.Demushkin.Primary.unramified U⟩

variable {S : Set (Place K)} {π : GK K →* G}

def inflation {T : Type u} [Group T] [TopologicalSpace T]
    (f : T →* G) (hf : Continuous f) (z : ZTwo A) :
    ZTwo (A.comp f) := by
  refine ⟨fun g h ↦ z.val (f g) (f h),
    z.property.1.comp_continuous ((hf.comp continuous_fst).prodMk (hf.comp continuous_snd)),?_⟩
  intro g h k
  simpa only [d₂,map_mul,MonoidHom.comp_apply] using z.property.2 (f g) (f h) (f k)

theorem away (q : Restricted S π) (hv : v ∉ S) (h : Above w v)
    {r : ℕ} (hr : 0 < r) (hM : ∀ x : M, r • x = 0) (c : ZTwo A) :
    qTwo _ (inflation (π.comp (decomp w).subtype)
      (q.quotient.continuous.comp continuous_subtype_val) c) = 0 := by
  haveI := compact_decomp w
  obtain ⟨z,hz⟩ := generator h
  have he (i : decomp w) (hi : i ∈ I₀ w) (a b : decomp w) :
      π (a*i*b).val = π (a*b).val := by
    rw [Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_mul,map_mul,map_mul,map_mul,
      show π i.val = 1 from q.unramified hv w h i.val hi,mul_one]
  apply unramified_zero hr hM hz
  · intro x i hi a b
    exact congrArg (fun t ↦ c.val t (π x.val)) (he i hi a b)
  intro x i hi a b
  exact congrArg (c.val (π x.val)) (he i hi a b)

end Residue
end BUFM.PositiveBG.Journal
end




end


-- JrRecBrauerGlobal
section


/-! The classical Brauer reciprocity input on the absolute Galois group. -/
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
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 440000
namespace Residue
open NumberField Sites
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {I : ∀ v : Place K, Poitou.LocalInvariant v} {S : Set (Place K)}

abbrev Global (K : Type u) [Field K] := algebraic (MonoidHom.id (GK K))

variable (H : Subgroup (GK K))

def rest : ZTwo (Global K) →+ ZTwo (algebraic H.subtype) where
  toFun z := ⟨fun g h ↦ z.val g.val h.val,
    z.property.1.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)),fun g h k ↦ z.property.2 g.val h.val k.val⟩
  map_zero' := rfl
  map_add' _ _ := rfl

omit [NumberField K] in
theorem rest_zero (c : ZTwo (Global K)) (hc : qTwo _ c = 0) : qTwo _ (rest H c) = 0 := by
  obtain ⟨f,hf,he⟩ := (zero_iff _).mp hc
  apply (zero_iff _).mpr
  refine ⟨f ∘ H.subtype,hf.comp_continuous continuous_subtype_val,?_⟩
  funext g k
  change c.val g.val k.val = _
  rw [he]
  rfl

def localize : HTwo (Global K) →+ HTwo (algebraic H.subtype) :=
  Segment.descent (X:=ZTwo (Global K)) (Y:=HTwo (Global K)) (Z:=HTwo (algebraic H.subtype)) (qTwo (Global K)) (onto _ _)
    ((qTwo (algebraic H.subtype)).comp (rest H)) (rest_zero H)

omit [NumberField K] in
theorem localize_apply (c : ZTwo (Global K)) :
    localize H (qTwo _ c) = qTwo _ (rest H c) := by
  rw [localize,Segment.descent_apply]; rfl

inductive Value (I : ∀ v : Place K, Poitou.LocalInvariant v)
    (x : HTwo (Global K)) : Place K ⊕ InfinitePlace K → CompactSupport.Circle → Prop
  | finite {v : Place K} {w : RootIdeal K} (h : Above w v) (C : AlgebraicUnits.Chart v w) :
      Value I x (.inl v) (finiteInvariant I h C (localize (decomp w) x))
  | real {v : InfinitePlace K} {g : GK K} (h : RealLift v.embedding g) :
      Value I x (.inr v) (AtReal.brauer h (localize h.subgroup x))

/-- Sum of invariants of a Brauer class over a totally real number field.
No ramification group, coefficient prime, module or cohomology pairing occurs. -/
def Reciprocity (I : ∀ v : Place K, Poitou.LocalInvariant v) : Prop :=
  (∀ v : InfinitePlace K, v.IsReal) →
    ∀ (x : HTwo (Global K)) (t : Place K ⊕ InfinitePlace K → CompactSupport.Circle),
      (∀ i, Value I x i (t i)) → (Function.support t).Finite → ∑ᶠ i, t i = 0

omit [NumberField K] in
theorem extend_sum {V U : Type u} [Fintype U] (f : U → V) (hf : Function.Injective f)
    (t : U → CompactSupport.Circle) :
    (Function.support (Function.extend f t 0)).Finite ∧
      ∑ᶠ i, Function.extend f t 0 i = ∑ j, t j := by
  have h : Function.support (Function.extend f t 0) ⊆ ↑(Finset.univ.image f) := by
    intro i hi
    by_contra hn
    have ht : ¬∃ x, f x = i := by
      rintro ⟨x,rfl⟩
      exact hn (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩)
    exact hi (Function.extend_apply' (f:=f) t (0 : V → CompactSupport.Circle) i ht)
  refine ⟨(Finset.finite_toSet _).subset h,?_⟩
  rw [finsum_eq_sum_of_support_subset _ h,Finset.sum_image (fun _ _ _ _ e ↦ hf e)]
  exact Finset.sum_congr rfl fun i _ ↦ hf.extend_apply t 0 i

end Residue
end BUFM.PositiveBG.Journal
end




end


-- JrRecBrauerSupported
section


/-! Pass from all places to an arbitrary ordered support and chosen places above them. -/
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
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 440000
namespace Residue
open NumberField Sites
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {I : ∀ v : Place K, Poitou.LocalInvariant v} {S : Set (Place K)}

open Poitou.Ces
variable {U : Type u} [Fintype U]

theorem at_place {i : S ⊕ InfinitePlace K} {D : Subgroup (GK K)} {φ : Invariant D.subtype}
    (h : AtPlace i D) (hφ : LocalTrace I (Sum.map Subtype.val id i) D φ)
    (x : HTwo (Global K)) :
    Value I x (Sum.map Subtype.val id i) (φ (localize D x)) := by
  cases i with
  | inl v =>
    cases hφ with
    | finite _ _ hw C => exact .finite hw C
  | inr v =>
    obtain ⟨g,h,rfl⟩ := h
    cases hφ with
    | real _ _ φ hi =>
      rw [AtReal.brauer_unique h φ hi]
      exact .real h

theorem supported (H : Reciprocity I) (hR : ∀ v : InfinitePlace K, v.IsReal)
    (f : U ≃ S ⊕ InfinitePlace K)
    (d : U → Subgroup (GK K)) (φ : ∀ i, Invariant (d i).subtype)
    (h : ∀ i, AtPlace (f i) (d i))
    (hφ : ∀ i, LocalTrace I (Sum.map Subtype.val id (f i)) (d i) (φ i))
    (x : HTwo (Global K)) (hx : ∀ v ∉ S, Value I x (.inl v) 0) :
    ∑ i, φ i (localize (d i) x) = 0 := by
  let j := fun i ↦ Sum.map Subtype.val id (f i)
  have hj : Function.Injective j :=
    (Subtype.val_injective.sumMap Function.injective_id).comp f.injective
  let t := fun i ↦ φ i (localize (d i) x)
  obtain ⟨hf,he⟩ := extend_sum j hj t
  rw [←he]
  refine H hR x _ ?_ hf
  intro v
  by_cases hv : ∃ i, j i = v
  · obtain ⟨i,rfl⟩ := hv
    rw [hj.extend_apply]
    exact at_place (h i) (hφ i) x
  rw [Function.extend_apply' _ _ _ hv]
  cases v with
  | inl v =>
    apply hx
    intro hv'
    exact hv ⟨f.symm (.inl ⟨v,hv'⟩),by unfold j; rw [f.apply_symm_apply]; rfl⟩
  | inr v =>
    exact (hv ⟨f.symm (.inr v),by unfold j; rw [f.apply_symm_apply]; rfl⟩).elim

end Residue
end BUFM.PositiveBG.Journal
end




end


-- JrRecBrauerOutside
section


/-! Application of the sum-zero theorem to an inflated roots-of-unity class. -/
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
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 440000
namespace Residue
variable {G M N : Type u} [Group G] [TopologicalSpace G] [AddCommGroup M] [AddCommGroup N]
    {A : Action G M} {B : Action G N} {p b : ℕ} [Fact p.Prime]
open NumberField Sites
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {I : ∀ v : Place K, Poitou.LocalInvariant v} {S : Set (Place K)}

variable {π : GK K →* G} {D : Action G (Mu K p b)}
    (hD : NormSymbol.Compatible (D.comp π) (MonoidHom.id (GK K)))
    (q : Restricted S π)

def globalClass (c : ZTwo D) : ZTwo (Global K) :=
  intoBrauer hD (inflation π q.quotient.continuous c)

theorem outside (I : ∀ v : Place K, Poitou.LocalInvariant v)
    (c : ZTwo D) (v : Place K) (hv : v ∉ S) :
    Value I (qTwo _ (globalClass hD q c)) (.inl v) 0 := by
  obtain ⟨w,hw⟩ := Reduction.prime_above v
  obtain ⟨C⟩ := AlgebraicUnits.chart_exists hw
  let f := π.comp (decomp w).subtype
  have hf : Continuous f := q.quotient.continuous.comp continuous_subtype_val
  have he : NormSymbol.Compatible (D.comp f) (decomp w).subtype :=
    fun g ↦ hD g.val
  have ha : qTwo _ (rest (decomp w) (globalClass hD q c)) = 0 :=
    NormSymbol.into_boundary he (inflation f hf c)
      (away q hv hw (NeZero.pos (p^b)) (fun x : Mu K p b ↦ Subtype.ext x.property) c)
  have hs := Value.finite (I:=I) (x:=qTwo _ (globalClass hD q c)) hw C
  rwa [localize_apply,ha,map_zero] at hs

variable {U : Type u} [Fintype U] {R : Infinity K} {f : U → Place K ⊕ R.W}

theorem vanishing_sum (H : Reciprocity I)
    (hf : Invariants.Enumeration S R f)
    (d : U → Subgroup (GK K)) (φ : ∀ i, Invariant (d i).subtype)
    (hd : ∀ i, Poitou.At I R (f i) (d i) (φ i))
    (c : ZTwo D) :
    let Ω := collection d q.quotient.continuous
    let t := localSum (S:=Ω) (i:=fun i ↦ (d i).subtype) (T:=D)
      (Poitou.Ces.at_prime hD d q.quotient.continuous) φ
    t (locTwo D Ω (qTwo _ c)) = 0 := by
  intro Ω t
  obtain ⟨hi,hL⟩ := Poitou.Ces.identified hf d φ hd
  have he := supported H (real_places R) (list hf) d φ hi hL
    (qTwo _ (globalClass hD q c)) (outside hD q I c)
  rw [locTwo_apply]
  refine (localSum_value (Poitou.Ces.at_prime hD d q.quotient.continuous) φ
    (resTwo D Ω c)).trans ?_
  refine Eq.trans ?_ he
  apply Finset.sum_congr rfl
  intro i _
  rw [localize_apply]
  rfl

end Residue
end BUFM.PositiveBG.Journal
end




end


-- JrRecBrauerPairing
section


/-! Localization commutes with evaluation. Comparing finite orders gives exactness. -/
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
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 440000
namespace Residue
variable {G M N : Type u} [Group G] [TopologicalSpace G] [AddCommGroup M] [AddCommGroup N]
    {A : Action G M} {B : Action G N} {p b : ℕ} [Fact p.Prime]

variable {U : Type u} (Ω : Places G U) {D : Action G N}
    (y : invariants (dual A D))

def evaluate (z : ZTwo A) : ZTwo D := by
  refine ⟨fun g k ↦ y.val (z.val g k),z.property.1.comp y.val,?_⟩
  intro g k l
  have hz := congrArg y.val (show d₂ A z.val g k l = 0 from z.property.2 _ _ _)
  rw [d₂,map_sub,map_add,map_sub,map_zero,inv_equivariant] at hz
  exact hz

theorem product_value (z : ZTwo A) :
    FinalArrow.productEval y Ω (locTwo A Ω (qTwo _ z)) =
      locTwo D Ω (qTwo _ (evaluate y z)) := by
  rw [locTwo_apply,FinalArrow.productEval_mk,locTwo_apply]
  rfl

theorem paired (t : LTwo D Ω →+ CompactSupport.Circle) (A : Action G M)
    (h : ∀ c : ZTwo D, t (locTwo D Ω (qTwo _ c)) = 0) :
    (connectTwo A Ω).ker ≤ (FinalArrow.pairing t A).ker := by
  rw [local_two_exact]
  rintro _ ⟨x,rfl⟩
  obtain ⟨z,rfl⟩ := onto _ _ x
  rw [AddMonoidHom.mem_ker]
  apply AddMonoidHom.ext
  intro y
  rw [FinalArrow.pairing_apply,product_value]
  exact h _

open CompactDual
theorem exact_of_adjunction {K : Type u} [Field K] [Finite M] [Finite (Mu K p b)]
    {D : Action G (Mu K p b)}
    (h : Evaluates (killed_zero (A:=A) (D:=D)) (Lim.clsThree A Ω)
      (id : invariants (dual A D) → _) (fun x y ↦ Lim.clsThree D Ω (Lim.cupZero x y)))
    (t : LTwo A Ω →+ (invariants (dual A D) →+ CompactSupport.Circle))
    (he : (connectTwo A Ω).ker ≤ t.ker) (hs : Function.Surjective t) :
    Function.Exact (locTwo A Ω) t := by
  let Y := ↥(invariants (dual A D))
  letI : Module (ZMod (p^b)) Y := AddCommGroup.zmodModule (killed_zero (A:=A) (D:=D))
  obtain ⟨_,e,_⟩ := h
  let u₁ : Lim.three A Ω ≃+ (Y →+ ZMod (p^b)) := e.trans (linearCharacters (X:=Y) (p^b))
  let u₂ : (Y →+ ZMod (p^b)) ≃+ (Y →+ CompactSupport.Circle) :=
    identify (killed_zero (A:=A) (D:=D))
  let r : HCThree A Ω ≃+ (Y →+ CompactSupport.Circle) :=
    (Lim.identify (thirdBounds A Ω) (thirdCycles A Ω)).symm.trans (u₁.trans u₂)
  letI : Finite (M →+ Mu K p b) :=
    Finite.of_injective (fun f : M →+ Mu K p b ↦ (f : M → Mu K p b)) DFunLike.coe_injective
  letI : Finite Y := Subtype.finite
  letI : Finite (Y →+ CompactSupport.Circle) := Nat.finite_of_card_ne_zero
    ((dual_order Y).trans_ne Nat.card_pos.ne')
  rw [AddMonoidHom.exact_iff, ←local_two_exact]
  exact (ker_eq_of_detects _ t he hs r).symm

end Residue
end BUFM.PositiveBG.Journal
end




end


-- JrRecBrauerTerminal
section


/-! The last Poitou–Tate arrow for finite coefficients via the ordinary sum of Brauer invariants. -/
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
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 440000
namespace Residue
open NumberField Sites
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {I : ∀ v : Place K, Poitou.LocalInvariant v} {S : Set (Place K)}

theorem terminal {p : ℕ} [Fact p.Prime]
    (H : Reciprocity I) (hdim : Poitou.LocalDimension K p) (C : CompactDual.At K p) :
    Poitou.Terminal I p := by
  intro S hs hp R U _ f hf d φ hφ G _ _ _ _ π q e hl he b hb M _ _ A ha hm
  haveI := finite_mu K p b
  letI : Module (ZMod (p^b)) M := AddCommGroup.zmodModule hm
  let Ω := collection d q.quotient.continuous
  let t := sum_invariants d φ q.quotient.continuous he b
  have hD : NormSymbol.Compatible ((Tate K e b).comp π) (MonoidHom.id (GK K)) :=
    on_roots (K:=K) (l:=MonoidHom.id (GK K)) (p:=p) (b:=b) (ε:=e) (i:=π) he
  obtain ⟨v⟩ := Poitou.Ces.has_finite_site hp
  obtain ⟨i,hi⟩ := (hf.finite v.val).mp v.property
  have hfi := hφ i
  rw [hi] at hfi
  have h₀ : Function.Surjective (FinalArrow.pairing t A) :=
    surjective q.quotient.continuous hD hdim hb i hfi ha hm
  have hg : ∀ c : ZTwo (Tate K e b), t (locTwo _ Ω (qTwo _ c)) = 0 :=
    vanishing_sum hD q H hf d φ hφ
  have hsite := fun i ↦ Poitou.Ces.raw_site (hφ i)
  obtain ⟨_,h₃⟩ := C S hs hp R f hf d hsite π q e hl he b hb M A ha (scale_lc (hl b))
  exact ⟨exact_of_adjunction Ω h₃ _ (paired Ω t A hg) h₀,h₀⟩

end Residue
end BUFM.PositiveBG.Journal
end



end


-- JrRecBrauerSupport
section


/-! Only the ordinary Brauer sum remains as the reciprocity input for the last arrow. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Journal
open Primes TameGeometry Geometry
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open SingleBlock.Components.Algebraic
universe u
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 390000

structure BrauerDuality.{a} : Prop where
  finite : FiniteLocal.Statements.{a}
  globalEuler : ∀ (K : Type a) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime],
    Liu.Ordinary.Theorem71 K p
  invariants : ∀ (K : Type a) [Field K] [NumberField K],
    ∃ I : ∀ v : Place K, Poitou.LocalInvariant v, Residue.Reciprocity I
  compactDual : ∀ (K : Type a) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime],
    CompactDual.Bar.Scalar.Theorem451 K p

theorem BrauerDuality.toBarDuality (H : BrauerDuality.{u}) : BarDuality.{u} where
  localEuler := FiniteLocal.euler H.finite
  globalEuler := fun K _ _ p _ ↦ Liu.Ordinary.formula (H.globalEuler K p)
  dimension := FiniteLocal.dimension H.finite
  poitou := by
    intro K _ _
    obtain ⟨I,hI⟩ := H.invariants K
    exact ⟨I,fun p _ ↦ Residue.terminal hI (FiniteLocal.dimension H.finite K p)
      (CompactDual.Bar.published (CompactDual.Bar.Scalar.printed (H.compactDual K p)))⟩
  compactDual := fun K _ _ p _ ↦ CompactDual.Bar.Scalar.printed (H.compactDual K p)

structure BrauerSupport.{a} : Prop where
  count : ∀ (K : Type a) [Field K] [NumberField K], IntegralLevels.ClassCount K
  rank : RationalRank
  pairings : BrauerDuality.{a}
  power : NikolovSegal.{a}
  borel : Affine.Conjugacy.{a}
  semisimple : Steinberg.{a}
  regular : EmbeddingDimension.Localization.{a}
  ega : Fibres.Change.EGA.{a}
  cohomology : Parameters.Punctured.Cohomology.BrodmannRung.{a}
  framed : ∀ (p : ℕ) [Fact p.Prime], MatrixTheorem.FixedResidue.UnitType.Thorne.{a} p
  products : TensorCompletion.LemmaThreeDVR.{a}

theorem BrauerSupport.toBarSupport (H : BrauerSupport.{u}) : BarSupport.{u} where
  count := H.count
  rank := H.rank
  pairings := H.pairings.toBarDuality
  power := H.power
  borel := Affine.borel H.borel
  semisimple := H.semisimple
  regular := H.regular
  ega := H.ega
  cohomology := H.cohomology
  framed := H.framed
  products := H.products

theorem BrauerSupport.toSupport (H : BrauerSupport.{u}) : Support.{u} := H.toBarSupport.toSupport

theorem BrauerSupport.arithmetic (h : BrauerSupport.{u}) (d : FiniteReciprocity.{u}) :
    Published.SupportArithmetic d :=
  h.toSupport.arithmetic d

end BUFM.PositiveBG.Journal
end




end
