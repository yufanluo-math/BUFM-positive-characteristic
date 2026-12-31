import CoreBatch18101
import CoreBatch10139
import CoreBatch10929
import RedIHrReciprocity
import JrRecAbLocalMaps
import CoreBatch00707


-- BrInterface
section






set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.GlobalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank LocalBrauer
open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Journal.Residue
open scoped Classical NumberField
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6000
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {d : FiniteReciprocity.{u}} {σ : K →+* ℝ} {c : GK K}

/-- Invariants at the finite primes in the supplied reciprocity convention. -/
def traces (d : FiniteReciprocity.{u}) (v : Place K) : PlaceTrace v :=
  Published.traceOfCyclic (d:=d) (v:=v) (LocalBrauer.cyclicInvariant d (O v))

def finiteAt (d : FiniteReciprocity.{u}) (v : Place K) : Br K →+ CompactSupport.Circle :=
  ((traces d v).value (prime_above v).choose_spec).comp (localize (decomp (prime_above v).choose))

def realEmb (σ : K →+* ℝ) : K →+* ℂ := Complex.ofRealHom.comp σ

theorem lift_exists (σ : K →+* ℝ) : ∃ c, RealLift (realEmb σ) c :=
  Reduction.real_at (fun x ↦ Complex.conj_ofReal (σ x))

def realAt (σ : K →+* ℝ) : Br K →+ CompactSupport.Circle :=
  let h := (lift_exists σ).choose_spec
  (AtReal.brauer h).comp (localize h.subgroup)

theorem finite_local (d : FiniteReciprocity.{u}) (hw : Above w v) (a : Br K) :
    finiteAt d v a = (traces d v).value hw (localize (decomp w) a) := by
  let h := (prime_above v).choose_spec
  apply congrArg (AtCompletion.geometric (traces d v).pair).inv
  exact DFunLike.congr_fun (finite_independent h (AlgebraicUnits.chart_exists h).some
    hw (AlgebraicUnits.chart_exists hw).some) a

theorem finite_apply (d : FiniteReciprocity.{u}) (hw : Above w v) (z : ZTwo (Sc K)) :
    finiteAt d v (qTwo _ z) = (traces d v).value hw (qTwo _ (rest (decomp w) z)) := by
  rw [finite_local d hw,localize_apply]

theorem real_local (hc : RealLift (realEmb σ) c) (a : Br K) :
    realAt σ a = AtReal.brauer hc (localize hc.subgroup a) :=
  real_independent (lift_exists σ).choose_spec hc a

theorem real_apply (hc : RealLift (realEmb σ) c) (z : ZTwo (Sc K)) :
    realAt σ (qTwo _ z) = AtReal.brauer hc (qTwo _ (rest hc.subgroup z)) := by
  rw [real_local hc,localize_apply]

theorem split_iff (H : Subgroup (GK K)) (z : ZTwo (Sc K)) :
    Split z H ↔ localize H (qTwo _ z) = 0 := by
  rw [localize_apply,qTwo, zero_iff]
  constructor
  · rintro ⟨b,hb,e⟩
    exact ⟨b,hb,funext fun g ↦ funext (e g)⟩
  · rintro ⟨b,hb,e⟩
    exact ⟨b,hb,fun g h ↦ congrFun (congrFun e g) h⟩

theorem finite_zero (d : FiniteReciprocity.{u}) (hw : Above w v) (z : ZTwo (Sc K)) :
    finiteAt d v (qTwo _ z) = 0 ↔ Split z (decomp w) := by
  have hi : Function.Injective ((traces d v).value hw) :=
    AtCompletion.induced_injective _ _ _
  rw [finite_local d hw,split_iff,← map_zero ((traces d v).value hw)]
  exact hi.eq_iff

theorem real_zero (hc : RealLift (realEmb σ) c) (z : ZTwo (Sc K)) :
    realAt σ (qTwo _ z) = 0 ↔ Split z hc.subgroup := by
  rw [real_local hc,split_iff,← map_zero (AtReal.brauer hc)]
  exact (AtReal.brauer_injective hc).eq_iff

def UnramifiedAlmostEverywhere (d : FiniteReciprocity.{u}) (K : Type u)
    [Field K] [NumberField K] : Prop :=
  ∀ a : Br K, {v | finiteAt d v a ≠ 0}.Finite

def Separated (d : FiniteReciprocity.{u}) (K : Type u)
    [Field K] [NumberField K] : Prop :=
  ∀ a : Br K, (∀ v, finiteAt d v a = 0) → (∀ σ, realAt σ a = 0) → a = 0

def RangeCriterion (d : FiniteReciprocity.{u}) (K : Type u)
    [Field K] [NumberField K] : Prop :=
  ∀ (T : Finset (Place K)) (f : Place K → CompactSupport.Circle)
    (g : (K →+* ℝ) → CompactSupport.Circle), (∀ v ∉ T, f v = 0) →
    (∀ σ, 2 • g σ = 0) →
    ((∃ a : Br K, (∀ v, finiteAt d v a = f v) ∧ ∀ σ, realAt σ a = g σ) ↔
      (∑ v ∈ T, f v) + (∑ σ, g σ) = 0)

end BUFM.PositiveBG.GlobalBrauer
end


end


-- BrLocal
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.GlobalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank LocalBrauer
open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Journal.Residue
open scoped Classical NumberField
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6000
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {d : FiniteReciprocity.{u}} {σ : K →+* ℝ} {c : GK K}

variable {L : Type u} [Field L] [NumberField L] [Algebra K L]
variable {z : ZTwo (Sc K)}

def LocalZero (d : FiniteReciprocity.{u}) (a : Br K) : Prop :=
  (∀ v, finiteAt d v a = 0) ∧ (∀ σ, realAt σ a = 0)

theorem below_real (V : FieldView K L) {τ : L →+* ℝ} {g : GK L}
    (hg : RealLift (realEmb τ) g) :
    RealLift (realEmb (τ.comp (algebraMap K L))) (V.emb g) := by
  obtain ⟨i,hi,he⟩ := hg.lift
  refine ⟨i.comp V.e.toRingEquiv.toRingHom,fun x ↦ ?_,fun x ↦ ?_⟩
  · change i (V.e (algebraMap K _ x)) = _
    rw [V.e.commutes,IsScalarTower.algebraMap_apply K L (AlgebraicClosure L)]
    exact hi _
  · change i (V.e (actOn (V.emb g) x)) = star (i (V.e x))
    rw [V.compat]
    exact he _

theorem LocalZero.restrict (hz : LocalZero d (qTwo _ z)) (V : FieldView K L) :
    LocalZero d (qTwo _ (pull V.continuous (scChange V) z)) := by
  constructor
  · intro v
    obtain ⟨w,hw⟩ := prime_above v
    apply (finite_zero d hw _).mpr
    have h := (finite_zero d (V.above_below hw) z).mp (hz.1 _)
    exact h.restrict V.continuous (scChange V) (fun g hg ↦ V.decomp_down hg)
  · intro τ
    obtain ⟨g,hg⟩ := lift_exists τ
    apply (real_zero hg _).mpr
    have h := (real_zero (below_real V hg) z).mp (hz.2 _)
    apply h.restrict V.continuous (scChange V)
    intro y hy
    rcases hy with h|h
    · exact Or.inl (by rw [h,map_one])
    · exact Or.inr (congrArg V.emb h)

theorem split_top (z : ZTwo (Sc K)) : Split z ⊤ ↔ qTwo _ z = 0 := by
  constructor
  · rintro ⟨a,ha,h⟩
    apply (zero_iff _).mpr
    exact ⟨fun x ↦ a ⟨x, trivial⟩,ha.comp_continuous (continuous_id.subtype_mk _),
      funext fun x ↦ funext fun y ↦ h ⟨x,trivial⟩ ⟨y,trivial⟩⟩
  · intro h
    rw [split_iff,h,map_zero]

def PrimeVanishing (d : FiniteReciprocity.{u}) : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime],
    ∀ (χ : GK K →* Multiplicative (ZMod p)) (hl : IsLocallyConstant χ),
      Function.Surjective χ → ∀ x : Kˣ, LocalZero d ((character χ hl).value x) →
      (character χ hl).value x = 0

end BUFM.PositiveBG.GlobalBrauer
end


end


-- BrSylow
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.GlobalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank LocalBrauer
open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Journal.Residue
open scoped Classical NumberField
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6000
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {d : FiniteReciprocity.{u}} {σ : K →+* ℝ} {c : GK K}

theorem simple_character {T : Type u} [Group T] [Finite T] [IsSolvable T] [Nontrivial T] :
    ∃ (p : ℕ) (_ : Fact p.Prime) (θ : T →* Multiplicative (ZMod p)), Function.Surjective θ := by
  obtain ⟨n,hn,χ,x,hx⟩ := soluble_character (T:=T)
  haveI : Nontrivial χ.range := χ.range.nontrivial_iff_exists_ne_one.mpr ⟨χ x,⟨x,rfl⟩,hx⟩
  let e := (zmodCyclicMulEquiv (show IsCyclic χ.range from inferInstance)).symm
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (Finite.one_lt_card (α:=χ.range)).ne'
  let f := ZMod.castHom hd (ZMod p)
  let g := AddMonoidHom.toMultiplicative f.toAddMonoidHom
  refine ⟨p,⟨hp⟩,g.comp (e.toMonoidHom.comp χ.rangeRestrict),?_⟩
  have hg : Function.Surjective g := fun y ↦ by
    obtain ⟨a,ha⟩ := ZMod.ringHom_surjective f y.toAdd
    exact ⟨Multiplicative.ofAdd a,congrArg Multiplicative.ofAdd ha⟩
  exact hg.comp (e.surjective.comp χ.rangeRestrict_surjective)

section
variable {G M : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] {A : Action G M} {z : ZTwo A} {U : Subgroup G}

/-- Only relative classes split by a cyclic extension of prime degree are needed. -/
def PrimeStep (z : ZTwo A) : Prop :=
  ∀ U : Subgroup G, IsOpen (U : Set G) → ∀ p : ℕ, [Fact p.Prime] →
    ∀ θ : U →* Multiplicative (ZMod p), IsLocallyConstant θ → Function.Surjective θ →
      Split z (θ.ker.map U.subtype) → Split z U

theorem split_pgroup (h : PrimeStep z) {p : ℕ} [Fact p.Prime]
    {T : Type u} [Group T] [Finite T] (f : G →* T) (hf : IsLocallyConstant f)
    (hs : Split z f.ker) (ho : IsOpen (U : Set G)) (hp : IsPGroup p (U.map f)) :
    Split z U := by
  suffices h : ∀ S : Subgroup T, IsPGroup p S → ∀ B : Subgroup G, B.map f = S →
      IsOpen (B : Set G) → Split z B from h _ hp U rfl ho
  intro S
  induction S using WellFoundedLT.induction with
  | ind S ih =>
    intro hS B hb hb'
    subst S
    by_cases he : B.map f = ⊥
    · exact hs.smaller (fun g hg ↦ by
        have hd : f g ∈ B.map f := ⟨g,hg,rfl⟩
        rw [he] at hd
        exact hd)
    haveI : Nontrivial (B.map f) := (Subgroup.nontrivial_iff_ne_bot _).mpr he
    haveI := hS.isNilpotent
    haveI : IsSolvable (B.map f) := IsNilpotent.to_isSolvable
    obtain ⟨q,hq,θ,ht⟩ := simple_character (T:=B.map f)
    let r : B →* B.map f := (f.comp B.subtype).codRestrict _ (fun b ↦ ⟨b.val,b.property,rfl⟩)
    have hr : Function.Surjective r := by
      rintro ⟨_,g,hg,rfl⟩
      exact ⟨⟨g,hg⟩,rfl⟩
    let χ := θ.comp r
    have hl : IsLocallyConstant χ :=
      (lc_codomain (hf.comp_continuous continuous_subtype_val)
        (P:=fun y ↦ y ∈ B.map f) (fun b ↦ ⟨b.val,b.property,rfl⟩)).comp θ
    let C := χ.ker.map B.subtype
    have hlt : C.map f < B.map f := by
      refine ⟨Subgroup.map_mono ?_,?_⟩
      · rintro _ ⟨g,_,rfl⟩
        exact g.property
      intro e
      obtain ⟨x,hx⟩ := ht (Multiplicative.ofAdd 1)
      obtain ⟨g,⟨a,ha,rfl⟩,hg⟩ := e x.property
      have he : θ x = 1 := by
        rw [← show r a = x from Subtype.ext hg]
        exact ha
      exact one_ne_zero (α:=ZMod q) (congrArg Multiplicative.toAdd (hx.symm.trans he))
    have hc : IsOpen (C : Set G) :=
      hb'.isOpenMap_subtype_val _ (hl.isOpen_fiber 1)
    have hC := hS.of_injective (Subgroup.inclusion hlt.le) (Subgroup.inclusion_injective hlt.le)
    exact h B hb' q χ hl (ht.comp hr) (ih _ hlt hC C rfl hc)
end

section
variable {G M : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] {A : Action G M} {z : ZTwo A} {U : Subgroup G}

theorem of_prime_step [CompactSpace G] [TotallyDisconnectedSpace G] (h : PrimeStep z) :
    qTwo A z = 0 := by
  obtain ⟨N,hs⟩ := split_normal z
  let f := QuotientGroup.mk' N.toSubgroup
  haveI : Finite (G ⧸ N.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen _ N.toOpenSubgroup.isOpen'
  have hf : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_exists_open]
    intro x
    refine ⟨(fun y ↦ x⁻¹ * y) ⁻¹' N.toSubgroup, N.toOpenSubgroup.isOpen'.preimage
      (continuous_const.mul continuous_id),by simpa using N.toSubgroup.one_mem,?_⟩
    exact fun y hy ↦ (QuotientGroup.eq.mpr hy).symm
  have hs' : Split z f.ker := by rwa [show f.ker = N.toSubgroup from QuotientGroup.ker_mk' _]
  by_contra hn
  have ht : addOrderOf (qTwo A z) ≠ 1 := by
    intro he
    have ht := addOrderOf_nsmul_eq_zero (qTwo A z)
    rw [he,one_smul] at ht
    exact hn ht
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd ht
  haveI : Fact p.Prime := ⟨hp⟩
  let P : Sylow p (G ⧸ N.toSubgroup) := Classical.arbitrary _
  let H := P.toSubgroup.comap f
  have ho : IsOpen (H : Set G) := hf _
  haveI : Finite (G ⧸ H) := Subgroup.quotient_finite_of_isOpen _ ho
  have le : H.map f ≤ P.toSubgroup := Subgroup.map_comap_le _ _
  have hsub := P.isPGroup'.of_injective (Subgroup.inclusion le) (Subgroup.inclusion_injective le)
  obtain ⟨b,hb,he⟩ := split_pgroup h f hf hs' ho hsub
  have hz := Cosets.killed ho z (by
    apply (zero_iff _).mpr
    exact ⟨b,hb,funext fun g ↦ funext (he g)⟩)
  have hi := hd.trans (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz)
  rw [show H.index = P.toSubgroup.index from
    P.toSubgroup.index_comap_of_surjective (QuotientGroup.mk'_surjective N.toSubgroup)] at hi
  exact P.not_dvd_index hi
end

end BUFM.PositiveBG.GlobalBrauer
end



end


-- BrIntegral
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.GlobalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank LocalBrauer
open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Journal.Residue
open scoped Classical NumberField
universe u
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6000
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {d : FiniteReciprocity.{u}} {σ : K →+* ℝ} {c : GK K}

open FiniteComparison.FiniteExtensions Carry
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.Induction GlobalArtin
open SinglePlace.Induction.CMNorm
open NormClasses NormClasses.Fundamental CyclicBound
open AlgebraicUnits AlgebraicUnits.Chart
open LocalSymbols LocalSymbols.Comparison
open NumberField Module
open Filter
attribute [local instance] local_top

open scoped NumberField

theorem int_unit {z : ℤ} (hz : z ≠ 0) :
    ∀ᶠ v : Place K in cofinite, IsUnit (z : O v) := by
  have hin : ∀ᶠ v : Place K in cofinite, (z.natAbs : 𝓞 K) ∉ v.val :=
    eventually_cofinite.mpr (by simpa [atPrime] using InertialSupport.finite_at K z.natAbs (Int.natAbs_ne_zero.mpr hz))
  filter_upwards [hin] with v hv
  have hu : IsUnit (z.natAbs : O v) := by
    have he := PlaceRing.Split.incl_mem v 1 (z.natAbs : 𝓞 K)
    rw [pow_one,pow_one,map_natCast] at he
    exact Classical.byContradiction (fun e ↦ hv (he.mp e))
  rcases Int.natAbs_eq z with e|e
  · exact (congrArg (fun t : ℤ ↦ IsUnit (t : O v)) e).mpr (by rw [Int.cast_natCast];exact hu)
  · exact (congrArg (fun t : ℤ ↦ IsUnit (t : O v)) e).mpr (by rw [Int.cast_neg,Int.cast_natCast];exact hu.neg)

theorem integral_at {x : AlgebraicClosure K} {z : ℤ} (hx : IsIntegral ℤ (z • x))
    {E : Type u} [Field E] [Algebra (O v) E]
    (h : IsUnit (z : O v)) (j : AlgebraicClosure K →+* E) : IsIntegral (O v) (j x) := by
  letI : IsScalarTower ℤ (O v) E := ⟨fun z a b ↦ by
    rw [zsmul_eq_mul,Algebra.smul_def,map_mul,map_intCast,mul_assoc,zsmul_eq_mul,Algebra.smul_def]⟩
  have ht : IsIntegral (O v) (j (z • x)) := (hx.map j.toIntAlgHom).tower_top
  rw [map_zsmul,zsmul_eq_mul] at ht
  have e : (z : E) = algebraMap (O v) E h.unit.val :=
    (map_intCast _ z).symm
  rw [e] at ht
  have hm := (isIntegral_algebraMap (R:=O v) (A:=E) (x:=(h.unit⁻¹).val)).mul ht
  rwa [← mul_assoc,← map_mul,Units.inv_mul,map_one,one_mul] at hm

theorem integral_late (x : AlgebraicClosure K) :
    ∀ᶠ v : Place K in cofinite, ∀ j : AlgebraicClosure K →+* Ω v, IsIntegral (O v) (j x) := by
  obtain ⟨z,hz,hx⟩ := InertialSupport.clear x
  filter_upwards [int_unit (K:=K) hz] with v hv
  exact fun j ↦ integral_at hx hv j

def IntegralPair {R E : Type u} [CommRing R] [Field E] [Algebra R (AlgebraicClosure E)]
    (a : Scalars E) : Prop := IsIntegral R (valSc a) ∧ IsIntegral R (valSc (-a))

theorem pair_late (x : Scalars K) :
    ∀ᶠ v : Place K in cofinite, ∀ j : AlgebraicClosure K →+* Ω v,
      IntegralPair (R:=O v) (ScalarMap.push j x) := by
  filter_upwards [integral_late (valSc x),integral_late (valSc (-x))] with v hv hv'
  intro j
  refine ⟨hv j,?_⟩
  rw [← map_neg]
  exact hv' j

theorem entries_late (z : ZTwo (Sc K)) :
    ∀ᶠ v : Place K in cofinite, ∀ j : AlgebraicClosure K →+* Ω v, ∀ g h,
      IntegralPair (R:=O v) (ScalarMap.push j (z.val g h)) := by
  haveI := compact_galois (K:=K)
  have hf : (Set.range (fun p : GK K × GK K ↦ z.val p.1 p.2)).Finite :=
    IsLocallyConstant.range_finite z.prop.1
  have he := hf.eventually_all (l:=cofinite) (p:=fun x (v : Place K) ↦ ∀ j : AlgebraicClosure K →+* Ω v,
    IntegralPair (R:=O v) (ScalarMap.push j x))
  filter_upwards [he.mpr (fun x _ ↦ pair_late x)] with v hv
  exact fun j g h ↦ hv _ ⟨(g,h),rfl⟩ j

end BUFM.PositiveBG.GlobalBrauer
end




end


-- BrKey
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.GlobalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank LocalBrauer
open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Journal.Residue
open scoped Classical NumberField
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6000
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {d : FiniteReciprocity.{u}} {σ : K →+* ℝ} {c : GK K}

open FiniteComparison.FiniteExtensions Carry
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.Induction GlobalArtin
open SinglePlace.Induction.CMNorm
open NormClasses NormClasses.Fundamental CyclicBound
open AlgebraicUnits AlgebraicUnits.Chart
open LocalSymbols LocalSymbols.Comparison
open NumberField Module
open Filter
attribute [local instance] local_top

theorem near_prime (v : Place K) : ∃ x : Kˣ, lv v (localization v x) = 1 := by
  let e : Multiplicative ℤ ≃* ULift.{u} (Multiplicative ℤ) := MulEquiv.ulift.symm
  let f (w : Place K) := e.toMonoidHom.comp (orderAt w)
  have hf : Limited 1 f := by
    intro w a _
    exact (congrArg e (show orderAt w (unitsInto (O w) a) = 1 from
      Multiplicative.toAdd.injective (lv_unit w a))).trans (map_one _)
  obtain ⟨x,_,h⟩ := CyclicBound.approximate (S:={v}) one_ne_zero hf
    (fun w ↦ (panel w.val).uniformizer)
  have he := e.injective (h ⟨v,Finset.mem_singleton_self _⟩)
  exact ⟨x,(congrArg Multiplicative.toAdd he).trans (lv_pi v)⟩

def chosen (v : Place K) : Kˣ := (near_prime v).choose

def symbolLift (d : FiniteReciprocity.{u}) (v : Place K) : GK K :=
  (Global.projection_onto K (d.every.theorems.fields.allFields.contribution v
    (localization v (chosen v)))).choose

theorem symbolLift_spec (d : FiniteReciprocity.{u}) (v : Place K) :
    NormSymbol.projection _ (symbolLift d v) =
      d.every.theorems.fields.allFields.contribution v (localization v (chosen v)) :=
  (Global.projection_onto K _).choose_spec



theorem one_value (d : FiniteReciprocity.{u}) (v : Place K) {m : ℕ} (hm : 0 < m) :
    ∃ χ : GK K →* (AlgebraicClosure K)ˣ, IsLocallyConstant χ ∧ m ∣ orderOf (χ (symbolLift d v)) := by
  haveI : NeZero m := ⟨hm.ne'⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) m
  let y := (hz.isUnit hm).unit
  have he : m = orderOf y := hz.eq_orderOf.trans (orderOf_units (y:=y))
  obtain ⟨χ,t,hχ,_,_,h⟩ := all_supplies d.every (AlgebraicClosure K) K
    (1 : GK K →* (AlgebraicClosure K)ˣ) IsLocallyConstant.one v _ (near_prime v).choose_spec
    y m hm (he.symm ▸ pow_orderOf_eq_one y)
  exact ⟨χ,hχ.lc,dvd_of_eq (he.trans (congrArg orderOf (h _ (symbolLift_spec d v))).symm)⟩

end BUFM.PositiveBG.GlobalBrauer
end



end


-- BrOrders
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.GlobalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank LocalBrauer
open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Journal.Residue
open scoped Classical NumberField
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6000
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {d : FiniteReciprocity.{u}} {σ : K →+* ℝ} {c : GK K}

theorem matching_gcd {n a b : ℕ} (hn : 0 < n)
    (h : n ∣ a.lcm b) (he : n.gcd a = n.gcd b) : n ∣ a := by
  by_cases ha : a = 0
  · exact ha.symm ▸ Nat.dvd_zero n
  by_cases hb : b = 0
  · rw [hb,Nat.gcd_zero_right] at he
    exact Nat.gcd_eq_left_iff_dvd.mp he
  have h₀ := (Nat.factorization_le_iff_dvd hn.ne' (Nat.lcm_ne_zero ha hb)).mpr h
  rw [Nat.factorization_lcm ha hb] at h₀
  have e := congrArg Nat.factorization he
  rw [Nat.factorization_gcd hn.ne' ha,Nat.factorization_gcd hn.ne' hb] at e
  apply (Nat.factorization_le_iff_dvd hn.ne' ha).mp
  calc
    _ = n.factorization ⊓ (a.factorization ⊔ b.factorization) := (inf_eq_left.mpr h₀).symm
    _ = n.factorization ⊓ a.factorization := by
      ext p
      have e' := DFunLike.congr_fun e p
      rw [Finsupp.inf_apply,Finsupp.inf_apply] at e'
      rw [Finsupp.inf_apply,Finsupp.sup_apply,Finsupp.inf_apply,inf_sup_left,←e',sup_idem]
    _ ≤ _ := inf_le_right

variable {A : Type*} [CommGroup A] {n : ℕ}
def perturb (n : ℕ) (a b : A) (i : ℕ) := a * b ^ (n ^ i)

theorem pair_orders (hn : 0 < n) {a b : A} (ha : n ∣ orderOf a)
    {i j : ℕ} (h : i < j) :
    n ∣ (orderOf (perturb n a b i)).lcm (orderOf (perturb n a b j)) := by
  let m := (orderOf (perturb n a b i)).lcm (orderOf (perturb n a b j))
  have hi : (a * b^(n^i))^m = 1 := orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_left _ _)
  have hj : (a * b^(n^j))^m = 1 := orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_right _ _)
  let t := n ^ (j-i)
  have ht : 1 ≤ t := Nat.pow_pos hn
  have hd : n ∣ t := dvd_pow_self _ (Nat.sub_ne_zero_of_lt h)
  have hc : n.Coprime (t - 1) :=
    ((Nat.coprime_self_sub_right ht).mpr (Nat.coprime_one_right _)).of_dvd_left hd
  apply hc.dvd_of_dvd_mul_left
  apply ha.trans
  apply orderOf_dvd_of_pow_eq_one
  rw [mul_pow] at hi hj
  have he := congrArg (fun x : A ↦ x^t) hi
  dsimp at he
  rw [mul_pow,one_pow,pow_right_comm (b^(n^i)),←pow_mul b,show n^i*t = n^j from
    (pow_add n i (j-i)).symm.trans (by rw [Nat.add_sub_of_le h.le])] at he
  change a^((t-1)*m) = 1
  rw [mul_comm (t-1),pow_mul,pow_sub _ ht,pow_one,←div_eq_mul_inv,div_eq_one]
  exact mul_right_cancel (he.trans hj.symm)

theorem many_orders {ι : Type*} [Fintype ι] (hn : 0 < n) (a b : ι → A)
    (ha : ∀ v, n ∣ orderOf (a v)) :
    ∃ i ≤ Fintype.card ι * (n+1), ∀ v, n ∣ orderOf (perturb n (a v) (b v) i) := by
  let r := Fintype.card ι * (n+1)
  by_contra! hh
  choose v hv using fun i : Fin (r+1) ↦ hh i.val (Nat.le_of_lt_succ i.isLt)
  let z (i : Fin (r+1)) := orderOf (perturb n (a (v i)) (b (v i)) i.val)
  let f (i : Fin (r+1)) : ι × Fin (n+1) := (v i,⟨n.gcd (z i),Nat.lt_succ_of_le (Nat.gcd_le_left _ hn)⟩)
  obtain ⟨i,j,hij,e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp [r])
  have bad (i j : Fin (r+1)) (hlt : i < j) (he : f i = f j) : False := by
    have ev : v i = v j := congrArg Prod.fst he
    have eg : n.gcd (z i) = n.gcd (z j) := congrArg (fun w ↦ w.2.val) he
    unfold z at eg
    rw [←ev] at eg
    exact hv i (matching_gcd hn (pair_orders hn (ha (v i)) (b:=b (v i)) hlt) eg)
  rcases lt_or_gt_of_ne hij with h|h
  · exact bad i j h e
  exact bad j i h e.symm

theorem new_order (hn : 0 < n) {a b : A} {m i r : ℕ} (hm : 0 < m) (ha : a^m=1)
    (hb : n * (m * n^r) ∣ orderOf b) (hi : i ≤ r) :
    n ∣ orderOf (perturb n a b i) := by
  let s := orderOf (perturb n a b i)
  have e : (a * b^(n^i))^(m*s) = 1 := by
    rw [mul_comm m,pow_mul]
    exact (congrArg (fun x : A ↦ x^m) (pow_orderOf_eq_one (perturb n a b i))).trans (one_pow _)
  rw [mul_pow,pow_mul a,ha,one_pow,one_mul,←pow_mul] at e
  have h := (hb.trans (orderOf_dvd_of_pow_eq_one e)).trans
    (Nat.mul_dvd_mul_right (Nat.pow_dvd_pow n hi) (m*s))
  rw [show n^r * (m*s) = s * (m * n^r) by ring] at h
  exact Nat.dvd_of_mul_dvd_mul_right (by positivity) h

end BUFM.PositiveBG.GlobalBrauer
end



end


-- BrPrimary
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.GlobalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank LocalBrauer
open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Journal.Residue
open scoped Classical NumberField
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6000
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {d : FiniteReciprocity.{u}} {σ : K →+* ℝ} {c : GK K}

/-- Reduce global injectivity to the norm theorem for a cyclic extension of prime degree. -/
theorem separated_of_prime (h : PrimeVanishing d) : Separated d K := by
  intro a ha hb
  haveI := compact_galois (K:=K)
  haveI : TotallyDisconnectedSpace (GK K) := inferInstanceAs
    (TotallyDisconnectedSpace (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  haveI : T2Space (GK K) := inferInstanceAs
    (T2Space (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  obtain ⟨z,rfl⟩ := onto (twoBoundaries (Sc K)) (ZTwo (Sc K)) a
  apply of_prime_step
  intro U ho p hp θ hl ht hs
  obtain ⟨Z⟩ := Reduction.realization ho
  haveI := compact_galois (K:=Z.E)
  let V := Z.view
  let χ := θ.comp Z.f
  have hc : Continuous Z.f := by
    apply continuous_induced_rng.mpr
    have he : Subtype.val ∘ Z.f = V.emb := funext (fun g ↦ (Z.inclusion g).symm)
    rw [he]
    exact V.continuous
  have hl' : IsLocallyConstant χ := hl.comp_continuous hc
  let z' := pull V.continuous (scChange V) z
  have hs' : Split z' χ.ker := hs.restrict V.continuous (scChange V)
    (fun g hg ↦ ⟨Z.f g,hg,(Z.inclusion g).symm⟩)
  obtain ⟨x,hx⟩ := cyclic_class hl' (ht.comp Z.onto) hs'
  have loc : LocalZero d (qTwo _ z') := LocalZero.restrict ⟨ha,hb⟩ V
  have he := h Z.E p χ hl' (ht.comp Z.onto) x (hx ▸ loc)
  have ht' := (split_top z').mpr (hx.trans he)
  have hm := ht'.descend V.injective (by simp)
  apply hm.smaller
  intro g hg
  obtain ⟨a,rfl⟩ := Z.image.ge hg
  exact ⟨a,trivial,rfl⟩

end BUFM.PositiveBG.GlobalBrauer
end


end


-- BrUnram
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.GlobalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank LocalBrauer
open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Journal.Residue
open scoped Classical NumberField
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6000
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {d : FiniteReciprocity.{u}} {σ : K →+* ℝ} {c : GK K}

open FiniteComparison.FiniteExtensions Carry
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.Induction GlobalArtin
open SinglePlace.Induction.CMNorm
open NormClasses NormClasses.Fundamental CyclicBound
open AlgebraicUnits AlgebraicUnits.Chart
open LocalSymbols LocalSymbols.Comparison
open NumberField Module
open Filter
attribute [local instance] local_top

open IsLocalRing
variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)] [CharZero R]
    [TopologicalSpace R] [CompactSpace R] [T2Space R] [IsTopologicalRing R]
local notation "F₀" => FractionRing R
local notation "G₀" => GK (FractionRing R)
variable {n : ℕ} [NeZero n]

theorem cyclic_relative {H : Subgroup G₀} (ho : IsOpen (H : Set G₀))
    (hi : ∀ g : G₀, ResiduePower R g 1 → g ∈ H) :
    ∃ n : ℕ, ∃ _ : NeZero n, ∃ χ : G₀ →* Multiplicative (ZMod n),
      IsLocallyConstant χ ∧ Function.Surjective χ ∧
      (∀ g : G₀, ResiduePower R g 1 → χ g = 1) ∧ χ.ker ≤ H := by
  obtain ⟨ℓ,hℓ⟩ := CharP.exists (ResidueField R)
  haveI : Fact ℓ.Prime := ⟨CharP.char_is_prime (ResidueField R) ℓ⟩
  obtain ⟨S⟩ := Published.deriveTame ℓ R (TameGeometry.padic_integers ℓ R)
  let ρ : G₀ →* S.D := S.π.comp S.β
  have hρ : Continuous ρ := S.groups.cont.comp S.quotient.continuous
  haveI : CompactSpace G₀ := compact_galois (K:=F₀)
  haveI : TotallyDisconnectedSpace G₀ := inferInstanceAs
    (TotallyDisconnectedSpace (AlgebraicClosure F₀ ≃ₐ[F₀] AlgebraicClosure F₀))
  obtain ⟨t,ht⟩ := S.quotient.surjective S.σ
  have he : ρ t = S.π S.σ := congrArg S.π ht
  have hd : Dense (Subgroup.zpowers (ρ t) : Set S.D) := by rw [he];exact S.groups.unramified
  obtain ⟨n,hn,χ,hl,hu,ha,hk⟩ :=
    cyclic_quotient hρ hd ho (fun g hg ↦ hi g ((S.inertia g).mpr hg))
  exact ⟨n,hn,χ,hl,hu,fun g hg ↦ ha ((S.inertia g).mp hg),hk⟩

theorem unram_zero (D : BareSymbols (R:=R)) {χ : G₀ →* Multiplicative (ZMod n)}
    (hl : IsLocallyConstant χ) (hu : Function.Surjective χ)
    (hi : ∀ g : G₀, ResiduePower R g 1 → χ g = 1) (x : Rˣ) :
    (character χ hl).value (unitsInto R x) = 0 := by
  obtain ⟨A,i,he⟩ := Carry.represent χ hl hu
  have eq : character χ hl = fromLayer A i := by
    have hv : (character χ hl).val = (fromLayer A i).val :=
      funext (fun g ↦ congrArg Multiplicative.toAdd (he g).symm)
    unfold character fromLayer
    congr
  rw [eq]
  apply Carry.norm_zero
  apply (D.finiteLaws.conductor A).mpr _ x
  intro g hg
  exact i.injective ((he g).trans ((hi g hg).trans (map_one i).symm))

end BUFM.PositiveBG.GlobalBrauer
end


end


-- BrReal
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.GlobalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank LocalBrauer
open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Journal.Residue
open scoped Classical NumberField
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6000
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {d : FiniteReciprocity.{u}} {σ : K →+* ℝ} {c : GK K}

open FiniteComparison.FiniteExtensions Carry
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.Induction GlobalArtin
open SinglePlace.Induction.CMNorm
open NormClasses NormClasses.Fundamental CyclicBound
open AlgebraicUnits AlgebraicUnits.Chart
open LocalSymbols LocalSymbols.Comparison
open NumberField Module
open Filter
attribute [local instance] local_top

open CompactSupport.AtReal
variable {n : ℕ} [NeZero n]

theorem val_at_one (χ : Carry.Character K n) : χ.val 1 = 0 := by
  simpa using (χ.law 1 1).symm

theorem carry_inv (χ : Carry.Character K n) (hc : RealLift (realEmb σ) c) (hn : χ.val c ≠ 0) :
    carry χ.val c c = 1 := by
  have h := carry_identity χ.law c c
  rw [hc.square,val_at_one,ZMod.val_zero,zero_add] at h
  have h₁ : 0 < (χ.val c).val := Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr hn)
  have h₂ := ZMod.val_lt (χ.val c)
  have ha : 0 < carry χ.val c c := Nat.pos_of_ne_zero (fun e ↦ by rw [e,mul_zero] at h;omega)
  have hb : carry χ.val c c < 2 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=n)
    rw [h]
    omega
  omega

theorem real_cyclic (χ : Carry.Character K n) (x : Kˣ) (hc : RealLift (realEmb σ) c) :
    realAt σ (χ.value x) = if 0 < σ x.val then 0 else -fraction n (χ.val c) := by
  obtain ⟨ι,hi,he⟩ := hc.lift
  rw [Carry.Character.value,real_apply hc,AtReal.Comparison.brauer_value hc ι he]
  have e₀ : (rest hc.subgroup (χ.classAt x)).val 1 1 = 0 := by
    change (χ.classAt x).val 1 1 = 0
    rw [classAt_apply]
    simp [carry,val_at_one]
  rw [AtReal.entry,e₀,map_zero,sub_zero]
  change (if 0 < (ι (valSc ((χ.classAt x).val c c))).re then _ else _) = _
  rw [classAt_apply]
  by_cases hz : χ.val c = 0
  · have hx : carry χ.val c c = 0 := by simp [carry,hz]
    rw [hx,zero_smul,show valSc (0 : Scalars K) = 1 from rfl,map_one,hz,map_zero]
    simp
  rw [carry_inv χ hc hz,one_smul]
  have hr : (ι (valSc (Additive.ofMul (IntegralBoundary.scalar x) : Scalars K))).re = σ x.val :=
    congrArg Complex.re (hi x.val)
  rw [hr]
  have e : -fraction n (χ.val c) = AtReal.midpoint := by
    have hs : χ.val c + χ.val c = 0 := (χ.law _ _).symm.trans
      ((congrArg χ.val hc.square).trans (val_at_one _))
    apply only_half
    · rw [← neg_add,← map_add,hs,map_zero,neg_zero]
    · rw [neg_ne_zero]
      exact fun h ↦ hz (Catalogue.CompactSecond.FiniteRing.fraction_injective n
        (h.trans (map_zero _).symm))
  rw [e]

def embedding (i : RealHom K) : K →+* ℝ := ((realEquiv K i).property).embedding

theorem emb_eq (i : RealHom K) (x : K) : (embedding i x : ℂ) = i.val x :=
  ((realEquiv K i).property).coe_embedding_apply x

variable {L : Type u} [Field L] [NumberField L] [Algebra K L] [IsGalois K L]

theorem extends_of_mem (V : FieldView K L) (i : RealHom K)
    (hc : RealLift (realEmb (embedding i)) c) (hm : c ∈ V.emb.range) :
    Extends L i := by
  obtain ⟨ι,hi,he⟩ := hc.lift
  let j : Emb L := (ι.comp V.subfield.toRingHom).toRatAlgHom
  have hu : Fundamental.under K j = i.val := by
    apply AlgHom.ext
    intro x
    change ι (V.subfield (algebraMap K L x)) = i.val x
    rw [V.subfield.commutes,hi]
    exact emb_eq i x
  have hj : mate j = j := by
    apply AlgHom.ext
    intro y
    have h := he (V.subfield y)
    change ι (actOn c (V.subfield y)) = _ at h
    rw [(V.mem_range c).mp hm] at h
    exact h.symm
  obtain ⟨s,hs⟩ := align (j:=Fundamental.above L i.val) (hu.trans (above_spec i.val).symm)
  unfold Extends
  rw [← hs]
  exact congrArg (fun k ↦ prolong k s) hj

theorem positive_bad (V : FieldView K L) {χ : Carry.Character K n}
    (hχ : ∀ g, χ.val g = 0 → g ∈ V.emb.range)
    {x : Kˣ} (hz : ∀ σ, realAt σ (χ.value x) = 0) (i : Bad K L) :
    0 < realPart i.val (Infinity.diagonalPart x) := by
  obtain ⟨g,hg⟩ := lift_exists (embedding i.val)
  have h : 0 < embedding i.val x.val := by
    by_contra hn
    have hu := hz (embedding i.val)
    rw [real_cyclic χ x hg,if_neg hn,neg_eq_zero] at hu
    exact i.prop (extends_of_mem V _ hg (hχ g
      (Catalogue.CompactSecond.FiniteRing.fraction_injective n (hu.trans (map_zero _).symm))))
  change 0 < (i.val.val x.val).re
  rwa [← emb_eq,Complex.ofReal_re]

end BUFM.PositiveBG.GlobalBrauer
end


end


-- BrCircle
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.GlobalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank LocalBrauer
open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Journal.Residue
open scoped Classical NumberField
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6000
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {d : FiniteReciprocity.{u}} {σ : K →+* ℝ} {c : GK K}

open FiniteComparison.FiniteExtensions Carry
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.Induction GlobalArtin
open SinglePlace.Induction.CMNorm
open NormClasses NormClasses.Fundamental CyclicBound
open AlgebraicUnits AlgebraicUnits.Chart
open LocalSymbols LocalSymbols.Comparison
open NumberField Module
open Filter
attribute [local instance] local_top

open AddSubgroup
local notation "QZ" => CompactSupport.Circle

theorem fraction_order (n : ℕ) [NeZero n] : addOrderOf (fraction n 1) = n := by
  rw [reciprocal]
  exact AddCircle.addOrderOf_period_div (NeZero.pos _)

theorem circle_pos (x : QZ) : 0 < addOrderOf x := by
  obtain ⟨n,hn,j,e⟩ := fraction_surjective x
  have h : n • x = 0 := by
    have hv := addOrderOf_nsmul_eq_zero (fraction n 1)
    rw [fraction_order] at hv
    rw [e,smul_comm,hv,smul_zero]
  exact Nat.pos_of_dvd_of_pos (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h) (NeZero.pos _)

theorem periodic {n : ℕ} [NeZero n] {x : QZ} (hx : n • x = 0) :
    x ∈ zmultiples (fraction n 1) := by
  induction x using QuotientAddGroup.induction_on with
  | _ a =>
    change n • (a : QZ) = 0 at hx
    rw [←AddCircle.coe_nsmul,AddCircle.coe_eq_zero_iff] at hx
    obtain ⟨m,hm⟩ := hx
    rw [mem_zmultiples_iff,reciprocal]
    refine ⟨m,?_⟩
    rw [←AddCircle.coe_zsmul]
    have h : m • (1/(n:ℚ) : ℚ) = a := by
      rw [zsmul_eq_mul,←mul_div_assoc,←zsmul_eq_mul,hm,nsmul_eq_mul,mul_comm]
      exact mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne _))
    rw [h]

theorem circle_multiple (x y : QZ) (h : addOrderOf x ∣ addOrderOf y) :
    ∃ j : ℤ, j • y = x := by
  let n := addOrderOf y
  haveI : NeZero n := ⟨(circle_pos y).ne'⟩
  haveI : Finite (zmultiples (fraction n 1)) := Nat.finite_of_card_ne_zero
    (by rw [Nat.card_zmultiples,fraction_order];exact NeZero.ne _)
  have he : zmultiples y = zmultiples (fraction n 1) :=
    AddSubgroup.eq_of_le_of_card_ge
      (zmultiples_le.mpr (periodic (addOrderOf_nsmul_eq_zero y))) (by
        rw [Nat.card_zmultiples,Nat.card_zmultiples,fraction_order])
  rw [←mem_zmultiples_iff,he]
  exact periodic (addOrderOf_dvd_iff_nsmul_eq_zero.mp h)

theorem order_fraction {H : Type*} [Group H] {m : ℕ} [NeZero m]
    (i : H ≃* Multiplicative (ZMod m)) (a : H) :
    addOrderOf (-fraction m (i a).toAdd) = orderOf a := by
  rw [addOrderOf_neg,addOrderOf_injective _
    (Catalogue.CompactSecond.FiniteRing.fraction_injective m),←i.orderOf_eq a]
  rfl

end BUFM.PositiveBG.GlobalBrauer
end



end


-- BrFinite
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.GlobalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank LocalBrauer
open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Journal.Residue
open scoped Classical NumberField
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6000
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {d : FiniteReciprocity.{u}} {σ : K →+* ℝ} {c : GK K}

open FiniteComparison.FiniteExtensions Carry
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.Induction GlobalArtin
open SinglePlace.Induction.CMNorm
open NormClasses NormClasses.Fundamental CyclicBound
open AlgebraicUnits AlgebraicUnits.Chart
open LocalSymbols LocalSymbols.Comparison
open NumberField Module
open Filter
attribute [local instance] local_top

variable {n : ℕ} [NeZero n] {H : Type u} [CommGroup H] {q : GK K →* H}

theorem formula {A : CompleteSymbol (O v)} (I : AtCompletion.LocalTrace A)
    (h : Above w v) (C : Chart v w) (χ : Carry.Character K n) (x : Kˣ)
    (ψ : TopologicalAbelianization (Loc v) →* Multiplicative (ZMod n))
    (hψ : ∀ g, (ψ (NormSymbol.projection _ g)).toAdd = χ.val (C.ρ g)) :
    AtCompletion.induced I C h (qTwo _ (rest (decomp w) (χ.classAt x))) =
    -fraction n (ψ (A.art (localization v x))).toAdd := by
  let a := localization v x
  let u := IntegralBoundary.scalar x
  have hu (g : decomp w) : actOn g.val u.val = u.val := (actOn g.val).commutes _
  let t := χ.val ∘ (decomp w).subtype
  have ht : IsLocallyConstant t := χ.lc.comp_continuous continuous_subtype_val
  have he : ∀ g k, t (g*k) = t g + t k := fun g k ↦ χ.law _ _
  have eh : (AtCompletion.coeff v a).val = C.i u.val := (C.onK x.val).symm
  have hmap := ScalarMap.cyclic_formula (l:=(decomp w).subtype) (r:=AtCompletion.identity v)
    (e:=C.onto h) C.i (C.compatibility h) u hu (AtCompletion.coeff v a)
      (AtCompletion.fixed a) eh t ht he
  exact (congrArg I.inv hmap).trans
    (I.artin a n (t ∘ C.onto h) (ht.comp_continuous (C.onto h).continuous)
      (fun g k ↦ (congrArg t (map_mul _ g k)).trans (he _ _)) ψ hψ)

theorem cyclic_at (d : FiniteReciprocity.{u}) (v : Place K)
    (hq : IsLocallyConstant q) (i : H →* Multiplicative (ZMod n)) (x : Kˣ) :
    finiteAt d v ((character (i.comp q) (hq.comp i)).value x) =
      -fraction n (i (localValue d.every.theorems.fields.allFields hq v (localization v x))).toAdd := by
  let h := (prime_above v).choose_spec
  let C := (chart_exists h).some
  let P := d.every.theorems.fields.allFields
  let D := traces d v
  let χ := character (i.comp q) (hq.comp i)
  obtain ⟨ψ,_,hψ⟩ := Global.abelian (χ:=q.comp C.ρ) (hq.comp_continuous C.cont)
  have hN : P.FiniteNorm := d.every.theorems.fields.test.norm
  have hc : P.localMap (O v) = D.C := CompleteSymbol.PrimeTest.unique hN.prime_test D.test
  have hv : localValue P hq v = ψ.comp D.C.art :=
    (evaluate_eq (P:=P) hq C (c:=ψ) hψ).trans (congrArg (fun A ↦ ψ.comp A.art) hc)
  have hf := formula (AtCompletion.geometric D.pair) h C χ x (i.comp ψ)
    (fun g ↦ congrArg (fun y ↦ (i y).toAdd) (hψ g))
  exact (finite_apply d h (χ.classAt x)).trans
    (hf.trans (congrArg (fun z ↦ -fraction n (i z).toAdd) (DFunLike.congr_fun hv (localization v x)).symm))

theorem cyclic_zero (d : FiniteReciprocity.{u}) (v : Place K)
    (hq : IsLocallyConstant q) (i : H ≃* Multiplicative (ZMod n)) (x : Kˣ) :
    finiteAt d v ((character (i.toMonoidHom.comp q) (hq.comp i)).value x) = 0 ↔
      localValue d.every.theorems.fields.allFields hq v (localization v x) = 1 := by
  rw [cyclic_at d v hq i.toMonoidHom,neg_eq_zero,← map_zero (fraction n),
      (Catalogue.CompactSecond.FiniteRing.fraction_injective n).eq_iff]
  exact (Multiplicative.toAdd.injective.eq_iff (b:=(1 : Multiplicative (ZMod n)))).trans
    (i.map_eq_one_iff)

end BUFM.PositiveBG.GlobalBrauer
end


end


-- BrMany
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.GlobalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank LocalBrauer
open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Journal.Residue
open scoped Classical NumberField
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6000
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {d : FiniteReciprocity.{u}} {σ : K →+* ℝ} {c : GK K}

open FiniteComparison.FiniteExtensions Carry
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.Induction GlobalArtin
open SinglePlace.Induction.CMNorm
open NormClasses NormClasses.Fundamental CyclicBound
open AlgebraicUnits AlgebraicUnits.Chart
open LocalSymbols LocalSymbols.Comparison
open NumberField Module
open Filter
attribute [local instance] local_top

theorem simultaneous (d : FiniteReciprocity.{u}) {n : ℕ} (hn : 0 < n)
    (S : Finset (Place K)) :
    ∃ χ : GK K →* (AlgebraicClosure K)ˣ, IsLocallyConstant χ ∧
      ∀ v ∈ S, n ∣ orderOf (χ (symbolLift d v)) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,IsLocallyConstant.one,by simp⟩
  | @insert v S hv ih =>
    obtain ⟨a,ha,hs⟩ := ih
    haveI := finite_image ha
    let m := Nat.card a.range
    have hm : 0 < m := Nat.card_pos
    let r := Fintype.card (↥S) * (n+1)
    obtain ⟨b,hb,he⟩ := one_value d v (m:=n * (m * n^r)) (by positivity)
    obtain ⟨i,hi,hh⟩ := many_orders hn (fun w : ↥S ↦ a (symbolLift d w.val))
      (fun w ↦ b (symbolLift d w.val)) (fun w ↦ hs _ w.property)
    refine ⟨a * b^(n^i),ha.mul (hb.comp (fun x ↦ x^(n^i))),?_⟩
    intro w hw
    rw [MonoidHom.mul_apply,MonoidHom.pow_apply]
    rcases Finset.mem_insert.mp hw with h|h
    · subst w
      have hpow : a (symbolLift d v)^m = 1 := congrArg Subtype.val
        (show a.rangeRestrict (symbolLift d v) ^ m = 1 from pow_card_eq_one')
      exact new_order hn hm hpow he hi
    · exact hh ⟨w,h⟩

theorem sign_adjust {H : Type*} [CommGroup H] {a b : H} {n : ℕ}
    (ha : n*4 ∣ orderOf a) (hb : b^2 = 1) : n ∣ orderOf (a^2*b) := by
  let s := orderOf (a^2*b)
  have he : (a^2*b)^(2*s) = 1 := by
    rw [mul_comm 2,pow_mul,pow_orderOf_eq_one,one_pow]
  rw [mul_pow,pow_mul b,hb,one_pow,mul_one,←pow_mul,←mul_assoc,show 2*2=4 by decide] at he
  rw [mul_comm] at ha
  exact Nat.dvd_of_mul_dvd_mul_left (by decide) (ha.trans (orderOf_dvd_of_pow_eq_one he))

end BUFM.PositiveBG.GlobalBrauer
end

end


-- BrNorm
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.GlobalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank LocalBrauer
open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Journal.Residue
open scoped Classical NumberField
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6000
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {d : FiniteReciprocity.{u}} {σ : K →+* ℝ} {c : GK K}

open FiniteComparison.FiniteExtensions Carry
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.Induction GlobalArtin
open SinglePlace.Induction.CMNorm
open NormClasses NormClasses.Fundamental CyclicBound
open AlgebraicUnits AlgebraicUnits.Chart
open LocalSymbols LocalSymbols.Comparison
open NumberField Module
open Filter
attribute [local instance] local_top

open LocalBase
open FiniteUnits IdeleBase ConjugateArtin IdeleOrder
variable {L : Type u} [Field L] [NumberField L] [Algebra K L] [IsGalois K L]

/-- The cyclic norm criterion with the finite and real conditions kept separate. -/
theorem hasse_prime (D : EveryField.{u}) (V : FieldView K L) (hp : (finrank K L).Prime)
    (x : Kˣ) (hr : ∀ i : Bad K L, 0 < realPart i.val (Infinity.diagonalPart x))
    (hf : letI : CommGroup (L ≃ₐ[K] L) :=
        { (inferInstance : Group (L ≃ₐ[K] L)) with mul_comm := commutative_prime hp }
      ∀ v, localValue D.theorems.fields.allFields (restrict_locally V) v (localization v x) = 1) :
    ∃ a : Lˣ, nr K L a = x := by
  have hc : commutative K L := commutative_prime hp
  letI : CommGroup (L ≃ₐ[K] L) := { (inferInstance : Group (L ≃ₐ[K] L)) with mul_comm := hc }
  let A := (IdeleOrder.support (SinglePlace.Induction.diagonal K x)).toFinset
  obtain ⟨S,T,ha,_,h,u,c,t⟩ := spread_large D hc A ∅
  have hs : x ∈ unitsAt S := by
    intro v hv
    exact Classical.byContradiction fun e ↦ hv (ha
      ((IdeleOrder.support (SinglePlace.Induction.diagonal K x)).mem_toFinset.mpr e))
  let f (v : Place K) := localValue D.theorems.fields.allFields (restrict_locally V) v
  have e : Projection L S (imageMap f L S) := by
    apply CyclicBound.projection f hp
    · intro v
      exact congrArg (fun H : Subgroup (L ≃ₐ[K] L) ↦ Nat.card ↥H)
        (local_range D V hc (below_top L v))
    intro v
    exact local_kernel D V (restrict_locally V) (Step.kernel V) (below_top L v)
  have hm : (⟨x,hs⟩ : unitsAt S) ∈ (h.norm u).range := by
    rw [← e.hasse hp h u c t (CyclicBound.prime_bound D K L hp)]
    change imageMap f L S (Infinity.principal K x) = 1
    refine Prod.ext (funext fun i ↦ ?_) (funext fun v ↦ Subtype.ext ?_)
    · exact if_pos (hr i)
    · exact (congrArg (f v.val) (Fundamental.local_principal _ x)).trans (hf v.val)
  obtain ⟨a,he⟩ := hm
  exact ⟨a.val,congrArg Subtype.val he⟩

end BUFM.PositiveBG.GlobalBrauer
end




end


-- BrSign
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.GlobalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank LocalBrauer
open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Journal.Residue
open scoped Classical NumberField
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6000
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {d : FiniteReciprocity.{u}} {σ : K →+* ℝ} {c : GK K}

open FiniteComparison.FiniteExtensions Carry
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.Induction GlobalArtin
open SinglePlace.Induction.CMNorm
open NormClasses NormClasses.Fundamental CyclicBound
open AlgebraicUnits AlgebraicUnits.Chart
open LocalSymbols LocalSymbols.Comparison
open NumberField Module
open Filter
attribute [local instance] local_top

/-- The quadratic character detecting all real primes. -/
theorem sign_exists (K : Type u) [Field K] [NumberField K] :
    ∃ χ : GK K →* (AlgebraicClosure K)ˣ, IsLocallyConstant χ ∧ (∀ g, χ g ^ 2 = 1) ∧
      ∀ (σ : K →+* ℝ) (g : GK K), RealLift (realEmb σ) g → χ g ≠ 1 := by
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure K) (n:=2) (by decide)
  have hn : t ≠ 0 := by intro h; simp [h] at ht
  let f (z : AlgebraicClosure K) : (AlgebraicClosure K)ˣ := if z = t then 1 else -1
  have hfix (g : GK K) (x : AlgebraicClosure K) : actOn g (f x).val = (f x).val := by
    unfold f
    split <;> simp
  have he (g : GK K) : (f (actOn g t)).val * t = actOn g t := by
    have hx : actOn g t ^ 2 = t ^ 2 := by rw [← map_pow,ht,map_neg,map_one]
    unfold f
    split
    · next h => simp [h]
    · next h => simp [(sq_eq_sq_iff_eq_or_eq_neg.mp hx).resolve_left h]
  let χ : GK K →* (AlgebraicClosure K)ˣ := {
    toFun g := f (actOn g t)
    map_one' := if_pos rfl
    map_mul' g h := by
      apply Units.ext
      apply mul_right_cancel₀ hn
      rw [he,Units.val_mul,mul_comm (f (actOn g t)).val,mul_assoc,he,←hfix g (actOn h t),←map_mul,he]
      rfl }
  refine ⟨χ,(radical_lc t).comp f,fun g ↦ ?_,fun σ g hg h ↦ ?_⟩
  · change f _ ^ 2 = 1
    unfold f
    split <;> simp
  obtain ⟨ι,_,hi⟩ := hg.lift
  have hm := he g
  change (χ g).val * t = _ at hm
  rw [h,Units.val_one,one_mul] at hm
  have hx : ι t ^ 2 = Complex.I ^ 2 := by rw [←map_pow,ht,map_neg,map_one,Complex.I_sq]
  have hcon : star (ι t) = ι t := (hi t).symm.trans (congrArg ι hm.symm)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx with h|h <;>
    apply_fun Complex.im at hcon <;> simp [h,Complex.star_def] at hcon <;> norm_num at hcon

end BUFM.PositiveBG.GlobalBrauer
end



end


-- BrUnits
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.GlobalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank LocalBrauer
open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Journal.Residue
open scoped Classical NumberField
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6000
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {d : FiniteReciprocity.{u}} {σ : K →+* ℝ} {c : GK K}

open FiniteComparison.FiniteExtensions Carry
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.Induction GlobalArtin
open SinglePlace.Induction.CMNorm
open NormClasses NormClasses.Fundamental CyclicBound
open AlgebraicUnits AlgebraicUnits.Chart
open LocalSymbols LocalSymbols.Comparison
open NumberField Module
open Filter
attribute [local instance] local_top

open IsLocalRing
variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)] [CharZero R]
    [TopologicalSpace R] [CompactSpace R] [T2Space R] [IsTopologicalRing R]
local notation "F₀" => FractionRing R
local notation "G₀" => GK (FractionRing R)
variable {n : ℕ} [NeZero n]

theorem IntegralPair.sum {E : Type u} [Field E] [Algebra R (AlgebraicClosure E)]
    {ι : Type*} (s : Finset ι) (a : ι → Scalars E) (h : ∀ i, IntegralPair (R:=R) (a i)) :
    IntegralPair (R:=R) (∑ i ∈ s, a i) := by
  constructor
  · rw [Carry.sum_sc]
    exact IsIntegral.prod _ (fun i _ ↦ (h i).1)
  · rw [←Finset.sum_neg_distrib,Carry.sum_sc]
    exact IsIntegral.prod _ (fun i _ ↦ (h i).2)

theorem base_unit (a : F₀ˣ)
    (h : IntegralPair (R:=R) (Additive.ofMul (IntegralBoundary.scalar a) : Scalars F₀)) :
    ∃ x : Rˣ, unitsInto R x = a := by
  have hf (x : F₀) (hx : IsIntegral R (algebraMap F₀ (AlgebraicClosure F₀) x)) :
      ∃ y : R, algebraMap R F₀ y = x :=
    IsIntegrallyClosed.isIntegral_iff.mp
      ((isIntegral_algebraMap_iff (algebraMap F₀ (AlgebraicClosure F₀)).injective).mp hx)
  obtain ⟨x,hx⟩ := hf a.val h.1
  obtain ⟨y,hy⟩ := hf (a⁻¹).val h.2
  have he : x*y = 1 := IsFractionRing.injective R F₀ (by rw [map_mul,hx,hy,Units.mul_inv,map_one])
  exact ⟨⟨x,y,he,(mul_comm _ _).trans he⟩,Units.ext hx⟩


theorem vanish (D : BareSymbols (R:=R)) (z : ZTwo (Sc F₀)) {H : Subgroup G₀}
    (ho : IsOpen (H : Set G₀)) (hr : Relative z H)
    (hi : ∀ g : G₀, ResiduePower R g 1 → g ∈ H)
    (hu : ∀ g h, IntegralPair (R:=R) (z.val g h)) : qTwo _ z = 0 := by
  obtain ⟨m,hm,χ,hl,hs,hχ,hk⟩ := cyclic_relative ho hi
  have hrel : Relative z χ.ker := ⟨fun g h hh ↦ hr.right g h (hk hh),
    fun h g hh ↦ hr.left h g (hk hh)⟩
  obtain ⟨t,ht⟩ := hs (.ofAdd 1)
  have ht' : (χ t).toAdd = 1 := congrArg Multiplicative.toAdd ht
  obtain ⟨x,hx⟩ := from_base _ (hrel.fixed_sum ht')
  let b := LocalBrauer.row (n:=m) z t
  have hu' : IntegralPair (R:=R) (partialSum b m) :=
    IntegralPair.sum (Finset.range m) (fun j : ℕ ↦ b j) (fun j ↦ hu _ _)
  rw [hx] at hu'
  obtain ⟨u,heu⟩ := base_unit x hu'
  refine Eq.trans ?_ ((congrArg (character χ hl).value heu.symm).trans (unram_zero D hl hs hχ u))
  rw [Character.value,←sub_eq_zero,←map_sub,qTwo,zero_iff]
  refine ⟨fun g ↦ -partialSum b (χ g).toAdd.val,hl.comp (fun a ↦ -partialSum b a.toAdd.val),?_⟩
  funext g h
  change z.val g h - ((character χ hl).classAt x).val g h = _
  rw [classAt_apply,←hx]
  exact hrel.formula ht' g h

end BUFM.PositiveBG.GlobalBrauer
end



end


-- BrNegative
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.PositiveBG.GlobalBrauer
open Primes Reduction CompactSupport CompactSupport.Segment LocalRank LocalBrauer
open NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open Journal.Residue
open scoped Classical NumberField
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6000
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}
    {d : FiniteReciprocity.{u}} {σ : K →+* ℝ} {c : GK K}

open FiniteComparison.FiniteExtensions Carry
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.Induction GlobalArtin
open SinglePlace.Induction.CMNorm
open NormClasses NormClasses.Fundamental CyclicBound
open AlgebraicUnits AlgebraicUnits.Chart
open LocalSymbols LocalSymbols.Comparison
open NumberField Module
open Filter
attribute [local instance] local_top

open NumberField.ComplexEmbedding

def SingleNeg (σ : K →+* ℝ) (x : Kˣ) : Prop :=
  σ x.val < 0 ∧ ∀ τ : K →+* ℝ, τ ≠ σ → 0 < τ x.val

theorem single_exists (σ : K →+* ℝ) : ∃ x : Kˣ, SingleNeg σ x := by
  obtain ⟨x,hx⟩ := prescribed_signs {σ}
  exact ⟨x,(hx σ).1 (Finset.mem_singleton_self _),fun τ ht ↦ (hx τ).2 (by simpa using ht)⟩

theorem norm_negative {x : Kˣ} (h : SingleNeg σ x) :
    (signedNorm K x).val < 0 := by
  let e : Emb K ≃ Emb K := ⟨mate,mate,twice,twice⟩
  let f (j : Emb K) := (if j = complexify σ then (-1 : ℂ) else 1) * j x.val
  have hf (i : Emb K) : f (e i) = starRingEnd ℂ (f i) := by
    have he : e i = complexify σ ↔ i = complexify σ := by
      rw [←show e (complexify σ) = complexify σ from complexify_mate σ,e.apply_eq_iff_eq]
      rw [show e (complexify σ) = complexify σ from complexify_mate σ]
    simp only [f,he,map_mul]
    split <;> simp <;> rfl
  have hr (i : Emb K) (hi : e i = i) : ∃ y : ℝ, 0 ≤ y ∧ (y : ℂ) = f i := by
    dsimp only [f]
    split
    · next he => exact ⟨-σ x.val,neg_nonneg.mpr h.1.le,by rw [he,Complex.ofReal_neg,neg_one_mul];rfl⟩
    · next he =>
      let s : RealHom K := ⟨i,hi⟩
      have ht : embedding s ≠ σ := by
        intro ht
        apply he
        exact AlgHom.ext (fun a ↦ (emb_eq s a).symm.trans (by rw [ht];rfl))
      exact ⟨_,(h.2 _ ht).le,(emb_eq s _).trans (one_mul _).symm⟩
  obtain ⟨z,hz⟩ := Cyclotomy.positive_product e twice f hf hr
  unfold f at hz
  rw [Finset.prod_mul_distrib,Finset.prod_ite_eq',if_pos (Finset.mem_univ _),
    neg_one_mul,←Algebra.norm_eq_prod_embeddings,Complex.mul_conj] at hz
  have he : ((-(Algebra.norm ℚ x.val) : ℚ) : ℝ) = Complex.normSq z := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_ratCast,Rat.cast_neg]
    exact hz
  have hp : 0 ≤ -(Algebra.norm ℚ x.val) :=
    Rat.cast_nonneg (K:=ℝ) |>.mp (he.symm ▸ Complex.normSq_nonneg _)
  exact lt_of_le_of_ne (neg_nonneg.mp hp) ((signedNorm K x).ne_zero)

end BUFM.PositiveBG.GlobalBrauer
end



end
