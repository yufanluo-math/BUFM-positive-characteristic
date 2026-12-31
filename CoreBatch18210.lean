import CoreBatch18192
import CoreBatch18205
import CoreBatch10554
import CoreBatch18184
import CoreBatch18101
import CoreBatch18200
import CoreBatch10566
import CoreBatch16198
import CFBuffer
import DPeriodValue


-- LCWitness
section



/-! # A lift of the Artin image of a norm of a uniformizer -/
noncomputable section
namespace BUFM.LocalNorm
open Primes PositiveBG Reduction PositiveBG.PlaceRing.DirectArtin
open AlgebraicUnits PadicField IsLocalRing
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 450000
set_option maxRecDepth 5200
set_option linter.unusedSectionVars false
universe u

variable {p : ℕ} [Fact p.Prime] {K Ω : Type u} [Field K] [Algebra ℚ_[p] K]
  [FiniteDimensional ℚ_[p] K] [Field Ω] [Algebra K Ω] [Algebra ℚ_[p] Ω]
  [IsScalarTower ℚ_[p] K Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic ℚ_[p] Ω]

theorem artin_lift (x : Kˣ) (hx : v p (x : K) = 1) :
    ∃ σ : Ω ≃ₐ[K] Ω, QuotientGroup.mk σ = arithFrob p K Ω ∧
      ∀ y : maxAbelian K Ω, σ y = artin p K Ω x y := by
  haveI := normal_of_isAlgClosed p K Ω
  obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective Ω (artin p K Ω x)
  have he : ∀ y : maxAbelian K Ω, σ y = artin p K Ω x y := by
    intro y
    rw [← hσ]
    exact (AlgEquiv.restrictNormalHom_apply _ σ y).symm
  exact ⟨σ, mk_eq_arithFrob_of_artin x hx σ he, he⟩

theorem norm_lift (E B : IntermediateField K Ω) [FiniteDimensional K E]
    [FiniteDimensional K B] [IsAbelianGalois K B]
    (x : Eˣ) (hx : v p (x : E) = 1) :
    ∃ σ : Ω ≃ₐ[E] Ω, QuotientGroup.mk σ = arithFrob p E Ω ∧
      ∀ z : B, σ z.val = (abRec p B (normU E x) z).val := by
  obtain ⟨σ, hσ, he⟩ := artin_lift (Ω := Ω) x hx
  refine ⟨σ, hσ, ?_⟩
  intro z
  let z' : maxAbelian K Ω := ⟨z, le_maxAbelian ⟨B, inferInstance, inferInstance⟩ z.property⟩
  exact (he ⟨z', maxAbelian_le_baseChange E z'.property⟩).trans
    ((artin_baseChange (p := p) E x z').trans (artin_apply (p := p) (normU E x) B z.val z.property))

variable [Algebra ℤ_[p] K] [IsScalarTower ℤ_[p] ℚ_[p] K]
  {S : Type u} [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
  [IsAdicComplete (maximalIdeal S) S] [Algebra K (FractionRing S)] [FiniteDimensional K (FractionRing S)]

theorem witness (J : FieldView K (FractionRing S))
    (hi : letI := ((rangeEquiv J).toRingHom.comp (algebraMap S (FractionRing S))).toAlgebra
          IsIntegralClosure S ℤ_[p] J.subfield.fieldRange)
    (B : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K B]
    [IsAbelianGalois K B] {y : S} (hy : Irreducible y) (u : (FractionRing S)ˣ)
    (hu : u.val = algebraMap S _ y) :
    ∃ γ : LocalGroup S, ResiduePower S γ (Nat.card (ResidueField S)) ∧
      ∀ z : B, actOn (J.emb γ) z.val = (abRec p B (Units.map (Algebra.norm K) u) z).val := by
  haveI : FiniteDimensional K J.subfield.fieldRange :=
    Module.Finite.equiv (rangeEquiv J).toLinearEquiv
  haveI : Algebra.IsAlgebraic ℚ_[p] (AlgebraicClosure K) :=
    Algebra.IsAlgebraic.trans ℚ_[p] K (AlgebraicClosure K)
  letI := ((rangeEquiv J).toRingHom.comp (algebraMap S (FractionRing S))).toAlgebra
  haveI := towerIntegral (p := p) J.subfield.fieldRange
  haveI : IsIntegralClosure S ℤ_[p] J.subfield.fieldRange := hi
  let x := Units.map (rangeEquiv J).toMonoidHom u
  have hx : v p (x : J.subfield.fieldRange) = 1 := by
    change v p (rangeEquiv J u.val) = 1
    rw [hu]
    exact v_model p J.subfield.fieldRange S hy
  have hn : normU J.subfield.fieldRange x = Units.map (Algebra.norm K) u :=
    Units.ext (Algebra.norm_eq_of_algEquiv (rangeEquiv J) u.val)
  obtain ⟨σ, hσ, he⟩ := norm_lift J.subfield.fieldRange B x hx
  obtain ⟨γ, hγ, hq⟩ := transfer J hi σ hσ
  refine ⟨γ, hq, ?_⟩
  intro z
  rw [hγ, ← hn]
  exact he z

end BUFM.LocalNorm
end


end


-- KDCollect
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
open Primes Reduction LocalBrauer
open Primes.NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open NumberField Module IntermediateField InfiniteGalois Slice
namespace Earth
attribute [local instance] local_top
variable {K F : Type u} [Field K] [Field F] [NumberField K] [NumberField F] [Algebra K F]
variable [T2Space G] {S : Set (Place K)} {π : GK K →* G}
    {H : Subgroup G} {V : FieldView K F} {p : ℕ} [Fact p.Prime]
set_option maxHeartbeats 370000
open GlobalBrauer GlobalBrauer.KRam
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global.NormClasses.Fundamental
open scoped NumberField
open ConjugateArtin SinglePlace.BaseChange.Conjugation
variable {E : Type u} [Group E] {σ : E →* RingAut K}
abbrev RealSites (K : Type u) [Field K] (p : ℕ) := {ρ : K →+* ℝ // p = 2}

def siteAction (σ : E →* RingAut K) (p : ℕ) : MulAction E (RealSites K p) where
  smul g χ := ⟨χ.val.comp (σ g⁻¹).toRingHom,χ.prop⟩
  one_smul χ := Subtype.ext (by change χ.val.comp (σ 1⁻¹).toRingHom = _;rw [inv_one,map_one]; rfl)
  mul_smul g j χ := Subtype.ext (by
    change χ.val.comp (σ (g*j)⁻¹).toRingHom = _
    rw [mul_inv_rev,map_mul]; rfl)

abbrev Vals (S : Set (Place K)) (p : ℕ) := (S → ZMod p) × (RealSites K p → ZMod p)

def Stable.targets (s : Stable S σ) (p : ℕ) : Action E (Vals S p) :=
  letI := s.within
  letI := siteAction σ p
  Signed.pair (Orbit.base E S (ZMod p)) (Orbit.base E (RealSites K p) (ZMod p))

lemma targets_killed (S : Set (Place K)) [Finite S] (p : ℕ) [Fact p.Prime] :
    Killed p (Vals S p) :=
  fun x => Prod.ext (Orbit.base_k _ x.1) (Orbit.base_k _ x.2)

def total (S : Set (Place K)) [Finite S] (p : ℕ) : Vals S p →+ Dvr.digit.{u} p :=
  letI := Fintype.ofFinite S
  letI := Fintype.ofFinite (RealSites K p)
  AddMonoidHom.mk' (fun v _ => (∑ t, v.1 t) + (∑ χ, v.2 χ))
    (fun x y => funext fun _ => by
      simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,Finset.sum_add_distrib]
      abel)

lemma total_at [Finite S] [Fintype S] [Fintype (RealSites K p)] (v : Vals S p)
    (a : PUnit.{u+1}) : total S p v a = (∑ t, v.1 t) + (∑ χ, v.2 χ) := by
  change @Finset.sum S _ _ (@Finset.univ S (Fintype.ofFinite S)) v.1 + @Finset.sum (RealSites K p) _ _ (@Finset.univ (RealSites K p) (Fintype.ofFinite _)) v.2 = _
  rw [Subsingleton.elim (Fintype.ofFinite S) (inferInstance : Fintype S),
    Subsingleton.elim (Fintype.ofFinite (RealSites K p)) (inferInstance : Fintype (RealSites K p))]

lemma total_onto (S : Set (Place K)) [Finite S] (hp : ContainsP S p) :
    Function.Surjective (total S p) := by
  letI := Fintype.ofFinite S
  letI := Fintype.ofFinite (RealSites K p)
  obtain ⟨v,hv⟩ := FieldView.place_over K p
  let t : S := ⟨v,hp v hv.1⟩
  intro y
  refine ⟨(fun x => if x=t then y PUnit.unit else 0,0),funext fun a => ?_⟩
  rw [total_at]
  simp

lemma Stable.total_eq (s : Stable S σ) [Finite S] :
    LocalRank.Equivariant (s.targets p) (LocalRank.trivial E _) (total S p) := by
  letI := s.within
  letI := siteAction σ p
  letI := Fintype.ofFinite S
  letI := Fintype.ofFinite (RealSites K p)
  intro g v
  funext a
  change total S p (s.targets p g v) a = total S p v a
  rw [total_at,total_at]
  exact congrArg₂ (· + ·) (Fintype.sum_equiv (MulAction.toPerm g⁻¹) _ _ fun _ => rfl)
    (Fintype.sum_equiv (MulAction.toPerm g⁻¹) _ _ fun _ => rfl)
end Earth
end BUFM.PositiveBG.Signed
end

end


-- KDRows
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
open Primes Reduction LocalBrauer
open Primes.NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open NumberField Module IntermediateField InfiniteGalois Slice
namespace Earth
attribute [local instance] local_top
variable {K F : Type u} [Field K] [Field F] [NumberField K] [NumberField F] [Algebra K F]
variable [T2Space G] {S : Set (Place K)} {π : GK K →* G}
    {H : Subgroup G} {V : FieldView K F} {p : ℕ} [Fact p.Prime]
set_option maxHeartbeats 370000
open GlobalBrauer GlobalBrauer.KRam
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global.NormClasses.Fundamental
open scoped NumberField
open ConjugateArtin SinglePlace.BaseChange.Conjugation
variable {E : Type u} [Group E] {σ : E →* RingAut K}
open scoped BigOperators
variable {X : Type u} [AddCommGroup X] {d : FiniteReciprocity.{u}} 
def code (p : ℕ) [Fact p.Prime] : ZMod p →+ CompactSupport.Circle :=
  (tors p _).subtype.comp (Mirror.basis (Complete.circle_card p)).symm.toAddMonoidHom

lemma code_inj (p : ℕ) [Fact p.Prime] : Function.Injective (code p) :=
  Subtype.val_injective.comp (Mirror.basis (Complete.circle_card p)).symm.injective

lemma code_zero (z : ZMod p) : code p z = 0 ↔ z = 0 :=
  map_eq_zero_iff _ (code_inj p)

lemma code_k (z : ZMod p) : p • code p z = 0 := by
  rw [← map_nsmul,nsmul_eq_mul,ZMod.natCast_self,zero_mul,map_zero]

def decode (p : ℕ) [Fact p.Prime] (f : X →+ CompactSupport.Circle)
    (h : ∀ x, p • f x = 0) : X →+ ZMod p :=
  (Mirror.basis (Complete.circle_card p)).toAddMonoidHom.comp
    (f.codRestrict _ (fun x => h x))

lemma code_decode (f : X →+ CompactSupport.Circle)
    (h : ∀ x, p • f x = 0) (x : X) : code p (decode p f h x) = f x :=
  congrArg Subtype.val ((Mirror.basis (Complete.circle_card p)).symm_apply_apply
    (⟨f x,h x⟩ : tors p CompactSupport.Circle))

def fin_row (v : Vals S p) (t : Place K) : CompactSupport.Circle :=
  if h : t ∈ S then code p (v.1 ⟨t,h⟩) else 0

def real_row (v : Vals S p) (χ : K →+* ℝ) : CompactSupport.Circle :=
  if h : p = 2 then code p (v.2 ⟨χ,h⟩) else 0

lemma fin_inside (v : Vals S p) (t : S) : fin_row v t.val = code p (v.1 t) :=
  dif_pos t.property

lemma fin_outside (v : Vals S p) (t : Place K) (ht : t ∉ S) : fin_row v t = 0 :=
  dif_neg ht

lemma real_inside (v : Vals S p) (χ : RealSites K p) :
    real_row v χ.val = code p (v.2 χ) := dif_pos χ.property

lemma real_period_row (v : Vals S p) (χ : K →+* ℝ) :
    (2:ℕ) • real_row v χ = 0 := by
  by_cases h : p = 2
  · rw [← h,real_inside v ⟨χ,h⟩,code_k]
  rw [real_row,dif_neg h,smul_zero]

lemma rows_inj (v w : Vals S p) (a : ∀ t, fin_row v t = fin_row w t)
    (b : ∀ χ, real_row v χ = real_row w χ) : v = w :=
  Prod.ext (funext fun t => code_inj p (by rw [← fin_inside,← fin_inside,a]))
    (funext fun χ => code_inj p (by rw [← real_inside,← real_inside,b]))

lemma sum_real (v : Vals S p) [Fintype (RealSites K p)] :
    (∑ χ, real_row v χ) = code p (∑ χ, v.2 χ) := by
  by_cases hp : p = 2
  · let e : RealSites K p ≃ (K →+* ℝ) := ⟨Subtype.val,fun χ => ⟨χ,hp⟩,fun _ => rfl,fun _ => rfl⟩
    rw [map_sum]
    exact (Fintype.sum_equiv e _ _ fun χ => (real_inside v χ).symm).symm
  haveI : IsEmpty (RealSites K p) := ⟨fun χ => hp χ.property⟩
  simp [real_row,hp]

lemma sum_fin (v : Vals S p) [Fintype S] :
    (∑ t ∈ S.toFinset, fin_row v t) = code p (∑ t, v.1 t) := by
  rw [map_sum]
  exact (Finset.sum_subtype S.toFinset (fun t => Set.mem_toFinset) _).trans
    (Finset.sum_congr rfl fun t _ => fin_inside v t)

lemma total_rule [Finite S] [Fintype S] (v : Vals S p) : total S p v = 0 ↔
    (∑ t ∈ S.toFinset, fin_row v t) + (∑ χ, real_row v χ) = 0 := by
  letI := Fintype.ofFinite (RealSites K p)
  rw [sum_fin,sum_real,← map_add,code_zero,← total_at v PUnit.unit]
  exact ⟨fun h => congrFun h _, fun h => funext fun _ => h⟩
end Earth
end BUFM.PositiveBG.Signed
end

end


-- KDReadings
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
open Primes Reduction LocalBrauer
open Primes.NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open NumberField Module IntermediateField InfiniteGalois Slice
namespace Earth
attribute [local instance] local_top
variable {K F : Type u} [Field K] [Field F] [NumberField K] [NumberField F] [Algebra K F]
variable [T2Space G] {S : Set (Place K)} {π : GK K →* G}
    {H : Subgroup G} {V : FieldView K F} {p : ℕ} [Fact p.Prime]
set_option maxHeartbeats 370000
open GlobalBrauer GlobalBrauer.KRam
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global.NormClasses.Fundamental
open scoped NumberField
open ConjugateArtin SinglePlace.BaseChange.Conjugation
variable {E : Type u} [Group E] {σ : E →* RingAut K}
variable {W : Action G (Mu K p 1)} {x y : Additive Kˣ} {c f : Segment.HOne W}
variable {D D' : KRam.Div S}
variable (q : Restricted S π) (hp : ContainsP S p) (h : Compatible π W)
variable (o : OrbitData π σ W) (s : Stable S σ) (d : FiniteReciprocity.{u})
lemma kram_k (x : HTwo W) : p • KRam.image q h x = 0 := by
  rw [← map_nsmul,Tunnel.two_killed W (mu_killed K p),map_zero]

lemma kram_real (x : HTwo W) (χ : K →+* ℝ) (hp : p ≠ 2) :
    realAt χ (KRam.image q h x) = 0 :=
  Tunnel.cop_zero ((Nat.coprime_primes (Fact.out : p.Prime) Nat.prime_two).mpr hp)
    (by rw [← map_nsmul,kram_k q h,map_zero]) (real_period _ _)

def collectMap {I : Type u} {X : Type u} [AddCommGroup X] (f : I → X →+ ZMod p) :
    X →+ (I → ZMod p) := AddMonoidHom.mk' (fun x i => f i x)
      (fun x y => funext fun i => map_add (f i) x y)

def readings (q : Restricted S π) (h : Compatible π W) (d : FiniteReciprocity.{u}) :
    HTwo W →+ Vals S p :=
  (collectMap (p:=p) (X:=HTwo W) (fun t : S => decode (X:=HTwo W) p ((finiteAt d t.val).comp (KRam.image q h))
    (by intro x; rw [AddMonoidHom.comp_apply,← map_nsmul,kram_k q h,map_zero]))).prod
    (collectMap (p:=p) (X:=HTwo W) (fun χ : RealSites K p => decode (X:=HTwo W) p ((realAt χ.val).comp (KRam.image q h))
      (by intro x; rw [AddMonoidHom.comp_apply,← map_nsmul,kram_k q h,map_zero])))

include hp in
lemma readings_fin (x : HTwo W) (t : Place K) :
    fin_row (readings q h d x) t = finiteAt d t (KRam.image q h x) := by
  by_cases ht : t ∈ S
  · rw [fin_inside _ ⟨t,ht⟩]
    exact code_decode (X:=HTwo W) (p:=p) ((finiteAt d t).comp (KRam.image q h))
      (by intro y;rw [AddMonoidHom.comp_apply,← map_nsmul,kram_k q h,map_zero]) x
  rw [fin_outside _ _ ht]
  exact (image_away q h d x ht).symm

lemma readings_real (x : HTwo W) (χ : K →+* ℝ) :
    real_row (readings q h d x) χ = realAt χ (KRam.image q h x) := by
  by_cases ht : p = 2
  · rw [real_inside _ ⟨χ,ht⟩]
    exact code_decode (X:=HTwo W) (p:=p) ((realAt χ).comp (KRam.image q h))
      (by intro y;rw [AddMonoidHom.comp_apply,← map_nsmul,kram_k q h,map_zero]) x
  rw [real_row,dif_neg ht,kram_real q h x χ ht]

include hp in
lemma readings_zero (x : HTwo W) :
    readings q h d x = 0 ↔ KRam.image q h x = 0 := by
  have ha : ∀ t, fin_row (0 : Vals S p) t = 0 := by
    intro t
    unfold fin_row
    split
    · exact map_zero _
    rfl
  have hb : ∀ χ, real_row (0 : Vals S p) χ = 0 := by
    intro χ
    unfold real_row
    split
    · exact map_zero _
    rfl
  constructor
  · intro e
    apply separated d K
    · intro t; rw [← readings_fin q hp h d,e,ha]
    intro χ; rw [← readings_real q h d,e,hb]
  intro e
  exact rows_inj _ _ (fun t => by rw [readings_fin q hp h d,e,map_zero,ha])
    (fun χ => by rw [readings_real q h d,e,map_zero,hb])
end Earth
end BUFM.PositiveBG.Signed
end

end


-- KDBalanced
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
open Primes Reduction LocalBrauer
open Primes.NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open NumberField Module IntermediateField InfiniteGalois Slice
namespace Earth
attribute [local instance] local_top
variable {K F : Type u} [Field K] [Field F] [NumberField K] [NumberField F] [Algebra K F]
variable [T2Space G] {S : Set (Place K)} {π : GK K →* G}
    {H : Subgroup G} {V : FieldView K F} {p : ℕ} [Fact p.Prime]
set_option maxHeartbeats 370000
open GlobalBrauer GlobalBrauer.KRam
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global.NormClasses.Fundamental
open scoped NumberField
open ConjugateArtin SinglePlace.BaseChange.Conjugation
variable {E : Type u} [Group E] {σ : E →* RingAut K}
variable {W : Action G (Mu K p 1)} {x y : Additive Kˣ} {c f : Segment.HOne W}
variable {D D' : KRam.Div S}
variable (q : Restricted S π) (hp : ContainsP S p) (h : Compatible π W)
variable (o : OrbitData π σ W) (s : Stable S σ) (d : FiniteReciprocity.{u})
lemma roots_back (v : Vals S p) (a : Br K)
    (ha : ∀ t, finiteAt d t a = fin_row v t)
    (hb : ∀ χ, realAt χ a = real_row v χ) : p^1 • a = 0 := by
  rw [pow_one]
  apply separated d K
  · intro t
    rw [map_nsmul,ha,fin_row]
    split
    · exact code_k _
    exact smul_zero _
  intro χ
  rw [map_nsmul,hb,real_row]
  split
  · exact code_k _
  exact smul_zero _

include q hp h d in
lemma total_exact [Finite S] (v : Vals S p) :
    total S p v = 0 ↔ ∃ x, readings q h d x = v := by
  letI := Fintype.ofFinite S
  rw [total_rule,← range_criterion d K S.toFinset _ _
    (fun t ht => fin_outside v t (mt Set.mem_toFinset.mpr ht)) (real_period_row v)]
  constructor
  · rintro ⟨a,ha,hb⟩
    obtain ⟨x,hx⟩ := (image_range q hp h d a).mpr
      ⟨roots_back d v a ha hb,fun t ht => (ha t).trans (fin_outside v t ht)⟩
    exact ⟨x,rows_inj _ _ (fun t => by rw [readings_fin q hp h d,hx,ha])
      (fun χ => by rw [readings_real q h d,hx,hb])⟩
  rintro ⟨x,rfl⟩
  exact ⟨KRam.image q h x,fun t => (readings_fin q hp h d x t).symm,
    fun χ => (readings_real q h d x χ).symm⟩
end Earth
end BUFM.PositiveBG.Signed
end

end


-- KDTwoOrbit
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
open Primes Reduction LocalBrauer
open Primes.NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open NumberField Module IntermediateField InfiniteGalois Slice
namespace Earth
attribute [local instance] local_top
variable {K F : Type u} [Field K] [Field F] [NumberField K] [NumberField F] [Algebra K F]
variable [T2Space G] {S : Set (Place K)} {π : GK K →* G}
    {H : Subgroup G} {V : FieldView K F} {p : ℕ} [Fact p.Prime]
set_option maxHeartbeats 370000
open GlobalBrauer GlobalBrauer.KRam
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global.NormClasses.Fundamental
open scoped NumberField
open ConjugateArtin SinglePlace.BaseChange.Conjugation
variable {E : Type u} [Group E] {σ : E →* RingAut K}
variable {W : Action G (Mu K p 1)} {x y : Additive Kˣ} {c f : Segment.HOne W}
variable {D D' : KRam.Div S}
variable (q : Restricted S π) (hp : ContainsP S p) (h : Compatible π W)
variable (o : OrbitData π σ W) (s : Stable S σ) (d : FiniteReciprocity.{u})
include hp in
lemma OrbitData.readings_eq :
    LocalRank.Equivariant o.second (s.targets p) (readings q h d) := by
  letI := s.within
  letI := siteAction σ p
  intro g x
  obtain ⟨z,rfl⟩ := onto _ _ x
  obtain ⟨z',hz,he⟩ := o.h₂ g z
  rw [hz]
  have en := image_automorphism q h d (rational (σ g)) (o.U g) (o.base g)
    (o.θ g) (o.intertwine g) he
  apply Prod.ext
  · funext v
    apply code_inj p
    change code p _ = code p ((readings q h d (qTwo W z)).1 (g⁻¹ • v))
    rw [← fin_inside,← fin_inside,readings_fin q hp h d,readings_fin q hp h d]
    exact en.1 _ _ (pull σ g v.val)
  funext χ
  apply code_inj p
  change code p _ = code p ((readings q h d (qTwo W z)).2 (g⁻¹ • χ))
  rw [← real_inside,← real_inside,readings_real,readings_real]
  apply en.2
  change χ.val.comp (σ g).toRingHom = χ.val.comp (σ (g⁻¹)⁻¹).toRingHom
  rw [inv_inv]

def embedClass (q : Restricted S π) (hp : ContainsP S p) (h : Compatible π W) :
    Slice.mod (p^1) (ClassS S) →+ HTwo W :=
  (KRam.image q h).ker.subtype.comp (classEquiv q hp h).toAddMonoidHom

lemma embedClass_eq (D : KRam.Div S) :
    embedClass q hp h (KRam.quotient S (p^1) D) = connect q hp h D :=
  classEquiv_apply _ _ _ _

lemma OrbitData.class_eq :
    LocalRank.Equivariant (rem (p^1) s.classes) o.second (embedClass q hp h) := by
  intro g x
  obtain ⟨D,rfl⟩ := quotient_onto _ _ x
  change embedClass q hp h (KRam.quotient S (p^1) (s.divisors g D)) = _
  rw [embedClass_eq,embedClass_eq]
  obtain ⟨z,hz⟩ := Segment.onto (twoBoundaries W) (ZTwo W) (connect q hp h D)
  change qTwo W z = _ at hz
  obtain ⟨y,hy,he⟩ := o.h₂ g z
  rw [← hz,hy]
  exact connect_automorphism q hp h (rational (σ g)) (o.U g) (o.base g)
    (o.θ g) (o.intertwine g) (o.kernels g)
    (fun v t hv => (s g v t hv).not.mpr)
    (fun v t hv => s.at_over g v t hv D) he hz.symm
end Earth
end BUFM.PositiveBG.Signed
end

end


-- KDTwoMass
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
open Primes Reduction LocalBrauer
open Primes.NormSymbol PlaceRing PlaceRing.DirectArtin
open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open NumberField Module IntermediateField InfiniteGalois Slice
namespace Earth
attribute [local instance] local_top
variable {K F : Type u} [Field K] [Field F] [NumberField K] [NumberField F] [Algebra K F]
variable [T2Space G] {S : Set (Place K)} {π : GK K →* G}
    {H : Subgroup G} {V : FieldView K F} {p : ℕ} [Fact p.Prime]
set_option maxHeartbeats 370000
open GlobalBrauer GlobalBrauer.KRam
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global.NormClasses.Fundamental
open scoped NumberField
open ConjugateArtin SinglePlace.BaseChange.Conjugation
variable {E : Type u} [Group E] {σ : E →* RingAut K}
variable {W : Action G (Mu K p 1)} {x y : Additive Kˣ} {c f : Segment.HOne W}
variable {D D' : KRam.Div S}
variable (q : Restricted S π) (hp : ContainsP S p) (h : Compatible π W)
variable (o : OrbitData π σ W) (s : Stable S σ) (d : FiniteReciprocity.{u})
lemma embed_inj : Function.Injective (embedClass q hp h) :=
  Subtype.val_injective.comp (classEquiv q hp h).injective

lemma embed_exact (x : HTwo W) :
    readings q h d x = 0 ↔ ∃ y, embedClass q hp h y = x := by
  rw [readings_zero q hp]
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := (classEquiv q hp h).surjective ⟨x,hx⟩
    exact ⟨y,congrArg Subtype.val hy⟩
  rintro ⟨y,rfl⟩
  exact (classEquiv q hp h y).prop

lemma Stable.target_mass (s : Stable S σ) [Finite S] (F : Mass E p) :
    letI := s.within
    letI := siteAction σ p
    F.value (s.targets p) = F.norm (Orbit.plain E S) * F.norm (Orbit.plain E (RealSites K p)) := by
  letI := s.within
  letI := siteAction σ p
  rw [Orbit.scalar,Orbit.scalar]
  exact F.add (pair_spec _ _) (targets_killed S p)

lemma mass_trivial (F : Mass E p) :
    F.value (LocalRank.trivial E (Dvr.digit.{u} p)) =
      F.norm (LocalRank.trivial E Archimedean.axis.{u}) := by
  letI := Orbit.trivialSet E
  exact (Orbit.scalar F PUnit.{u+1}).symm

include q hp h d in
lemma OrbitData.second_mass [Finite S] (F : Mass E p) :
    letI := s.within
    letI := siteAction σ p
    Finite (HTwo W) ∧ F.value o.second * F.norm (LocalRank.trivial E Archimedean.axis.{u}) =
      F.value (rem p s.classes) * (F.norm (Orbit.plain E S) *
        F.norm (Orbit.plain E (RealSites K p))) := by
  letI := s.within
  letI := siteAction σ p
  haveI := class_finite S
  have t := F.four (OrbitData.class_eq q hp h o s) (OrbitData.readings_eq q hp h o s d)
    s.total_eq (embed_inj q hp h) (total_onto S hp) (embed_exact q hp h d)
    (total_exact q hp h d) (Tunnel.two_killed W (mu_killed K p)) (targets_killed S p)
  rw [pow_one,mass_trivial,s.target_mass] at t
  exact t
end Earth
end BUFM.PositiveBG.Signed
end

end


-- CFJump
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000

open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.Trivialization
open BUFM.Periods.Weil.Splitting
open FilteredTest FilteredTest.Operators
open TensorProduct
variable {k : Type v} {K R V D L : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [Algebra k K] [AddCommGroup V] [Module K V]
    [Field D] [Field L] [Algebra K L] [Algebra K D]
    {I : Type w} [Fintype I] {i : R →ₐ[K] D} {l : L →ₐ[K] D}
    {t : D} {H : Subring D} {f : ℤ → Submodule L (L ⊗[K] V)}
    {T : Type x} {z : T → R ⊗[K] V} {U : Submodule K V} {b : Basis I K U}

variable [FiniteDimensional K V]
theorem jump_eq (hf : Antitone f) (j : ℤ) :
    Coefficient.Source.AllSteps.size (U.baseChange L) (f j) (f (j+1)) =
    count (U.baseChange L) f j := by
  let X : Submodule L (L ⊗[K] V) := U.baseChange L ⊓ f j
  let Y : Submodule L (L ⊗[K] V) := U.baseChange L ⊓ f (j+1)
  have hm : Y ≤ X := inf_le_inf_left _ (hf (by omega))
  have h := Submodule.finrank_quotient_add_finrank (R:=L) (M:=↥X) (Y.submoduleOf X)
  rw [(Submodule.submoduleOfEquivOfLe hm).finrank_eq] at h
  exact Nat.eq_sub_of_add_eq h

def steps (t : D) (H : Subring D) (n : ℤ) : Set D := {x | t^(-n)*x∈H}

theorem filtered_iff (x : D ⊗[K] V) :
    x ∈ periodStep l (steps t H) f 0 ↔ Filtered l t H f x := by
  unfold periodStep steps Filtered
  simp only [Set.mem_setOf_eq,zero_sub,neg_neg]
  rfl

theorem Coordinates.depth [DecidableEq I] (Z : Coordinates z U b)
    (hl : ∀ c, l c ∈ H) (hf : Antitone f) (ht : t ≠ 0) (ht' : t ∈ H)
    (ha : ∃ a, f a = ⊤) (hb : ∃ b, f b = ⊥)
    (hs : ∀ x, Trivialization.push i (z x) ∈ periodStep l (steps t H) f 0) :
    ∃ m : ℤ, (m:ℚ) = hodge f U ∧ t^m * i Z.mat.det ∈ H := by
  have hcard : Fintype.card I = finrank L (U.baseChange L) := by
    rw [extension_rank,finrank_eq_card_basis b]
  obtain ⟨A⟩ := adapted _ hf ha.choose_spec hb.choose_spec hcard
  refine ⟨∑ k, A.wt k,?_,hodge_bound hl hf ht ht' A b Z.mat ?_⟩
  · rw [Int.cast_sum,←A.sum,hodge]
    simp only [jump_eq hf]
  intro j
  have he := (filtered_iff _).mp (hs (Z.a j))
  change Filtered l t H f (FilteredDescent.push i (∑ k, Z.M (Z.a j) k ⊗ₜ[K] (b k).val))
  rw [Z.expand]
  exact he



end BUFM.Periods.FilteredDescent
end

end


-- CFDetLine
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000

open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.Trivialization
open BUFM.Periods.Weil.Splitting
open FilteredTest FilteredTest.Operators
open TensorProduct
variable {k : Type v} {K R V D L : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [Algebra k K] [AddCommGroup V] [Module K V]
    [Field D] [Field L] [Algebra K L] [Algebra K D]
    {I : Type w} [Fintype I] {i : R →ₐ[K] D} {l : L →ₐ[K] D}
    {t : D} {H : Subring D} {f : ℤ → Submodule L (L ⊗[K] V)}
    {T : Type x} {z : T → R ⊗[K] V} {U : Submodule K V} {b : Basis I K U}

attribute [local instance] Canonical.restricted Canonical.tower
variable [FiniteDimensional K V] [IsDomain R] {δ : R →ₗ[k] R} {φ : R →ₐ[k] R}
    {σ : K ≃ₐ[k] K} {h : Compatible δ φ σ} {ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V}
    {A : V →ₗ[K] V} {v : K → ℚ}

def Lines (δ : R →ₗ[k] R) (φ : R →ₐ[k] R) (i : R →ₐ[K] D)
    (t : D) (H : Subring D) (v : K → ℚ) : Prop :=
  ∀ (a : K) (m : ℤ) (x : R), x ≠ 0 → δ x = 0 → φ x * algebraMap K R a = x →
    (m:ℚ) ≤ v a → t^m * i x ∈ H →
    IsUnit x ∧ (m:ℚ) = v a ∧
    ∀ y : R, δ y = 0 → φ y * algebraMap K R a = y → t^m * i y ∈ H →
      ∃ c : k, y = x * algebraMap k R c

def determinant [DecidableEq I] (ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V)
    (b : Basis I K U) (hp : preserved ψ U) : K :=
  b.det (fun j ↦ ⟨ψ (b j).val,hp _ (b j).property⟩)

variable [DecidableEq I]
    (Z : Coordinates (fun s : space h ψ A i l (steps t H) f ↦ s.val) U b)
    (hd : ∀ x y, δ (x*y) = x*δ y + δ x*y)
    (hl : ∀ c, l c ∈ H) (hf : Antitone f) (ht : t ≠ 0) (ht' : t ∈ H)
    (ha : ∃ a, f a = ⊤) (hb : ∃ b, f b = ⊥) (hn : IsNilpotent (A : Module.End K V))

include hd hl hf ht ht' ha hb hn in
theorem Coordinates.laws :
    ∃ (hp : preserved ψ U) (m : ℤ), preserved A U ∧ (m:ℚ) = hodge f U ∧
      δ Z.mat.det = 0 ∧ φ Z.mat.det * algebraMap K R (determinant ψ b hp) = Z.mat.det ∧
      t^m * i Z.mat.det ∈ H := by
  obtain ⟨hp,hp'⟩ := Z.frob_det ψ φ.toRingHom (frob h ψ) (frob_pure h ψ)
    (fun s ↦ s.property.1)
  obtain ⟨hq,hq'⟩ := Z.mono_det A hn δ.toAddMonoidHom hd (mono h A) (mono_pure h A)
    (fun s ↦ s.property.2.1)
  obtain ⟨m,hm,hm'⟩ := Z.depth hl hf ht ht' ha hb (fun s ↦ s.property.2.2)
  exact ⟨hp,m,hq,hm,hq',hp',hm'⟩

include hd hl hf ht ht' ha hb hn in
theorem Coordinates.whole
    (Y : Coordinates (fun s : space h ψ A i l (steps t H) f ↦ s.val) U (Module.finBasis K U))
    (hs : Lines δ φ i t H v) (hw : inequalities v ψ A f) :
    let S := space h ψ A i l (steps t H) f
    FiniteDimensional k S ∧ finrank k S = finrank K U ∧
    Submodule.span R (S : Set (R ⊗[K] V)) = U.baseChange R ∧
    ∃ hp : preserved ψ U, preserved A U ∧ hodge f U = Trivialization.newton v ψ U hp := by
  obtain ⟨hp,m,hq,hm,hδ,hφ,htm⟩ := Y.laws hd hl hf ht ht' ha hb hn
  obtain ⟨hu,he,hr⟩ := hs _ _ _ Y.mat_nz hδ hφ (hm.trans_le (hw _ hp hq)) htm
  suffices hc : ∀ e, (∃ c : k, (Y.minor e).det = Y.mat.det * algebraMap k R c) by
    obtain ⟨hfin,hrk,hspan⟩ := Y.ranks (fun _ _ ↦ rfl) hc hu
    exact ⟨hfin,hrk,hspan,hp,hq,hm.symm.trans he⟩
  intro e
  by_cases h₀ : (Y.minor e).det = 0
  · exact ⟨0,by rw [map_zero,mul_zero,h₀]⟩
  obtain ⟨_,n,_,hsub,hd',hp',hl'⟩ := (Y.resample e h₀).laws hd hl hf ht ht' ha hb hn
  have hnm : n = m := Int.cast_injective (hsub.trans hm.symm)
  subst n
  exact hr _ hd' hp' hl'


end BUFM.Periods.FilteredDescent
end

end


-- CFSupportTest
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000

open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.Trivialization
open BUFM.Periods.Weil.Splitting
open FilteredTest FilteredTest.Operators
open TensorProduct
variable {k : Type v} {K R V D L : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [Algebra k K] [AddCommGroup V] [Module K V]
    [Field D] [Field L] [Algebra K L] [Algebra K D]
    {I : Type w} [Fintype I] {i : R →ₐ[K] D} {l : L →ₐ[K] D}
    {t : D} {H : Subring D} {f : ℤ → Submodule L (L ⊗[K] V)}
    {T : Type x} {z : T → R ⊗[K] V} {U : Submodule K V} {b : Basis I K U}

attribute [local instance] Canonical.restricted Canonical.tower
variable [FiniteDimensional K V] [IsDomain R] {δ : R →ₗ[k] R} {φ : R →ₐ[k] R}
    {σ : K ≃ₐ[k] K} {h : Compatible δ φ σ} {ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V}
    {A : V →ₗ[K] V} {v : K → ℚ}

def SolutionRows (h : Compatible δ φ σ) (G : Set (D →+* D))
    (i : R →ₐ[K] D) (l : L →ₐ[K] D) (t : D) (H : Subring D)
    (ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V) (A : V →ₗ[K] V)
    (f : ℤ → Submodule L (L ⊗[K] V)) : Prop :=
  let S := space h ψ A i l (steps t H) f
  StableRows i.toRingHom G (rows (Module.finBasis K V) (fun s : S ↦ s.val))

theorem descent_and_degrees
    {G : Set (D →+* D)} (hi : Function.Injective i)
    (hr : RatioTest (algebraMap K R) i.toRingHom G) (hg : SolutionRows h G i l t H ψ A f)
    (hs : Lines δ φ i t H v) (hd : ∀ x y, δ (x*y) = x*δ y + δ x*y)
    (hl : ∀ c, l c ∈ H) (hf : Antitone f) (ht : t ≠ 0) (ht' : t ∈ H)
    (ha : ∃ a, f a = ⊤) (hb : ∃ b, f b = ⊥) (hn : IsNilpotent (A : Module.End K V))
    (hw : inequalities v ψ A f) :
    let S := space h ψ A i l (steps t H) f
    FiniteDimensional k S ∧ descends S ∧
    (∃ U : Submodule K V, ∃ hp : preserved ψ U, preserved A U ∧
      hodge f U = Trivialization.newton v ψ U hp ∧ finrank k S = finrank K U ∧
      Submodule.span R (S : Set (R ⊗[K] V)) = U.baseChange R) ∧
    (finrank k S = finrank K V → ∀ u : preserved ψ (⊤ : Submodule K V),
      hodge f ⊤ = Trivialization.newton v ψ ⊤ u) := by
  let S := space h ψ A i l (steps t H) f
  obtain ⟨U,⟨Y⟩⟩ := chart_exists (z:=fun s : S ↦ s.val) (Module.finBasis K V) hi hr hg
  obtain ⟨hfin,hrk,hspan,hp,hq,he⟩ := Coordinates.whole hd hl hf ht ht' ha hb hn Y hs hw
  refine ⟨hfin,equalSpans.descent ⟨U,hrk,hspan⟩,⟨U,hp,hq,he,hrk,hspan⟩,?_⟩
  intro hr u
  have htop := Submodule.eq_top_of_finrank_eq (hrk.symm.trans hr)
  subst U
  exact he


end BUFM.Periods.FilteredDescent
end

end


-- CFMove
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000

open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.Trivialization
open BUFM.Periods.Weil.Splitting
open FilteredTest FilteredTest.Operators
open TensorProduct
variable {k : Type v} {K R V D L : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [Algebra k K] [AddCommGroup V] [Module K V]
    [Field D] [Field L] [Algebra K L] [Algebra K D]
    {I : Type w} [Fintype I] {i : R →ₐ[K] D} {l : L →ₐ[K] D}
    {t : D} {H : Subring D} {f : ℤ → Submodule L (L ⊗[K] V)}
    {T : Type x} {z : T → R ⊗[K] V} {U : Submodule K V} {b : Basis I K U}

variable [FiniteDimensional K V] [IsDomain R] {δ : R →ₗ[k] R} {φ : R →ₐ[k] R}
    {σ : K ≃ₐ[k] K} {h : Compatible δ φ σ} {ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V}
    {A : V →ₗ[K] V} {v : K → ℚ}

def move (τ : R →ₐ[K] R) : R ⊗[K] V →ₗ[K] R ⊗[K] V :=
  TensorProduct.map τ.toLinearMap LinearMap.id

theorem move_pure (τ : R →ₐ[K] R) (x : R) (w : V) :
    move τ (x ⊗ₜ[K] w) = τ x ⊗ₜ[K] w := by rw [move,TensorProduct.map_tmul];rfl

theorem eval_move (τ : R →ₐ[K] R) (e : Basis I K V) (a : I) (x : R ⊗[K] V) :
    (e.baseChange R).repr (move τ x) a = τ ((e.baseChange R).repr x a) := by
  rw [←eval_coord,←eval_coord]
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x v => rw [move_pure,eval_tmul,eval_tmul,map_mul,τ.commutes]

theorem move_smul (g : D →ₐ[K] D) (a : D) (x : D ⊗[K] V) :
    move g (a • x) = g a • move g x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [smul_add,map_add,hx,hy]
  | tmul x v => rw [smul_tmul',move_pure,move_pure,smul_tmul',smul_eq_mul,smul_eq_mul,map_mul]

theorem move_scalar (g : D →ₐ[K] D) (hl : ∀ y, g (l y) = l y) (x : L ⊗[K] V) :
    move g (FilteredDescent.push l x) = FilteredDescent.push l x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x v => rw [FilteredDescent.push_tmul,move_pure,hl]

theorem move_filter (g : D →ₐ[K] D) (hl : ∀ y, g (l y) = l y)
    (ht : ∀ (n : ℤ) (z : D), t^n*z ∈ H → t^n*g z ∈ H)
    {x : D ⊗[K] V} (hx : Filtered l t H f x) : Filtered l t H f (move g x) := by
  unfold Filtered at *
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨n,b,hb,y,hy,rfl⟩ := h
    exact Submodule.subset_span ⟨n,g b,ht n _ hb,y,hy,by rw [move_smul,move_scalar g hl]⟩
  | zero => rw [map_zero];exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add];exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul];exact Submodule.smul_mem _ c hx

theorem move_push (τ : R →ₐ[K] R) (g : D →ₐ[K] D) (h : ∀ x, i (τ x) = g (i x))
    (x : R ⊗[K] V) :
    Trivialization.push i (move τ x) = move g (Trivialization.push i x) := by
  change FilteredDescent.push i (move τ x) = move g (FilteredDescent.push i x)
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x v => rw [move_pure,FilteredDescent.push_tmul,FilteredDescent.push_tmul,move_pure,h]


end BUFM.Periods.FilteredDescent
end

end


-- CFStable
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000

open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.Trivialization
open BUFM.Periods.Weil.Splitting
open FilteredTest FilteredTest.Operators
open TensorProduct
variable {k : Type v} {K R V D L : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [Algebra k K] [AddCommGroup V] [Module K V]
    [Field D] [Field L] [Algebra K L] [Algebra K D]
    {I : Type w} [Fintype I] {i : R →ₐ[K] D} {l : L →ₐ[K] D}
    {t : D} {H : Subring D} {f : ℤ → Submodule L (L ⊗[K] V)}
    {T : Type x} {z : T → R ⊗[K] V} {U : Submodule K V} {b : Basis I K U}

variable [FiniteDimensional K V] [IsDomain R] {δ : R →ₗ[k] R} {φ : R →ₐ[k] R}
    {σ : K ≃ₐ[k] K} {h : Compatible δ φ σ} {ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V}
    {A : V →ₗ[K] V} {v : K → ℚ}

theorem move_frob (h : Compatible δ φ σ) (ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V)
    (τ : R →ₐ[K] R) (he : ∀ a, φ (τ a) = τ (φ a)) (x : R ⊗[K] V) :
    frob h ψ (move τ x) = move τ (frob h ψ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x v => rw [move_pure,frob_pure,frob_pure,move_pure,he]

theorem move_mono (h : Compatible δ φ σ) (A : V →ₗ[K] V)
    (τ : R →ₐ[K] R) (he : ∀ a, δ (τ a) = τ (δ a)) (x : R ⊗[K] V) :
    mono h A (move τ x) = move τ (mono h A x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x v => rw [move_pure,mono_pure,mono_pure,map_add,move_pure,move_pure,he]

structure Motion (δ : R →ₗ[k] R) (φ : R →ₐ[k] R) (i : R →ₐ[K] D)
    (l : L →ₐ[K] D) (t : D) (H : Subring D) (g : D →+* D) where
  τ : R →ₐ[K] R
  u : D →ₐ[K] D
  inverse : ∀ a, g (u a) = a
  lift : ∀ a, i (τ a) = u (i a)
  fixes : ∀ a, u (l a) = l a
  frobenius : ∀ a, φ (τ a) = τ (φ a)
  nil : ∀ a, δ (τ a) = τ (δ a)
  step : ∀ (n : ℤ) (z : D), t^n*z ∈ H → t^n*u z ∈ H

theorem stable_rows {G : Set (D →+* D)}
    (h : Compatible δ φ σ) (ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V) (A : V →ₗ[K] V)
    (f : ℤ → Submodule L (L ⊗[K] V)) (hr : ∀ g ∈ G, Nonempty (Motion δ φ i l t H g)) :
    SolutionRows h G i l t H ψ A f := by
  intro g hg s
  obtain ⟨u⟩ := hr g hg
  have hs : move u.τ s.val ∈ space h ψ A i l (steps t H) f := by
    refine ⟨?_,?_,?_⟩
    · rw [move_frob h ψ u.τ u.frobenius,s.property.1]
    · rw [move_mono h A u.τ u.nil,s.property.2.1,map_zero]
    rw [move_push u.τ u.u u.lift,filtered_iff]
    exact move_filter _ u.fixes u.step ((filtered_iff _).mp s.property.2.2)
  refine ⟨⟨_,hs⟩,fun a ↦ ?_⟩
  let c := Module.finBasis K V
  change g (i ((c.baseChange R).repr (move u.τ s.val) a)) = i ((c.baseChange R).repr s.val a)
  rw [eval_move,u.lift,u.inverse]


end BUFM.Periods.FilteredDescent
end

end


-- CFCover
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000

open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.Trivialization
open BUFM.Periods.Weil.Splitting
open FilteredTest FilteredTest.Operators
open TensorProduct
variable {k : Type v} {K R V D L : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [Algebra k K] [AddCommGroup V] [Module K V]
    [Field D] [Field L] [Algebra K L] [Algebra K D]
    {I : Type w} [Fintype I] {i : R →ₐ[K] D} {l : L →ₐ[K] D}
    {t : D} {H : Subring D} {f : ℤ → Submodule L (L ⊗[K] V)}
    {T : Type x} {z : T → R ⊗[K] V} {U : Submodule K V} {b : Basis I K U}


variable [FiniteDimensional K V] [IsDomain R] {δ : R →ₗ[k] R} {φ : R →ₐ[k] R}
    {σ : K ≃ₐ[k] K} {h : Compatible δ φ σ} {ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V}
    {A : V →ₗ[K] V} {v : K → ℚ}

variable {g : ℤ → Submodule L (L ⊗[K] V)} {a : ℤ}

def lattice (l : L →ₐ[K] D) (t : D) (H : Subring D)
    (f : ℤ → Submodule L (L ⊗[K] V)) : Submodule K (D ⊗[K] V) :=
  Submodule.span K {z | ∃ (n : ℤ) (b : D), t^n * b ∈ H ∧
    ∃ y ∈ f n, b • FilteredDescent.push l y = z}

theorem lattice_mono (hg : g ≤ f) : lattice l t H g ≤ lattice l t H f := by
  apply Submodule.span_mono
  rintro z ⟨n,c,hc,y,hy,rfl⟩
  exact ⟨n,c,hc,y,hg _ hy,rfl⟩

theorem push_base {x : L ⊗[K] V} (hx : x∈U.baseChange L) :
    FilteredDescent.push l x ∈ U.baseChange D := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a,ha,rfl⟩ := hz
    change FilteredDescent.push l (1 ⊗ₜ[K] a) ∈ _
    rw [FilteredDescent.push_tmul]
    exact Submodule.tmul_mem_baseChange_of_mem _ ha
  | zero => rw [map_zero];exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => rw [map_add];exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    change Trivialization.push l (a • x) ∈ _
    rw [Canonical.push_smul]
    exact Submodule.smul_mem _ _ hx

def Cover (h : Compatible δ φ σ) (ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V)
    (A : V →ₗ[K] V) (i : R →ₐ[K] D) (l : L →ₐ[K] D) (t : D) (H : Subring D)
    (f : ℤ → Submodule L (L ⊗[K] V)) (U : Submodule K V) : Prop :=
  ∀ y ∈ U.baseChange D, ∃ x ∈ U.baseChange R, frob h ψ x=x ∧ mono h A x=0 ∧
    FilteredDescent.push i x - y ∈ lattice l t H f

theorem lattice_depth (hl : ∀ c, l c ∈ H) (hg : Antitone g)
    (ht : t≠0) (hp : t∈H) {q : (L ⊗[K] V) →ₗ[L] L}
    (hq : ∀ y∈g a, q y=0)
    {x : D ⊗[K] V} (hx : x∈lattice l t H g) :
    ∃ u ∈ H, t^a * contract l q x = t*u := by
  have hu := contract_filtered (m:=a-1) (a:=q) hl hg ht hp hx (by rw [sub_add_cancel];exact hq)
  exact ⟨_,hu,by rw [←mul_assoc,show t*t^(a-1)=t^a by rw [mul_comm,←zpow_add_one₀ ht,sub_add_cancel]]⟩

theorem Cover.lift (hc : Cover h ψ A i l t H g U) (hg : g ≤ f)
    {y : L ⊗[K] V} (hy : y ∈ U.baseChange L) (hf : y ∈ f a)
    (b : D) (hb : t^a * b∈H) :
    ∃ x : space h ψ A i l (steps t H) f,
      FilteredDescent.push i x.val - b • FilteredDescent.push l y ∈ lattice l t H g := by
  obtain ⟨x,_,hx,h₀,h₁⟩ := hc _ ((U.baseChange D).smul_mem b (push_base hy))
  refine ⟨⟨x,hx,h₀,(filtered_iff _).mpr ?_⟩,h₁⟩
  have he : b • FilteredDescent.push l y ∈ lattice l t H f :=
    Submodule.subset_span ⟨a,b,hb,y,hf,rfl⟩
  have ht' := (lattice l t H f).add_mem (lattice_mono hg h₁) he
  rw [sub_add_cancel] at ht'
  exact ht'


end BUFM.Periods.FilteredDescent
end

end


-- CFMotion
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000

open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.Trivialization
open BUFM.Periods.Weil.Splitting
open FilteredTest FilteredTest.Operators
open TensorProduct
variable {k : Type v} {K R V D L : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [Algebra k K] [AddCommGroup V] [Module K V]
    [Field D] [Field L] [Algebra K L] [Algebra K D]
    {I : Type w} [Fintype I] {i : R →ₐ[K] D} {l : L →ₐ[K] D}
    {t : D} {H : Subring D} {f : ℤ → Submodule L (L ⊗[K] V)}
    {T : Type x} {z : T → R ⊗[K] V} {U : Submodule K V} {b : Basis I K U}

attribute [local instance] Canonical.restricted Canonical.tower
variable [FiniteDimensional K V] [IsDomain R] {δ : R →ₗ[k] R} {φ : R →ₐ[k] R}
    {σ : K ≃ₐ[k] K} {h : Compatible δ φ σ} {ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V}
    {A : V →ₗ[K] V} {v : K → ℚ}

open BUFM.Periods.DivisionTower
theorem action_steps (u : D →+* D) (h : ∀ a ∈ H, u a ∈ H)
    {c : D} (hc : Clean H c) (hu : u t=c*t)
    (n : ℤ) (z : D) (hz : t^n*z ∈ H) : t^n*u z ∈ H := by
  have hn : c^(-n) ∈ H := by
    cases n with
    | ofNat n =>
      rw [_root_.zpow_neg,Int.ofNat_eq_coe,zpow_natCast,←inv_pow]
      exact H.pow_mem hc.inv _
    | negSucc n =>
      rw [Int.neg_negSucc,zpow_natCast]
      exact H.pow_mem hc.integral _
  have h' := H.mul_mem hn (h _ hz)
  rwa [map_mul,map_zpow₀,hu,mul_zpow,←mul_assoc,←mul_assoc,←zpow_add₀ hc.nz,
    neg_add_cancel,zpow_zero,one_mul] at h'

def Motion.ofRing {g : D →+* D} {u : D →+* D} {τ : R →+* R}
    (hi : Function.Injective i)
    (hinv : ∀ a, g (u a) = a) (he : ∀ a, i (τ a) = u (i a))
    (hl : ∀ a, u (l a) = l a) (hφ : ∀ a, φ (τ a) = τ (φ a))
    (hδ : ∀ a, δ (τ a) = τ (δ a)) (hu : ∀ n : ℤ, ∀ z : D, t^n*z ∈ H → t^n*u z ∈ H) :
    Motion δ φ i l t H g :=
  have hK (a : K) : u (algebraMap K D a) = algebraMap K D a := by
    rw [←l.commutes,hl]
  { τ := ⟨τ,fun a ↦ hi (by change i (τ _) = _; rw [he,i.commutes,hK])⟩
    u := ⟨u,hK⟩
    inverse := hinv
    lift := he
    fixes := hl
    frobenius := hφ
    nil := hδ
    step := hu }


end BUFM.Periods.FilteredDescent
end

end


-- CFPositive
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000

open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.Trivialization
open BUFM.Periods.Weil.Splitting
open FilteredTest FilteredTest.Operators
open TensorProduct
variable {k : Type v} {K R V D L : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [Algebra k K] [AddCommGroup V] [Module K V]
    [Field D] [Field L] [Algebra K L] [Algebra K D]
    {I : Type w} [Fintype I] {i : R →ₐ[K] D} {l : L →ₐ[K] D}
    {t : D} {H : Subring D} {f : ℤ → Submodule L (L ⊗[K] V)}
    {T : Type x} {z : T → R ⊗[K] V} {U : Submodule K V} {b : Basis I K U}


variable [FiniteDimensional K V] [IsDomain R] {δ : R →ₗ[k] R} {φ : R →ₐ[k] R}
    {σ : K ≃ₐ[k] K} {h : Compatible δ φ σ} {ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V}
    {A : V →ₗ[K] V} {v : K → ℚ}

variable {g : ℤ → Submodule L (L ⊗[K] V)} {a : ℤ}

def Balanced (v : K → ℚ) (ψ : V → V) (A : V → V)
    (f : ℤ → Submodule L (L ⊗[K] V)) (U : Submodule K V) : Prop :=
  preserved A U ∧ ∃ hp : preserved ψ U,
    hodge f U = Trivialization.newton v ψ U hp ∧
    ∀ W ≤ U, ∀ hw : preserved ψ W, preserved A W →
      hodge f W ≤ Trivialization.newton v ψ W hw

theorem hodge_degree (hf : Antitone f) (U : Submodule K V) :
    hodge f U = degree (U.baseChange L) f := by
  unfold hodge degree
  simp only [jump_eq hf]

theorem zero_subspace (hv : v 1 = 0) (hf : Antitone f) (hp : preserved ψ (⊥ : Submodule K V)) :
    hodge f (⊥ : Submodule K V) ≤ Trivialization.newton v ψ (⊥ : Submodule K V) hp := by
  let U : Submodule K V := ⊥
  let b := finBasis K U
  have he : (fun i ↦ (⟨ψ (b i).val,hp _ (b i).property⟩ : U)) = b := by
    funext j
    apply Subtype.ext
    have h₁ : (b j).val = 0 := (b j).property
    exact (show ψ (b j).val = (b j).val by rw [h₁,map_zero])
  have hv' : Trivialization.newton v ψ U hp=0 := by
    change v (b.det _) = 0
    rw [he,b.det_self,hv]
  rw [show Trivialization.newton v ψ _ hp = 0 from hv',hodge_degree hf,Submodule.baseChange_bot]
  have zero_count (a : ℤ) : count (⊥ : Submodule L (L ⊗[K] V)) f a = 0 := by
    rw [count,bot_inf_eq,bot_inf_eq,Nat.sub_self]
  change degree (⊥ : Submodule L (L ⊗[K] V)) f ≤ 0
  simp [degree,zero_count]

theorem minimal_positive (hv : v 1 = 0) (hf : Antitone f) (hbad : ¬ inequalities v ψ A f) :
    ∃ (U : Submodule K V) (hp : preserved ψ U), U ≠ ⊥ ∧ preserved A U ∧
      Trivialization.newton v ψ U hp < hodge f U ∧
      ∀ W < U, ∀ hw : preserved ψ W, preserved A W →
        hodge f W ≤ Trivialization.newton v ψ W hw := by
  let bad (U : Submodule K V) := ∃ hp : preserved ψ U, preserved A U ∧
    Trivialization.newton v ψ U hp < hodge f U
  have hs : ∃ n : ℕ, ∃ U : Submodule K V, finrank K U=n ∧ bad U := by
    by_contra h
    apply hbad
    intro U hp hq
    exact le_of_not_gt fun hg ↦ h ⟨_,U,rfl,hp,hq,hg⟩
  obtain ⟨U,hr,hp,hq,hg⟩ := Nat.find_spec hs
  refine ⟨U,hp,?_,hq,hg,?_⟩
  · intro he
    subst U
    exact (zero_subspace hv hf hp).not_gt hg
  intro W hw hw' hw''
  exact le_of_not_gt fun he ↦ not_lt_of_ge (Nat.find_min' hs ⟨W,rfl,hw',hw'',he⟩)
    ((Submodule.finrank_lt_finrank_of_lt hw).trans_eq hr)


end BUFM.Periods.FilteredDescent
end

end


-- CFForm
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000

open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.Trivialization
open BUFM.Periods.Weil.Splitting
open FilteredTest FilteredTest.Operators
open TensorProduct
variable {k : Type v} {K R V D L : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [Algebra k K] [AddCommGroup V] [Module K V]
    [Field D] [Field L] [Algebra K L] [Algebra K D]
    {I : Type w} [Fintype I] {i : R →ₐ[K] D} {l : L →ₐ[K] D}
    {t : D} {H : Subring D} {f : ℤ → Submodule L (L ⊗[K] V)}
    {T : Type x} {z : T → R ⊗[K] V} {U : Submodule K V} {b : Basis I K U}


variable [FiniteDimensional K V] [IsDomain R] {δ : R →ₗ[k] R} {φ : R →ₐ[k] R}
    {σ : K ≃ₐ[k] K} {h : Compatible δ φ σ} {ψ : V →ₛₗ[σ.toRingEquiv.toRingHom] V}
    {A : V →ₗ[K] V} {v : K → ℚ}

variable {g : ℤ → Submodule L (L ⊗[K] V)} {a : ℤ}

theorem eval_scalar (q : V →ₗ[K] K) (c : R) (x : R ⊗[K] V) :
    evaluate R q (c • x) = c * evaluate R q x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [smul_add,map_add,hx,hy,mul_add]
  | tmul x v =>
    rw [smul_tmul',smul_eq_mul,eval_tmul,eval_tmul,mul_assoc]

theorem eval_auto (q : V →ₗ[K] K) (τ : R →ₐ[K] R) (x : R ⊗[K] V) :
    evaluate R q (move τ x) = τ (evaluate R q x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x v => rw [move_pure,eval_tmul,eval_tmul,map_mul,τ.commutes]

def lifted (L : Type u) [Field L] [Algebra K L] (q : V →ₗ[K] K) : L ⊗[K] V →ₗ[L] L :=
  AlgebraTensorModule.lift ((LinearMap.id : L →ₗ[L] L).smulRight
    ((Algebra.linearMap K L).comp q))

theorem lifted_one (q : V →ₗ[K] K) (x : V) :
    lifted L q (1 ⊗ₜ[K] x) = algebraMap K L (q x) := by
  rw [lifted,AlgebraTensorModule.lift_tmul]
  exact one_smul L (algebraMap K L (q x))

theorem contract_eval (q : V →ₗ[K] K) (x : R ⊗[K] V) :
    contract l (lifted L q) (FilteredDescent.push i x) = i (evaluate R q x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x v =>
    rw [FilteredDescent.push_tmul,contract_tmul,lifted_one,l.commutes,eval_tmul,map_mul,i.commutes]

theorem eval_depth (q : V →ₗ[K] K) (hl : ∀ c, l c ∈ H) (hg : Antitone f)
    (ht : t≠0) (hp : t∈H) {r : ℕ} (hr : f (r:ℤ) = ⊥)
    {x : R ⊗[K] V} {v : V}
    (hx : FilteredDescent.push i x - (t^r)⁻¹ ⊗ₜ[K] v ∈ lattice l t H f) :
    ∃ u ∈ H, t^r * i (evaluate R q x) - algebraMap K D (q v) = t*u := by
  have hh (y) (hy : y ∈ f (r:ℤ)) : lifted L q y = 0 := by
    rw [hr] at hy
    rw [show y=0 from hy,map_zero]
  obtain ⟨u,hu,he⟩ := lattice_depth hl hg ht hp hh hx
  rw [map_sub,zpow_natCast,contract_eval,contract_tmul,lifted_one,l.commutes,
    mul_sub,←mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ ht),one_mul] at he
  exact ⟨u,hu,he⟩


end BUFM.Periods.FilteredDescent
end

end
