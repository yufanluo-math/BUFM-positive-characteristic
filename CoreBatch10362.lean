import CoreBatch10353
import Mathlib.Topology.Algebra.UniformRing
import CoreBatch10004
import CoreBatch00308
import CoreBatch10354


-- Positive.RealizeAllConjugatePrimes
section


/-! # Identifying all conjugate coordinates at one split prime -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction.SplitPlace
open Module IsLocalRing Primes Reduction NumberField IntermediateField Specialization
open scoped Classical
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 520000

variable {L : Type u} [Field L] [NumberField L] {ℓ : ℕ} [Fact ℓ.Prime]
    {E : IntermediateField ℚ ℂ} (h : normalClosure ℚ L ℂ ≤ E) (e : E →ₐ[ℚ] ℚ_[ℓ])
variable {K : Type u} [Field K] [NumberField K] [Algebra K L] (V : FieldView K L)
    {v : Place K} {l : RootIdeal K}

theorem realize (hv : Primes.below v = ℓ) (hl : Above l v) :
    ∃ j : AlgebraicClosure K →+* ℂ, ∀ g : GK K, ∀ y : Place L,
      Above (V.transfer (l.comap (ringAt g))) y →
      index h e (above_embedding V j g) = y := by
  obtain ⟨z,hz,hp,hc⟩ := extension e
  obtain ⟨j,hj⟩ := PrimeComparison.embed hl.1
    ((above_nat hl ℓ).mp ((not_iff_not.mp below_ne).mp hv)) hz hp
  refine ⟨j,fun g y hy ↦ ?_⟩
  apply Subtype.ext
  ext x
  rw [(FieldView.above_contract_iff hy.1).mp hy]
  exact (contraction h e hc (above_embedding V j g) x).symm.trans
    (hj (applyInt g (V.integers.symm (algebraMap (𝓞 L) (𝓞 (AlgebraicClosure L)) x))))

include h e in
theorem splits (hv : Primes.below v = ℓ) (hl : Above l v) : decomp l ≤ V.emb.range := by
  obtain ⟨j,hj⟩ := realize h e V hv hl
  obtain ⟨y,hy⟩ := V.transfer_above hl
  intro g hg
  have ha (s : GK K) (hs : s ∈ decomp l) : index h e (above_embedding V j s) = y := by
    have hh : l.comap (ringAt s) = l := Ideal.ext fun x ↦ hs x
    exact hj s y (by rwa [hh])
  have he := distinct h e ((ha g hg).trans (ha 1 (decomp l).one_mem).symm)
  apply (V.mem_range g).mpr
  intro x
  exact j.injective (DFunLike.congr_fun he x)

end BUFM.PositiveBG.SinglePlace.Induction.SplitPlace

end
end


-- Positive.SplitCompletionMap
section




/-! # Continuous extension from the valued number field to its completion -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction.SplitPlace
open Module IsLocalRing Primes Reduction NumberField IntermediateField Specialization
open scoped Classical
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 520000

variable {L : Type u} [Field L] [NumberField L] {ℓ : ℕ} [Fact ℓ.Prime]
    (f : L →+* ℚ_[ℓ])

open Topology Filter UniformSpace FiniteUnits IsDedekindDomain

abbrev valuation := (spectrum (place f)).valuation L

theorem estimate {x y : L} (h : valuation f x < valuation f y) : ‖f x‖ ≤ ‖f y‖ := by
  rcases ratio_total (place f) x y with ⟨a,b,hb,he⟩ | ⟨a,b,hb,he⟩
  · exact bound f hb he
  have ha : valuation f a.val ≤ 1 := (spectrum (place f)).valuation_le_one a
  have h1 : valuation f b.val = 1 := by
    apply le_antisymm ((spectrum (place f)).valuation_le_one b)
    apply not_lt.mp
    intro h'
    have hm := ((spectrum (place f)).valuation_lt_one_iff_dvd (K:=L) b).mp h'
    rw [Ideal.dvd_span_singleton] at hm
    exact hb hm
  have hu := congrArg (valuation f) he
  rw [map_mul,map_mul,h1,mul_one] at hu
  exact False.elim (not_le.mpr h (hu.le.trans
    (mul_le_of_le_one_right zero_le' ha)))

abbrev source := WithVal (valuation f)
def valuedMap : source f →+* ℚ_[ℓ] := f.comp (WithVal.equiv (valuation f)).toRingHom

theorem continuous_valued : Continuous (valuedMap f) := by
  apply continuous_of_continuousAt_zero
  rw [ContinuousAt,map_zero,Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε (padicNormE.norm_p_lt_one (p := ℓ))
  let y : L := (ℓ : L)^n
  have hy : y ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero)
  have hv : valuation f y ≠ 0 := (map_ne_zero _).mpr hy
  let γ := Units.mk0 _ hv
  apply Valued.mem_nhds.mpr
  refine ⟨γ,?_⟩
  intro x hx
  change Valued.v (x - 0) < _ at hx
  rw [sub_zero] at hx
  rw [Set.mem_setOf_eq,dist_zero_right]
  have h : valuation f ((WithVal.equiv (valuation f)) x) < valuation f y := hx
  apply (estimate f h).trans_lt
  unfold y
  rwa [map_pow,map_natCast,norm_pow]

def extend : fieldAt (place f) →+* ℚ_[ℓ] :=
  Completion.extensionHom _ (continuous_valued f)

theorem extend_global (x : L) : extend f (intoField (place f) x) = f x :=
  Completion.extensionHom_coe _ (continuous_valued f) ((WithVal.equiv (valuation f)).symm x)

theorem continuous_extend : Continuous (extend f) :=
  Completion.continuous_extension

end BUFM.PositiveBG.SinglePlace.Induction.SplitPlace

end
end


-- Positive.IntegralCompletionMap
section





/-! # Comparing the integral completion with the integral finite adele factor -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction.FiniteUnits
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing LocalIntegers Specialization
open scoped NumberField Classical
universe u
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 490000

variable {K : Type u} [Field K] [NumberField K] (v : Place K)

theorem jets_at : SameJets (PlaceRing.incl v.val) v.val (maximalIdeal (O v)) :=
  fun n ↦ ⟨PlaceRing.eval v.val n,rfl,eval_kernel v n⟩

theorem parameter_at : ∃ t : integers v, W (fieldAt v) t.val = radius := by
  obtain ⟨π,hπ⟩ := (spectrum v).valuation_exists_uniformizer K
  have hp : W (fieldAt v) (intoField v π) = radius := (global_value v π).trans hπ
  exact ⟨⟨_,hp.le.trans radius_lt.le⟩,hp⟩

theorem to_factor : ∃ f : O v →+* integers v, f.comp (PlaceRing.incl v.val) = intoRing v := by
  obtain ⟨t,ht⟩ := parameter_at v
  haveI : IsAdicComplete (maximalIdeal (integers v)) (integers v) :=
    LocalIntegers.complete (π:=t) ht
  apply Incidence.Completion.extend (jets_at v) (M:=maximalIdeal (integers v))
  intro x hx
  exact (residue_eq_zero_iff _).mp ((vanishes v x).mpr hx)

def compare : O v →+* integers v := (to_factor v).choose

theorem compare_incl (a : OK K) : compare v (PlaceRing.incl v.val a) = intoRing v a :=
  DFunLike.congr_fun (to_factor v).choose_spec a

theorem compare_injective : Function.Injective (compare v) := by
  rw [RingHom.injective_iff_ker_eq_bot]
  by_contra hn
  have he := eq_maximalIdeal ((RingHom.ker_isPrime (compare v)).isMaximal hn)
  obtain ⟨a,ha,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.prop.2
  have hb : PlaceRing.incl v.val a ∈ RingHom.ker (compare v) := by
    rw [he,PlaceRing.Split.max_eq]
    exact Ideal.mem_map_of_mem _ ha
  rw [RingHom.mem_ker,compare_incl] at hb
  have he' : intoField v a.val = 0 := congrArg Subtype.val hb
  exact hne (Subtype.ext ((map_eq_zero _).mp he'))

theorem maps_powers (n : ℕ) :
    (maximalIdeal (O v))^n ≤ ((maximalIdeal (integers v))^n).comap (compare v) := by
  rw [← Ideal.map_le_iff_le_comap,Ideal.map_pow]
  apply Ideal.pow_right_mono
  rw [PlaceRing.Split.max_eq,Ideal.map_map,Ideal.map_le_iff_le_comap]
  intro a ha
  rw [Ideal.mem_comap,RingHom.comp_apply,compare_incl,← residue_eq_zero_iff]
  exact (vanishes v a).mpr ha

end BUFM.PositiveBG.SinglePlace.Induction.FiniteUnits

end
end


-- Positive.ContinuousCompletionMap
section


/-! # Continuity of the comparison at a finite place -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction.FiniteUnits
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing LocalIntegers Specialization
open scoped NumberField Classical
universe u
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 490000

variable {K : Type u} [Field K] [NumberField K] (v : Place K)

theorem power_neighborhood (n : ℕ) : (↑(maximalIdeal (O v) ^ n) : Set (O v)) ∈ 𝓝 0 := by
  rw [← eval_kernel]
  exact ((eval_lc (I:=v.val) (n:=n)).isOpen_fiber 0).mem_nhds (map_zero _)

theorem into_continuous : Continuous (fun a : O v ↦ (compare v a).val) := by
  let r : O v →+* fieldAt v := (D (fieldAt v)).subtype.comp (compare v)
  change Continuous r
  apply continuous_of_continuousAt_zero
  rw [ContinuousAt,map_zero]
  intro U hU
  obtain ⟨γ,hγ⟩ := Valued.mem_nhds_zero.mp hU
  obtain ⟨m,hm⟩ := powers_small γ.ne_zero
  obtain ⟨t,ht⟩ := parameter_at v
  apply mem_of_superset (power_neighborhood v m)
  intro a ha
  apply hγ
  exact ((power_iff (π:=t) ht m (compare v a)).mp (maps_powers v m ha)).trans_lt hm

theorem compare_continuous : Continuous (compare v) :=
  continuous_induced_rng.mpr (into_continuous v)

theorem closed_integral_range : IsClosed (Set.range fun a : O v ↦ (compare v a).val) :=
  (isCompact_range (into_continuous v)).isClosed

end BUFM.PositiveBG.SinglePlace.Induction.FiniteUnits

end
end


-- Positive.SplitIdeleEvaluation
section


/-! # Evaluation on the factors of the restricted product -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction.SplitPlace
open Module IsLocalRing Primes Reduction NumberField IntermediateField Specialization
open scoped Classical
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 520000

variable {L : Type u} [Field L] [NumberField L] {ℓ : ℕ} [Fact ℓ.Prime]
    {E : IntermediateField ℚ ℂ} (h : normalClosure ℚ L ℂ ≤ E) (e : E →ₐ[ℚ] ℚ_[ℓ])

open Topology Filter UniformSpace FiniteUnits IsDedekindDomain Dwork.Hecke

theorem component_continuous (v : Place L) : Continuous (component v) := by
  have hc : Continuous (fun x : Ideles L ↦ (component v x).val) := by
    exact (continuous_apply (spectrum v)).comp
      (RestrictedProduct.continuous_coe.comp Units.continuous_val)
  haveI := top_ideles L
  refine Units.continuous_iff.mpr ⟨hc,?_⟩
  simpa only [Function.comp_def,map_inv] using hc.comp (continuous_inv (G := Ideles L))

def evaluate (τ : L →ₐ[ℚ] ℂ) : Ideles L →* ℚ_[ℓ]ˣ :=
  (Units.map (extend (e.comp (into_field h τ)).toRingHom).toMonoidHom).comp
    (component (index h e τ))

theorem evaluate_continuous (τ : L →ₐ[ℚ] ℂ) : Continuous (evaluate h e τ) := by
  have hc : Continuous (fun x : Ideles L ↦ (evaluate h e τ x).val) :=
    (continuous_extend (e.comp (into_field h τ)).toRingHom).comp
      (Units.continuous_val.comp (component_continuous _))
  haveI := top_ideles L
  refine Units.continuous_iff.mpr ⟨hc,?_⟩
  simpa only [Function.comp_def,map_inv] using hc.comp (continuous_inv (G := Ideles L))

theorem principal (τ : L →ₐ[ℚ] ℂ) (x : Lˣ) :
    evaluate h e τ (diagonal L x) = unitMap e (unitMap (into_field h τ) x) :=
  Units.ext (extend_global _ x.val)

theorem supported (τ : L →ₐ[ℚ] ℂ) {v : Place L} (hv : index h e τ ≠ v)
    (a : (integers v)ˣ) : evaluate h e τ (single v a) = 1 := by
  let b := Units.map (extend (e.comp (into_field h τ)).toRingHom).toMonoidHom
  exact (congrArg b (component_off hv a)).trans (map_one b)

end BUFM.PositiveBG.SinglePlace.Induction.SplitPlace

end
end


-- Positive.ConjugateSplitCoordinates
section


/-! # Conjugation on split coordinates from the action on completions -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction.SplitPlace
open Module IsLocalRing Primes Reduction NumberField IntermediateField Specialization
open scoped Classical
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 520000

variable {L : Type u} [Field L] [NumberField L] {ℓ : ℕ} [Fact ℓ.Prime]
    {E : IntermediateField ℚ ℂ} (h : normalClosure ℚ L ℂ ≤ E) (e : E →ₐ[ℚ] ℚ_[ℓ])

open Topology Filter UniformSpace FiniteUnits IsDedekindDomain Dwork.Hecke
variable {F : Type u} [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {D : QuadraticData F J}

/-- On finite ideles the involution acts by the continuous maps of
completions over the transported primes. -/
def LocalAction (D : QuadraticData F J) : Prop :=
  ∀ v w : Place L, (∀ x : 𝓞 L, x ∈ w.val ↔ RingOfIntegers.mapRingHom J x ∈ v.val) →
    ∃ b : fieldAt w →+* fieldAt v, Continuous b ∧
      ∀ t, b (component w t).val = (component v (D.action t)).val

theorem conjugate_place (τ : L →ₐ[ℚ] ℂ) (x : 𝓞 L) :
    x ∈ (index h e (conjugates J ℂ τ)).val ↔
      RingOfIntegers.mapRingHom J x ∈ (index h e τ).val := by
  obtain ⟨z,_,_,hz⟩ := extension e
  exact (contraction h e hz _ x).symm.trans (contraction h e hz τ (RingOfIntegers.mapRingHom J x))

theorem dense (v : Place L) : DenseRange (intoField v) := by
  let a := (spectrum v).valuation L
  have hr : DenseRange (Completion.coe' (α:=WithVal a)) := Completion.denseRange_coe
  exact hr.mono (by
    rintro _ ⟨x,rfl⟩
    exact ⟨WithVal.equiv a x,rfl⟩)

theorem evaluate_action (hd : LocalAction D) (τ : L →ₐ[ℚ] ℂ) (t : Ideles L) :
    evaluate h e τ (D.action t) = evaluate h e (conjugates J ℂ τ) t := by
  let v := index h e τ
  let σ := conjugates J ℂ τ
  let w := index h e σ
  obtain ⟨b,hb,ht⟩ := hd v w (conjugate_place h e τ)
  let f := (e.comp (into_field h τ)).toRingHom
  let g := (e.comp (into_field h σ)).toRingHom
  have he : (extend f) ∘ b = (extend g : fieldAt w → ℚ_[ℓ]) := by
    apply (dense w).equalizer ((continuous_extend f).comp hb) (continuous_extend g)
    funext x
    change extend f (b (intoField w x)) = extend g (intoField w x)
    by_cases hx : x = 0
    · simp only [hx,map_zero]
    have hx' := ht (diagonal L (Units.mk0 x hx))
    rw [D.equiv,component_diagonal,component_diagonal] at hx'
    change b (intoField w x) = intoField v (J x) at hx'
    rw [hx']
    exact (extend_global f (J x)).trans (extend_global g x).symm
  apply Units.ext
  change extend f (component v (D.action t)).val = extend g (component w t).val
  rw [← ht t]
  exact congrFun he _

end BUFM.PositiveBG.SinglePlace.Induction.SplitPlace

end
end


-- Positive.IntegralFractionsInRange
section


/-! # Fractions with unit denominator in the image of the completion -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction.FiniteUnits
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing LocalIntegers Specialization
open scoped NumberField Classical
universe u
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 490000

variable {K : Type u} [Field K] [NumberField K] (v : Place K)

theorem invertible {b : 𝓞 K} (h : b ∉ v.val) : IsUnit (PlaceRing.incl v.val b) := by
  by_contra hn
  have hm : PlaceRing.incl v.val b ∈ maximalIdeal (O v) := hn
  have ht := PlaceRing.Split.incl_mem v 1 b
  rw [pow_one,pow_one] at ht
  exact h (ht.mp hm)

theorem fraction_range (x : integers v) {a b : 𝓞 K} (hb : b ∉ v.val)
    (he : x * intoRing v b = intoRing v a) : x ∈ Set.range (compare v) := by
  obtain ⟨c,hc⟩ := isUnit_iff_exists_inv.mp (invertible v hb)
  refine ⟨PlaceRing.incl v.val a * c,?_⟩
  have hi := congrArg (compare v) hc
  rw [map_mul,compare_incl,map_one] at hi
  rw [map_mul,compare_incl,← he,mul_assoc,hi,mul_one]

theorem rational_range (t : K) (ht : intoField v t ∈ D (fieldAt v)) :
    intoField v t ∈ Set.range fun a : O v ↦ (compare v a).val := by
  let x : integers v := ⟨_,ht⟩
  have mul (a b : 𝓞 K) (he : t * b.val = a.val) :
      x * intoRing v b = intoRing v a := by
    apply Subtype.ext
    change intoField v t * (intoRing v b).val = (intoRing v a).val
    rw [compatible,compatible,← map_mul]
    exact congrArg (intoField v) he
  suffices h : x ∈ Set.range (compare v) by
    obtain ⟨u,hu⟩ := h
    exact ⟨u,congrArg Subtype.val hu⟩
  rcases ratio_total v t 1 with ⟨a,b,hb,he⟩ | ⟨a,b,hb,he⟩
  · rw [one_mul] at he
    exact fraction_range v x hb (mul a b he)
  rw [one_mul] at he
  have hs := mul b a he.symm
  apply fraction_range v x _ hs
  intro ha
  apply hb
  apply (vanishes v b).mp
  have h0 := (vanishes v a).mpr ha
  change residue _ (intoRing v a) = 0 at h0
  change residue _ (intoRing v b) = 0
  rw [← hs,map_mul,h0,mul_zero]

end BUFM.PositiveBG.SinglePlace.Induction.FiniteUnits

end
end


-- Positive.IntegralCompletionsEquiv
section



/-! # The two integral completions are canonically isomorphic -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction.FiniteUnits
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing LocalIntegers Specialization
open scoped NumberField Classical
universe u
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 490000

variable {K : Type u} [Field K] [NumberField K] (v : Place K)

theorem compare_surjective : Function.Surjective (compare v) := by
  intro x
  have he : x.val ∈ Set.range (fun a : O v ↦ (compare v a).val) := by
    rw [← (closed_integral_range v).closure_eq,mem_closure_iff_nhds]
    intro U hU
    have ho : (D (fieldAt v) : Set (fieldAt v)) ∈ 𝓝 x.val :=
      (Valued.valuationSubring_isOpen _).mem_nhds x.prop
    obtain ⟨t,htu,ht⟩ := (SplitPlace.dense v).mem_nhds (inter_mem hU ho)
    exact ⟨_,htu,rational_range v t ht⟩
  obtain ⟨a,ha⟩ := he
  exact ⟨a,Subtype.ext ha⟩

def equiv : O v ≃+* integers v :=
  RingEquiv.ofBijective (compare v) ⟨compare_injective v,compare_surjective v⟩

theorem equiv_incl (x : 𝓞 K) : equiv v (PlaceRing.incl v.val x) = intoRing v x :=
  compare_incl v x

theorem equiv_continuous : Continuous (equiv v) := compare_continuous v

theorem symm_continuous : Continuous (equiv v).symm :=
  ((equiv v).toEquiv.toHomeomorphOfContinuousClosed (equiv_continuous v)
    (equiv_continuous v).isClosedMap).symm.continuous

end BUFM.PositiveBG.SinglePlace.Induction.FiniteUnits

end
end


-- Positive.LocalEmbeddingOnIntegers
section




/-! # A rational local embedding and its integral restriction -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.OrdinaryGrading
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Specialization Induction Crystalline Sites Control
open scoped NumberField Classical
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 505000

variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] (v : PointAt K p)

open ArtinCoordinates Completions UniqueFactorizationMonoid

variable {C : Type u} [Field C] [CharZero C] [Algebra ℤ_[p] C] (P : AdicPlace p C)

abbrev LocalEmb (v : PointAt K p) (C : Type u) [Field C] [CharZero C] [Algebra ℤ_[p] C] :=
  letI := structureMap v
  letI := (coeff (algebraMap ℤ_[p] C)).toAlgebra
  localField v →ₐ[ℚ_[p]] C

def evalLocal (s : LocalEmb v C) : localField v →+* C :=
  letI := structureMap v
  letI := (coeff (algebraMap ℤ_[p] C)).toAlgebra
  s.toRingHom

def restrict (s : LocalEmb v C) : K →ₐ[ℚ] C :=
  ((evalLocal v s).comp (PlaceRing.atField v.v)).toRatAlgHom

def onO (s : LocalEmb v C) : O v.v →+* C :=
  (evalLocal v s).comp (algebraMap (O v.v) (localField v))

theorem on_scalars (s : LocalEmb v C) (x : ℤ_[p]) :
    onO v s (scalar v x) = algebraMap ℤ_[p] C x := by
  letI := (scalar v).toAlgebra
  letI := structureMap v
  letI := (coeff (algebraMap ℤ_[p] C)).toAlgebra
  haveI := rational_tower v
  change s (algebraMap (integral v).D (localField v)
    (algebraMap ℤ_[p] (integral v).D x)) = _
  rw [← IsScalarTower.algebraMap_apply,IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (localField v),
    s.commutes]
  exact IsFractionRing.lift_algebraMap (g:=algebraMap ℤ_[p] C)
    (Coefficient.injective (algebraMap ℤ_[p] C)) _

theorem bounded (s : LocalEmb v C) (x : O v.v) : IsIntegral ℤ_[p] (onO v s x) := by
  letI := (scalar v).toAlgebra
  haveI : Module.Finite ℤ_[p] (integral v).D := Coefficient.finite_scalar_map (V:=integral v) (scalar v)
  let b : (integral v).D →ₐ[ℤ_[p]] C := ⟨onO v s,on_scalars v s⟩
  exact IsIntegral.map b (Algebra.IsIntegral.isIntegral (R:=ℤ_[p]) (A:=(integral v).D) x)

def toClosure (s : LocalEmb v C) : O v.v →+* integralClosure ℤ_[p] C :=
  (onO v s).codRestrict _ (bounded v s)

theorem on_global (s : LocalEmb v C) (x : OK K) :
    toClosure v s (PlaceRing.incl v.v.val x) = AdicPlace.integers (restrict v s).toRingHom x := by
  apply Subtype.ext
  exact congrArg (evalLocal v s) (PlaceRing.atField_int v.v x).symm

end BUFM.PositiveBG.SinglePlace.OrdinaryGrading

end
end


-- Positive.PrimeOfLocalEmbedding
section


/-! # An embedding of a local field restricts to the prescribed prime -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.OrdinaryGrading
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Specialization Induction Crystalline Sites Control
open scoped NumberField Classical
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 505000

variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] (v : PointAt K p)

open ArtinCoordinates Completions UniqueFactorizationMonoid

variable {C : Type u} [Field C] [CharZero C] [Algebra ℤ_[p] C] (P : AdicPlace p C)

theorem contraction (s : LocalEmb v C) :
    P.P.comap (toClosure v s) = maximalIdeal (O v.v) := by
  apply eq_maximalIdeal
  apply (P.prime.comap _).isMaximal
  intro he
  have hp : (p : O v.v) ∈ P.P.comap (toClosure v s) := by
    rw [Ideal.mem_comap,map_natCast]
    exact P.above
  rw [he,Ideal.mem_bot] at hp
  exact Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero hp

theorem prime_restrict (s : LocalEmb v C) :
    P.atField (restrict v s).toRingHom = v.v := by
  apply Subtype.ext
  ext a
  change AdicPlace.integers (restrict v s).toRingHom a ∈ P.P ↔ a ∈ v.v.val
  rw [← on_global,← Ideal.mem_comap,contraction]
  simpa only [pow_one] using PlaceRing.Split.incl_mem v.v 1 a

end BUFM.PositiveBG.SinglePlace.OrdinaryGrading

end
end


-- Positive.UniqueLocalExtension
section


/-! # Uniqueness of extending an embedding from the number field -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.OrdinaryGrading
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Specialization Induction Crystalline Sites Control
open scoped NumberField Classical
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 505000

variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] (v : PointAt K p)

open ArtinCoordinates Completions UniqueFactorizationMonoid

variable {C : Type u} [Field C] [CharZero C] [Algebra ℤ_[p] C] (P : AdicPlace p C)

omit [Fact p.Prime] in
theorem approximate_at_p (x : O v.v) (n : ℕ) :
    ∃ a : OK K, (p : O v.v)^n ∣ x - PlaceRing.incl v.v.val a := by
  obtain ⟨a,ha⟩ := (FiniteUnits.jets_at v.v).dense x (ram v.v * n)
  rw [pow_mul,← modulus_exact _ v.char,modulus,Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at ha
  exact ⟨a,ha⟩

variable [Algebra.IsAlgebraic ℤ_[p] C]
include P

theorem closure_unique {s t : LocalEmb v C} (h : restrict v s = restrict v t)
    (x : O v.v) : toClosure v s x = toClosure v t x := by
  apply sub_eq_zero.mp
  apply separated P
  intro n
  obtain ⟨a,z,hz⟩ := approximate_at_p v x n
  have hs := congrArg (toClosure v s) hz
  have ht := congrArg (toClosure v t) hz
  rw [map_sub,on_global,map_mul,map_pow,map_natCast,h] at hs
  rw [map_sub,on_global,map_mul,map_pow,map_natCast] at ht
  exact ⟨toClosure v s z - toClosure v t z,by rw [mul_sub,← hs,← ht,sub_sub_sub_cancel_right]⟩

theorem restrict_injective :
    Function.Injective (restrict v (C:=C)) := by
  intro s t h
  have he : evalLocal v s = evalLocal v t := by
    apply IsFractionRing.ringHom_ext (A:=(integral v).D)
    intro x
    exact congrArg Subtype.val (closure_unique v P h x)
  letI := structureMap v
  letI := (coeff (algebraMap ℤ_[p] C)).toAlgebra
  exact AlgHom.ext fun x ↦ DFunLike.congr_fun he x

end BUFM.PositiveBG.SinglePlace.OrdinaryGrading

end
end


-- Positive.AllLocalEmbeddings
section


/-! # Global embeddings as the disjoint union of the local embeddings -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.OrdinaryGrading
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Specialization Induction Crystalline Sites Control
open scoped NumberField Classical
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 505000

variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] (v : PointAt K p)

open ArtinCoordinates Completions UniqueFactorizationMonoid

variable {C : Type u} [Field C] [CharZero C] [Algebra ℤ_[p] C] (P : AdicPlace p C)

variable [IsAlgClosed C]

def finiteEmb : Fintype (LocalEmb v C) :=
  letI := structureMap v
  letI := (coeff (algebraMap ℤ_[p] C)).toAlgebra
  haveI : FiniteDimensional ℚ_[p] (localField v) := finite v
  inferInstanceAs (Fintype (localField v →ₐ[ℚ_[p]] C))

attribute [local instance] finiteEmb

theorem count_local (C : Type u) [Field C] [CharZero C] [Algebra ℤ_[p] C] [IsAlgClosed C] :
    Fintype.card (LocalEmb v C) = degree v.v := by
  letI := structureMap v
  letI := (coeff (algebraMap ℤ_[p] C)).toAlgebra
  haveI : FiniteDimensional ℚ_[p] (localField v) := finite v
  exact (AlgHom.card ℚ_[p] (localField v) C).trans (local_degree v)

abbrev AllLocal (K C : Type u) [Field K] [NumberField K] [Field C] [CharZero C] (p : ℕ)
    [Fact p.Prime] [Algebra ℤ_[p] C] :=
  Σ v : ↥(aboveEll K p), LocalEmb (atPlace v) C

def restrictAll : AllLocal K C p → (K →ₐ[ℚ] C) :=
  fun y ↦ restrict (atPlace y.1) y.2

theorem count_all : Fintype.card (AllLocal K C p) = Fintype.card (K →ₐ[ℚ] C) := by
  rw [Fintype.card_sigma,AlgHom.card,← total_degree K p]
  exact Finset.sum_congr rfl fun i _ ↦ count_local (atPlace i) C

variable [Algebra.IsAlgebraic ℤ_[p] C]
include P in
theorem bijective_restriction : Function.Bijective (restrictAll (K:=K) (C:=C) (p:=p)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,count_all⟩
  rintro ⟨v,s⟩ ⟨w,t⟩ he
  have he' : restrict (atPlace v) s = restrict (atPlace w) t := he
  have hw := prime_restrict (atPlace v) P s
  rw [he',prime_restrict] at hw
  have ht : w = v := Subtype.ext hw
  subst w
  exact congrArg (Sigma.mk v) (restrict_injective _ P he')

def allEmbeddings : AllLocal K C p ≃ (K →ₐ[ℚ] C) :=
  Equiv.ofBijective _ (bijective_restriction P)

end BUFM.PositiveBG.SinglePlace.OrdinaryGrading

end
end


-- Positive.LocalEmbeddingsAtFactors
section


/-! # Moving local algebraic embeddings to the actual finite idele factor -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.OrdinaryGrading
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Specialization Induction Crystalline Sites Control
open scoped NumberField Classical
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 505000

variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] (v : PointAt K p)

open ArtinCoordinates Completions UniqueFactorizationMonoid

variable {C : Type u} [Field C] [CharZero C] [Algebra ℤ_[p] C] (P : AdicPlace p C)

open FiniteUnits

def toLocal : fieldAt v.v ≃+* localField v :=
  IsFractionRing.ringEquivOfRingEquiv (FiniteUnits.equiv v.v).symm

omit [Fact p.Prime] in
theorem toLocal_int (x : integers v.v) :
    toLocal v x.val = algebraMap (O v.v) (localField v) ((FiniteUnits.equiv v.v).symm x) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap (K:=fieldAt v.v) (L:=localField v)
    (FiniteUnits.equiv v.v).symm x

omit [Fact p.Prime] in
theorem toLocal_field (a : K) : toLocal v (intoField v.v a) = PlaceRing.atField v.v a := by
  suffices h : (toLocal v).toRingHom.comp (intoField v.v) = PlaceRing.atField v.v from
    DFunLike.congr_fun h a
  apply PlaceRing.atField_ext
  intro x
  rw [PlaceRing.atField_int]
  change toLocal v (intoRing v.v x).val = _
  rw [toLocal_int,← equiv_incl,RingEquiv.symm_apply_apply]

def localMap (s : LocalEmb v C) : fieldAt v.v →+* C :=
  (evalLocal v s).comp (toLocal v).toRingHom

theorem extends_field (s : LocalEmb v C) (x : K) :
    localMap v s (intoField v.v x) = restrict v s x := by
  change evalLocal v s (toLocal v (intoField v.v x)) = _
  rw [toLocal_field]
  rfl

theorem component_single (w : Place K) (u : (integers w)ˣ) :
    (component w (single w u)).val = u.val.val := by
  change (integralUnits K (Pi.mulSingle w u)).val (spectrum w) = _
  rw [integralUnits_eval,Pi.mulSingle_eq_same]

theorem eval_unit (s : LocalEmb v C) (u : (integers v.v)ˣ) :
    localMap v s (component v.v (single v.v u)).val =
      onO v s ((FiniteUnits.equiv v.v).symm u.val) := by
  rw [component_single]
  exact congrArg (evalLocal v s) (toLocal_int v u.val)

end BUFM.PositiveBG.SinglePlace.OrdinaryGrading

end
end


-- Positive.ExtensionsAtEveryPlace
section


/-! # Simultaneously extending every global embedding -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.OrdinaryGrading
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Specialization Induction Crystalline Sites Control
open scoped NumberField Classical
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 505000

variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] (v : PointAt K p)

open ArtinCoordinates Completions UniqueFactorizationMonoid

variable {C : Type u} [Field C] [CharZero C] [Algebra ℤ_[p] C] (P : AdicPlace p C)

open FiniteUnits
variable [IsAlgClosed C] [Algebra.IsAlgebraic ℤ_[p] C]

theorem one_map (τ : K →ₐ[ℚ] C) :
    ∃ b : fieldAt (P.atField τ.toRingHom) →+* C,
      (∀ x : K, b (intoField _ x) = τ x) ∧
      ∀ z : AllLocal K C p, restrictAll z = τ → ∀ t : Ideles K,
        b (component _ t).val =
          localMap (atPlace z.1) z.2 (component z.1.val t).val := by
  obtain ⟨⟨w,s⟩,rfl⟩ := (bijective_restriction P).surjective τ
  have he : P.atField (restrictAll (K:=K) (C:=C) (p:=p) ⟨w,s⟩).toRingHom = w.val :=
    prime_restrict (atPlace w) P s
  rw [he]
  refine ⟨localMap (atPlace w) s,extends_field _ s,?_⟩
  intro z hz t
  have hh := (bijective_restriction P).injective hz
  subst z
  rfl

def Chosen (B : LocalEmbeddings K P) : Prop :=
  ∀ z : AllLocal K C p, ∀ t : Ideles K,
    (B.eval (restrictAll z) t).val = localMap (atPlace z.1) z.2 (component z.1.val t).val

theorem choose_maps : ∃ B : LocalEmbeddings K P, Chosen P B := by
  choose b hb hc using one_map (K:=K) P
  exact ⟨⟨b,hb⟩,fun z t ↦ hc (restrictAll z) z rfl t⟩

end BUFM.PositiveBG.SinglePlace.OrdinaryGrading

end
end


-- Positive.SplitCoordinateRealization
section


/-! # Split coordinates and their support from a rational embedding -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction.SplitPlace
open Module IsLocalRing Primes Reduction NumberField IntermediateField Specialization
open scoped Classical
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 520000

variable {L : Type u} [Field L] [NumberField L] {ℓ : ℕ} [Fact ℓ.Prime]
    {E : IntermediateField ℚ ℂ} (h : normalClosure ℚ L ℂ ≤ E) (e : E →ₐ[ℚ] ℚ_[ℓ])

open Topology Filter UniformSpace FiniteUnits IsDedekindDomain Dwork.Hecke
variable {F : Type u} [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {D : QuadraticData F J}
open QuadraticData
variable {K : Type u} [Field K] [NumberField K] [Algebra K L] (V : FieldView K L)
    {A : FieldSymbol L}

/-- Cyclotomic norm formula for the geometric symbol. -/
def Cyclotomy (D : QuadraticData F J) (A : FieldSymbol L) : Prop :=
  ∀ t x, A.ρ t = NormSymbol.projection (GK L) x →
    incUnits ℓ (epsilon L ℓ x) =
      rationalUnits ℚ_[ℓ] (D.upstairs t) * ∏ τ, evaluate h e τ t

def coordinates (b : LocalAction D) : SplitCoordinates D E ℓ where
  e := e
  value := evaluate h e
  continuous := evaluate_continuous h e
  on_diagonal _ τ x := principal h e τ x
  action := evaluate_action h e b

def realization (b : LocalAction D) (n : Cyclotomy h e D A) : FieldwiseSplit V D A E ℓ where
  toSplitCoordinates := coordinates h e b
  splits _ hv _ hl := splits h e V hv hl
  cyclotomic := n
  outside v hv u τ :=
    supported h e τ (v:=v) (fun he ↦ hv (he ▸ char h e τ)) u
  support v hv l hl := by
    obtain ⟨j,hj⟩ := realize h e V hv hl
    refine ⟨j,fun g y hy u τ hτ ↦ supported h e τ ?_ u⟩
    intro he
    exact hτ (distinct h e (he.trans (hj g y hy).symm))

end BUFM.PositiveBG.SinglePlace.Induction.SplitPlace

end
end


-- Positive.ProductOverLocalFibre
section


/-! # The product over a single fibre is the local norm -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.OrdinaryGrading
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Specialization Induction Crystalline Sites Control
open scoped NumberField Classical
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 505000

variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] (v : PointAt K p)

open ArtinCoordinates Completions UniqueFactorizationMonoid

variable {C : Type u} [Field C] [CharZero C] [Algebra ℤ_[p] C] (P : AdicPlace p C)

open FiniteUnits
variable [IsAlgClosed C] [Algebra.IsAlgebraic ℤ_[p] C]

attribute [local instance] finiteEmb

def onUnits (w : Place K) : (O w)ˣ ≃* (integers w)ˣ :=
  Units.mapEquiv (FiniteUnits.equiv w).toMulEquiv

variable {B : LocalEmbeddings K P}

omit [IsAlgClosed C] [Algebra.IsAlgebraic ℤ_[p] C] in
theorem fibre_value (hB : Chosen P B) (w : ↥(aboveEll K p)) (x : (O w.val)ˣ)
    (s : LocalEmb (atPlace w) C) :
    (B.eval (restrict (atPlace w) s) (single w.val (onUnits w.val x))).val =
      onO (atPlace w) s x.val := by
  have he := hB ⟨w,s⟩ (single w.val (onUnits w.val x))
  refine he.trans ((eval_unit (atPlace w) s (onUnits w.val x)).trans ?_)
  exact congrArg _ ((FiniteUnits.equiv w.val).symm_apply_apply x.val)

omit [IsAlgClosed C] [Algebra.IsAlgebraic ℤ_[p] C] in
theorem fibre_off (hB : Chosen P B) (w j : ↥(aboveEll K p)) (hj : j ≠ w)
    (x : (O w.val)ˣ) (s : LocalEmb (atPlace j) C) :
    (B.eval (restrict (atPlace j) s) (single w.val (onUnits w.val x))).val = 1 := by
  refine (hB ⟨j,s⟩ _).trans ?_
  change localMap (atPlace j) s (component j.val (single w.val _)).val = _
  rw [component_off (show j.val ≠ w.val from mt Subtype.ext hj),Units.val_one,map_one]

theorem fibre_product (hB : Chosen P B) (w : ↥(aboveEll K p)) (x : (O w.val)ˣ) :
    (∏ τ, B.eval τ (single w.val (onUnits w.val x))).val =
      coeff (algebraMap ℤ_[p] C) (normOfUnit (atPlace w) x) := by
  let t := single w.val (onUnits w.val x)
  change (Units.coeHom C) (∏ τ, B.eval τ t) = _
  rw [map_prod,← Equiv.prod_comp (allEmbeddings (K:=K) P) (fun τ ↦ (Units.coeHom C) (B.eval τ t)),
    Fintype.prod_sigma,Fintype.prod_eq_single w]
  · have hh := product_formula (atPlace w) (algebraMap ℤ_[p] C) x 1
    rw [zpow_one] at hh
    refine Eq.trans ?_ hh
    letI := structureMap (atPlace w)
    letI := (coeff (algebraMap ℤ_[p] C)).toAlgebra
    haveI : FiniteDimensional ℚ_[p] (localField (atPlace w)) := finite (atPlace w)
    unfold labels
    refine Finset.prod_congr rfl (fun s _ ↦ ?_)
    rw [zpow_one]
    exact fibre_value P hB w x s
  · intro j hj
    exact Finset.prod_eq_one fun s _ ↦ fibre_off P hB w j hj x s

end BUFM.PositiveBG.SinglePlace.OrdinaryGrading

end
end
