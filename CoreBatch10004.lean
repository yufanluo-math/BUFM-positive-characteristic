import CoreBatch00744
import BUFM.RootsClose
import CoreBatch00315
import CoreBatch00330
import CoreBatch00287
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import CoreBatch00737
import CoreBatch00751


-- Positive.UniformCharacterDepth
section



/-! # One congruence depth for all the values of a locally constant map -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Filter Topology Patch
variable [TopologicalSpace R] [CompactSpace R] [T2Space R] [IsTopologicalRing R]
    [IsLocalRing R] [IsNoetherianRing R] {D : Type u} {f : R → D}

omit [IsLocalRing R] [IsNoetherianRing R] in
theorem closed_principal (z : R) (k : ℕ) :
    IsClosed ((Ideal.span {z} ^ k : Ideal R) : Set R) := by
  have he : ((Ideal.span {z} ^ k : Ideal R) : Set R) =
      Set.range (fun a : R ↦ z^k * a) := by
    ext x
    rw [SetLike.mem_coe,Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    exact ⟨fun ⟨y,hy⟩ ↦ ⟨y,hy.symm⟩,fun ⟨y,hy⟩ ↦ ⟨y,hy.symm⟩⟩
  rw [he]
  exact (isCompact_range (continuous_const.mul continuous_id)).isClosed

theorem single_depth {z : R} (hz : ¬IsUnit z) (h : IsLocallyConstant f) :
    ∃ n : ℕ, ∀ x y : R, x - y ∈ Ideal.span {z} ^ n → f x = f y := by
  by_contra! hn
  choose x y he hbad using hn
  obtain ⟨u,hu⟩ := Marked.compact_limit (fun n ↦ (x n,y n))
  have h₁ : Tendsto x track (𝓝 u.1) := (continuous_fst.tendsto u).comp hu
  have h₂ : Tendsto y track (𝓝 u.2) := (continuous_snd.tendsto u).comp hu
  have ha : u.1 - u.2 ∈ ⨅ k : ℕ, Ideal.span {z} ^ k := by
    rw [Ideal.mem_iInf]
    intro k
    refine (closed_principal z k).mem_of_tendsto (h₁.sub h₂) ?_
    exact ((eventually_ge_atTop k).filter_mono track_le).mono
      fun n hnk ↦ Ideal.pow_le_pow_right hnk (he n)
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (mt Ideal.span_singleton_eq_top.mp hz),
    Ideal.mem_bot,sub_eq_zero] at ha
  obtain ⟨n,hx,hy⟩ := ((h₁.eventually ((IsLocallyConstant.iff_eventually_eq _).mp h u.1)).and
    (h₂.eventually ((IsLocallyConstant.iff_eventually_eq _).mp h u.2))).exists
  exact hbad n (hx.trans ((congrArg f ha).trans hy.symm))

theorem uniform_depth {ι : Type u} [Finite ι] {z : R} (hz : ¬IsUnit z)
    {g : ι → R → D} (h : ∀ i, IsLocallyConstant (g i)) :
    ∀ᶠ n : ℕ in atTop, ∀ i x y, x - y ∈ Ideal.span {z} ^ n → g i x = g i y := by
  apply eventually_all.mpr
  intro i
  obtain ⟨k,hk⟩ := single_depth hz (h i)
  exact (eventually_ge_atTop k).mono fun n hn x y he ↦ hk _ _ (Ideal.pow_le_pow_right hn he)

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.AxesOnCompletedUnits
section



/-! # Finite character axes in the completed integral coordinates -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

set_option synthInstance.maxHeartbeats 130000
namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Primes Reduction NumberField
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {p : ℕ}

open OrdinaryGroup Filter
variable {D : Type u} [CommGroup D] {f : (O v)ˣ →* D} {b : ℕ}

def unitsCopy (v : Place K) := Units.mapEquiv (panelCopy v).toMulEquiv


theorem copy_π (v : Place K) :
    (panelCopy v).symm ⟨(panel v).π,(panel v).integral⟩ = π v :=
  (panelCopy v).symm_apply_apply (π v)

theorem copy_eq {x y : (panel v).O} :
    modπ (panel v) b x = modπ (panel v) b y ↔
    π v ^ b ∣ (panelCopy v).symm x - (panelCopy v).symm y := by
  rw [Ideal.Quotient.eq,powerIdeal,Ideal.mem_span_singleton,← map_sub]
  constructor
  · intro h
    have he := map_dvd (panelCopy v).symm h
    rwa [map_pow,copy_π] at he
  intro h
  have he := map_dvd (panelCopy v) h
  rw [map_pow,RingEquiv.apply_symm_apply] at he
  exact he

def Deep (b : ℕ) (f : (O v)ˣ →* D) : Prop :=
  ∀ x y : O v, π v ^ b ∣ x - y → padded f x = padded f y

theorem deep_eventually {ι : Type u} [Finite ι] {d : ι → (O v)ˣ →* D}
    (hl : ∀ i, IsLocallyConstant (d i)) :
    ∀ᶠ b : ℕ in atTop, ∀ i, Deep b (d i) :=
  (uniform_depth (R:=O v) (z:=π v) (g:=fun i ↦ padded (d i))
    (π_irreducible v).not_isUnit (fun i ↦ pad_lc (hl i))).mono fun n hn i x y he ↦
      hn i x y (by rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]; exact he)

def Deep.axis (h : Deep b f) : FiniteAxis (panel v) b D where
  f := f.comp (unitsCopy v).symm.toMonoidHom
  same u w he := by
    have hh := h _ _ ((copy_eq (v:=v) (b:=b)).mp he)
    change padded f ((unitsCopy v).symm u).val = padded f ((unitsCopy v).symm w).val at hh
    rw [padded_unit,padded_unit] at hh
    exact hh

theorem Deep.value (h : Deep b f) (x : (O v)ˣ) : h.axis.f (unitsCopy v x) = f x :=
  congrArg f ((unitsCopy v).symm_apply_apply x)

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.IntegralMatrixCoordinates
section




/-! # Matrix entries over the completion at integral depth -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Primes Reduction NumberField
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {p : ℕ}

open Sites Completions Control
set_option synthInstance.maxHeartbeats 120000

open OrdinaryGroup
variable {ι D : Type u} [LinearOrder ι] [Fintype ι] [CommGroup D] {b t : ℕ}
    {f : (O v)ˣ →* D}
set_option maxHeartbeats 2400000

def integralMatrix (v : Place K) (ι : Type u) [LinearOrder ι] [Fintype ι] (t : ℕ) :
    full (panel v) ι t →* Matrix ι ι (O v) :=
  (panelCopy v).symm.toRingHom.mapMatrix.toMonoidHom.comp OrdinaryGroup.matrix

theorem matrix_one (x : full (panel v) ι t)
    (he : integralMatrix v ι t x = 1) : x.val = 1 := by
  apply Units.ext
  have hm : OrdinaryGroup.matrix x = 1 := by
    apply Matrix.map_injective (f:=(panelCopy v).symm.toRingHom) (panelCopy v).symm.injective
    exact he.trans (map_one (panelCopy v).symm.toRingHom.mapMatrix).symm
  exact (congrArg (panel v).O.subtype.mapMatrix hm).trans (map_one _)

theorem upper_at (hv : Primes.below v = p) (ht : 0 < t) (hb : ram v * b ≤ t)
    (x : full (panel v) ι t) :
    (Control.reduce p b (integralMatrix v ι t) x).BlockTriangular id := by
  intro i j hij
  have h : modπ (panel v) t (OrdinaryGroup.matrix x i j) = modπ (panel v) t 0 :=
    (OrdinaryGroup.upper ht x hij).trans (map_zero _).symm
  rw [copy_eq,map_zero,sub_zero] at h
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [modulus_exact _ hv,← pow_mul]
  apply Ideal.pow_le_pow_right hb
  rw [← (parameter v).choose_spec.2,Ideal.span_singleton_pow,Ideal.mem_span_singleton]
  exact h

theorem Deep.matrix_value (h : Deep t f) (ht : 0 < t)
    (x : full (panel v) ι t) (i : ι) :
    h.axis.f (unit ht x i) = padded f (integralMatrix v ι t x i i) :=
  (padded_unit f ((unitsCopy v).symm (unit ht x i))).symm


end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.FieldAtPlace
section



/-! # Embedding the ground field into the fraction field of the completed integers -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Primes Reduction NumberField
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {p : ℕ}

open scoped Multiplicative
open IsDedekindDomain Topology Filter
set_option synthInstance.maxHeartbeats 260000

scoped instance fraction_ok (K : Type u) [Field K] [NumberField K] :
    IsFractionRing (OK K) K := inferInstanceAs (IsFractionRing (𝓞 K) K)

def atField (v : Place K) : K →+* FractionRing (O v) :=
  IsFractionRing.lift (g:=(into (O v)).comp (incl v.val))
    (into_inj.comp (integers_injective v))

theorem atField_int (v : Place K) (a : OK K) :
    atField v (algebraMap (OK K) K a) = into (O v) (incl v.val a) :=
  IsFractionRing.lift_algebraMap (K:=K) (g:=(into (O v)).comp (incl v.val))
    (into_inj.comp (integers_injective v)) a

theorem atField_ext {F : Type u} [Field F] {f g : K →+* F}
    (h : ∀ a : OK K, f (algebraMap (OK K) K a) = g (algebraMap (OK K) K a)) : f = g :=
  IsFractionRing.ringHom_ext h

theorem integer_unit (v : Place K) {a : OK K} (h : a ∉ v.val) : IsUnit (incl v.val a) := by
  rw [← residue_ne_zero_iff_isUnit]
  intro he
  have hh : residue_at v (residue (O v) (incl v.val a)) = 0 := by rw [he,map_zero]
  rw [residue_first,first_incl] at hh
  exact h (Ideal.Quotient.eq_zero_iff_mem.mp hh)

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.MapOfCompletions
section


/-! # Functoriality on the compact rings of integers -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

variable {S : Type u} [CommRing S] {J : Ideal S} {f : R →+* S}
    (hf : I ≤ J.comap f)

def jetMap (n : ℕ) : Jet I n →+* Jet J n :=
  Ideal.quotientMap (J^n) f (Ideal.map_le_iff_le_comap.mp
    (by rw [Ideal.map_pow]; exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr hf) _))

def onJets : (∀ n, Jet I n) →+* ∀ n, Jet J n :=
  Pi.ringHom fun n ↦ (jetMap hf n).comp (Pi.evalRingHom _ n)

theorem onJets_cts : Continuous (onJets hf) :=
  continuous_pi fun n ↦ (continuous_of_discreteTopology (f:=jetMap hf n)).comp (continuous_apply n)

def transport : complete I →+* complete J :=
  ((onJets hf).comp (complete I).subtype).codRestrict _ fun x ↦ by
    have he : Set.MapsTo (onJets hf) (Set.range (jets I)) (Set.range (jets J)) := by
      rintro _ ⟨y,rfl⟩
      exact ⟨f y,rfl⟩
    exact he.closure (onJets_cts hf) x.prop

theorem transport_continuous : Continuous (transport hf) :=
  ((onJets_cts hf).comp continuous_subtype_val).subtype_mk _

theorem transport_incl (x : R) : transport hf (incl I x) = incl J (f x) := rfl

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.SplitLocalDegree
section




/-! # Ramification and residue degree one at each split prime -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Primes Reduction NumberField
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {p : ℕ}

open scoped Multiplicative
open IsDedekindDomain Topology Filter
set_option synthInstance.maxHeartbeats 260000

open Completions

theorem ram_not_square {S : Type u} [CommRing S] {f : R →+* S} {J : Ideal S}
    (h : Ideal.ramificationIdx f I J = 1) : ¬ I.map f ≤ J^2 := by
  classical
  by_cases he : ∃ n : ℕ, ∀ k : ℕ, I.map f ≤ J^k → k ≤ n
  · intro hh
    rw [Ideal.ramificationIdx_eq_find he] at h
    have hl := Nat.find_spec he 2 hh
    omega
  push_neg at he
  exact fun _ ↦ one_ne_zero (h.symm.trans (Ideal.ramificationIdx_eq_zero he))

variable {J : FieldView K L} (E : Arithmetic.{u}) (hs : SplitAt J v)
    (hw : Reduction.below K w = v)

include hw hs E in
theorem ones [IsGalois K L] :
    Ideal.ramificationIdx (algebraMap (𝓞 K) (𝓞 L)) (idealOf v) (idealOf w) = 1 ∧
    (idealOf v).inertiaDeg (idealOf w) = 1 := by
  obtain ⟨l,hl⟩ := prime_above v
  have h := ideal_mul hw
  rw [split_size E J hl (hs _ hl)] at h
  have he := Nat.eq_of_mul_eq_mul_left Module.finrank_pos (h.trans (mul_one _).symm)
  exact ⟨Nat.eq_one_of_mul_eq_one_right he,Nat.eq_one_of_mul_eq_one_left he⟩

include hw hs E in
theorem norm_same [IsGalois K L] : Primes.norm w = Primes.norm v := by
  haveI : (idealOf v).IsMaximal := res_max v
  haveI : (idealOf w).LiesOver (idealOf v) := ⟨congrArg Subtype.val hw.symm⟩
  letI := Ideal.Quotient.field (idealOf v)
  haveI : Finite (𝓞 K ⧸ idealOf v) := res_finite _
  haveI : Finite (𝓞 L ⧸ idealOf w) := res_finite _
  haveI : Module.Finite (𝓞 K ⧸ idealOf v) (𝓞 L ⧸ idealOf w) := Module.Finite.of_finite
  change Nat.card (𝓞 L ⧸ idealOf w) = Nat.card (𝓞 K ⧸ idealOf v)
  rw [Module.natCard_eq_pow_finrank (K:=𝓞 K ⧸ idealOf v),← Ideal.inertiaDeg_algebraMap,
    (ones E hs hw).2,pow_one]

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.CompletedPlaceMap
section


/-! # The homomorphism of completed integer rings above a finite place -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Primes Reduction NumberField
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {p : ℕ}

open scoped Multiplicative
open IsDedekindDomain Topology Filter
set_option synthInstance.maxHeartbeats 260000

open Completions
variable {J : FieldView K L} (E : Arithmetic.{u}) (hs : SplitAt J v)
    (hw : Reduction.below K w = v)
namespace Split

abbrev basic (K L : Type u) [Field K] [Field L] [Algebra K L] : OK K →+* OK L :=
  algebraMap (𝓞 K) (𝓞 L)

def onO : O v →+* O w :=
  transport (f:=basic K L) (show v.val ≤ w.val.comap (basic K L) from (congrArg Subtype.val hw.symm).le)

omit [NumberField L] in
theorem onO_incl (a : OK K) : onO hw (incl v.val a) = incl w.val (basic K L a) := rfl

omit [NumberField L] in
theorem cont : Continuous (onO hw) := transport_continuous _

theorem incl_mem (w : Place L) (n : ℕ) (a : OK L) :
    incl w.val a ∈ maximalIdeal (O w) ^ n ↔ a ∈ w.val ^ n := by
  rw [← eval_kernel,RingHom.mem_ker,eval_incl]
  exact Ideal.Quotient.eq_zero_iff_mem

theorem max_eq (v : Place K) :
    maximalIdeal (O v) = v.val.map (incl v.val) := by
  haveI := res_max v
  exact kernel_max.symm.trans first_ker

theorem map_iff (n : ℕ) :
    (maximalIdeal (O v)).map (onO hw) ≤ maximalIdeal (O w) ^ n ↔
      v.val.map (basic K L) ≤ w.val ^ n := by
  rw [max_eq,Ideal.map_map,Ideal.map_le_iff_le_comap,Ideal.map_le_iff_le_comap]
  constructor
  · exact fun h a ha ↦ (incl_mem w n _).mp (h ha)
  exact fun h a ha ↦ (incl_mem w n _).mpr (h ha)

end Split

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.SplitUniformizer
section


/-! # A uniformizer stays a uniformizer at a completely split place -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Primes Reduction NumberField
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {p : ℕ}

open scoped Multiplicative
open IsDedekindDomain Topology Filter
set_option synthInstance.maxHeartbeats 260000

open Completions
variable {J : FieldView K L} (E : Arithmetic.{u}) (hs : SplitAt J v)
    (hw : Reduction.below K w = v)
namespace Split

open IsDiscreteValuationRing

theorem maps_max :
    (maximalIdeal (O v)).map (onO hw) ≤ maximalIdeal (O w) := by
  have h := map_iff hw 1
  rw [pow_one,pow_one] at h
  exact h.mpr (Ideal.map_le_iff_le_comap.mpr (congrArg Subtype.val hw.symm).le)

instance localMap : IsLocalHom (onO hw) :=
  ((local_hom_TFAE _).out 0 2).mpr (maps_max hw)

theorem at_first_power (w : Place L) {I : Ideal (O w)}
    (h : I ≤ maximalIdeal (O w)) (h₂ : ¬ I ≤ maximalIdeal (O w)^2) :
    I = maximalIdeal (O w) := by
  have e := (irreducible_iff_uniformizer _).mp (π_irreducible w)
  obtain ⟨n,hn⟩ := ideal_eq_span_pow_irreducible
    (show I ≠ ⊥ from fun he ↦ h₂ (he.symm ▸ bot_le)) (π_irreducible w)
  rw [← Ideal.span_singleton_pow,← e] at hn
  rw [hn] at h h₂ ⊢
  have ha : n ≠ 0 := by
    rintro rfl
    rw [pow_zero,Ideal.one_eq_top] at h
    exact (maximalIdeal.isMaximal _).ne_top (top_unique h)
  have hb : ¬2 ≤ n := fun hl ↦ h₂ (Ideal.pow_le_pow_right hl)
  rw [show n = 1 by omega,pow_one]

include E hs in
theorem uniformizer [IsGalois K L] :
    maximalIdeal (O w) = Ideal.span {onO hw (π v)} := by
  have h : ¬ (maximalIdeal (O v)).map (onO hw) ≤ maximalIdeal (O w)^2 := by
    rw [map_iff]
    exact ram_not_square (ones E hs hw).1
  have e := (at_first_power w (maps_max hw) h).symm
  rwa [(irreducible_iff_uniformizer _).mp (π_irreducible v),
    Ideal.map_span,Set.image_singleton] at e

end Split

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.SplitResidueLift
section


/-! # Lifting residues and cancellation on the source DVR -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Primes Reduction NumberField
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {p : ℕ}

open scoped Multiplicative
open IsDedekindDomain Topology Filter
set_option synthInstance.maxHeartbeats 260000

open Completions
variable {J : FieldView K L} (E : Arithmetic.{u}) (hs : SplitAt J v)
    (hw : Reduction.below K w = v)
namespace Split

theorem injective : Function.Injective (onO hw) := by
  rw [RingHom.injective_iff_ker_eq_bot]
  by_contra h
  have he := eq_maximalIdeal ((RingHom.ker_isPrime (onO hw)).isMaximal h)
  obtain ⟨a,ha,ha'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.prop.2
  have hm : incl v.val a ∈ RingHom.ker (onO hw) := by
    rw [he,max_eq]
    exact Ideal.mem_map_of_mem _ ha
  have h₀ := RingHom.mem_ker.mp hm
  rw [onO_incl,map_eq_zero_iff _ (integers_injective w)] at h₀
  apply ha'
  exact Subtype.ext ((algebraMap K L).injective (show algebraMap K L a.val = algebraMap K L 0
    from (congrArg (fun z : OK L ↦ z.val) h₀).trans (map_zero (algebraMap K L)).symm))

theorem lift_mod {S : Type u} [CommRing S] [IsLocalRing R] [IsLocalRing S]
    [Finite (ResidueField S)] (f : R →+* S) [IsLocalHom f]
    (he : Nat.card (ResidueField R) = Nat.card (ResidueField S)) (y : S) :
    ∃ x, y - f x ∈ maximalIdeal S := by
  obtain ⟨z,hz⟩ := ((Nat.bijective_iff_injective_and_card (ResidueField.map f)).mpr
    ⟨(ResidueField.map f).injective,he⟩).surjective (residue _ y)
  obtain ⟨x,rfl⟩ := residue_surjective z
  refine ⟨x,?_⟩
  rw [ResidueField.map_residue] at hz
  rw [← residue_eq_zero_iff,map_sub,hz,sub_self]

include E hs in
theorem lift_residue [IsGalois K L] (y : O w) :
    ∃ x : O v, y - onO hw x ∈ maximalIdeal (O w) := by
  have he : Nat.card (ResidueField (O v)) = Nat.card (ResidueField (O w)) := by
    rw [Nat.card_congr (residue_at v).toEquiv,Nat.card_congr (residue_at w).toEquiv]
    exact (norm_same E hs hw).symm
  haveI := res_finite w
  letI : Finite (ResidueField (O w)) := Finite.of_injective _ (residue_at w).injective
  exact @lift_mod (O v) _ (O w) _ _ _ this (onO hw) (localMap hw) he y

end Split

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.SplitCompleteIso
section


/-! # Surjectivity on completions from successive approximation -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Primes Reduction NumberField
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {p : ℕ}

open scoped Multiplicative
open IsDedekindDomain Topology Filter
set_option synthInstance.maxHeartbeats 260000

open Completions
variable {J : FieldView K L} (E : Arithmetic.{u}) (hs : SplitAt J v)
    (hw : Reduction.below K w = v)
namespace Split

include E hs in
theorem approximate [IsGalois K L] (n : ℕ) (y : O w) :
    ∃ x : O v, y - onO hw x ∈ maximalIdeal (O w) ^ n := by
  induction n generalizing y with
  | zero => exact ⟨0,by rw [pow_zero,Ideal.one_eq_top]; trivial⟩
  | succ n ih =>
    obtain ⟨t,ht⟩ := lift_residue E hs hw y
    rw [uniformizer E hs hw,Ideal.mem_span_singleton] at ht
    obtain ⟨d,hd⟩ := ht
    obtain ⟨x,hx⟩ := ih d
    refine ⟨t + π v * x,?_⟩
    rw [map_add,map_mul,← sub_sub,hd,← mul_sub,pow_succ']
    exact Ideal.mul_mem_mul (show onO hw (π v) ∈ maximalIdeal (O w) by
      rw [uniformizer E hs hw]; exact Ideal.mem_span_singleton_self _) hx

theorem in_limit (w : Place L) (x : ℕ → O w) (y : O w)
    (h : ∀ n, y - x n ∈ maximalIdeal (O w) ^ n) : Tendsto x atTop (𝓝 y) := by
  refine IsInducing.subtypeVal.tendsto_nhds_iff.mpr (tendsto_pi_nhds.mpr fun n ↦ ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop n] with k hk
  have he := Ideal.pow_le_pow_right (I:=maximalIdeal (O w)) hk (h k)
  rw [← eval_kernel,RingHom.mem_ker,map_sub,sub_eq_zero] at he
  exact he

include E hs in
theorem surjective [IsGalois K L] : Function.Surjective (onO hw) := by
  intro y
  choose x hx using fun n ↦ approximate E hs hw n y
  exact (isCompact_range (cont hw)).isClosed.mem_of_tendsto
    (in_limit w (fun n ↦ onO hw (x n)) y hx)
    (Eventually.of_forall (fun n ↦ Set.mem_range_self _))

end Split

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.IntegralAlmostEverywhere
section


/-! # Integrality away from the finite set of prime divisors of a denominator -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Primes Reduction NumberField
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {p : ℕ}

open scoped Multiplicative
open IsDedekindDomain Topology Filter
set_option synthInstance.maxHeartbeats 260000

theorem finite_support {b : OK K} (hb : b ≠ 0) : {v : Place K | b ∈ v.val}.Finite := by
  let r : Place K → HeightOneSpectrum (𝓞 K) := fun v ↦ ⟨v.val,v.prop.1,v.prop.2⟩
  have hi : Function.Injective r := fun _ _ he ↦ Subtype.ext (congrArg
    (fun w : HeightOneSpectrum (𝓞 K) ↦ w.asIdeal) he)
  have h := Ideal.finite_factors (R:=𝓞 K) (I:=Ideal.span {(show 𝓞 K from b)})
    (fun he ↦ hb (Ideal.span_singleton_eq_bot.mp he))
  refine (h.preimage hi.injOn).subset (fun v hv ↦ ?_)
  change (r v).asIdeal ∣ Ideal.span {(show 𝓞 K from b)}
  rw [Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem]
  exact hv

theorem quotient_integral (v : Place K) {b : OK K} (a : OK K) (hb : b ∉ v.val) :
    atField v (algebraMap (OK K) K a / algebraMap (OK K) K b) ∈ (into (O v)).range := by
  rw [map_div₀,atField_int,atField_int,div_eq_mul_inv]
  obtain ⟨u,hu⟩ := integer_unit v hb
  refine ⟨incl v.val a * u.inv,?_⟩
  rw [map_mul,← hu]
  have h : into (O v) u.inv * into (O v) u.val = 1 := by
    rw [← map_mul,u.inv_val,map_one]
  rw [eq_inv_of_mul_eq_one_left h]

theorem eventually_integral (x : K) :
    ∀ᶠ v : Place K in cofinite, atField v x ∈ (into (O v)).range := by
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective (A:=OK K) x
  filter_upwards [(finite_support (nonZeroDivisors.ne_zero hb)).eventually_cofinite_nmem] with v hv
  exact quotient_integral v a hv

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.DenominatorTest
section



/-! # Integrality from divisibility at every finite place -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Primes Reduction NumberField
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {p : ℕ}

open scoped Multiplicative
open IsDedekindDomain Topology Filter
set_option synthInstance.maxHeartbeats 260000

open UniqueFactorizationMonoid

theorem prime_power_test [IsDedekindDomain R] {a b : R} (hb : b ≠ 0)
    (h : ∀ (I : Ideal R), Prime I → ∀ n : ℕ, b ∈ I^n → a ∈ I^n) : b ∣ a := by
  classical
  let J := Ideal.span {b}
  have hj : J ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hb
  rw [← Ideal.mem_span_singleton,← Ideal.Quotient.eq_zero_iff_mem]
  apply (quotientEquivPiFactors hj).injective
  have he : quotientEquivPiFactors hj (Ideal.Quotient.mk J b) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _),map_zero]
  rw [map_zero,quotientEquivPiFactors_mk]
  funext P
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (h P.val (prime_of_factor P.val (Multiset.mem_toFinset.mp P.prop)) _
      (Ideal.Quotient.eq_zero_iff_mem.mp (congrFun he P)))

theorem integral_of_test {x : K}
    (h : ∀ v : Place K, ∀ a b : OK K,
      algebraMap (OK K) K a = algebraMap (OK K) K b * x →
        ∀ n : ℕ, b ∈ v.val^n → a ∈ v.val^n) : IsIntegral ℤ x := by
  obtain ⟨a,b,hb,hx⟩ := IsFractionRing.div_surjective (A:=OK K) x
  have hd : algebraMap (OK K) K b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (nonZeroDivisors.ne_zero hb)
  have he := (div_eq_iff hd).mp hx
  rw [mul_comm] at he
  letI : IsDedekindDomain (OK K) := inferInstanceAs (IsDedekindDomain (𝓞 K))
  obtain ⟨d,hd'⟩ := prime_power_test (R:=↥(OK K)) (a:=a) (b:=b)
    (nonZeroDivisors.ne_zero hb) (fun I hI ↦ h ⟨I,Ideal.isPrime_of_prime hI,hI.ne_zero⟩ a b he)
  have h₁ : algebraMap (OK K) K a = algebraMap (OK K) K b * algebraMap (OK K) K d := by
    rw [← map_mul]; exact congrArg _ hd'
  rw [← mul_left_cancel₀ hd (h₁.symm.trans he)]
  exact d.prop

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.BranchAtSplit
section



/-! # The embedding of the upper field specified by a place above a split prime -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Primes Reduction NumberField
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {p : ℕ}

open scoped Multiplicative
open IsDedekindDomain Topology Filter
set_option synthInstance.maxHeartbeats 260000

open Completions
variable {J : FieldView K L} (E : Arithmetic.{u}) (hs : SplitAt J v)
    (hw : Reduction.below K w = v)
namespace Split

variable [IsGalois K L]

def iso : O v ≃+* O w :=
  RingEquiv.ofBijective (onO hw) ⟨injective hw,surjective E hs hw⟩

def reverse : FractionRing (O w) ≃+* FractionRing (O v) :=
  IsFractionRing.ringEquivOfRingEquiv (iso E hs hw).symm

theorem reverse_int (a : O w) :
    reverse E hs hw (into (O w) a) = into (O v) ((iso E hs hw).symm a) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _

def branch : L →+* FractionRing (O v) :=
  (reverse E hs hw).toRingHom.comp (atField w)

theorem branch_int (a : OK L) :
    branch E hs hw (algebraMap (OK L) L a) = into (O v) ((iso E hs hw).symm (incl w.val a)) := by
  change reverse E hs hw (atField w (algebraMap (OK L) L a)) = _
  rw [atField_int,reverse_int]

theorem extends_base :
    (branch E hs hw).comp (algebraMap K L) = atField v := by
  apply atField_ext
  intro a
  rw [RingHom.comp_apply,atField_int]
  change branch E hs hw (algebraMap (OK L) L (basic K L a)) = _
  rw [branch_int,← onO_incl hw]
  exact congrArg _ ((iso E hs hw).symm_apply_apply _)

theorem integral {a : L} (h : atField w a ∈ (into (O w)).range) :
    branch E hs hw a ∈ (into (O v)).range := by
  obtain ⟨b,hb⟩ := h
  refine ⟨(iso E hs hw).symm b,?_⟩
  change _ = reverse E hs hw (atField w a)
  rw [← hb,reverse_int]

end Split

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.ExtendLocalConjugation
section


/-! # Continuity of the involution extended to the field of fractions -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Topology
variable {F : Type u} [Field F] [Algebra R F] [IsFractionRing R F]
    (a : R ≃+* R)

theorem involution_on_fraction (h : Function.Involutive a) :
    Function.Involutive (IsFractionRing.ringEquivOfRingEquiv (K:=F) (L:=F) a) := by
  let b : F ≃+* F := IsFractionRing.ringEquivOfRingEquiv a
  have he : b.toRingHom.comp b.toRingHom = RingHom.id F := by
    refine IsFractionRing.ringHom_ext (A:=R) (fun x ↦ ?_)
    change b (b _) = _
    rw [show b (algebraMap R F x) = algebraMap R F (a x) from
      IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _]
    rw [show b (algebraMap R F (a x)) = algebraMap R F (a (a x)) from
      IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _,h x]
    rfl
  exact fun x ↦ DFunLike.congr_fun he x

theorem continuous_fraction [TopologicalSpace F] [IsTopologicalRing F] [TopologicalSpace R]
    (h : Continuous a) (he : IsOpenEmbedding (algebraMap R F)) :
    Continuous (IsFractionRing.ringEquivOfRingEquiv (K:=F) (L:=F) a) := by
  let b : F ≃+* F := IsFractionRing.ringEquivOfRingEquiv a
  have hc : Continuous (b ∘ algebraMap R F) := (he.continuous.comp h).congr
    fun x ↦ (IsFractionRing.ringEquivOfRingEquiv_algebraMap a x).symm
  have h₀ := (he.continuousAt_iff (g:=b) (x:=0)).mp hc.continuousAt
  rw [map_zero] at h₀
  exact continuous_of_continuousAt_zero b h₀

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.InertFractionInvolution
section



/-! # The field involution at an inert prime and the global conjugation -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace Nonsplit
open NumberField Primes Completions
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {J : FieldView K L} {l : RootIdeal K} {g : GK K}
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 2800000

open PlaceRing Hermitian
namespace Branch
variable (b : Branch J v)

def conjugation : FractionRing (O b.place) ≃+* FractionRing (O b.place) :=
  IsFractionRing.ringEquivOfRingEquiv b.star

theorem star_fraction : Function.Involutive b.conjugation :=
  involution_on_fraction b.star b.involutive

theorem continuous_fraction_star : Continuous b.conjugation :=
  continuous_fraction b.star b.continuous_star (into_openEmbedding b.place)

theorem conjugation_int (x : O b.place) :
    b.conjugation (into (O b.place) x) = into (O b.place) (b.star x) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _

theorem equivariant (x : L) : atField b.place (b.c x) = b.conjugation (atField b.place x) := by
  have he : (atField b.place).comp b.c.toRingEquiv.toRingHom =
      b.conjugation.toRingHom.comp (atField b.place) := by
    refine atField_ext (fun r ↦ ?_)
    change atField b.place (algebraMap (OK L) L (action b.c r)) =
      b.conjugation (atField b.place (algebraMap (OK L) L r))
    rw [atField_int,atField_int,b.conjugation_int]
    rfl
  exact DFunLike.congr_fun he x

end Branch

end Nonsplit
end BUFM.PositiveBG

end
end
