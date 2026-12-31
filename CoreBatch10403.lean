import CoreBatch10394
import CoreBatch00752
import CoreBatch10345
import CoreBatch10362
import CoreBatch10322
import CoreBatch00236


-- Positive.PrincipalIdeleOrder
section


/-! # Order of an integral principal idele at a place -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open InfiniteGalois IntermediateField Dwork.Hecke BaseChange.Conjugation
open scoped NumberField Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 510000

variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {D : QuadraticData F J}
    {A : FieldSymbol L} {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace CMNorm
open IdeleBase IdeleOrder ConjugateArtin


def asUnit {x : 𝓞 L} (hx : x ≠ 0) : Lˣ :=
  Units.mk0 (algebraMap (𝓞 L) L x) (RingOfIntegers.coe_ne_zero_iff.mpr hx)

theorem local_principal (v : Place L) {x : 𝓞 L} (hx : x ≠ 0) :
    ((identify v).symm (component v (diagonal L (asUnit hx)))).val =
      into (O v) (PlaceRing.incl v.val x) := by
  let φ : FractionRing (O v) ≃+* fieldAt v :=
    IsFractionRing.ringEquivOfRingEquiv (FiniteUnits.equiv v)
  apply φ.injective
  let y := component v (diagonal L (asUnit hx))
  change (identify v ((identify v).symm y)).val =
    φ (algebraMap (O v) (FractionRing (O v)) (PlaceRing.incl v.val x))
  rw [MulEquiv.apply_symm_apply,show φ _ = (FiniteUnits.equiv v (PlaceRing.incl v.val x)).val from
    IsFractionRing.ringEquivOfRingEquiv_algebraMap (K:=FractionRing (O v))
      (L:=fieldAt v) (FiniteUnits.equiv v) (PlaceRing.incl v.val x),equiv_incl]
  exact component_diagonal v (asUnit hx)

theorem order_principal (v : Place L) {x : 𝓞 L} (hx : x ≠ 0) :
    values (diagonal L (asUnit hx)) v = (exponent v x : ℤ) := by
  obtain ⟨a,ha⟩ := exponent_factor v hx
  apply Local.read_ord (panel_factors v) (u:=unitsCopy v a)
  rw [local_principal,ha,map_mul,map_pow,mul_comm,zpow_natCast]
  rfl

end CMNorm
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.PrincipalIdealContent
section


/-! # Content and the absolute norm of a principal ideal -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open InfiniteGalois IntermediateField Dwork.Hecke BaseChange.Conjugation
open scoped NumberField Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 510000

variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {D : QuadraticData F J}
    {A : FieldSymbol L} {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace CMNorm
open IdeleBase IdeleOrder ConjugateArtin


def indices (L : Type u) [Field L] [NumberField L] : Place L ≃ HeightOneSpectrum (𝓞 L) where
  toFun := spectrum
  invFun := FiniteUnits.place
  left_inv _ := rfl
  right_inv _ := rfl

theorem residue_size (v : Place L) : Ideal.absNorm (S:=𝓞 L) v.val = Primes.norm v := rfl

theorem ideal_factor (v : Place L) {x : 𝓞 L} (hx : x ≠ 0) :
    (weight (diagonal L (asUnit hx)) v).val =
      (Ideal.absNorm ((spectrum v).maxPowDividing (Ideal.span {x})) : ℚ) := by
  rw [weight,order_principal,zpow_natCast,Units.val_pow_eq_pow_val]
  change (Primes.norm v : ℚ) ^ exponent v x =
    (Ideal.absNorm (S:=𝓞 L) (v.val ^ exponent v x) : ℚ)
  rw [map_pow,Nat.cast_pow,residue_size]

theorem integer_content {x : 𝓞 L} (hx : x ≠ 0) :
    (content L (diagonal L (asUnit hx))).val =
      (Ideal.absNorm (Ideal.span {x}) : ℚ) := by
  let t := diagonal L (asUnit hx)
  let I := Ideal.span {x}
  let H := (Nat.castRingHom ℚ).toMonoidHom.comp
    (Ideal.absNorm (S:=𝓞 L)).toMonoidHom
  have hi : I ≠ 0 := by simp [I,hx]
  change Units.coeHom ℚ (∏ᶠ v, weight t v) = H I
  rw [(Units.coeHom ℚ).map_finprod (weight_support t)]
  conv_rhs => rw [← Ideal.finprod_heightOneSpectrum_factorization hi,
    H.map_finprod (Ideal.finite_mulSupport hi),← finprod_comp_equiv (indices L)]
  exact finprod_congr fun v ↦ ideal_factor v hx

end CMNorm
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.ContentOnPrincipalIdeles
section


/-! # The absolute principal formula by passage to the fraction field -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open InfiniteGalois IntermediateField Dwork.Hecke BaseChange.Conjugation
open scoped NumberField Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 510000

variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {D : QuadraticData F J}
    {A : FieldSymbol L} {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace CMNorm
open IdeleBase IdeleOrder ConjugateArtin


theorem integer_abs {x : 𝓞 L} (hx : x ≠ 0) :
    (content L (diagonal L (asUnit hx))).val =
      |(signedNorm L (asUnit hx)).val| := by
  rw [integer_content,Ideal.absNorm_span_singleton,Int.cast_natAbs,Int.cast_abs,
    Algebra.coe_norm_int]
  rfl

theorem as_fraction (x : Lˣ) :
    ∃ (a b : 𝓞 L) (ha : a ≠ 0) (hb : b ≠ 0), x = asUnit ha / asUnit hb := by
  obtain ⟨a,b,hb,h⟩ := IsFractionRing.div_surjective (A:=𝓞 L) x.val
  have ha : a ≠ 0 := by
    rintro rfl
    exact x.ne_zero (by rw [← h,map_zero,zero_div])
  refine ⟨a,b,ha,nonZeroDivisors.ne_zero hb,Units.ext ?_⟩
  rw [Units.val_div_eq_div_val]
  exact h.symm

theorem abs_val (x : ℚˣ) : (normAbs x).val = |x.val| := by
  unfold normAbs
  split
  · exact (Units.val_neg x).trans (abs_of_neg ‹_›).symm
  exact (abs_of_nonneg (not_lt.mp ‹_›)).symm

theorem principal_content (x : Lˣ) : content L (diagonal L x) = normAbs (signedNorm L x) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := as_fraction x
  apply Units.ext
  rw [abs_val,map_div,map_div,map_div,Units.val_div_eq_div_val,Units.val_div_eq_div_val,abs_div,
    integer_abs,integer_abs]

end CMNorm
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.FractionalIdealCoordinates
section




/-! # Valuations of ideals and of principal ideles in the same normalization -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open scoped NumberField Classical QuadraticData
universe u
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 510000
variable {L : Type u} [Field L] [NumberField L] {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace GlobalArtin
open IdeleOrder ConjugateArtin

namespace RationalModulus
open Dwork.Hecke
open scoped nonZeroDivisors
variable {q : ℕ} {x : Lˣ} {I : Ideals L}

def valuation (v : Place L) (I : Ideals L) : ℤ := FractionalIdeal.count L (spectrum v) I.val

theorem val_mul (v : Place L) (I J : Ideals L) :
    valuation v (I*J) = valuation v I + valuation v J :=
  FractionalIdeal.count_mul L _ I.ne_zero J.ne_zero

theorem val_inv (v : Place L) (I : Ideals L) :
    valuation v I⁻¹ = -valuation v I := by
  have h := val_mul v I I⁻¹
  rw [mul_inv_cancel,show valuation v 1 = 0 from FractionalIdeal.count_one L _] at h
  omega

theorem by_val {J : Ideals L} (h : ∀ v : Place L, valuation v I = valuation v J) : I = J := by
  apply Units.ext
  rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' L I.ne_zero,
    ← FractionalIdeal.finprod_heightOneSpectrum_factorization' L J.ne_zero]
  exact finprod_congr fun v ↦ congrArg _ (h (place v))

theorem principal_integer (v : Place L) {a : 𝓞 L} (ha : a ≠ 0) :
    valuation v (Dwork.Hecke.principal L (CMNorm.asUnit ha)) = (CMNorm.exponent v a : ℤ) := by
  open FractionalIdeal in
    rw [valuation,Dwork.Hecke.principal,coe_toPrincipalIdeal,CMNorm.asUnit,Units.val_mk0,
      ← coeIdeal_span_singleton,count_coe L _ (by simp [ha])]
  rfl

theorem val_principal (v : Place L) (x : Lˣ) :
    valuation v (Dwork.Hecke.principal L x) = values (diagonal L x) v := by
  obtain ⟨a,b,ha,hb,rfl⟩ := CMNorm.as_fraction x
  rw [div_eq_mul_inv,map_mul,map_inv,val_mul,val_inv,principal_integer,principal_integer,
    ← CMNorm.order_principal v ha,← CMNorm.order_principal v hb,map_mul,map_inv]
  simp only [values, map_mul,map_inv,IdeleOrder.mul,IdeleOrder.inv]

end RationalModulus
end GlobalArtin
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.ResidueMapAtFixedPrime
section


/-! # The action on the residue field of a fixed CM prime -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open InfiniteGalois IntermediateField Dwork.Hecke BaseChange.Conjugation
open scoped NumberField Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 510000

variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {D : QuadraticData F J}
    {A : FieldSymbol L} {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace CMNorm
open IdeleBase IdeleOrder ConjugateArtin


variable {P : FieldView F L} (E : Arithmetic.{u}) (h : RealPart F J) (k : Over J w w)

include h in
theorem ring_involution : Function.Involutive k.ring := by
  have he : k.arrow ∘ k.arrow = id := by
    apply (PlaceRing.dense w.val).equalizer (k.continuous.comp k.continuous) continuous_id
    funext x
    change k.ring (k.ring (PlaceRing.incl w.val x)) = PlaceRing.incl w.val x
    rw [on_principal,on_principal]
    exact congrArg _ (Subtype.ext (ConjugateArtin.twice h.conjugate _))
  exact fun x ↦ congrFun he x

include E h in
theorem residue_ne_one (hc : Nonsplit.Clear P (Reduction.below F w)) :
    ResidueField.mapEquiv k.ring ≠ 1 := by
  intro he
  obtain ⟨x,hx⟩ := moved_residue E h k hc
  apply hx
  have hm := Split.incl_mem w 1 (RingOfIntegers.mapRingHom J x - x)
  rw [pow_one,pow_one] at hm
  apply hm.mp
  rw [← residue_eq_zero_iff,map_sub,map_sub,sub_eq_zero,← on_principal k]
  exact DFunLike.congr_fun he (residue (O w) (PlaceRing.incl w.val x))

end CMNorm
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.UnramifiedNormOnUnits
section


/-! # Integral unit norms for an unramified quadratic involution, including residue characteristic two -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open InfiniteGalois IntermediateField Dwork.Hecke BaseChange.Conjugation
open scoped NumberField Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 510000

variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {D : QuadraticData F J}
    {A : FieldSymbol L} {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace CMNorm
open IdeleBase IdeleOrder ConjugateArtin


variable {P : FieldView F L} (E : Arithmetic.{u}) (h : RealPart F J) (k : Over J w w)

open Hermitian

theorem local_norm {S : Type u} [CommRing S] [IsLocalRing S]
    [Finite (ResidueField S)] [IsAdicComplete (maximalIdeal S) S] {σ : S ≃+* S}
    (hi : Function.Involutive σ) (hnt : ResidueField.mapEquiv σ ≠ 1) (a : Sˣ)
    (ha : σ a.val = a.val) : ∃ z : Sˣ, σ z.val * z.val = a.val := by
  let t := ResidueField.mapEquiv σ
  have ht (x : S) : residue S (σ x) = t (residue S x) := rfl
  let x := residue S a.val
  have hf : Subgroup.zpowers t ≤ MulAction.stabilizer (ResidueField S ≃+* ResidueField S) x :=
    Subgroup.zpowers_le.mpr (MulAction.mem_stabilizer_iff.mpr
      ((ht a.val).symm.trans (congrArg _ ha)))
  let b : invariants t := ⟨x,fun g ↦ MulAction.mem_stabilizer_iff.mp (hf g.prop)⟩
  obtain ⟨z,hz⟩ := (inert_of_reduction hi hnt ht).norm ha a.isUnit b rfl
  have hu : IsUnit z := isUnit_of_mul_isUnit_left (hz.symm ▸ a.isUnit)
  exact ⟨hu.unit,(mul_comm _ _).trans hz⟩

end CMNorm
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.LocalUnitsAtFixedPrime
section



/-! # The local norm on the units in the finite idele coordinates -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open InfiniteGalois IntermediateField Dwork.Hecke BaseChange.Conjugation
open scoped NumberField Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 510000

variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {D : QuadraticData F J}
    {A : FieldSymbol L} {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace CMNorm
open IdeleBase IdeleOrder ConjugateArtin


variable {P : FieldView F L} (E : Arithmetic.{u}) (h : RealPart F J) (k : Over J w w)

theorem equiv_action (a : O w) :
    k.whole (FiniteUnits.equiv w a) = FiniteUnits.equiv w (k.ring a) := by
  change FiniteUnits.equiv w (k.ring ((FiniteUnits.equiv w).symm (FiniteUnits.equiv w a))) = _
  rw [RingEquiv.symm_apply_apply]

include E h in
theorem local_units (hc : Nonsplit.Clear P (Reduction.below F w))
    (a : (integers w)ˣ) (ha : k.units a = a) :
    ∃ z : (integers w)ˣ, k.units z * z = a := by
  obtain ⟨x,rfl⟩ := (onUnits w).surjective a
  have hx : k.ring x.val = x.val := by
    apply (FiniteUnits.equiv w).injective
    rw [← equiv_action]
    exact congrArg Units.val ha
  obtain ⟨z,hz⟩ := local_norm (ring_involution h k) (residue_ne_one E h k hc) x hx
  refine ⟨onUnits w z,Units.ext ?_⟩
  change k.whole (FiniteUnits.equiv w z.val) * FiniteUnits.equiv w z.val =
    FiniteUnits.equiv w x.val
  rw [equiv_action,← map_mul,hz]

end CMNorm
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.CMUnitOrbits
section


/-! # Choosing a norm preimage on all conjugation orbits of finite places -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open InfiniteGalois IntermediateField Dwork.Hecke BaseChange.Conjugation
open scoped NumberField Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 510000

variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {D : QuadraticData F J}
    {A : FieldSymbol L} {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace CMNorm
open IdeleBase IdeleOrder ConjugateArtin


variable {P : FieldView F L} (E : Arithmetic.{u}) (h : RealPart F J) (k : Over J w w)

theorem source_is (k' : Over J v w) (hs : ActsAsConjugation J) :
    source J w = v := (k'.back hs).unique ((source_over J w).back hs)

include E h in
theorem orbit_preimage (hc : ∀ u, Nonsplit.Clear P u)
    (a : ∀ w : Place L, (integers w)ˣ)
    (ha : ∀ v w, ∀ g : Over J v w, g.units (a v) = a w) :
    ∃ b : ∀ w : Place L, (integers w)ˣ,
      ∀ v w, ∀ g : Over J v w, g.units (b v) * b w = a w := by
  have hx (w : Place L) : ∃ z : (integers w)ˣ, ∀ g : Over J w w, g.units z * z = a w := by
    by_cases hg : Over J w w
    · obtain ⟨z,hz⟩ := local_units E h hg (hc _) _ (ha _ _ hg)
      exact ⟨z,fun _ ↦ hz⟩
    exact ⟨1,fun g ↦ (hg g).elim⟩
  choose d hd using hx
  let b (w : Place L) : (integers w)ˣ :=
    if WellOrderingRel w (source J w) then a w else
    if WellOrderingRel (source J w) w then 1 else d w
  refine ⟨b,fun v w g ↦ ?_⟩
  have ev := source_is (g.back h.conjugate) h.conjugate
  have ew := source_is g h.conjugate
  rcases trichotomous (r:=WellOrderingRel) v w with hv|rfl|hw
  · have bv : b v = a v := by unfold b; rw [ev,if_pos hv]
    have bw : b w = 1 := by unfold b; rw [ew,if_neg (asymm hv),if_pos hv]
    rw [bv,bw,mul_one,ha v w g]
  · have bv : b v = d v := by unfold b; rw [ev,if_neg (irrefl _),if_neg (irrefl _)]
    rw [bv]
    exact hd v g
  · have bv : b v = 1 := by unfold b; rw [ev,if_neg (asymm hw),if_pos hw]
    have bw : b w = a w := by unfold b; rw [ew,if_pos hw]
    rw [bv,bw,map_one,one_mul]

end CMNorm
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.CMUnitsAreNorms
section



/-! # Norm preimages for invariant finite integral ideles -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open InfiniteGalois IntermediateField Dwork.Hecke BaseChange.Conjugation
open scoped NumberField Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 510000

variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {D : QuadraticData F J}
    {A : FieldSymbol L} {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace CMNorm
open IdeleBase IdeleOrder ConjugateArtin


variable {P : FieldView F L} (E : Arithmetic.{u}) (h : RealPart F J) (k : Over J w w)

include E h in
theorem integral_preimage (hc : ∀ u, Nonsplit.Clear P u)
    {t : Ideles L} (ht : t ∈ (integralUnits L).range) (hf : move J t = t) :
    ∃ z ∈ (integralUnits L).range, move J z * z = t := by
  obtain ⟨a,rfl⟩ := ht
  have ha (v w : Place L) (g : Over J v w) : g.units (a v) = a w := by
    apply Units.ext
    apply Subtype.ext
    have he := move_on_components g (integralUnits L a)
    rw [hf] at he
    exact (g.field_val (a v).val).symm.trans he.symm
  obtain ⟨b,hb⟩ := orbit_preimage E h hc a ha
  refine ⟨integralUnits L b,⟨b,rfl⟩,?_⟩
  apply components
  intro w
  let g := source_over J w
  rw [map_mul,Units.val_mul,move_on_components g]
  change g.field (b (source J w)).val.val * (b w).val.val = (a w).val.val
  rw [Over.field_val]
  exact congrArg (fun u : (integers w)ˣ ↦ u.val.val) (hb _ _ g)

theorem pushes_units {x : Ideles F} (hx : x ∈ (integralUnits F).range) :
    base F L x ∈ (integralUnits L).range := by
  obtain ⟨t,rfl⟩ := hx
  refine ⟨fun w ↦ localUnits (u₁:=w) (u₀:=Reduction.below F w) rfl (t (Reduction.below F w)),?_⟩
  symm
  apply components
  intro w
  refine (at_above (u₀:=Reduction.below F w) rfl (integralUnits F t)).trans ?_
  exact on_integer rfl (t (Reduction.below F w)).val

include E h in
theorem onto_units (hc : ∀ u, Nonsplit.Clear P u)
    {x : Ideles F} (hx : x ∈ (integralUnits F).range) :
    ∃ z ∈ (integralUnits L).range, relNorm h z = x := by
  obtain ⟨z,hz,he⟩ := integral_preimage E h hc (pushes_units hx) (IdeleBase.fixed h x)
  exact ⟨z,hz,IdeleBase.injective F L ((relative h z).trans he)⟩

end CMNorm
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.ContentOnUniformizers
section


/-! # Local normalization and continuity of idele content -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open InfiniteGalois IntermediateField Dwork.Hecke BaseChange.Conjugation
open scoped NumberField Classical
universe u
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 510000

variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {D : QuadraticData F J}
    {A : FieldSymbol L} {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace CMNorm
open IdeleBase IdeleOrder ConjugateArtin


theorem integral_eq_one {t : Ideles L} (ht : t ∈ (integralUnits L).range) :
    content L t = 1 := weight_zero ((zero_iff t).mpr ht)

theorem unit_content (v : Place L) (a : (integers v)ˣ) :
    content L (single v a) = 1 := integral_eq_one ⟨Pi.mulSingle v a,rfl⟩

theorem smooth (L : Type u) [Field L] [NumberField L] :
    IsLocallyConstant (content L) := by
  haveI := top_ideles L
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro t
  refine ⟨_,(integralUnits_open L).isOpen_range.preimage
    (continuous_id.mul (continuous_const (y:=t⁻¹))),?_,?_⟩
  · change t * t⁻¹ ∈ (integralUnits L).range
    rw [mul_inv_cancel]
    exact Subgroup.one_mem _
  intro t' ht
  have he := integral_eq_one (t:=t' * t⁻¹) ht
  rwa [map_mul,map_inv,mul_inv_eq_one] at he

theorem at_slot (v : Place L) (x : (panel v).Fˣ) :
    values (slot v x) v = (panelVal v).order x := by
  have he : component v (slot v x) = identify v x := Units.ext (slot_here v x)
  rw [values,he,ord,MulEquiv.symm_apply_apply]

theorem prime_content (v : Place L) :
    content L (slot v (panel v).uniformizer) = q v := by
  let x := (panel v).uniformizer
  change (∏ᶠ w, weight (slot v x) w) = q v
  rw [finprod_eq_single _ v]
  · rw [weight,at_slot,show (panelVal v).order x = 1 from (panelVal v).uniformizer,zpow_one]
  intro w hw
  have he : values (slot v x) w = 0 := (ord_zero w _).mpr ⟨1,slot_off v w hw x⟩
  rw [weight,he,zpow_zero]

end CMNorm
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.IdeleRepresentatives
section




/-! # A multiplicative idele representative for every nonzero fractional ideal -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open scoped NumberField Classical QuadraticData
universe u
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 510000
variable {L : Type u} [Field L] [NumberField L] {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace GlobalArtin
open IdeleOrder ConjugateArtin

namespace RationalModulus
open Dwork.Hecke
open scoped nonZeroDivisors
variable {q : ℕ} {x : Lˣ} {I : Ideals L}

def factor (I : Ideals L) (v : HeightOneSpectrum (𝓞 L)) :=
  slot (place v) (panel (place v)).uniformizer ^ valuation (place v) I

theorem factors (I : Ideals L) : (Function.mulSupport (factor I)).Finite := by
  have h := FractionalIdeal.finite_factors I.val
  rw [Filter.eventually_cofinite] at h
  refine h.subset fun v hv he ↦ hv ?_
  change valuation (place v) I = 0 at he
  rw [factor,he,zpow_zero]

def representative (L : Type u) [Field L] [NumberField L] : Ideals L →* Ideles L where
  toFun I := ∏ᶠ v, factor I v
  map_one' := by
    apply finprod_eq_one_of_forall_eq_one
    intro v
    rw [factor,show valuation (place v) 1 = 0 from FractionalIdeal.count_one L _,zpow_zero]
  map_mul' I J := by
    rw [← finprod_mul_distrib (factors I) (factors J)]
    exact finprod_congr fun v ↦ by rw [factor,val_mul,zpow_add]; rfl

theorem at_component (v : Place L) (I : Ideals L) :
    component v (representative L I) =
      component v (slot v (panel v).uniformizer) ^ valuation v I := by
  change component v (∏ᶠ w, factor I w) = _
  rw [MonoidHom.map_finprod _ (factors I),finprod_eq_single _ (spectrum v)]
  · rw [factor,map_zpow]
  intro w hw
  have he : component v (slot (place w) (panel (place w)).uniformizer) = 1 :=
    Units.ext (slot_off (place w) v (fun h ↦ hw (congrArg spectrum h.symm)) _)
  rw [factor,map_zpow,he,one_zpow]

theorem val_representative (v : Place L) (I : Ideals L) :
    values (representative L I) v = valuation v I := by
  rw [values,at_component,ord,map_zpow]
  have he : component v (slot v (panel v).uniformizer) = identify v (panel v).uniformizer :=
    Units.ext (slot_here v _)
  rw [he,MulEquiv.symm_apply_apply]
  exact CMOrientation.Slots.uniform_zpow v _

end RationalModulus
end GlobalArtin
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.ComponentsAtTheModulus
section


/-! # The local components at the modulus and at a prime away from it -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open scoped NumberField Classical QuadraticData
universe u
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 510000
variable {L : Type u} [Field L] [NumberField L] {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace GlobalArtin
open IdeleOrder ConjugateArtin

namespace RationalModulus
open Dwork.Hecke
open scoped nonZeroDivisors
variable {q : ℕ} {x : Lˣ} {I : Ideals L}

theorem prime_representative (v : Place L) :
    representative L (primeIdeal v) = slot v (panel v).uniformizer := by
  change (∏ᶠ w, factor (primeIdeal v) w) = _
  rw [finprod_eq_single _ (spectrum v)]
  · have h : valuation v (primeIdeal v) = 1 := FractionalIdeal.count_self L (spectrum v)
    rw [factor,show valuation (place (spectrum v)) (primeIdeal v) = 1 from h,zpow_one]
  intro w hw
  have h : valuation (place w) (primeIdeal v) = 0 :=
    FractionalIdeal.count_maximal_coprime L w (Ne.symm hw)
  rw [factor,h,zpow_zero]

omit [NumberField L] in
theorem outside (h : v ∈ atPrime L q) {a : 𝓞 L} (ha : (q : 𝓞 L) ∣ a-1) :
    a ∉ v.val := by
  intro he
  obtain ⟨b,hb⟩ := ha
  apply v.prop.1.ne_top
  apply (Ideal.eq_top_iff_one _).mpr
  rw [show (1 : 𝓞 L) = a - q*b from by rw [← hb];ring]
  exact v.val.sub_mem he (v.val.mul_mem_right _ h)

theorem val_meets (h : v ∈ atPrime L q) (t : Meets q I) : valuation v I ≤ 0 := by
  obtain ⟨a,ha,hq,hi⟩ := t
  have he : CMNorm.exponent v a = 0 := by
    by_contra hn
    apply outside h hq
    simpa using (CMNorm.exp_iff v ha 1).mp (Nat.one_le_iff_ne_zero.mpr hn)
  let J := Dwork.Hecke.principal L (CMNorm.asUnit ha)
  have hJ : J.val ≤ I.val := by
    unfold J
    open FractionalIdeal in rw [Dwork.Hecke.principal,coe_toPrincipalIdeal]
    exact FractionalIdeal.spanSingleton_le_iff_mem.mpr hi
  have ht : valuation v I ≤ valuation v J :=
    FractionalIdeal.count_mono L (spectrum v) J.ne_zero hJ
  simpa only [J,principal_integer,he,Nat.cast_zero] using ht

theorem vanishes (h : v ∈ atPrime L q) (I : RayAvatar.Id L q) :
    component v (representative L I.val) = 1 := by
  have a := val_meets (I:=I.val) h I.property.1
  have b := val_meets (I:=I.val⁻¹) h I.property.2
  rw [val_inv] at b
  rw [at_component,show valuation v I.val = 0 by omega,zpow_zero]

end RationalModulus
end GlobalArtin
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.ProductCongruences
section



/-! # Congruences at a rational modulus with arbitrary multiplicities -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open scoped NumberField Classical QuadraticData
universe u
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 510000
variable {L : Type u} [Field L] [NumberField L] {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace GlobalArtin
open IdeleOrder ConjugateArtin

namespace RationalModulus
open Dwork.Hecke
open scoped nonZeroDivisors
variable {q : ℕ} {x : Lˣ} {I : Ideals L}

open CMNorm

theorem unit_at {a : 𝓞 L} (ha : a ∉ v.val) : IsUnit (intoRing v a) := by
  rw [← equiv_incl]
  exact (invertible v ha).map _

theorem all_components (q : ℕ) (a : ∀ v : Place L, integers v) :
    ((q : ∀ v : Place L, integers v) ∣ a) ↔
    ∀ v ∈ atPrime L q, (q : integers v) ∣ a v := by
  constructor
  · rintro ⟨b,rfl⟩ v _
    exact ⟨b v,rfl⟩
  intro h
  have hm (v : Place L) : (q : integers v) ∣ a v := by
    by_cases hv : v ∈ atPrime L q
    · exact h v hv
    have hu := unit_at (v:=v) (a:=(q:𝓞 L)) hv
    rw [map_natCast] at hu
    exact hu.dvd
  choose b hb using hm
  exact ⟨b,funext hb⟩

theorem test (hq : q ≠ 0) (a : ∀ v : Place L, integers v) :
    inclusionRing L a * adele L (q : L)⁻¹ ∈ Set.range (inclusion L) ↔
    ∀ v ∈ atPrime L q, (q : integers v) ∣ a v := by
  rw [← all_components]
  have he : adele L (q : L)⁻¹ * (q : FiniteAdeleRing (𝓞 L) L) = 1 := by
    rw [← map_natCast (adele L),← map_mul,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hq),map_one]
  constructor
  · rintro ⟨b,hb⟩
    change inclusionRing L b = _ at hb
    refine ⟨b,(inclusion_open L).injective ?_⟩
    change inclusionRing L a = inclusionRing L (_ * b)
    rw [map_mul,map_natCast,hb,mul_comm (q : FiniteAdeleRing (𝓞 L) L),
      mul_assoc (inclusionRing L a) (adele L (q : L)⁻¹) (q : FiniteAdeleRing (𝓞 L) L),he,mul_one]
  · rintro ⟨b,rfl⟩
    refine ⟨b,?_⟩
    rw [map_mul,map_natCast,mul_comm (q : FiniteAdeleRing (𝓞 L) L),
      mul_assoc (inclusionRing L b) (q : FiniteAdeleRing (𝓞 L) L) (adele L (q : L)⁻¹),
      mul_comm (q : FiniteAdeleRing (𝓞 L) L),he,mul_one]
    rfl

theorem in_base (hq : q ≠ 0) (a : ∀ v : Place L, (integers v)ˣ) :
    integralUnits L a ∈ rayBase L q ↔
    ∀ v ∈ atPrime L q, (q : integers v) ∣ (a v).val - 1 := by
  rw [rayBase_iff,and_iff_right (show integralUnits L a ∈ (integralUnits L).range from ⟨a,rfl⟩)]
  have e := test hq ((fun v ↦ (a v).val) - 1)
  rw [map_sub,map_one] at e
  exact e

end RationalModulus
end GlobalArtin
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.IntegralRayCondition
section



/-! # Local criteria for the integral and principal ray conditions -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open scoped NumberField Classical QuadraticData
universe u
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 510000
variable {L : Type u} [Field L] [NumberField L] {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace GlobalArtin
open IdeleOrder ConjugateArtin

namespace RationalModulus
open Dwork.Hecke
open scoped nonZeroDivisors
variable {q : ℕ} {x : Lˣ} {I : Ideals L}

open CMNorm

theorem integer_test (hq : q ≠ 0) (a : 𝓞 L) :
    (q : 𝓞 L) ∣ a-1 ↔ ∀ v ∈ atPrime L q, (q : integers v) ∣ intoRing v a - 1 := by
  constructor
  · intro h v _
    simpa only [map_natCast,map_sub,map_one] using map_dvd (intoRing v) h
  intro h
  have he : inclusionRing L (fun v ↦ intoRing v a - 1) = adele L (a.val - 1) := by
    rw [map_sub,map_one]
    exact FiniteAdeleRing.ext L fun v ↦ congrArg (fun y : fieldAt (place v) ↦ y - 1)
      (compatible (place v) a)
  have hi := (test (L:=L) hq (fun v ↦ intoRing v a - 1)).mpr h
  rw [he,← map_mul] at hi
  obtain ⟨b,hb⟩ := integral_of_local hi
  refine ⟨b,?_⟩
  apply IsFractionRing.injective (𝓞 L) L
  rw [map_mul,map_natCast,map_sub,map_one]
  change a.val - 1 = (q : L) * b.val
  rw [hb,mul_comm (q : L),mul_assoc,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hq),mul_one]

theorem fraction_test (h : v ∈ atPrime L q) (a b : 𝓞 L) (hb : (q : 𝓞 L) ∣ b-1)
    (y : (integers v)ˣ) (he : y.val * intoRing v b = intoRing v a) :
    ((q : integers v) ∣ y.val - 1) ↔ (q : integers v) ∣ intoRing v a - 1 := by
  have ht : (q : integers v) ∣ intoRing v b - 1 := by
    simpa only [map_natCast,map_sub,map_one] using map_dvd (intoRing v) hb
  rw [← (unit_at (outside h hb)).dvd_mul_right,sub_mul,he,one_mul]
  exact ⟨fun t ↦ by simpa using dvd_add t ht,fun t ↦ by simpa using dvd_sub t ht⟩

end RationalModulus
end GlobalArtin
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.PrincipalRayComparison
section


/-! # Recognition of the principal ray from a comparison of ideles -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open scoped NumberField Classical QuadraticData
universe u
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 510000
variable {L : Type u} [Field L] [NumberField L] {v w : Place L}
    {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

namespace GlobalArtin
open IdeleOrder ConjugateArtin

namespace RationalModulus
open Dwork.Hecke
open scoped nonZeroDivisors
variable {q : ℕ} {x : Lˣ} {I : Ideals L}

open CMNorm

theorem denominator (h : Dwork.Hecke.principal L x ∈ Dwork.Hecke.away L q) :
    ∃ a b : 𝓞 L, a ≠ 0 ∧ b ≠ 0 ∧ (q : 𝓞 L) ∣ b-1 ∧
      (a:L) = x.val * (b:L) := by
  have hm : Meets q (Dwork.Hecke.principal L x⁻¹) := by rw [map_inv]; exact h.2
  obtain ⟨b,a,hb,hd,he⟩ := meets_principal hm
  have ha : a ≠ 0 := by
    rintro rfl
    apply RingOfIntegers.coe_ne_zero_iff.mpr hb
    simp [he]
  refine ⟨a,b,ha,hb,(congr_iff b).mpr hd,?_⟩
  rw [he,← mul_assoc,Units.mul_inv,one_mul]

variable {f : ∀ v : Place L, (integers v)ˣ}

theorem compares (hq : q ≠ 0) {a b : 𝓞 L} (hb : (q : 𝓞 L) ∣ b-1)
    (he : (a:L) = x.val * (b:L)) (I : RayAvatar.Id L q)
    (hf : integralUnits L f * representative L I.val = diagonal L x) :
    integralUnits L f ∈ rayBase L q ↔ (q : 𝓞 L) ∣ a-1 := by
  rw [in_base hq,integer_test hq]
  refine forall_congr' fun v ↦ forall_congr' fun hv ↦ fraction_test hv a b hb _ ?_
  have ht := congrArg (component v) hf
  rw [map_mul,vanishes hv,mul_one] at ht
  have hu : (f v).val.val = intoField v x.val :=
    (congrArg Units.val ht).trans (component_diagonal v x)
  apply Subtype.ext
  change (f v).val.val * (intoRing v b).val = (intoRing v a).val
  rw [compatible,compatible,hu,he,map_mul]

theorem principal_test (hq : q ≠ 0) (I : RayAvatar.Id L q)
    (hf : integralUnits L f * representative L I.val = diagonal L x) :
    Dwork.Hecke.principal L x = I.val ∧
    (integralUnits L f ∈ rayBase L q ↔ InRay q x) := by
  have e : Dwork.Hecke.principal L x = I.val := by
    apply by_val
    intro v
    have h : values (integralUnits L f) v = 0 :=
      congrFun ((zero_iff _).mpr ⟨f,rfl⟩) v
    rw [val_principal,← hf,← val_representative]
    unfold values at h ⊢
    rw [map_mul,IdeleOrder.mul,h,zero_add]
  refine ⟨e,?_,?_⟩
  · intro t
    obtain ⟨a,b,ha,hb,hd,he⟩ := denominator (q:=q) (x:=x) (by rw [e]; exact I.property)
    exact ⟨a,b,ha,hb,(compares hq hd he I hf).mp t,hd,he⟩
  rintro ⟨a,b,_,_,hd,hd',he⟩
  exact (compares hq hd' he I hf).mpr hd

end RationalModulus
end GlobalArtin
end BUFM.PositiveBG.SinglePlace.Induction

end
end
