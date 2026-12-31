import CoreBatch10382
import CoreBatch00198
import CoreBatch10004
import CoreBatch00741
import CoreBatch00751
import CoreBatch10376


-- Positive.CMFixedBaseIdeles
section



/-! # The CM action fixes the embedded real ideles -/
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

namespace IdeleBase
variable {u₀ : Place F} {u₁ : Place L} (h : Reduction.below F u₁ = u₀)


open ConjugateArtin
variable (hr : RealPart F J) {a b : Place L} (k : Over J a b)

include hr k in
theorem same_place : Reduction.below F a = Reduction.below F b := by
  apply Subtype.ext
  ext x
  change Split.basic F L x ∈ a.val ↔ Split.basic F L x ∈ b.val
  rw [k]
  have he : RingOfIntegers.mapRingHom J (Split.basic F L x) = Split.basic F L x :=
    Subtype.ext (hr.fixed x.val)
  rw [he]

include hr in
theorem commute (e : Reduction.below F a = u₀) (e' : Reduction.below F b = u₀) :
    k.field ∘ fields e = fields e' := by
  apply (SplitPlace.dense u₀).equalizer (k.field_continuous.comp (fields_cts e)) (fields_cts e')
  funext x
  change k.field (fields e (intoField u₀ x)) = fields e' (intoField u₀ x)
  rw [global,global,Over.field_global,hr.fixed]

include hr in
theorem fixed (t : Ideles F) : move J (base F L t) = base F L t := by
  apply components
  intro w
  let k := source_over J w
  have ee := same_place hr k
  rw [move_on_components k,at_above ee,at_above (u₀:=Reduction.below F w) rfl]
  exact congrFun (commute hr k ee rfl) _

end IdeleBase
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.IdeleRayBase
section



/-! # An open subgroup of integral finite ideles at a rational level -/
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


def dilation {S : Type u} [CommRing S] (a : S) (T : Subring S) (U : Subgroup Sˣ)
    (hu : ∀ u ∈ U, u.val ∈ T) : Subgroup Sˣ where
  carrier := {u | u ∈ U ∧ (u.val - 1) * a ∈ T}
  one_mem' := ⟨U.one_mem,by rw [Units.val_one,sub_self,zero_mul]; exact T.zero_mem⟩
  mul_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    refine ⟨U.mul_mem hx hy,?_⟩
    rw [Units.val_mul,show (x.val * y.val - 1) * a =
      x.val * ((y.val - 1) * a) + (x.val - 1) * a by ring]
    exact T.add_mem (T.mul_mem (hu x hx) hy') hx'
  inv_mem' := by
    rintro x ⟨hx,hx'⟩
    refine ⟨U.inv_mem hx,?_⟩
    have he : ((x⁻¹).val - 1) * a = -(x⁻¹).val * ((x.val - 1) * a) := by
      rw [← mul_assoc,neg_mul,mul_sub,Units.inv_mul,mul_one,neg_sub]
    rw [he]
    exact T.mul_mem (T.neg_mem (hu _ (U.inv_mem hx))) hx'

variable (L)
def inclusionRing : (∀ v : Place L, integers v) →+* FiniteAdeleRing (𝓞 L) L where
  __ := inclusion L
  map_zero' := FiniteAdeleRing.ext L (fun _ ↦ rfl)
  map_add' _ _ := FiniteAdeleRing.ext L (fun _ ↦ rfl)

def rayBase (q : ℕ) : Subgroup (Ideles L) :=
  dilation (adele L (q : L)⁻¹) (inclusionRing L).range (integralUnits L).range (by
    rintro _ ⟨x,rfl⟩
    exact ⟨fun v ↦ (x v).val,rfl⟩)

theorem rayBase_iff (q : ℕ) (t : Ideles L) :
    t ∈ rayBase L q ↔ t ∈ (integralUnits L).range ∧ t ∈ congruence L q := Iff.rfl

theorem rayBase_open (q : ℕ) : IsOpen (rayBase L q : Set (Ideles L)) := by
  haveI := top_ideles L
  apply Subgroup.isOpen_of_mem_nhds _ (g:=1)
  exact inter_mem ((integralUnits_open L).isOpen_range.mem_nhds ⟨1,map_one _⟩)
    (congruence_mem L q)

end CMNorm
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.SupportedCMUnits
section


/-! # Integral finite ideles supported above a single prime of the real field -/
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


variable (L) {u₀ : Place F}

def supported (u₀ : Place F) : Subgroup (Ideles L) :=
  (integralUnits L).range ⊓ ⨅ w : Place L, ⨅ _ : Reduction.below F w ≠ u₀, (component w).ker

variable {L}
theorem supported_iff (t : Ideles L) :
    t ∈ supported L u₀ ↔ t ∈ (integralUnits L).range ∧
      ∀ w : Place L, Reduction.below F w ≠ u₀ → component w t = 1 := by
  simp only [supported,Subgroup.mem_inf,Subgroup.mem_iInf,MonoidHom.mem_ker]

theorem integral_move {t : Ideles L} (ht : t ∈ (integralUnits L).range) :
    move J t ∈ (integralUnits L).range := by
  obtain ⟨a,rfl⟩ := ht
  refine ⟨fun w ↦ (source_over J w).units (a (source J w)),?_⟩
  symm
  apply components
  intro w
  exact (move_on_components (source_over J w) _).trans
    ((source_over J w).field_val (a (source J w)).val)

theorem supported_move (h : RealPart F J) {t : Ideles L} (ht : t ∈ supported L u₀) :
    move J t ∈ supported L u₀ := by
  obtain ⟨hi,hf⟩ := (supported_iff t).mp ht
  refine (supported_iff _).mpr ⟨integral_move hi,fun w hw ↦ Units.ext ?_⟩
  have hn : Reduction.below F (source J w) ≠ u₀ := (same_place h (source_over J w)) ▸ hw
  rw [move_on_components (source_over J w),hf _ hn,Units.val_one,map_one,Units.val_one]

theorem single_supported (w : Place L) (a : (integers w)ˣ) :
    single w a ∈ supported L (Reduction.below F w) := by
  refine (supported_iff _).mpr ⟨⟨Pi.mulSingle w a,rfl⟩,fun v hv ↦ Units.ext ?_⟩
  have h : v ≠ w := fun e ↦ hv (congrArg _ e)
  change ((Pi.mulSingle w a : ∀ y : Place L, (integers y)ˣ) v).val.val = 1
  rw [Pi.mulSingle_eq_of_ne h]
  rfl

end CMNorm
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.CongruentAwayFromLevel
section



/-! # The rational level condition outside the residue characteristic -/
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


variable {q : ℕ}

theorem inverse_integral (hq : q.Prime) (hn : Primes.below w ≠ q) :
    intoField w (q : L)⁻¹ ∈ (spectrum w).adicCompletionIntegers L := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hv : (spectrum w).valuation L (q : L) = 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L)]
    apply le_antisymm ((spectrum w).valuation_le_one _)
    apply not_lt.mp
    intro hl
    have hm := ((spectrum w).valuation_lt_one_iff_dvd (K:=L) (q : 𝓞 L)).mp hl
    rw [Ideal.dvd_span_singleton] at hm
    exact (Primes.below_ne.mp hn) hm
  change LocalIntegers.W (fieldAt w) (intoField w (q : L)⁻¹) ≤ 1
  rw [global_value,map_inv₀,hv,inv_one]

theorem supported_congruence (hq : q.Prime) {u₀ : Place F} (hu : Primes.below u₀ ≠ q)
    {t : Ideles L} (ht : t ∈ supported L u₀) : t ∈ rayBase L q := by
  obtain ⟨hi,hf⟩ := (supported_iff _).mp ht
  refine (rayBase_iff _ _ _).mpr ⟨hi,?_⟩
  have hm (w : Place L) :
      ((component w t).val - 1) * intoField w (q : L)⁻¹ ∈
        (spectrum w).adicCompletionIntegers L := by
    by_cases he : Reduction.below F w = u₀
    · have hn : Primes.below w ≠ q := by rw [← RationalSet.same F w,he]; exact hu
      apply mul_mem _ (inverse_integral hq hn)
      apply sub_mem _ (one_mem _)
      obtain ⟨x,rfl⟩ := hi
      exact (x w).val.prop
    rw [hf _ he,Units.val_one,sub_self,zero_mul]
    exact zero_mem _
  exact ⟨fun w ↦ ⟨_,hm w⟩,FiniteAdeleRing.ext L (fun _ ↦ rfl)⟩

end CMNorm
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.AllIntegralCompletions
section



/-! # Density of the integers in the product of all integral completions -/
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


theorem finite_level (v : Place L) (x : O v) {U : Set (O v)} (h : U ∈ 𝓝 x) :
    ∃ n : ℕ, ∀ y : O v, eval v.val n y = eval v.val n x → y ∈ U := by
  have he : 𝓝 x = Filter.comap (Subtype.val : O v → ∀ n, Jet v.val n) (𝓝 x.val) :=
    nhds_induced _ _
  rw [he,Filter.mem_comap] at h
  obtain ⟨V,hV,hVU⟩ := h
  rw [nhds_pi,Filter.mem_pi'] at hV
  obtain ⟨s,t,ht,hs⟩ := hV
  refine ⟨s.sup id,fun y hy ↦ hVU (hs ?_)⟩
  intro j hj
  have h₁ : y - x ∈ maximalIdeal (O v) ^ s.sup id := by
    rw [← eval_kernel,RingHom.mem_ker,map_sub,hy,sub_self]
  have h₂ : y - x ∈ maximalIdeal (O v) ^ j :=
    Ideal.pow_le_pow_right (show j ≤ s.sup id from Finset.le_sup (f:=id) hj) h₁
  rw [← eval_kernel,RingHom.mem_ker,map_sub,sub_eq_zero] at h₂
  change eval v.val j y ∈ t j
  rw [h₂]
  exact mem_of_mem_nhds (ht j)

def principal (x : 𝓞 L) : ∀ v : Place L, O v := fun v ↦ PlaceRing.incl v.val x

theorem dense_principal (L : Type u) [Field L] [NumberField L] :
    DenseRange (principal (L:=L)) := by
  intro x
  rw [mem_closure_iff_nhds]
  intro U hU
  rw [nhds_pi,Filter.mem_pi'] at hU
  obtain ⟨s,t,ht,hs⟩ := hU
  choose n hn using fun v ↦ finite_level v (x v) (ht v)
  let I (a : s) : Ideal (𝓞 L) := a.val.val ^ n a.val
  have hp : Pairwise (Function.onFun IsCoprime I) := by
    intro a b hab
    haveI : (show Ideal (𝓞 L) from a.val.val).IsMaximal := res_max a.val
    haveI : (show Ideal (𝓞 L) from b.val.val).IsMaximal := res_max b.val
    exact (Ideal.isCoprime_of_isMaximal (I:=show Ideal (𝓞 L) from a.val.val)
      (J:=show Ideal (𝓞 L) from b.val.val)
      (fun e ↦ hab (Subtype.ext (Subtype.ext e)))).pow
  obtain ⟨a,ha⟩ := Ideal.quotientInfToPiQuotient_surj hp
    (fun i : s ↦ eval i.val.val (n i.val) (x i.val))
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective a
  refine ⟨principal y,hs ?_,Set.mem_range_self _⟩
  intro v hv
  exact hn v _ (congrFun ha ⟨v,hv⟩)

end CMNorm
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.TraceOnIntegralProduct
section



/-! # Descent of traces on the product of all integer rings -/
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


theorem fixed_scalar (h : RealPart F J) (x : L) (hx : J x = x) :
    ∃ y : F, algebraMap F L y = x := by
  by_cases he : x = 0
  · exact ⟨0,(map_zero _).trans he.symm⟩
  obtain ⟨y,hy⟩ := h.descent (x:=Units.mk0 x he) (Units.ext hx.symm)
  exact ⟨y.val,congrArg Units.val hy⟩

abbrev lattice (L : Type u) [Field L] [NumberField L] := ∀ v : Place L, O v

def from_base (F L : Type u) [Field F] [Field L] [NumberField F] [NumberField L]
    [Algebra F L] (x : lattice F) : lattice L := fun v ↦
  Split.onO (v:=Reduction.below F v) (w:=v) rfl (x (Reduction.below F v))

def traced (J : L ≃ₐ[ℚ] L) (x : lattice L) : lattice L := fun v ↦
  x v + (source_over J v).ring (x (source J v))

theorem principal_trace (h : RealPart F J) (a : 𝓞 L) :
    traced J (principal a) ∈ Set.range (from_base F L) := by
  let b := a + RingOfIntegers.mapRingHom J a
  have hb : J b.val = b.val := by
    change J (a.val + J a.val) = a.val + J a.val
    rw [map_add,ConjugateArtin.twice h.conjugate,add_comm]
  obtain ⟨y,hy⟩ := fixed_scalar h b.val hb
  have hi : IsIntegral ℤ y :=
    (isIntegral_algebraMap_iff (algebraMap F L).injective).mp (hy.symm ▸ b.prop)
  let z : 𝓞 F := ⟨y,hi⟩
  have he : Split.basic F L z = b := Subtype.ext hy
  refine ⟨principal z,funext fun v ↦ ?_⟩
  change PlaceRing.incl v.val (Split.basic F L z) =
    PlaceRing.incl v.val a + PlaceRing.incl v.val (RingOfIntegers.mapRingHom J a)
  rw [he]
  exact map_add _ _ _

theorem all_traces (h : RealPart F J) (x : lattice L) :
    traced J x ∈ Set.range (from_base F L) := by
  have hc : Continuous (from_base F L) :=
    continuous_pi fun v ↦ (Split.cont (v:=Reduction.below F v) (w:=v) rfl).comp
      (continuous_apply (Reduction.below F v))
  have ht : Continuous (traced J) :=
    continuous_pi fun v ↦ (continuous_apply v).add
      ((source_over J v).continuous.comp (continuous_apply (source J v)))
  have he : Set.range (principal (L:=L)) ⊆ (traced J) ⁻¹' Set.range (from_base F L) := by
    rintro _ ⟨a,rfl⟩
    exact principal_trace h a
  exact closure_minimal he ((isCompact_range hc).isClosed.preimage ht) (dense_principal L x)

end CMNorm
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.CommonIdeleDenominator
section



/-! # A common rational denominator for the finite adele components -/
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


theorem approximate (v : Place L) (x : fieldAt v) :
    ∃ a : L, x - intoField v a ∈ (spectrum v).adicCompletionIntegers L := by
  have ho : IsOpen ((spectrum v).adicCompletionIntegers L : Set (fieldAt v)) :=
    Valued.valuationSubring_isOpen _
  have h : (fun y ↦ x - y) ⁻¹' ((spectrum v).adicCompletionIntegers L : Set (fieldAt v)) ∈
      𝓝 x := (ho.preimage (continuous_const.sub continuous_id)).mem_nhds
      (show x - x ∈ (spectrum v).adicCompletionIntegers L by rw [sub_self]; exact zero_mem _)
  exact (SplitPlace.dense v).mem_nhds h

theorem clear (t : Ideles L) : ∃ n : ℤ, n ≠ 0 ∧ ∃ x : lattice L, ∀ v : Place L,
    (FiniteUnits.equiv v (x v)).val = (n : fieldAt v) * (component v t).val := by
  haveI : Algebra.IsAlgebraic ℤ L :=
    ⟨fun a ↦ (IsFractionRing.isAlgebraic_iff ℤ ℚ L).mpr (Algebra.IsAlgebraic.isAlgebraic a)⟩
  choose a ha using fun v ↦ approximate v (component v t).val
  have hs := eventually_cofinite.mp (IdeleOrder.eventually_integral t)
  obtain ⟨n,hn,h⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ (hs.toFinset.image a)
  have he (v : Place L) : (n : fieldAt v) * (component v t).val ∈
      (spectrum v).adicCompletionIntegers L := by
    let A := (spectrum v).adicCompletionIntegers L
    by_cases hx : (component v t).val ∈ A
    · exact mul_mem (intCast_mem A n) hx
    have hv : IsIntegral ℤ (n • a v) :=
      h _ (Finset.mem_image_of_mem _ (hs.mem_toFinset.mpr hx))
    have hi : intoField v (n • a v) ∈ A :=
      (intoRing v ⟨_,hv⟩).prop
    rw [zsmul_eq_mul,map_mul,map_intCast] at hi
    have hh := add_mem (mul_mem (intCast_mem A n) (ha v)) hi
    rwa [mul_sub,sub_add_cancel] at hh
  exact ⟨n,hn,fun v ↦ (FiniteUnits.equiv v).symm ⟨_,he v⟩,fun v ↦
    congrArg Subtype.val ((FiniteUnits.equiv v).apply_symm_apply _)⟩

end CMNorm
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.TraceAfterIntegralScaling
section



/-! # Computing the trace after a common integral denominator -/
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


abbrev FiniteRing (K : Type u) [Field K] [NumberField K] := FiniteAdeleRing (𝓞 K) K

def assemble (x : lattice L) : FiniteRing L :=
  inclusion L (fun v ↦ FiniteUnits.equiv v (x v))

theorem assemble_base (F L : Type u) [Field F] [Field L] [NumberField F] [NumberField L]
    [Algebra F L] (x : lattice F) :
    adeles F L (assemble x) = assemble (from_base F L x) := by
  apply FiniteAdeleRing.ext L
  intro i
  let v := FiniteUnits.place i
  let w := Reduction.below F v
  have e := on_integer (u₀:=w) (u₁:=v) rfl (FiniteUnits.equiv w (x w))
  change fields (u₀:=w) (u₁:=v) rfl (FiniteUnits.equiv w (x w)).val = _
  rw [e]
  change (FiniteUnits.equiv v (Split.onO (v:=w) (w:=v) rfl
    ((FiniteUnits.equiv w).symm (FiniteUnits.equiv w (x w))))).val = _
  rw [RingEquiv.symm_apply_apply]
  rfl

theorem assemble_trace (J : L ≃ₐ[ℚ] L) (x : lattice L) :
    assemble (traced J x) = assemble x + transform J (assemble x) := by
  apply FiniteAdeleRing.ext L
  intro i
  let v := FiniteUnits.place i
  let w := source J v
  let h := source_over J v
  change (FiniteUnits.equiv v (x v + h.ring (x w))).val =
    (FiniteUnits.equiv v (x v)).val + h.field (FiniteUnits.equiv w (x w)).val
  rw [map_add,h.field_val]
  change _ = _ + (FiniteUnits.equiv v
    (h.ring ((FiniteUnits.equiv w).symm (FiniteUnits.equiv w (x w))))).val
  rw [RingEquiv.symm_apply_apply]
  rfl

theorem trace_scalar {R : Type u} [Ring R] (σ : R →+* R) (a : R)
    (ha : σ a = a) (n : ℤ) :
    n * a + σ (n * a) = ((2 * n : ℤ) : R) * a := by
  rw [map_mul,map_intCast,ha,← two_mul,Int.cast_mul,Int.cast_ofNat,mul_assoc]

theorem scaled (t : Ideles L) (h : move J t = t) :
    ∃ n : ℤ, n ≠ 0 ∧ ∃ x : lattice L, assemble (traced J x) = n * t.val := by
  obtain ⟨n,hn,x,hx⟩ := CMNorm.clear t
  have he : assemble x = n * t.val := by
    apply FiniteAdeleRing.ext L
    intro i
    exact hx (FiniteUnits.place i)
  have ht : transform J t.val = t.val := congrArg Units.val h
  refine ⟨2*n,mul_ne_zero (by decide) hn,x,?_⟩
  rw [assemble_trace,he]
  exact trace_scalar _ _ ht _

end CMNorm
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.CMDescentOfFixedAdeles
section


/-! # Fixed adeles descend to the real field -/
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


theorem cancel_integer {E A B : Type u} [Field E] [CharZero E] [CommRing A] [CommRing B]
    (g : E →+* A) (f : A →+* B) (a : A) (b : B) (n : ℤ) (hn : n ≠ 0)
    (ha : f a = (n : B) * b) :
    f (g (n : E)⁻¹ * a) = b := by
  rw [map_mul,ha,← map_intCast f n,← map_intCast g n,← mul_assoc,← map_mul,← map_mul,
    inv_mul_cancel₀ (Int.cast_ne_zero.mpr hn),map_one,map_one,one_mul]

theorem preimage_val (h : RealPart F J) (t : Ideles L) (ht : move J t = t) :
    ∃ z : FiniteRing F, adeles F L z = t.val := by
  obtain ⟨n,hn,x,hx⟩ := scaled t ht
  obtain ⟨y,hy⟩ := all_traces h x
  have e : adeles F L (assemble y) = n * t.val :=
    (assemble_base F L y).trans ((congrArg assemble hy).trans hx)
  exact ⟨_,cancel_integer (adele F) (adeles F L) (assemble y) t.val n hn e⟩

theorem at_adeles {a : Place F} {b : Place L} (e : Reduction.below F b = a) (z : FiniteRing F) :
    adeles F L z (spectrum b) = fields e (z (spectrum a)) := by
  subst a
  rfl

theorem inj_adeles (F L : Type u) [Field F] [Field L] [NumberField F] [NumberField L]
    [Algebra F L] : Function.Injective (adeles F L) := by
  intro x y hxy
  apply FiniteAdeleRing.ext F
  intro i
  obtain ⟨w,hw⟩ := places_onto F L (FiniteUnits.place i)
  apply (fields hw).injective
  rw [← at_adeles hw,← at_adeles hw,hxy]

end CMNorm
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.CMDescentOfFixedIdeles
section


/-! # Descent of conjugation-invariant finite ideles -/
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


theorem preimage (h : RealPart F J) (t : Ideles L) (ht : move J t = t) :
    ∃ y, IdeleBase.base F L y = t := by
  obtain ⟨z,hz⟩ := preimage_val h t ht
  obtain ⟨w,hw⟩ := preimage_val h t⁻¹ (by rw [map_inv,ht])
  have h₁ : z * w = 1 := by
    apply inj_adeles F L
    rw [map_mul,hz,hw,map_one]
    exact t.mul_inv
  have h₂ : w * z = 1 := by
    apply inj_adeles F L
    rw [map_mul,hz,hw,map_one]
    exact t.inv_mul
  exact ⟨⟨z,w,h₁,h₂⟩,Units.ext hz⟩

theorem commute_ideles (x y : Ideles L) : x * y = y * x := by
  apply ConjugateArtin.components
  intro v
  rw [map_mul,map_mul,mul_comm]

theorem is_fixed (h : RealPart F J) (t : Ideles L) :
    move J (move J t * t) = move J t * t := by
  rw [map_mul,move_twice h.conjugate t,commute_ideles]

theorem norm_preimage (h : RealPart F J) (t : Ideles L) :
    ∃ y, IdeleBase.base F L y = move J t * t := preimage h _ (is_fixed h t)

end CMNorm
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.RelativeCMIdeleNorm
section


/-! # The relative norm on finite ideles of a CM field -/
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


def relNorm (h : RealPart F J) : Ideles L →* Ideles F where
  toFun t := (norm_preimage h t).choose
  map_one' := by
    apply IdeleBase.injective F L
    rw [(norm_preimage h 1).choose_spec,map_one,map_one,one_mul]
  map_mul' t s := by
    apply IdeleBase.injective F L
    rw [map_mul (IdeleBase.base F L),(norm_preimage h t).choose_spec,(norm_preimage h s).choose_spec,
      (norm_preimage h (t*s)).choose_spec,map_mul]
    simp only [mul_assoc]
    rw [← mul_assoc (move J s),commute_ideles (move J s) t,mul_assoc]

theorem relative (h : RealPart F J) (t : Ideles L) :
    IdeleBase.base F L (relNorm h t) = move J t * t := (norm_preimage h t).choose_spec

theorem continuous_relative (h : RealPart F J) : Continuous (relNorm h) := by
  haveI := top_ideles L
  apply (IdeleBase.topology (F:=F) (L:=L)).continuous_iff.mpr
  have he : IdeleBase.base F L ∘ relNorm h = fun t ↦ move J t * t := funext (relative h)
  rw [he]
  exact (move_continuous J).mul continuous_id

theorem principal_relative (h : RealPart F J) (x : Lˣ) :
    ∃ y : Fˣ, relNorm h (diagonal L x) = diagonal F y ∧ signedNorm F y = signedNorm L x := by
  obtain ⟨y,hy⟩ := CMOrientation.norm_descends h x
  refine ⟨y,?_,QuadraticData.paired_norm h x y hy⟩
  apply IdeleBase.injective F L
  rw [relative,ConjugateArtin.on_diagonal,IdeleBase.on_diagonal,hy,map_mul]

end CMNorm
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.NoSplitAtFixedPrime
section





/-! # Fixed primes cannot lie over a split prime of the real subfield -/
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

theorem on_principal (x : 𝓞 L) :
    k.ring (PlaceRing.incl w.val x) =
      PlaceRing.incl w.val (RingOfIntegers.mapRingHom J x) := transport_incl k.bounded x

include h in
theorem fixes_base_ring {v₀ : Place F} (e : Reduction.below F w = v₀) :
    k.arrow ∘ Split.onO e = Split.onO e := by
  apply (PlaceRing.dense v₀.val).equalizer (k.continuous.comp (Split.cont e)) (Split.cont e)
  funext x
  simp only [Function.comp_apply,Split.onO_incl]
  exact (on_principal k _).trans (congrArg _ (Subtype.ext (h.fixed x.val)))

include E h k in
theorem nonsplit_at_fixed : ¬SplitAt P (Reduction.below F w) := by
  intro hs
  letI : Algebra.IsQuadraticExtension F L := ⟨h.degree⟩
  have ht (x : 𝓞 L) : RingOfIntegers.mapRingHom J x = x := by
    apply PlaceRing.incl_injective w.prop.1.ne_top
    rw [← on_principal k]
    obtain ⟨a,ha⟩ := Split.surjective E hs (w:=w) rfl (PlaceRing.incl w.val x)
    rw [← ha]
    exact congrFun (fixes_base_ring h k (v₀:=Reduction.below F w) rfl) a
  have he : J.toRingEquiv.toRingHom = RingHom.id L :=
    IsFractionRing.ringHom_ext (A:=𝓞 L) fun x ↦ congrArg Subtype.val (ht x)
  let i := (IsAlgClosed.lift : L →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨x,hx⟩ := h.imaginary i
  exact hx ((h.conjugate i x).symm.trans (congrArg i (DFunLike.congr_fun he x)))

end CMNorm
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.PositiveIdeleContent
section



/-! # The positive idele character associated to ideal norm -/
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


def q (v : Place L) : ℚˣ :=
  Units.mk0 (Primes.norm v : ℚ) (Nat.cast_ne_zero.mpr (Nat.ne_of_gt ((Nat.zero_lt_one).trans
    (Completions.positive_norm v))))

theorem q_pos (v : Place L) : 0 < (q v).val :=
  Nat.cast_pos.mpr (Nat.zero_lt_one.trans (Completions.positive_norm v))

def weight (t : Ideles L) (v : Place L) : ℚˣ := q v ^ values t v

theorem weight_support (t : Ideles L) : (Function.mulSupport (weight t)).Finite := by
  apply (IdeleOrder.support t).subset
  intro v hv he
  exact hv (by rw [weight,show values t v = 0 from he,zpow_zero])

theorem weight_zero {t : Ideles L} (ht : values t = 0) :
    ∏ᶠ v, weight t v = 1 :=
  finprod_eq_one_of_forall_eq_one fun v ↦ by rw [weight,ht,Pi.zero_apply,zpow_zero]

def content (L : Type u) [Field L] [NumberField L] : Ideles L →* ℚˣ where
  toFun t := ∏ᶠ v, weight t v
  map_one' := weight_zero ((zero_iff _).mpr (Subgroup.one_mem _))
  map_mul' a b := by
    rw [← finprod_mul_distrib (weight_support a) (weight_support b)]
    apply finprod_congr
    intro v
    simp only [weight,values,map_mul,IdeleOrder.mul,zpow_add]

theorem positive (t : Ideles L) : 0 < (content L t).val := by
  change 0 < Units.coeHom ℚ (∏ᶠ v, weight t v)
  rw [finprod_eq_prod_of_mulSupport_subset (weight t) (s:=(weight_support t).toFinset)
    (by rw [Set.Finite.coe_toFinset]),map_prod]
  apply Finset.prod_pos
  intro v _
  change 0 < ((q v ^ values t v : ℚˣ) : ℚ)
  rw [Units.val_zpow_eq_zpow_val]
  exact zpow_pos (q_pos v) _

end CMNorm
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.ExponentInTheCompletion
section


/-! # Exponents at the completed places and the ideal factorization -/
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


open IsDiscreteValuationRing Ideal
def exponent (v : Place L) (x : 𝓞 L) : ℕ :=
  (Associates.mk v.val).count (Associates.mk (Ideal.span {x})).factors

theorem exp_iff (v : Place L) {x : 𝓞 L} (hx : x ≠ 0) (k : ℕ) :
    k ≤ exponent v x ↔ x ∈ v.val ^ k := by
  have h₁ : Associates.mk (Ideal.span {x}) ≠ 0 := Associates.mk_ne_zero.mpr (by simp [hx])
  have h₂ : Irreducible (Associates.mk v.val) :=
    Associates.irreducible_mk.mpr (spectrum v).irreducible
  rw [exponent,← Associates.prime_pow_dvd_iff_le h₁ h₂,← Associates.mk_pow,
    ← Ideal.dvd_span_singleton,← Associates.mk_dvd_mk]
  simp only [Associates.dvd_eq_le]
  rfl

theorem exponent_factor (v : Place L) {x : 𝓞 L} (hx : x ≠ 0) :
    ∃ u : (O v)ˣ, PlaceRing.incl v.val x = u.val * (PlaceRing.π v) ^ exponent v x := by
  have hi := π_irreducible v
  obtain ⟨n,u,hu⟩ := eq_unit_mul_pow_irreducible
    ((map_ne_zero_iff _ (integers_injective v)).mpr hx) hi
  have he (k : ℕ) : k ≤ exponent v x ↔ k ≤ n := by
    rw [exp_iff v hx,← Split.incl_mem v,hu,(irreducible_iff_uniformizer _).mp hi,
      span_singleton_pow,mem_span_singleton,u.isUnit.dvd_mul_left,
      pow_dvd_pow_iff hi.ne_zero hi.not_isUnit]
  exact ⟨u,by rw [le_antisymm ((he _).mp le_rfl) ((he _).mpr le_rfl)]; exact hu⟩

end CMNorm
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.NontrivialResidueAtFixedPrime
section


/-! # A residue witness for the nontrivial involution at an unramified fixed prime -/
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
theorem square_descends (x : 𝓞 L) :
    ∃ y : 𝓞 F, Split.basic F L y = (RingOfIntegers.mapRingHom J x - x)^2 := by
  let d := (RingOfIntegers.mapRingHom J x - x)^2
  have hd : J d.val = d.val := by
    change J ((J x.val - x.val)^2) = (J x.val - x.val)^2
    rw [map_pow,map_sub,ConjugateArtin.twice h.conjugate,sub_sq_comm]
  obtain ⟨y,hy⟩ := fixed_scalar h d.val hd
  have hi : IsIntegral ℤ y :=
    (isIntegral_algebraMap_iff (algebraMap F L).injective).mp (hy.symm ▸ d.prop)
  exact ⟨⟨y,hi⟩,Subtype.ext hy⟩

include E h k in
theorem moved_residue (hc : Nonsplit.Clear P (Reduction.below F w)) :
    ∃ x : 𝓞 L, RingOfIntegers.mapRingHom J x - x ∉ w.val := by
  obtain ⟨b⟩ := Nonsplit.branch E h.degree hc (nonsplit_at_fixed E h k)
  obtain ⟨x,hx⟩ := b.moves
  let i := (IsAlgClosed.lift : L →ₐ[ℚ] ℂ).toRingHom
  have he : Nonsplit.action b.c x = RingOfIntegers.mapRingHom J x :=
    Subtype.ext (i.injective ((conjugates_over_real h.real h.imaginary h.degree b.c
      b.nontrivial i x.val).trans (h.conjugate i x.val).symm))
  rw [he] at hx
  refine ⟨x,fun hu ↦ hx ?_⟩
  obtain ⟨y,hy⟩ := square_descends h x
  have hm : y ∈ (Reduction.below F w).val := by
    change Split.basic F L y ∈ w.val
    rw [hy,pow_two]
    exact w.val.mul_mem_left _ hu
  rw [← b.above] at hm
  change Split.basic F L y ∈ b.place.val at hm
  rw [hy,pow_two] at hm
  exact (b.place.prop.1.mem_or_mem hm).elim id id

end CMNorm
end BUFM.PositiveBG.SinglePlace.Induction

end
end
