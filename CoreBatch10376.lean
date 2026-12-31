import CoreBatch10362
import CoreBatch10310
import CoreBatch00741
import CoreBatch00285
import BUFM.IntegralCyclotomy
import CoreBatch00736
import CoreBatch10004
import CoreBatch10272
import CoreBatch00269
import CoreBatch10290


-- Positive.IdelicLaws
section


/-! # Reciprocity hypotheses with no chosen split coordinates -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 520000

open InfiniteGalois IntermediateField NumberField.ComplexEmbedding Dwork.Hecke Completions
open scoped NumberField Classical
variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {D : QuadraticData F J}

def IdelicLaws.{a} (G : FieldSymbols.{a}) : Prop :=
  ∀ {F L : Type a} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (J : L ≃ₐ[ℚ] L) (h : RealPart F J),
    ∃ (D : QuadraticData F J), FieldSymbol.QuadraticLaws D (G L h.imaginary) ∧
      SplitPlace.LocalAction D ∧
      ∀ (E : IntermediateField ℚ ℂ) (_ : FiniteDimensional ℚ E) (hn : normalClosure ℚ L ℂ ≤ E)
        (ℓ : ℕ) (_ : Fact ℓ.Prime) (e : E →ₐ[ℚ] ℚ_[ℓ]),
        SplitPlace.Cyclotomy hn e D (G L h.imaginary)

theorem IdelicLaws.fieldwise {G : FieldSymbols.{u}} (I : IdelicLaws G) : FieldwiseLaws G := by
  intro K F L _ _ _ _ _ _ _ _ V J h
  obtain ⟨D,hD,b,n⟩ := I J h
  refine ⟨D,hD,?_⟩
  rintro E hE hn ℓ hℓ ⟨e⟩
  exact ⟨SplitPlace.realization hn e V b (n E hE hn ℓ hℓ e)⟩

end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.CMPrincipalModulus
section




/-! # The idelic modulus on principal ideles of a CM field -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 520000

open InfiniteGalois IntermediateField NumberField.ComplexEmbedding Dwork.Hecke Completions
open scoped NumberField Classical
variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {D : QuadraticData F J}

namespace QuadraticData

theorem paired_norm (h : RealPart F J) (x : Lˣ) (y : Fˣ)
    (hy : realIn F L y = Dwork.Hecke.conjugate J x * x) :
    signedNorm F y = signedNorm L x := by
  obtain ⟨e,he⟩ := h.extensions
  apply Units.ext
  change Algebra.norm ℚ y.val = Algebra.norm ℚ x.val
  apply (algebraMap ℚ ℂ).injective
  rw [Algebra.norm_eq_prod_embeddings,Algebra.norm_eq_prod_embeddings,
    ← Equiv.prod_comp e (fun φ ↦ φ x.val),Fintype.prod_sum_type,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro τ _
  have ht : algebraMap F L y.val = J x.val * x.val := congrArg Units.val hy
  rw [(he τ).1,← ((he τ).2 y.val).1,ht,map_mul,mul_comm]
  rfl

theorem modulus_determined (D : QuadraticData F J) {s t : Ideles F}
    (he : D.base s = D.base t) : D.modulus s = D.modulus t := by
  have hs : D.base (s/t) ∈ D.ray 1 := by
    rw [map_div,he,div_self']
    exact (D.ray 1).one_mem
  have hm := (D.conductor _ _ hs).2
  rwa [map_div,div_eq_one] at hm

theorem principal_modulus (D : QuadraticData F J) (h : RealPart F J) (x : Lˣ) :
    D.upstairs (diagonal L x) = (signedNorm L x)⁻¹ := by
  obtain ⟨y,hy⟩ := CMOrientation.norm_descends h x
  obtain ⟨z,hz,_,hm⟩ := D.norms (diagonal L x)
  rw [D.equiv,← map_mul,← hy,← D.embedded] at hz
  have ht : 0 ≤ (signedNorm L x).val := norm_nonnegative J h.conjugate h.imaginary x.val
  rw [← hm,D.modulus_determined hz,D.absolute,paired_norm h _ _ hy,normAbs,if_neg (not_lt.mpr ht)]

theorem smooth_modulus (D : QuadraticData F J) : IsLocallyConstant D.upstairs := by
  haveI := top_ideles L
  apply Marked.lc_of_open
  apply Subgroup.isOpen_mono _ (D.opened 1)
  intro u hu
  obtain ⟨y,hy,_,hm⟩ := D.norms u
  have hs : D.base y ∈ D.ray 1 := by
    rw [hy]
    exact (D.ray 1).mul_mem (D.stable 1 u hu) hu
  exact hm.symm.trans (D.conductor _ _ hs).2

end QuadraticData

end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.SplitFiniteNorm
section


/-! # The product of all split finite coordinates and the global modulus -/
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

theorem product_in_field (x : Lˣ) :
    (∏ τ, unitMap (into_field h τ) x) = rationalUnits E (signedNorm L x) := by
  apply unitMap_injective E.val
  rw [map_prod]
  simp_rw [into_field_eval]
  apply Units.ext
  change (Units.coeHom ℂ) (∏ τ : L →ₐ[ℚ] ℂ, unitMap τ x) =
    algebraMap ℚ ℂ (Algebra.norm ℚ x.val)
  rw [map_prod,Algebra.norm_eq_prod_embeddings]
  rfl

theorem product_principal (x : Lˣ) :
    (∏ τ, evaluate h e τ (diagonal L x)) = rationalUnits ℚ_[ℓ] (signedNorm L x) := by
  simp_rw [principal]
  rw [← map_prod,product_in_field]
  exact Units.ext (e.commutes _)

def fullNorm (D : QuadraticData F J) : Ideles L →* ℚ_[ℓ]ˣ :=
  ((rationalUnits ℚ_[ℓ]).comp D.upstairs) * ∏ τ, evaluate h e τ

theorem norm_value (t : Ideles L) : fullNorm h e D t =
    rationalUnits ℚ_[ℓ] (D.upstairs t) * ∏ τ, evaluate h e τ t := by
  rw [fullNorm,MonoidHom.mul_apply,MonoidHom.finset_prod_apply]
  rfl

theorem trivial (hr : RealPart F J) (x : Lˣ) : fullNorm h e D (diagonal L x) = 1 := by
  rw [norm_value,product_principal,D.principal_modulus hr,map_inv,inv_mul_cancel]

theorem continuous_norm (D : QuadraticData F J) : Continuous (fullNorm h e D) := by
  rw [show ⇑(fullNorm h e D) = _ from funext (norm_value h e (D:=D))]
  exact (D.smooth_modulus.comp (rationalUnits ℚ_[ℓ])).continuous.mul
    (continuous_finset_prod _ fun τ _ ↦ evaluate_continuous h e τ)

end BUFM.PositiveBG.SinglePlace.Induction.SplitPlace

end
end


-- Positive.UniformizerNormComparison
section




/-! # Comparison with cyclotomy on units and geometric Frobenius -/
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

def UniformNorm (D : QuadraticData F J) (A : FieldSymbol L) : Prop :=
  ∀ v : Place L, (D.upstairs (A.uniform v)).val = (Primes.norm v : ℚ)⁻¹

theorem unit_outside (q : FieldSymbol.QuadraticLaws D A) {v : Place L}
    (hv : Primes.below v ≠ ℓ) (a : (integers v)ˣ) :
    fullNorm h e D (single v a) = 1 := by
  rw [norm_value,q.units,map_one,one_mul]
  refine Finset.prod_eq_one fun τ _ ↦ supported h e τ ?_ a
  exact fun he ↦ hv (he ▸ char h e τ)

theorem uniform_outside {v : Place L} (hv : Primes.below v ≠ ℓ) (τ : L →ₐ[ℚ] ℂ) :
    evaluate h e τ (A.uniform v) = 1 := by
  have hn : index h e τ ≠ v := fun he ↦ hv (he ▸ char h e τ)
  have hc : component (index h e τ) (A.uniform v) = 1 :=
    Units.ext (A.off v _ hn)
  let b := Units.map (extend (e.comp (into_field h τ)).toRingHom).toMonoidHom
  exact (congrArg b hc).trans (map_one b)

theorem norm_at_frob (hu : UniformNorm D A) (z : Frobenius L) (hv : Primes.below z.v ≠ ℓ) :
    fullNorm h e D (A.uniform z.v) = incUnits ℓ (epsilon L ℓ z.φ⁻¹) := by
  rw [norm_value,Finset.prod_eq_one (fun τ _ ↦ uniform_outside h e (A:=A) hv τ),mul_one,
    map_inv,map_inv]
  apply Units.ext
  rw [Units.val_inv_eq_inv_val]
  change algebraMap ℚ ℚ_[ℓ] (D.upstairs (A.uniform z.v)).val =
    (algebraMap ℤ_[ℓ] ℚ_[ℓ] (epsilon L ℓ z.φ).val)⁻¹
  rw [hu,frobenius_law L ℓ z hv,map_inv₀,map_natCast,map_natCast]

theorem frob_agrees (q : FieldSymbol.QuadraticLaws D A) (hu : UniformNorm D A)
    (χ : GK L →* ℚ_[ℓ]ˣ)
    (hn : ∀ t x, A.ρ t = NormSymbol.projection (GK L) x → χ x = fullNorm h e D t)
    (z : Frobenius L) (hv : Primes.below z.v ≠ ℓ) : χ z.φ⁻¹ = incUnits ℓ (epsilon L ℓ z.φ⁻¹) := by
  obtain ⟨g,hg,he⟩ := A.geometric z
  obtain ⟨a,ha⟩ := A.inertia z.v _ z.frob.1 g hg
  have ht := hn _ _ he
  rw [map_mul,hn _ _ ha,unit_outside h e q hv,one_mul,norm_at_frob h e hu z hv] at ht
  exact ht

end BUFM.PositiveBG.SinglePlace.Induction.SplitPlace

end
end


-- Positive.CyclotomyByDensity
section


/-! # The global cyclotomic formula by density -/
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

def absolute (A : FieldSymbol L) (hd : GlobalSymbol.Integral D) : Reciprocity L (GK L) where
  art t x := A.ρ t = NormSymbol.projection _ x
  onto x := A.surj _
  mul _ _ _ _ h k := by rw [map_mul,map_mul,h,k]
  kernel t u x h k := (A.kernel _).mp (by rw [map_div];exact div_eq_one.mpr (h.trans k.symm))
  opened U h := by
    have hc : Continuous (NormSymbol.projection (GK L)) := QuotientGroup.continuous_mk
    exact ((A.opened hd) _ h).preimage hc

theorem inc_continuous (ℓ : ℕ) [Fact ℓ.Prime] : Continuous (incUnits ℓ) := by
  have hm : Continuous (fun x : ℤ_[ℓ] ↦ (x : ℚ_[ℓ])) := continuous_subtype_val
  have hc : Continuous (fun x : ℤ_[ℓ]ˣ ↦ (incUnits ℓ x).val) :=
    hm.comp Units.continuous_val
  refine Units.continuous_iff.mpr ⟨hc,?_⟩
  simpa only [Function.comp_def,map_inv] using hc.comp (continuous_inv (G := ℤ_[ℓ]ˣ))

theorem global_cyclotomy (c : Chebotarev L) (hr : RealPart F J)
    (q : FieldSymbol.QuadraticLaws D A) (hu : UniformNorm D A) : Cyclotomy h e D A := by
  obtain ⟨χ,hχ,hf⟩ := (absolute A q.integral).descend (fullNorm h e D)
    (continuous_norm h e D) (trivial h e hr)
  let S := RationalSet.atField L {ℓ}
  have hs : S.Finite := RationalSet.finite L (Set.finite_singleton ℓ)
  have hc : Continuous ((incUnits ℓ) ∘ (epsilon L ℓ)) :=
    (inc_continuous ℓ).comp (epsilon_continuous L)
  have he : ⇑χ = (incUnits ℓ) ∘ (epsilon L ℓ) := by
    apply Continuous.ext_on (c.dense_outside hs) hχ hc
    rintro _ ⟨z,hz,rfl⟩
    exact frob_agrees h e q hu χ hf z hz
  intro t x hx
  exact (congrFun he x).symm.trans ((hf t x hx).trans (norm_value h e t))

end BUFM.PositiveBG.SinglePlace.Induction.SplitPlace

end
end


-- Positive.ModulusLaws
section



/-! # From local moduli to the geometric global cyclotomic identity -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 520000

open InfiniteGalois IntermediateField NumberField.ComplexEmbedding Dwork.Hecke Completions
open scoped NumberField Classical
variable {L F : Type u} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]
    {J : L ≃ₐ[ℚ] L} {D : QuadraticData F J}

def ModulusLaws.{a} (G : FieldSymbols.{a}) : Prop :=
  ∀ {F L : Type a} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (J : L ≃ₐ[ℚ] L) (h : RealPart F J),
    ∃ (D : QuadraticData F J), FieldSymbol.QuadraticLaws D (G L h.imaginary) ∧
      SplitPlace.LocalAction D ∧ SplitPlace.UniformNorm D (G L h.imaginary)

theorem ModulusLaws.ideles {G : FieldSymbols.{u}} (I : ModulusLaws G) (C : SerreInputs.{u}) :
    IdelicLaws G := by
  intro F L _ _ _ _ _ J h
  obtain ⟨D,hD,b,n⟩ := I J h
  refine ⟨D,hD,b,?_⟩
  intro E hE hn ℓ hℓ e
  exact SplitPlace.global_cyclotomy hn e (C.split L) h hD n

end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.CompatibleArtinOnUnits
section


/-! # Local and global reciprocity on inertia -/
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

open FiniteUnits

def Compatible.{a} (G : FieldSymbols.{a}) (R : ReciprocitySystem.{a}) : Prop :=
  ∀ {L : Type a} [Field L] [NumberField L] (hn : Nonreal L) (v : Place L)
    (w : RootIdeal L) (h : Above w v) (x : inertia w),
   (G L hn).ρ (single v (onUnits v ((R.units L v w h).δ x))) = NormSymbol.projection _ x.val

omit [NumberField K] in
theorem epsilon_eq {x y : GK K} (h : NormSymbol.projection _ x = NormSymbol.projection _ y) :
    epsilon K p x = epsilon K p y := by
  have hi : x / y ∈ (commutator (GK K)).topologicalClosure :=
    (QuotientGroup.eq_one_iff _).mp (by
      change NormSymbol.projection _ (x / y) = 1
      rw [map_div,h,div_self'])
  have hu := Subgroup.topologicalClosure_minimal _ (Abelianization.commutator_subset_ker (epsilon K p))
    (isClosed_eq (epsilon_continuous K) continuous_const) hi
  rwa [MonoidHom.mem_ker,map_div,div_eq_one] at hu

end BUFM.PositiveBG.SinglePlace.OrdinaryGrading

end
end


-- Positive.LocalIdeleEmbedding
section


/-! # Embedding a local multiplicative group in the finite ideles -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open scoped NumberField Classical
universe u
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 510000

variable {L : Type u} [Field L] [NumberField L] (v : Place L)

def oneFactor : fieldAt v →* FiniteAdeleRing (𝓞 L) L where
  toFun x := ⟨Pi.mulSingle (f:=fun i : HeightOneSpectrum (𝓞 L) ↦ i.adicCompletion L)
    (spectrum v) x,by
      filter_upwards [eventually_cofinite_ne (spectrum v)] with w hw
      rw [Pi.mulSingle_eq_of_ne hw]
      exact one_mem _⟩
  map_one' := Subtype.ext (Pi.mulSingle_one _)
  map_mul' x y := Subtype.ext (Pi.mulSingle_mul (f:=fun i : HeightOneSpectrum (𝓞 L) ↦ i.adicCompletion L) (spectrum v) x y)

def slot : (panel v).Fˣ →* Ideles L :=
  let e : FractionRing (O v) ≃+* fieldAt v :=
    IsFractionRing.ringEquivOfRingEquiv (FiniteUnits.equiv v)
  Units.map ((oneFactor v).comp e.toMonoidHom)

theorem slot_off (w : Place L) (hw : w ≠ v) (x : (panel v).Fˣ) :
    (slot v x).val (spectrum w) = 1 := by
  have h : spectrum w ≠ spectrum v := fun h ↦ hw (Subtype.ext (congrArg (·.asIdeal) h))
  exact Pi.mulSingle_eq_of_ne (f:=fun i : HeightOneSpectrum (𝓞 L) ↦ i.adicCompletion L) h
    ((IsFractionRing.ringEquivOfRingEquiv (K:=FractionRing (O v)) (L:=fieldAt v)
      (FiniteUnits.equiv v)) x.val)


end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.OneFactorOnUnits
section



/-! # The single factor map agrees with the unit inclusion -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open scoped NumberField Classical
universe u
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 510000

variable {L : Type u} [Field L] [NumberField L] (v : Place L)

theorem slot_here (x : (panel v).Fˣ) :
    (slot v x).val (spectrum v) =
      IsFractionRing.ringEquivOfRingEquiv (K:=FractionRing (O v)) (L:=fieldAt v)
        (FiniteUnits.equiv v) x.val :=
  Pi.mulSingle_eq_same (f:=completion) (spectrum v) _

theorem slot_unit (x : (O v)ˣ) :
    slot v ((panel v).unitEmbed (unitsCopy v x)) = single v (onUnits v x) := by
  apply Units.ext
  apply FiniteAdeleRing.ext L
  intro i
  suffices h : ∀ w : Place L,
      (slot v ((panel v).unitEmbed (unitsCopy v x))).val (spectrum w) =
        (single v (onUnits v x)).val (spectrum w) from h (FiniteUnits.place i)
  intro w
  by_cases hw : w = v
  · subst w
    rw [slot_here]
    refine Eq.trans ?_ (component_single v (onUnits v x)).symm
    exact IsFractionRing.ringEquivOfRingEquiv_algebraMap (K:=FractionRing (O v))
      (L:=fieldAt v) (FiniteUnits.equiv v) x.val
  rw [slot_off v w hw]
  exact (congrArg Units.val (component_off hw (onUnits v x))).symm


end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.ArtinCompatibility
section




/-! # Compatibility of global reciprocity on a single Weil group -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open scoped NumberField Classical
universe u
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 510000

variable {L : Type u} [Field L] [NumberField L] (v : Place L)

variable {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

structure ArtinCompatibility (W : LocalWeil.Reciprocity R) (L : Type u) [Field L] [NumberField L]
    extends GlobalSymbol L (GK L) where
  local_map : ∀ (z : Frobenius L) (x : LocalWeil.group z),
    ρ (slot z.v ((W.atFrob z).toUnits x)) = NormSymbol.projection _ x.val

namespace ArtinCompatibility
variable (A : ArtinCompatibility W L) {v}

theorem inertia_eq {w : RootIdeal L} (h : Above w v) (x : inertia w) :
    A.ρ (single v (onUnits v ((R.units L v w h).δ x))) = NormSymbol.projection _ x.val := by
  obtain ⟨φ,hφ⟩ := IntegralLevels.frobenius v w h
  let z : Frobenius L := ⟨v,w,φ,hφ⟩
  have e := A.local_map z (LocalWeil.incl z x)
  rw [(W.atFrob z).restriction,slot_unit] at e
  exact e

theorem geometric (z : Frobenius L) :
    ∃ g, InertiaAt z.w g ∧
      A.ρ (slot z.v (panel z.v).uniformizer) = NormSymbol.projection _ (g * z.φ⁻¹) := by
  let D := W.atFrob z
  let t := D.toUnits (LocalWeil.frob z)
  obtain ⟨y,hy⟩ := LocalWeil.unit_of_zero (panelVal z.v) ((panel z.v).uniformizer * t) (by
    rw [(panelVal z.v).mul,(panelVal z.v).uniformizer,show (panelVal z.v).order t = -1 from
      D.valuation,add_neg_cancel])
  obtain ⟨x,hx⟩ := ((unitsCopy z.v).surjective.comp (R.atFrob z).quotient.surjective) y
  change unitsCopy z.v ((R.atFrob z).δ x) = y at hx
  refine ⟨x.val,x.property,?_⟩
  have hu : D.toUnits (LocalWeil.incl z x * (LocalWeil.frob z)⁻¹) = (panel z.v).uniformizer := by
    rw [map_mul,D.restriction,map_inv,hx,hy]
    exact mul_inv_cancel_right _ _
  rw [← hu]
  exact A.local_map z _

end ArtinCompatibility

end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.OneGlobalReciprocity
section


/-! # Deriving the two inertia laws and the Frobenius convention -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction
open Matrix Module IsLocalRing Reduction Primes Topology Filter NumberField
open TameGeometry PlaceRing Completions FiniteUnits OrdinaryGrading IsDedekindDomain
open scoped NumberField Classical
universe u
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 510000

variable {L : Type u} [Field L] [NumberField L] (v : Place L)

variable {R : ReciprocitySystem.{u}} {W : LocalWeil.Reciprocity R}

def ArtinCompatibility.field (A : ArtinCompatibility W L) : FieldSymbol L where
  toGlobalSymbol := A.toGlobalSymbol
  uniform v := slot v (panel v).uniformizer
  off v w hw := slot_off v w hw _
  geometric := A.geometric
  units v w h u := by
    obtain ⟨x,rfl⟩ := ((onUnits v).surjective.comp (R.units L v w h).quotient.surjective) u
    exact ⟨x.val,x.property,A.inertia_eq h x⟩
  inertia v w h g hg := ⟨_,A.inertia_eq h ⟨g,hg⟩⟩

structure GlobalReciprocity (W : LocalWeil.Reciprocity R) where
  symbol : ∀ (L : Type u) [Field L] [NumberField L], Nonreal L → ArtinCompatibility W L

def GlobalReciprocity.fields (G : GlobalReciprocity W) : FieldSymbols.{u} :=
  fun L _ _ hn ↦ (G.symbol L hn).field

theorem GlobalReciprocity.compatible (G : GlobalReciprocity W) : Compatible G.fields R :=
  fun {_} _ _ hn _ _ h x ↦ (G.symbol _ hn).inertia_eq h x


end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.ConjugationAboveCM
section




/-! # The action of an arbitrary lift of the CM involution on the absolute group -/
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

namespace ConjugateArtin

variable {s : AlgebraicClosure L ≃+* AlgebraicClosure L}
  (hs : ∀ a, s (algebraMap L _ a) = algebraMap L _ (J a))

def onGroup (hs : ∀ a, s (algebraMap L _ a) = algebraMap L _ (J a)) :
    GK L →* GK L where
  toFun g := show AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L from
    { (s.trans (actOn g).toRingEquiv).trans s.symm with
      commutes' a := by
        change s.symm (actOn g (s (algebraMap L _ a))) = _
        rw [hs,AlgEquiv.commutes,← hs,RingEquiv.symm_apply_apply] }
  map_one' := by
    apply AlgEquiv.ext
    exact s.symm_apply_apply
  map_mul' g h := by
    apply AlgEquiv.ext
    intro x
    change s.symm (actOn g (actOn h (s x))) = s.symm (actOn g (s (s.symm (actOn h (s x)))))
    rw [RingEquiv.apply_symm_apply]

theorem commutes (g : GK L) (x : AlgebraicClosure L) :
    s (actOn (onGroup hs g) x) = actOn g (s x) := s.apply_symm_apply _

theorem continuous_group : Continuous (onGroup hs) := krull_continuous _ s (commutes hs)

include hs in
theorem inverse_base (hr : ActsAsConjugation J) (x : L) :
    s.symm (algebraMap L _ x) = algebraMap L _ (J x) := by
  apply s.injective
  rw [hs,RingEquiv.apply_symm_apply]
  let i := (IsAlgClosed.lift : L →ₐ[ℚ] ℂ).toRingHom
  have h : J (J x) = x := i.injective (by
    rw [hr,hr]
    exact star_star _)
  rw [h]

include hs in
theorem frobenius (hr : ActsAsConjugation J) (z : Frobenius L) :
    IsFrobenius (liftMove s.symm z.w) (moved J.toRingEquiv z.v) (onGroup hs z.φ) := by
  apply move_frob J.toRingEquiv s.symm (inverse_base hs hr) _ z
  intro g y
  change s.symm (actOn g (s (s.symm y))) = _
  rw [RingEquiv.apply_symm_apply]

end ConjugateArtin
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.ConjugateIntegralRings
section



/-! # Isomorphisms of the completed local rings at conjugate primes -/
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

namespace ConjugateArtin
def Over (J : L ≃ₐ[ℚ] L) (v w : Place L) : Prop :=
  ∀ x : 𝓞 L, x ∈ v.val ↔ RingOfIntegers.mapRingHom J x ∈ w.val

theorem over_moved (J : L ≃ₐ[ℚ] L) (v : Place L) :
    Over J v (moved J.toRingEquiv v) := by
  intro x
  change x ∈ v.val ↔ (onIntegers J.toRingEquiv).symm (onIntegers J.toRingEquiv x) ∈ v.val
  rw [RingEquiv.symm_apply_apply]

namespace Over
variable (h : Over J v w)
include h

theorem symm : Over J.symm w v := by
  intro x
  rw [h]
  have e : RingOfIntegers.mapRingHom J (RingOfIntegers.mapRingHom J.symm x) = x :=
    Subtype.ext (J.apply_symm_apply _)
  rw [e]

theorem bounded : v.val ≤ w.val.comap (RingOfIntegers.mapRingHom J) :=
  fun x hx ↦ (h x).mp hx

def arrow (h : Over J v w) : O v →+* O w := PlaceRing.transport h.bounded

theorem continuous : Continuous h.arrow := transport_continuous h.bounded

theorem round_trip {k : Over J.symm w v} :
    k.arrow.comp h.arrow = RingHom.id (O v) := by
  have he : k.arrow ∘ h.arrow = id := by
    apply (PlaceRing.dense v.val).equalizer (k.continuous.comp h.continuous) continuous_id
    funext x
    exact congrArg (PlaceRing.incl v.val)
      (show RingOfIntegers.mapRingHom J.symm (RingOfIntegers.mapRingHom J x) = x
        from Subtype.ext (J.symm_apply_apply _))
  exact RingHom.ext (fun x ↦ congrFun he x)

def ring (h : Over J v w) : O v ≃+* O w :=
  RingEquiv.ofRingHom h.arrow h.symm.arrow (h.symm.round_trip (k:=h)) (h.round_trip (k:=h.symm))

theorem maps_prime :
    ∃ a : (O w)ˣ, π w * a.val = h.ring (π v) :=
  IsDiscreteValuationRing.associated_of_irreducible _ (π_irreducible w)
    (Irreducible.map h.ring (π_irreducible v))

end Over

end ConjugateArtin
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.ActionOnConjugateIntegers
section



/-! # Effect of CM conjugation on the integral local coordinates -/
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

namespace ConjugateArtin

variable {t : Ideles L} (hd : SplitPlace.LocalAction D)
  {x : O v} (h : Over J v w)

include hd h in
theorem on_integral (ht : (component v t).val = (FiniteUnits.equiv v x).val) :
    (component w (D.action t)).val = (FiniteUnits.equiv w (h.ring x)).val := by
  obtain ⟨b,hb,he⟩ := hd w v h
  rw [← he t,ht]
  have eq : (fun u : O v ↦ b (FiniteUnits.equiv v u).val) =
      (fun u : O v ↦ (FiniteUnits.equiv w (h.ring u)).val) := by
    apply (PlaceRing.dense v.val).equalizer (hb.comp
      (continuous_subtype_val.comp (equiv_continuous v)))
      (continuous_subtype_val.comp ((equiv_continuous w).comp h.continuous))
    funext a
    change b (FiniteUnits.equiv v (PlaceRing.incl v.val a)).val =
      (FiniteUnits.equiv w (PlaceRing.incl w.val (RingOfIntegers.mapRingHom J a))).val
    rw [equiv_incl,equiv_incl]
    change b (intoField v a.val) = intoField w (J a.val)
    by_cases ha : a.val = 0
    · simp [ha]
    have hf := he (diagonal L (Units.mk0 a.val ha))
    rw [D.equiv,component_diagonal,component_diagonal] at hf
    exact hf
  exact congrFun eq x

include hd h in
theorem on_trivial (ht : (component v t).val = 1) : (component w (D.action t)).val = 1 := by
  obtain ⟨b,_,he⟩ := hd w v h
  rw [← he t,ht,map_one]

theorem has_source (J : L ≃ₐ[ℚ] L) (w : Place L) : ∃ v, Over J v w :=
  ⟨_,(over_moved J.symm w).symm⟩

include h in
theorem Over.unique {w' : Place L} (k : Over J v w') : w' = w := by
  apply Subtype.ext
  ext a
  exact (k.symm a).trans (h.symm a).symm

end ConjugateArtin
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.ConjugateUniformizer
section



/-! # Transport of an idele supported on one uniformizer -/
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

namespace ConjugateArtin
theorem here (B : ArtinCompatibility W L) (v : Place L) :
    (component v (B.field.uniform v)).val = (FiniteUnits.equiv v (π v)).val := by
  refine (slot_here v (panel v).uniformizer).trans ?_
  exact IsFractionRing.ringEquivOfRingEquiv_algebraMap (K:=FractionRing (O v))
    (L:=fieldAt v) (FiniteUnits.equiv v) (π v)

theorem components {u t : Ideles L}
    (h : ∀ v : Place L, (component v u).val = (component v t).val) : u = t := by
  apply Units.ext
  apply FiniteAdeleRing.ext L
  intro i
  exact h (FiniteUnits.place i)

theorem move_prime (hd : SplitPlace.LocalAction D) (B : ArtinCompatibility W L)
    (h : Over J v w) : ∃ a : (integers w)ˣ,
      D.action (B.field.uniform v) = B.field.uniform w * single w a := by
  obtain ⟨a,ha⟩ := h.maps_prime
  refine ⟨onUnits w a,components fun u ↦ ?_⟩
  rw [map_mul,Units.val_mul]
  by_cases he : u = w
  · subst u
    rw [on_integral hd h (here B v),← ha,map_mul,here,component_single]
    rfl
  obtain ⟨j,hj⟩ := has_source J u
  have hj' : j ≠ v := by
    rintro rfl
    exact he (h.unique hj)
  rw [on_trivial (t:=B.field.uniform v) hd hj (B.field.off v j hj'),component_off he]
  change (1 : fieldAt u) = (B.field.uniform w).val (spectrum u) * 1
  rw [B.field.off w u he,mul_one]

end ConjugateArtin
end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.ContinuousCMAction
section


/-! # Continuity of the CM action on finite ideles -/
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

namespace ConjugateArtin
namespace Over
variable (h : Over J v w)

def whole (h : Over J v w) : integers v ≃+* integers w :=
  (FiniteUnits.equiv v).symm.trans (h.ring.trans (FiniteUnits.equiv w))

def units (h : Over J v w) : (integers v)ˣ ≃* (integers w)ˣ :=
  Units.mapEquiv h.whole.toMulEquiv

theorem unit_map : Continuous h.units := by
  have hc : Continuous h.whole :=
    (equiv_continuous w).comp (h.continuous.comp (symm_continuous v))
  exact Units.continuous_iff.mpr
    ⟨hc.comp Units.continuous_val,hc.comp Units.continuous_coe_inv⟩

include h in
theorem act (hd : SplitPlace.LocalAction D) (t : ∀ v : Place L, (integers v)ˣ) :
    (component w (D.action (integralUnits L t))).val = (h.units (t v)).val.val :=
  on_integral (x:=(FiniteUnits.equiv v).symm (t v).val) hd h
    (by rw [RingEquiv.apply_symm_apply]; rfl)
end Over

theorem continuous_action (hd : SplitPlace.LocalAction D) : Continuous D.action := by
  choose j hj using has_source J
  let f (t : ∀ v : Place L, (integers v)ˣ) := fun w ↦ (hj w).units (t (j w))
  have hc : Continuous f :=
    continuous_pi fun w ↦ (hj w).unit_map.comp (continuous_apply (j w))
  have he : D.action ∘ integralUnits L = integralUnits L ∘ f :=
    funext fun t ↦ components fun w ↦ (hj w).act hd t
  haveI := top_ideles L
  apply continuous_of_continuousAt_one D.action
  rw [← map_one (integralUnits L),← (integralUnits_open L).continuousAt_iff,he]
  exact ((integralUnits_open L).continuous.comp hc).continuousAt

end ConjugateArtin
end BUFM.PositiveBG.SinglePlace.Induction

end
end
