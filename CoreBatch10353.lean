import CoreBatch10348
import CoreBatch00754
import BUFM.FixedPower
import CoreBatch00327
import CoreBatch00744
import CoreBatch10303
import CoreBatch00308
import CoreBatch00198
import CoreBatch10343
import BUFM.ViewCyclotomy
import CoreBatch10312
import CoreBatch00154
import CoreBatch00285
import Mathlib.NumberTheory.Padics.PadicIntegers


-- Positive.ResidueFieldOfFiniteFactor
section




/-! # The residue field of a completion as the quotient by the original prime -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction.FiniteUnits
open IsLocalRing NumberField IsDedekindDomain HeightOneSpectrum Topology Filter
open scoped NumberField Classical
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 530000

variable {K : Type u} [Field K] [NumberField K] (v : Place K)
open LocalIntegers

open Reduction Specialization

theorem residue_lift (z : ResidueField (integers v)) :
    ∃ y : integers v, residue _ y = z ∧ ∃ t : K, y.val = intoField v t := by
  obtain ⟨x,rfl⟩ := residue_surjective z
  obtain ⟨t,ht⟩ := approximate v x
  have hi : intoField v t ∈ (spectrum v).adicCompletionIntegers K := by
    change W (fieldAt v) (intoField v t) ≤ 1
    rw [← sub_add_cancel (intoField v t) x.val]
    exact ((W (fieldAt v)).map_add _ _).trans (max_le ht.le x.prop)
  let y : integers v := ⟨_,hi⟩
  refine ⟨y,?_,t,rfl⟩
  rw [← sub_eq_zero,← map_sub,residue_eq_zero_iff]
  exact (Valuation.mem_maximalIdeal_iff (fieldAt v) (W (fieldAt v)) (a:=y-x)).mpr ht

theorem residue_ratio (z : ResidueField (integers v)) :
    ∃ a b : 𝓞 K, modPlace v b ≠ 0 ∧ z * modPlace v b = modPlace v a := by
  obtain ⟨y,rfl,t,ht⟩ := residue_lift v z
  have aux (a b : 𝓞 K) (h : t * b.val = a.val) :
      residue _ y * modPlace v b = modPlace v a := by
    change residue _ y * residue _ (intoRing v b) = residue _ (intoRing v a)
    rw [← map_mul]
    apply congrArg
    apply Subtype.ext
    change y.val * (intoRing v b).val = (intoRing v a).val
    rw [ht,compatible,compatible,← map_mul,h]
  rcases ratio_total v t 1 with ⟨a,b,hb,he⟩ | ⟨a,b,hb,he⟩
  · rw [one_mul] at he
    exact ⟨a,b,mt (vanishes v b).mp hb,aux a b he⟩
  rw [one_mul] at he
  have eq := aux b a he.symm
  refine ⟨b,a,fun h ↦ hb ((vanishes v b).mp ?_),eq⟩
  rw [← eq,h,mul_zero]

def residueMap : (𝓞 K ⧸ v.val) →+* ResidueField (integers v) :=
  Ideal.Quotient.lift v.val (modPlace v) fun x ↦ (vanishes v x).mpr

theorem bijective_residue : Function.Bijective (residueMap v) := by
  haveI := res_max v
  letI := Ideal.Quotient.field v.val
  refine ⟨(residueMap v).injective,fun z ↦ ?_⟩
  obtain ⟨a,b,hb,he⟩ := residue_ratio v z
  refine ⟨Ideal.Quotient.mk v.val a / Ideal.Quotient.mk v.val b,?_⟩
  rw [map_div₀]
  exact ((eq_div_iff hb).mpr he).symm

theorem completion_laws (K : Type u) [Field K] [NumberField K] : CompletionLaws K :=
  fun v ↦ ⟨henselian v,⟨(RingEquiv.ofBijective _ (bijective_residue v)).symm⟩⟩

end BUFM.PositiveBG.SinglePlace.Induction.FiniteUnits

end
end


-- Positive.CompactFiniteIdeleUnits
section




/-! # A compact open subgroup of the finite ideles and its single-place subgroups -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction.FiniteUnits
open IsLocalRing NumberField IsDedekindDomain HeightOneSpectrum Topology Filter
open scoped NumberField Classical
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 530000

variable {K : Type u} [Field K] [NumberField K] (v : Place K)
open LocalIntegers

theorem compact_ring : CompactSpace (integers v) := by
  obtain ⟨π,hπ⟩ := (spectrum v).valuation_exists_uniformizer K
  have hp : W (fieldAt v) (intoField v π) = radius := (global_value v π).trans hπ
  let x : D (fieldAt v) := ⟨intoField v π,hp.le.trans radius_lt.le⟩
  haveI := Reduction.res_finite v
  haveI : Finite (ResidueField (D (fieldAt v))) :=
    Finite.of_surjective (residueMap v) (bijective_residue v).2
  exact LocalIntegers.compact (π:=x) hp

theorem compact_units : CompactSpace (integers v)ˣ := by
  haveI := compact_ring v
  haveI : ContinuousMul (integers v) := by
    constructor
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)
  exact PlaceRing.units_compact _

theorem compact_range (K : Type u) [Field K] [NumberField K] :
    IsCompact (Set.range (integralUnits K)) := by
  haveI (v : Place K) := compact_units v
  exact isCompact_range (integralUnits_open K).continuous

theorem away_from_finite (K : Type u) [Field K] [NumberField K]
    (U : Set (Ideles K)) (ho : IsOpen U) (hu : 1 ∈ U) :
    ∃ B : Set ℕ, B.Finite ∧ ∀ v : Place K, Primes.below v ∉ B →
      ((single v).range : Set (Ideles K)) ⊆ U := by
  have hm : (integralUnits K) ⁻¹' U ∈ 𝓝 1 :=
    (integralUnits_open K).continuous.tendsto 1 (ho.mem_nhds (by rwa [map_one]))
  rw [nhds_pi,Filter.mem_pi'] at hm
  obtain ⟨s,t,ht,hs⟩ := hm
  refine ⟨Primes.below '' (s : Set (Place K)),s.finite_toSet.image _,?_⟩
  intro v hv u h
  obtain ⟨x,rfl⟩ := h
  apply hs (show Pi.mulSingle v x ∈ (s : Set (Place K)).pi t from ?_)
  intro w hw
  have hne : w ≠ v := fun he ↦ hv ⟨w,hw,congrArg Primes.below he⟩
  rw [Pi.mulSingle_eq_of_ne hne]
  exact mem_of_mem_nhds (ht w)

end BUFM.PositiveBG.SinglePlace.Induction.FiniteUnits

end
end


-- Positive.OpenGlobalReciprocity
section




/-! # Openness of reciprocity from a compact set of idele representatives -/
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

namespace GlobalSymbol

variable {X Y : Type u} [Group X] [Group Y] [TopologicalSpace X] [TopologicalSpace Y]
    [IsTopologicalGroup X]

theorem open_image (ρ : X →* Y) (h : IsQuotientMap ρ) : IsOpenMap ρ := by
  intro U hu
  rw [← h.isOpen_preimage,isOpen_iff_forall_mem_open]
  rintro x ⟨y,hy,he⟩
  let f (z : X) := y * (x⁻¹ * z)
  have hc : Continuous f := continuous_const.mul (continuous_const.mul continuous_id)
  refine ⟨f ⁻¹' U,fun z hz ↦ ⟨f z,hz,?_⟩,hu.preimage hc,?_⟩
  · unfold f
    rw [map_mul,map_mul,he,map_inv,mul_inv_cancel_left]
  change y * (x⁻¹ * x) ∈ U
  rwa [inv_mul_cancel,mul_one]

omit [IsTopologicalGroup X] in
theorem quotient_of_compact [T2Space Y] (ρ : X →* Y) (hc : Continuous ρ)
    (C : Set X) (hC : IsCompact C) (h : ∀ y, ∃ x ∈ C, ρ x = y) :
    IsQuotientMap ρ := by
  haveI : CompactSpace C := isCompact_iff_compactSpace.mp hC
  apply IsQuotientMap.of_comp (f:=fun x : C ↦ x.val) continuous_subtype_val hc
  refine IsQuotientMap.of_surjective_continuous ?_ (hc.comp continuous_subtype_val)
  intro y
  obtain ⟨x,hx,he⟩ := h y
  exact ⟨⟨x,hx⟩,he⟩

end GlobalSymbol

/-- The global reciprocity theorem for the finite ideles of a totally
imaginary field. Its kernel is the closure of the principal ideles. -/
structure GlobalSymbol (L G : Type u) [Field L] [NumberField L] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] where
  ρ : Ideles L →* TopologicalAbelianization G
  continuous : Continuous ρ
  surj : Function.Surjective ρ
  kernel : ∀ x, ρ x = 1 ↔ x ∈ closure (Set.range (diagonal L))

namespace GlobalSymbol

open scoped Pointwise
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (A : GlobalSymbol L G)

def Integral (D : QuadraticData F J) :=
  ∃ q, D.ray q ≤ (FiniteUnits.integralUnits L).range

theorem opened (hd : Integral D) : IsOpenMap A.ρ := by
  obtain ⟨q,hq⟩ := hd
  obtain ⟨R,hR⟩ := D.rayClasses q
  haveI := top_ideles L
  haveI : IsClosed ((commutator G).topologicalClosure : Set G) := isClosed_closure
  haveI : T2Space (TopologicalAbelianization G) :=
    inferInstanceAs (T2Space (G ⧸ (commutator G).topologicalClosure))
  apply open_image
  apply quotient_of_compact A.ρ A.continuous _
    (R.finite_toSet.isCompact.mul (FiniteUnits.compact_range L))
  intro y
  obtain ⟨x,rfl⟩ := A.surj y
  obtain ⟨r,hr,t,u,hu,rfl⟩ := hR x
  have ht : A.ρ (diagonal L t) = 1 :=
    (A.kernel _).mpr (subset_closure ⟨t,rfl⟩)
  refine ⟨r*u,Set.mul_mem_mul hr (hq hu),?_⟩
  rw [map_mul,map_mul,map_mul,ht,mul_one]

end GlobalSymbol

end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.SupportedIdeleFactors
section



/-! # The underlying open relation and units in one factor -/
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

namespace GlobalSymbol

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (A : GlobalSymbol L G)

def relation (hd : Integral D) : Reciprocity L G where
  art t x := A.ρ t = NormSymbol.projection G x
  onto x := A.surj _
  mul t u x y h k := by rw [map_mul,map_mul,h,k]
  kernel t u x h k := (A.kernel _).mp (by rw [map_div]; exact div_eq_one.mpr (h.trans k.symm))
  opened U h := by
    have hc : Continuous (NormSymbol.projection G) := QuotientGroup.continuous_mk
    exact ((A.opened hd) _ h).preimage hc

variable {K : Type u} [Field K] [NumberField K] [Algebra K L] {V : FieldView K L}
    {H : Subgroup (GK K)} {c : GK K} {v : Place K} {l : RootIdeal K}

/-- The subgroup of ideles supported on the units of the indicated
completion. Arbitrary root ideals are allowed in this definition. -/
def localUnits (V : FieldView K L) (l : RootIdeal K) : Subgroup (Ideles L) :=
  ⨆ y : {u : Place L // Above (V.transfer l) u}, (FiniteUnits.single y.val).range

omit [NumberField K] in
theorem local_formula {y : Place L} (h : Above (V.transfer l) y) :
    localUnits V l = (FiniteUnits.single y).range := by
  refine le_antisymm (iSup_le fun z ↦ ?_) (le_iSup_of_le ⟨y,h⟩ le_rfl)
  have e : z.val = y := by
    apply Subtype.ext
    exact ((FieldView.above_contract_iff z.prop.1).mp z.prop).trans
      ((FieldView.above_contract_iff h.1).mp h).symm
  subst y
  exact le_rfl

theorem below_char (V : FieldView K L) (h : Above l v) {y : Place L}
    (h' : Above (V.transfer l) y) : Primes.below y = Primes.below v := by
  rw [← RationalSet.same K y,V.below_eq h h']

theorem restricted (V : FieldView K L) (U : Set (Ideles L)) (hu : IsOpen U) (ho : 1 ∈ U) :
    ∃ B : Set ℕ, B.Finite ∧ ∀ v : Place K, Primes.below v ∉ B →
      ∀ l, Above l v → (localUnits V l : Set (Ideles L)) ⊆ U := by
  obtain ⟨B,hB,h⟩ := FiniteUnits.away_from_finite L U hu ho
  refine ⟨B,hB,?_⟩
  intro v hv l hl
  obtain ⟨w,hw⟩ := V.transfer_above hl
  rw [local_formula hw]
  exact h w (by rwa [below_char V hl hw])

end GlobalSymbol

end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.StandardLocalCoordinates
section


/-! # Local-unit images and evaluation at a single finite place -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix
universe u v w
set_option maxHeartbeats 1600000

open Primes Reduction
namespace SinglePlace.Induction

open Dwork.Hecke AuxiliaryPrime Completions
open scoped Classical
variable {ℓ : ℕ} [Fact ℓ.Prime] {D C : Type u} [Field D] [NumberField D]
    [Field C] [CharZero C] [Algebra ℤ_[ℓ] C] {P : AdicPlace ℓ C}
    {μ : GK D →* ℤ_[ℓ]ˣ} {b : Place D → ℕ}
set_option synthInstance.maxHeartbeats 350000

namespace ArtinCoordinates
variable {A : ArtinCoordinates D P} {ν : Ideles D →* ℤ_[ℓ]ˣ}
    {a : (D →ₐ[ℚ] C) → ℤ}

open FiniteUnits
open scoped QuadraticData
set_option synthInstance.maxHeartbeats 670000
set_option maxHeartbeats 4000000

structure StandardUnits (A : ArtinCoordinates D P) : Prop where
  unit_eq : ∀ v : Place D, A.unit v = (single v).range
  at_place : ∀ τ : D →ₐ[ℚ] C, ∀ x : Ideles D,
    x.val (spectrum (P.atField τ.toRingHom)) = 1 → A.eval τ x = 1

theorem StandardUnits.local_roots (h : A.StandardUnits)
    (hc : CompletionLaws D) : A.LocalRoots := by
  intro v hv x hx n
  rw [h.unit_eq] at hx
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨y,hy⟩ := root_off hc v hv u n
  exact ⟨single v y,by rw [← map_pow,hy,map_pow]⟩

theorem StandardUnits.unit_group (h : A.StandardUnits) :
    Nonempty A.UnitGroup := by
  have ht : UnitProduct.Presents (integralUnits D) A.unit := by
    rw [funext h.unit_eq]
    exact presents_single D
  obtain ⟨b,hb,ho,hs,hv⟩ := ht.assembled
  refine ⟨(integralUnits D).comp b,(integralUnits_open D).continuous.comp hb,
    (integralUnits_open D).isOpenMap.comp ho,hs,?_⟩
  intro x τ hx
  apply h.at_place
  rw [MonoidHom.comp_apply,integralUnits_eval,hv _ _ hx]
  rfl

end ArtinCoordinates

end SinglePlace.Induction
end BUFM.PositiveBG

end
end


-- Positive.ArtinOnAbsoluteGroup
section





/-! # One finite idele reciprocity map for the field and its subgroups -/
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

open FiniteUnits

/-- The geometric Artin map on a totally imaginary number field.
The unit image is the image of inertia. A uniformizer specifies
a geometric Frobenius modulo this image. -/
structure FieldSymbol (L : Type u) [Field L] [NumberField L]
    extends GlobalSymbol L (GK L) where
  uniform : Place L → Ideles L
  off : ∀ v w : Place L, w ≠ v → (uniform v).val (spectrum w) = 1
  geometric : ∀ z : Frobenius L, ∃ g, InertiaAt z.w g ∧
    ρ (uniform z.v) = NormSymbol.projection (GK L) (g*z.φ⁻¹)
  units : ∀ y : Place L, ∀ l, Above l y → ∀ a, ∃ g, InertiaAt l g ∧
    ρ (single y a) = NormSymbol.projection (GK L) g
  inertia : ∀ y : Place L, ∀ l, Above l y → ∀ g, InertiaAt l g → ∃ a,
    ρ (single y a) = NormSymbol.projection (GK L) g

abbrev FieldSymbols.{a} :=
  ∀ (L : Type a) [Field L] [NumberField L], Nonreal L → FieldSymbol L

def standardIdeles (A : FieldSymbol L) : IdeleCoordinates L :=
  ⟨fun y ↦ (single y).range,A.uniform⟩

variable {K : Type u} [Field K] [NumberField K] [Algebra K L] {V : FieldView K L}
    {H : Subgroup (GK K)} {c : GK K} {v : Place K} {l : RootIdeal K}

namespace FieldSymbol

def onRange (V : FieldView K L) (he : V.emb.range = H) : GK L ≃* H :=
  let f := V.emb.codRestrict H (fun x ↦ by rw [← he]; exact ⟨x,rfl⟩)
  MulEquiv.ofBijective f ⟨fun _ _ h ↦ V.injective (congrArg Subtype.val h),by
    rintro ⟨x,hx⟩
    rw [← he] at hx
    obtain ⟨y,hy⟩ := hx
    exact ⟨y,Subtype.ext hy⟩⟩

variable (he : V.emb.range = H)

omit [NumberField K] [NumberField L] in
theorem inverse (x : H) : V.emb ((onRange V he).symm x) = x.val :=
  congrArg Subtype.val ((onRange V he).apply_symm_apply x)

theorem inverse_continuous : Continuous (onRange V he).symm := by
  apply V.open_embedding.isEmbedding.continuous_iff.mpr
  rw [show V.emb ∘ (onRange V he).symm = Subtype.val from funext (inverse he)]
  exact continuous_subtype_val

variable (A : FieldSymbol L)

def onSubgroup (hd : GlobalSymbol.Integral D) : Reciprocity L H where
  art t x := A.ρ t = NormSymbol.projection _ ((onRange V he).symm x)
  onto x := A.surj _
  mul _ _ _ _ h k := by rw [map_mul,map_mul,map_mul,h,k]
  kernel t u x h k := (A.kernel _).mp (by rw [map_div];exact div_eq_one.mpr (h.trans k.symm))
  opened U h := by
    have hc : Continuous (NormSymbol.projection (GK L)) := QuotientGroup.continuous_mk
    exact ((A.opened hd) _ h).preimage (hc.comp (inverse_continuous he))

end FieldSymbol

end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.QuadraticSymbolTransport
section


/-! # Natural reciprocity on the imaginary quadratic extension -/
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
variable {K : Type u} [Field K] [NumberField K] [Algebra K L] {V : FieldView K L}
    {H : Subgroup (GK K)} {c : GK K} {v : Place K} {l : RootIdeal K}

open FiniteUnits
namespace FieldSymbol

variable (A : FieldSymbol L)

/-- Compatibility under every lift of the CM involution to the algebraic
closure, and the value of the finite idele modulus on a local unit. -/
structure QuadraticLaws (D : QuadraticData F J) (A : FieldSymbol L) : Prop where
  integral : GlobalSymbol.Integral D
  units : ∀ (v : Place L) (a : (integers v)ˣ), D.upstairs (single v a) = 1
  natural : ∀ s : AlgebraicClosure L ≃+* AlgebraicClosure L,
    (∀ a, s (algebraMap L _ a) = algebraMap L _ (J a)) →
    ∀ t g, A.ρ t = NormSymbol.projection _ g →
    ∀ h, (∀ x, actOn g (s x) = s (actOn h x)) →
      A.ρ (D.action t) = NormSymbol.projection _ h

def transport (V : FieldView K L) (c : GK K) : AlgebraicClosure L ≃+* AlgebraicClosure L :=
  (V.e.symm.toRingEquiv.trans (actOn c).toRingEquiv).trans V.e.toRingEquiv

variable (he : V.emb.range = H)
    (hj : ∀ t, V.subfield (J t) = actOn c (V.subfield t))

omit [NumberField K] in
include hj in
theorem transports_base (a : L) : transport V c (algebraMap L _ a) = algebraMap L _ (J a) := by
  change V.e (actOn c (V.subfield a)) = _
  rw [← hj,V.over]

omit [NumberField K] [NumberField L] in
theorem commute {x y : H} (hy : y.val = c⁻¹*x.val*c) (a : AlgebraicClosure L) :
    actOn ((onRange V he).symm x) (transport V c a) =
      transport V c (actOn ((onRange V he).symm y) a) := by
  let s := (onRange V he).symm
  have h : V.emb (s x) * c = c * V.emb (s y) := by
    rw [inverse he,inverse he,hy]
    group
  change actOn (s x) (V.e (actOn c (V.e.symm a))) =
    V.e (actOn c (V.e.symm (actOn (s y) a)))
  have ho : V.e.symm (actOn (s y) a) = actOn (V.emb (s y)) (V.e.symm a) := by
    apply V.e.injective
    rw [V.e.apply_symm_apply,V.compat,V.e.apply_symm_apply]
  rw [ho,← V.compat]
  exact congrArg (fun g : GK K ↦ V.e (actOn g (V.e.symm a))) h

def quadratic (he : V.emb.range = H)
    (hj : ∀ t, V.subfield (J t) = actOn c (V.subfield t))
    (h : QuadraticLaws D A) : CMReciprocity D H c where
  toReciprocity := A.onSubgroup he h.integral
  natural t x hx y hy := h.natural (transport V c) (transports_base hj)
    t ((onRange V he).symm x) hx ((onRange V he).symm y) (commute he hy)
  localUnits := GlobalSymbol.localUnits V
  unitModulus v l hl u hu := by
    obtain ⟨w,hw⟩ := V.transfer_above hl
    rw [GlobalSymbol.local_formula hw] at hu
    obtain ⟨a,rfl⟩ := hu
    exact h.units w a
  inertia v l hl x hx := by
    obtain ⟨w,hw⟩ := V.transfer_above hl
    have hg : InertiaAt (V.transfer l) ((onRange V he).symm x) :=
      V.inert.mp (by rwa [inverse he])
    obtain ⟨a,ha⟩ := A.inertia w _ hw _ hg
    refine ⟨single w a,?_,ha⟩
    rw [GlobalSymbol.local_formula hw]
    exact ⟨a,rfl⟩
  restricted := GlobalSymbol.restricted V

end FieldSymbol

end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.FieldwiseSplit
section



/-! # Geometric cyclotomy on the absolute Galois group -/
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
variable {K : Type u} [Field K] [NumberField K] [Algebra K L] {V : FieldView K L}
    {H : Subgroup (GK K)} {c : GK K} {v : Place K} {l : RootIdeal K}

open FiniteUnits QuadraticData

structure FieldwiseSplit (V : FieldView K L) (D : QuadraticData F J) (A : FieldSymbol L)
    (E : IntermediateField ℚ ℂ) (ℓ : ℕ) [Fact ℓ.Prime] extends SplitCoordinates D E ℓ where
  splits : ∀ v : Place K, Primes.below v = ℓ → ∀ l, Above l v → decomp l ≤ V.emb.range
  cyclotomic : ∀ t x, A.ρ t = NormSymbol.projection (GK L) x →
    incUnits ℓ (epsilon L ℓ x) = rationalUnits ℚ_[ℓ] (D.upstairs t) * ∏ τ, value τ t
  outside : ∀ v : Place L, Primes.below v ≠ ℓ → ∀ u : (integers v)ˣ, ∀ τ, value τ (single v u) = 1
  support : ∀ v : Place K, Primes.below v = ℓ → ∀ l, Above l v →
    ∃ j : AlgebraicClosure K →+* ℂ, ∀ g : GK K, ∀ y : Place L, Above (V.transfer (l.comap (ringAt g))) y →
      ∀ u : (integers y)ˣ, ∀ τ, τ ≠ above_embedding V j g → value τ (single y u) = 1

namespace FieldwiseSplit

open FieldSymbol
variable {E : IntermediateField ℚ ℂ} {ℓ : ℕ} [Fact ℓ.Prime] {A : FieldSymbol L}

def transport (he : V.emb.range = H)
    (hj : ∀ t, V.subfield (J t) = actOn c (V.subfield t))
    (h : QuadraticLaws D A) (P : FieldwiseSplit V D A E ℓ) :
    SplitReciprocity V (A.quadratic he hj h) E ℓ where
  toSplitCoordinates := P.toSplitCoordinates
  splits v hv l hl := he ▸ P.splits v hv l hl
  cyclotomic t x hx := by
    have hs := V.cyclotomic ℓ ((onRange V he).symm x)
    rw [inverse he] at hs
    rw [hs]
    exact P.cyclotomic t _ hx
  outside v hv l hl u hu τ := by
    obtain ⟨w,hw⟩ := V.transfer_above hl
    change u ∈ GlobalSymbol.localUnits V l at hu
    rw [GlobalSymbol.local_formula hw] at hu
    obtain ⟨a,rfl⟩ := hu
    exact P.outside w (by rwa [GlobalSymbol.below_char V hl hw]) a τ
  support v hv l hl := by
    obtain ⟨j,hj'⟩ := P.support v hv l hl
    refine ⟨j,fun g u hu τ hτ ↦ ?_⟩
    obtain ⟨y,hy⟩ := V.transfer_above (moved_above hl g)
    change u ∈ GlobalSymbol.localUnits V (l.comap (ringAt g)) at hu
    rw [GlobalSymbol.local_formula hy] at hu
    obtain ⟨a,rfl⟩ := hu
    exact hj' g y hy a τ hτ

end FieldwiseSplit

end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.FieldwiseLaws
section


/-! # Using one reciprocity map for both rank-one constructions -/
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

def FieldwiseLaws.{a} (G : FieldSymbols.{a}) : Prop :=
  ∀ {K F L : Type a} [Field K] [NumberField K] [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra K L] [Algebra F L] (V : FieldView K L)
    (J : L ≃ₐ[ℚ] L) (h : RealPart F J),
    ∃ (D : QuadraticData F J), FieldSymbol.QuadraticLaws D (G L h.imaginary) ∧
      ∀ (E : IntermediateField ℚ ℂ) (_ : FiniteDimensional ℚ E),
      normalClosure ℚ L ℂ ≤ E →
      ∀ (ℓ : ℕ) (_ : Fact ℓ.Prime), Nonempty (E →ₐ[ℚ] ℚ_[ℓ]) →
        Nonempty (FieldwiseSplit V D (G L h.imaginary) E ℓ)

theorem FieldwiseLaws.laws {G : FieldSymbols.{u}} (I : FieldwiseLaws G) :
    ReciprocityLaws.{u} := by
  intro K F L _ _ _ _ _ _ _ _ V H c J he h hj
  obtain ⟨D,hD,hS⟩ := I V J h
  refine ⟨D,(G L h.imaginary).quadratic he hj hD,?_⟩
  intro E hE hn ℓ hℓ hu
  obtain ⟨P⟩ := hS E hE hn ℓ hℓ hu
  exact ⟨P.transport he hj hD⟩

end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.ComplexPrimeComparison
section




/-! # Simultaneous realization of a prolongation by a complex embedding -/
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
variable {K : Type u} [Field K] [NumberField K] [Algebra K L] {V : FieldView K L}
    {H : Subgroup (GK K)} {c : GK K} {v : Place K} {l : RootIdeal K}

open NumberField
variable {ℓ : ℕ} [Fact ℓ.Prime] {z : Ideal (𝓞 ℂ)}
namespace PrimeComparison

theorem rational {w : RootIdeal ℚ} (hw : w.IsPrime) (hp : (ℓ : 𝓞 (AlgebraicClosure ℚ)) ∈ w) :
    ∃ v : Place ℚ, Above w v ∧ Primes.below v = ℓ := by
  let P := w.comap (algebraMap (𝓞 ℚ) (𝓞 (AlgebraicClosure ℚ)))
  have hm : (ℓ : 𝓞 ℚ) ∈ P := by
    unfold P
    erw [Ideal.mem_comap,map_natCast]
    exact hp
  have hn : P ≠ ⊥ := by
    intro he
    rw [he,Ideal.mem_bot] at hm
    exact Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero hm
  exact ⟨⟨P,hw.comap _,hn⟩,(FieldView.above_contract_iff hw).mpr rfl,
    (not_iff_not.mp below_ne).mpr hm⟩

theorem move {a b : RootIdeal ℚ} (ha : a.IsPrime) (hb : b.IsPrime)
    (ha' : (ℓ : 𝓞 (AlgebraicClosure ℚ)) ∈ a) (hb' : (ℓ : 𝓞 (AlgebraicClosure ℚ)) ∈ b) :
    ∃ g : GK ℚ, ∀ x : 𝓞 (AlgebraicClosure ℚ), applyInt g x ∈ b ↔ x ∈ a := by
  obtain ⟨v,hv,hv'⟩ := rational ha ha'
  obtain ⟨w,hw,hw'⟩ := rational hb hb'
  have he := DescentPrime.below_injective (finrank_self ℚ) (hv'.trans hw'.symm)
  exact IntegralLevels.transitive v a b hv (he.symm ▸ hw)

theorem embed (hl : l.IsPrime) (hp : (ℓ : AInt K) ∈ l)
    (hz : z.IsPrime) (hℓ : (ℓ : 𝓞 ℂ) ∈ z) :
    ∃ j : AlgebraicClosure K →+* ℂ,
      ∀ x : AInt K, RingOfIntegers.mapRingHom j x ∈ z ↔ x ∈ l := by
  let e := IsAlgClosure.equiv ℚ (AlgebraicClosure ℚ) (AlgebraicClosure K)
  let f : AlgebraicClosure ℚ →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let a := l.comap (RingOfIntegers.mapRingHom e)
  let b := z.comap (RingOfIntegers.mapRingHom f)
  have ha : (ℓ : 𝓞 (AlgebraicClosure ℚ)) ∈ a := by
    unfold a
    erw [Ideal.mem_comap,map_natCast]
    exact hp
  have hb : (ℓ : 𝓞 (AlgebraicClosure ℚ)) ∈ b := by
    unfold b
    erw [Ideal.mem_comap,map_natCast]
    exact hℓ
  obtain ⟨g,hg⟩ := move (hl.comap _) (hz.comap _) ha hb
  refine ⟨f.toRingHom.comp ((actOn g).toRingEquiv.toRingHom.comp e.symm.toRingEquiv.toRingHom),?_⟩
  intro x
  have hh := hg (RingOfIntegers.mapRingHom e.symm x)
  have he : RingOfIntegers.mapRingHom e (RingOfIntegers.mapRingHom e.symm x) = x :=
    Subtype.ext (e.apply_symm_apply x.val)
  exact hh.trans (iff_of_eq (congrArg (fun y : 𝓞 (AlgebraicClosure K) ↦ y ∈ l) he))

end PrimeComparison

end BUFM.PositiveBG.SinglePlace.Induction

end
end


-- Positive.RationalCompletionPlace
section




/-! # The place defined by a rational adic embedding -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction.SplitPlace
open Module IsLocalRing Primes Reduction NumberField IntermediateField Specialization
open scoped Classical
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 520000

variable {L : Type u} [Field L] [CharZero L] {ℓ : ℕ} [Fact ℓ.Prime]
    (f : L →+* ℚ_[ℓ])

omit [CharZero L] in
theorem integral (x : 𝓞 L) : ‖f x.val‖ ≤ 1 := by
  have h : IsIntegral ℤ_[ℓ] (f x.val) :=
    (IsIntegral.map f.toIntAlgHom x.property).tower_top
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  rw [← hz]
  exact PadicInt.norm_le_one z

def map : 𝓞 L →+* ℤ_[ℓ] where
  toFun x := ⟨f x.val,integral f x⟩
  map_one' := Subtype.ext (map_one f)
  map_zero' := Subtype.ext (map_zero f)
  map_add' x y := Subtype.ext (map_add f x.val y.val)
  map_mul' x y := Subtype.ext (map_mul f x.val y.val)

abbrev prime := (maximalIdeal ℤ_[ℓ]).comap (map f)

theorem over : (ℓ : 𝓞 L) ∈ prime f := by
  rw [prime,Ideal.mem_comap,map_natCast,PadicInt.maximalIdeal_eq_span_p]
  exact Ideal.subset_span (Set.mem_singleton _)

def place : Place L :=
  ⟨prime f,inferInstance,fun he ↦ by
    have hp := over f
    rw [he,Ideal.mem_bot] at hp
    exact Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero hp⟩

theorem below_eq : Primes.below (place f) = ℓ := (not_iff_not.mp below_ne).mpr (over f)

theorem mem (a : 𝓞 L) : a ∈ (place f).val ↔ ‖f a.val‖ < 1 := by
  change map f a ∈ maximalIdeal ℤ_[ℓ] ↔ _
  exact PadicInt.not_isUnit_iff

theorem outside {b : 𝓞 L} (hb : b ∉ (place f).val) : ‖f b.val‖ = 1 :=
  le_antisymm (integral f b) (not_lt.mp (mt (mem f b).mpr hb))

end BUFM.PositiveBG.SinglePlace.Induction.SplitPlace

end
end


-- Positive.RationalEmbeddingUnique
section


/-! # Rational adic embeddings are determined by their prime -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction.SplitPlace
open Module IsLocalRing Primes Reduction NumberField IntermediateField Specialization
open scoped Classical
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 520000

variable {L : Type u} [Field L] [NumberField L] {ℓ : ℕ} [Fact ℓ.Prime]
    (f : L →+* ℚ_[ℓ])

variable {g : L →+* ℚ_[ℓ]}

theorem bound {a b : 𝓞 L} {x y : L} (hb : b ∉ (place f).val)
    (he : x * b.val = y * a.val) : ‖f x‖ ≤ ‖f y‖ := by
  have hu := congrArg (fun t ↦ ‖f t‖) he
  simp only [map_mul,norm_mul,outside f hb,mul_one] at hu
  rw [hu]
  exact mul_le_of_le_one_right (norm_nonneg _) (integral f a)

variable {f}

theorem compare (h : place f = place g) {x y : L} (hx : ‖f x‖ < ‖f y‖) :
    ‖g x‖ ≤ ‖g y‖ := by
  rcases ratio_total (place f) x y with ⟨a,b,hb,he⟩ | ⟨a,b,hb,he⟩
  · rw [h] at hb
    exact bound g hb he
  exact False.elim (not_le.mpr hx (bound f hb he))

theorem unique (h : place f = place g) : f = g := by
  ext x
  by_contra hn
  have hp := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn))
  obtain ⟨n,hn'⟩ := exists_pow_lt_of_lt_one hp (padicNormE.norm_p_lt_one (p := ℓ))
  have hq : 0 < ‖(ℓ : ℚ_[ℓ])‖ ^ n :=
    pow_pos (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero)) _
  obtain ⟨r,hr⟩ := Padic.rat_dense ℓ (f x) hq
  have he : ‖f (x-r)‖ < ‖f ((ℓ : L)^n)‖ := by
    rwa [map_pow,map_natCast,norm_pow,map_sub,map_ratCast]
  have hg := compare h he
  rw [map_pow,map_natCast,norm_pow,map_sub,map_ratCast] at hg
  have ht := norm_sub_le (f x-r) (g x-r)
  rw [sub_sub_sub_cancel_right] at ht
  exact (not_lt.mpr ht) ((add_lt_add (hr.trans hn') (hg.trans_lt hn')).trans_eq (add_halves _))

theorem injective :
    Function.Injective (place (L := L) (ℓ := ℓ)) := fun _ _ h ↦ unique h

end BUFM.PositiveBG.SinglePlace.Induction.SplitPlace

end
end


-- Positive.SplitEmbeddingPrimes
section


/-! # Splitting on the full set of embeddings of a number field -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction.SplitPlace
open Module IsLocalRing Primes Reduction NumberField IntermediateField Specialization
open scoped Classical
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 520000

variable {L : Type u} [Field L] [NumberField L] {ℓ : ℕ} [Fact ℓ.Prime]
    {E : IntermediateField ℚ ℂ} (h : normalClosure ℚ L ℂ ≤ E) (e : E →ₐ[ℚ] ℚ_[ℓ])

def index (τ : L →ₐ[ℚ] ℂ) : Place L := place (e.comp (into_field h τ)).toRingHom

theorem char (τ : L →ₐ[ℚ] ℂ) : Primes.below (index h e τ) = ℓ := below_eq _

theorem distinct : Function.Injective (index h e) := by
  intro τ σ he
  have hf := injective he
  ext x
  have ht : into_field h τ x = into_field h σ x :=
    e.injective (DFunLike.congr_fun hf x)
  exact congrArg Subtype.val ht

theorem extension (e : E →ₐ[ℚ] ℚ_[ℓ]) :
    ∃ z : Ideal (𝓞 ℂ), z.IsPrime ∧ (ℓ : 𝓞 ℂ) ∈ z ∧
      z.comap (algebraMap (𝓞 E) (𝓞 ℂ)) = prime e.toRingHom := by
  have hi : Function.Injective (algebraMap (𝓞 E) (𝓞 ℂ)) := by
    intro x y hxy
    have he := congrArg (fun a : 𝓞 ℂ ↦ a.val) hxy
    exact Subtype.ext (Subtype.ext he)
  have hb : Ideal.comap (algebraMap (𝓞 E) (𝓞 ℂ)) ⊥ ≤ prime e.toRingHom := by
    rw [Ideal.comap_bot_of_injective _ hi]
    exact bot_le
  obtain ⟨z,_,hz,he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral _ _ hb
  refine ⟨z,hz,?_,he⟩
  have hm := over e.toRingHom
  rw [← he,Ideal.mem_comap,map_natCast] at hm
  exact hm

theorem contraction {z : Ideal (𝓞 ℂ)}
    (hz : z.comap (algebraMap (𝓞 E) (𝓞 ℂ)) = prime e.toRingHom)
    (τ : L →ₐ[ℚ] ℂ) (x : 𝓞 L) :
    RingOfIntegers.mapRingHom τ x ∈ z ↔ x ∈ (index h e τ).val := by
  let t := RingOfIntegers.mapRingHom (into_field h τ) x
  change t ∈ z.comap (algebraMap (𝓞 E) (𝓞 ℂ)) ↔ _
  rw [hz]
  rfl

end BUFM.PositiveBG.SinglePlace.Induction.SplitPlace

end
end


-- Positive.IdelicLocalEmbeddings
section



/-! # The Artin coordinates from embeddings of the individual completions -/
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
open FiniteUnits
variable {ℓ : ℕ} [Fact ℓ.Prime] {C : Type u} [Field C] [CharZero C]
    [Algebra ℤ_[ℓ] C] {P : AdicPlace ℓ C}

namespace FiniteUnits

def component (v : Place L) : Ideles L →* (fieldAt v)ˣ :=
  Units.map (RestrictedProduct.evalMonoidHom (fun i : IsDedekindDomain.HeightOneSpectrum
    (NumberField.RingOfIntegers L) ↦ i.adicCompletion L)
    (B := fun i ↦ i.adicCompletionIntegers L) (spectrum v))

theorem component_read (v : Place L) (x : Ideles L) :
    (component v x).val = x.val (spectrum v) := rfl

theorem component_diagonal (v : Place L) (x : Lˣ) :
    (component v (diagonal L x)).val = intoField v x.val := rfl

theorem component_off {v w : Place L} (h : w ≠ v) (x : (integers v)ˣ) :
    component w (single v x) = 1 := by
  apply Units.ext
  change (integralUnits L (Pi.mulSingle v x)).val (spectrum w) = 1
  rw [integralUnits_eval,Pi.mulSingle_eq_of_ne h]
  rfl

end FiniteUnits

/-- The embeddings at the coefficient prime are extensions of the
given global embeddings to the indicated completions. -/
structure LocalEmbeddings (L : Type u) [Field L] [NumberField L] (P : AdicPlace ℓ C) where
  map : ∀ τ : L →ₐ[ℚ] C, fieldAt (P.atField τ.toRingHom) →+* C
  extend : ∀ τ x, map τ (intoField _ x) = τ x

namespace LocalEmbeddings

variable (B : LocalEmbeddings L P)

def eval (τ : L →ₐ[ℚ] C) : Ideles L →* Cˣ :=
  (Units.map (B.map τ).toMonoidHom).comp (component _)

theorem on_principal (τ : L →ₐ[ℚ] C) (x : Lˣ) :
    B.eval τ (diagonal L x) = Units.map τ.toRingHom.toMonoidHom x := by
  apply Units.ext
  exact B.extend τ x.val

theorem supported (τ : L →ₐ[ℚ] C) (x : Ideles L)
    (h : x.val (spectrum (P.atField τ.toRingHom)) = 1) : B.eval τ x = 1 := by
  apply Units.ext
  change B.map τ (x.val _) = 1
  rw [h,map_one]

variable (A : FieldSymbol L)

/-- Norm compatibility for the restriction of the geometric Artin map
to the units at the coefficient prime. -/
def LocalNorm : Prop :=
  ∀ v : Place L, (ℓ : OK L) ∈ v.val → ∀ u : (integers v)ˣ, ∀ g : GK L,
    A.ρ (single v u) = NormSymbol.projection _ g →
    ∏ τ, B.eval τ (single v u) =
      Units.map (algebraMap ℤ_[ℓ] C).toMonoidHom (epsilon L ℓ g)

def coordinates (hn : B.LocalNorm A) : ArtinCoordinates L P where
  toIdeleCoordinates := standardIdeles A
  art t g := A.ρ t = NormSymbol.projection _ g
  principal x := by
    rw [map_one]
    exact (A.kernel _).mpr (subset_closure ⟨x,rfl⟩)
  geometric := A.geometric
  inertia v u h := by
    obtain ⟨a,rfl⟩ := h
    obtain ⟨w,hw⟩ := prime_above v
    exact ⟨w,hw,A.units v w hw a⟩
  eval := B.eval
  global := B.on_principal
  atUnit v u h τ hτ := by
    obtain ⟨a,rfl⟩ := h
    rw [eval,MonoidHom.comp_apply,component_off hτ,map_one]
  away v h τ := B.supported τ _ (A.off v _ fun e ↦ h (e ▸ P.over_l τ.toRingHom))
  norm v hv u h g hg := by
    obtain ⟨a,rfl⟩ := h
    exact hn v hv a g hg

theorem standards (hn : B.LocalNorm A) :
    (B.coordinates A hn).Reciprocity ∧ (B.coordinates A hn).StandardUnits :=
  ⟨⟨A.ρ,A.continuous,fun _ _ ↦ Iff.rfl⟩,fun _ ↦ rfl,B.supported⟩

end LocalEmbeddings

end BUFM.PositiveBG.SinglePlace.Induction

end
end
