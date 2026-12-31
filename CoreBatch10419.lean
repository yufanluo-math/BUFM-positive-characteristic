import CoreBatch10412
import CoreBatch10395
import CoreBatch10358
import CoreBatch10362
import CoreBatch00738
import CoreBatch10406
import CoreBatch10383
import CoreBatch10402
import CoreBatch10399
import CoreBatch10393
import CoreBatch10413
import CoreBatch10397


-- Positive.NarrowClassesAreCompact
section



/-! # Compact representatives modulo the totally positive principal ideles -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction.GlobalArtin.RationalModulus
open IsLocalRing Reduction Primes Topology Filter NumberField PlaceRing
open FiniteUnits IdeleOrder ConjugateArtin IsDedekindDomain Dwork.Hecke
open scoped NumberField Classical QuadraticData
universe u
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 350000
variable {K : Type u} [Field K] [NumberField K] {v w : Place K}

open scoped Pointwise

def positiveUnits (K : Type u) [Field K] : Subgroup Kˣ where
  carrier := {x | ∀ τ : K →+* ℝ, 0 < τ x.val}
  one_mem' := fun τ ↦ by rw [Units.val_one,map_one]; exact one_pos
  mul_mem' {x y} hx hy τ := by
    rw [Units.val_mul,map_mul]
    exact mul_pos (hx τ) (hy τ)
  inv_mem' {x} hx τ := by
    rw [Units.val_inv_eq_inv_val,map_inv₀]
    exact inv_pos.mpr (hx τ)

def narrowSub (K : Type u) [Field K] [NumberField K] :=
  (positiveUnits K).map (diagonal K)

theorem narrow_set (K : Type u) [Field K] [NumberField K] :
    (narrowSub K : Set (Ideles K)) = narrow K := rfl

theorem sign_classes (K : Type u) [Field K] [NumberField K] :
    ∃ R : Set (Ideles K), R.Finite ∧ ∀ x : Kˣ, ∃ a ∈ R, ∃ y ∈ narrow K, diagonal K x = a*y := by
  let s (x : Kˣ) := {τ : K →+* ℝ | 0 < τ x.val}
  let S := Set.range s
  choose b hb using fun i : S ↦ i.property
  refine ⟨Set.range ((diagonal K) ∘ b),Set.finite_range _,fun x ↦ ?_⟩
  let i : S := ⟨s x,x,rfl⟩
  have he (τ : K →+* ℝ) : 0 < τ (b i).val ↔ 0 < τ x.val :=
    Set.ext_iff.mp (hb i) τ
  refine ⟨_,Set.mem_range_self i,diagonal K (x / b i),⟨x / b i,?_,rfl⟩,?_⟩
  · intro τ
    rw [Units.val_div_eq_div_val,map_div₀]
    by_cases h : 0 < τ x.val
    · exact div_pos h ((he τ).mpr h)
    exact div_pos_of_neg_of_neg
      (lt_of_le_of_ne (not_lt.mp h) ((map_ne_zero τ).mpr x.ne_zero))
      (lt_of_le_of_ne (not_lt.mp (mt (he τ).mp h)) (((map_ne_zero τ).mpr) (b i).ne_zero))
  rw [map_div,Function.comp_apply,mul_comm,div_mul_cancel]

theorem compact_narrow (K : Type u) [Field K] [NumberField K] :
    ∃ C : Set (Ideles K), IsCompact C ∧ ∀ t : Ideles K,
      ∃ r ∈ C, ∃ y ∈ narrow K, t = r*y := by
  haveI := top_ideles K
  obtain ⟨C,hC,h⟩ := compact_principal K
  obtain ⟨R,hR,g⟩ := sign_classes K
  refine ⟨C * R,hC.mul hR.isCompact,fun t ↦ ?_⟩
  obtain ⟨r,hr,x,e⟩ := h t
  obtain ⟨a,ha,y,hy,e'⟩ := g x
  exact ⟨_,Set.mul_mem_mul hr ha,_,hy,by rw [e,e',mul_assoc]⟩

end BUFM.PositiveBG.SinglePlace.Induction.GlobalArtin.RationalModulus

end
end


-- Positive.NarrowCharactersSeparate
section



/-! # Separation by finite characters trivial on the totally positive principal ideles -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Induction.GlobalArtin.RationalModulus
open IsLocalRing Reduction Primes Topology Filter NumberField PlaceRing
open FiniteUnits IdeleOrder ConjugateArtin IsDedekindDomain Dwork.Hecke
open scoped NumberField Classical QuadraticData
universe u
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 350000
variable {K : Type u} [Field K] [NumberField K] {v w : Place K}

open CMNorm

theorem compact_image {H : Type u} [Group H] [TopologicalSpace H] (f : Ideles K →* H)
    (hf : Continuous f) (hp : ∀ t ∈ narrow K, f t = 1) :
    IsCompact (Set.range f) := by
  obtain ⟨C,hC,h⟩ := compact_narrow K
  have e : Set.range f = f '' C := by
    refine Set.Subset.antisymm ?_ (Set.image_subset_range _ _)
    rintro _ ⟨t,rfl⟩
    obtain ⟨r,hr,y,hy,rfl⟩ := h t
    exact ⟨r,hr,by rw [map_mul,hp _ hy,mul_one]⟩
  exact e.symm ▸ hC.image hf

theorem detect_narrow (x : Ideles K)
    (h : ∀ {H : Type u} [CommGroup H] [Finite H] (f : Ideles K →* H),
      IsLocallyConstant f → (∀ t ∈ narrow K, f t = 1) → f x = 1) :
    x ∈ closure (narrow K) := by
  haveI := top_ideles K
  apply mem_closure_iff.mpr
  intro s hs hx
  obtain ⟨q,_,hU⟩ := small (hs.preimage ((continuous_mul_left x).comp continuous_inv))
    (by change x * (1 : Ideles K)⁻¹ ∈ s; rwa [inv_one,mul_one])
  let U := narrowSub K ⊔ rayBase K q
  have ho : IsOpen (U : Set (Ideles K)) :=
    Subgroup.isOpen_mono le_sup_right (rayBase_open K q)
  let f := QuotientGroup.mk' U
  have hp (t) (ht : t ∈ narrow K) : f t = 1 :=
    (QuotientGroup.eq_one_iff t).mpr
      (show t ∈ U from (le_sup_left : narrowSub K ≤ U) ht)
  have hl : IsLocallyConstant f := by
    apply IsLocallyConstant.iff_isOpen_fiber_apply.mpr
    intro a
    have e : f ⁻¹' {f a} = (fun z ↦ a⁻¹ * z) ⁻¹' (U : Set (Ideles K)) := by
      ext z
      change f z = f a ↔ _
      rw [eq_comm]
      exact QuotientGroup.eq
    rw [e]
    exact ho.preimage (continuous_mul_left _)
  letI : TopologicalSpace (Ideles K ⧸ U) := ⊥
  haveI : DiscreteTopology (Ideles K ⧸ U) := ⟨rfl⟩
  have hf := (compact_image f hl.continuous hp).finite_of_discrete
  rw [(QuotientGroup.mk'_surjective U).range_eq,Set.finite_univ_iff] at hf
  haveI : Finite (Ideles K ⧸ U) := hf
  obtain ⟨y,hy,u,hu,e⟩ := Subgroup.mem_sup.mp ((QuotientGroup.eq_one_iff x).mp (h f hl hp))
  have ht : x * u⁻¹ ∈ s := hU hu
  rw [← e,mul_inv_cancel_right] at ht
  exact ⟨y,ht,hy⟩

end BUFM.PositiveBG.SinglePlace.Induction.GlobalArtin.RationalModulus

end
end


-- Positive.AnOpenConditionOnTheLocalGaloisGroupAtTheChosenProlongation
section


/-! # Elements near the identity detected on a finite rational extension -/
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational
open Primes Reduction IsLocalRing Matrix Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u v
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 480000
variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

open IntermediateField
namespace Position

open Filter Topology

variable {v : PointAt K p} (d : Position v)

theorem finite_neighbourhood {P : decomp v.w → Prop} (h : ∀ᶠ g in 𝓝 (1 : decomp v.w), P g) :
    ∃ T : IntermediateField ℚ_[p] (A p), FiniteDimensional ℚ_[p] T ∧
      ∀ s : G p, (∀ z : T, s z.val = z.val) → ∃ g, P g ∧ d.lift g = s := by
  obtain ⟨B,hB,hr⟩ := (mem_nhds_induced (Subtype.val : decomp v.w → GK K)
    1 {x | P x}).mp h
  obtain ⟨E,hE,hfix⟩ :=
    (krullTopology_mem_nhds_one_iff K (AlgebraicClosure K) B).mp hB
  obtain ⟨b,hb⟩ := hE.1
  let S := (fun x : E ↦ d.globalMap x) '' (b : Set E)
  haveI : Finite S := (b.finite_toSet.image _).to_subtype
  let L := IntermediateField.adjoin ℚ_[p] S
  haveI : FiniteDimensional ℚ_[p] L := IntermediateField.finiteDimensional_adjoin
    (fun x _ ↦ Algebra.IsIntegral.isIntegral x)
  haveI := d.i.finite
  refine ⟨d.i.F ⊔ L,inferInstance,?_⟩
  intro s hs
  obtain ⟨g,rfl⟩ := d.onto s (fun x ↦ hs ⟨x.val,(show d.i.F ≤ d.i.F ⊔ L from le_sup_left) x.property⟩)
  refine ⟨g,hr ?_,rfl⟩
  apply hfix
  apply (IntermediateField.mem_fixingSubgroup_iff E g.val).mpr
  have hx : (actOn g.val).toLinearMap.comp E.val.toLinearMap = E.val.toLinearMap := by
    apply LinearMap.ext_on hb
    intro a ha
    apply d.globalMap.injective
    change d.globalMap (actOn g.val a) = d.globalMap a
    rw [← d.onGlobal]
    exact hs ⟨_,(show L ≤ d.i.F ⊔ L from le_sup_right) (IntermediateField.subset_adjoin ℚ_[p] S ⟨a,ha,rfl⟩)⟩
  exact fun x h ↦ LinearMap.congr_fun hx ⟨x,h⟩

end Position
end BUFM.PositiveBG.Crystalline.Rational

end
end


-- Positive.RationalScalarsInTheLocalAlgebraicClosure
section




/-! # Rational integers in the chosen local algebraic closure -/
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational
open Primes Reduction IsLocalRing Matrix Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u v
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 480000
variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

open IntermediateField
open scoped TensorProduct


/-- A map on the rational integers is forced by its range in the integral closure. -/
theorem unique_integral (f g : ℤ_[p] →+* Inertial.O p) (x : ℤ_[p]) : f x = g x := by
  haveI : Algebra.IsAlgebraic ℤ_[p] (A p) :=
    (IsFractionRing.comap_isAlgebraic_iff (K:=ℚ_[p])).mpr inferInstance
  let P : AdicPlace p (A p) := ⟨maximalIdeal (Inertial.O p),inferInstance,Inertial.p_mem p⟩
  apply sub_eq_zero.mp
  apply OrdinaryGrading.separated P
  intro n
  let t := (PadicInt.toZModPow n x).val
  have hd : (p : ℤ_[p])^n ∣ x - t := by
    rw [← Ideal.mem_span_singleton,← PadicInt.ker_toZModPow,RingHom.mem_ker,
      map_sub,map_natCast,sub_eq_zero]
    exact (ZMod.natCast_zmod_val _).symm
  obtain ⟨a,ha⟩ := hd
  have h (b : ℤ_[p] →+* Inertial.O p) :
      b x - t = (p : Inertial.O p)^n * b a := by
    have e := congrArg b ha
    rwa [map_sub,map_natCast,map_mul,map_pow,map_natCast] at e
  exact ⟨f a - g a,by rw [mul_sub,← h,← h,sub_sub_sub_cancel_right]⟩

namespace Identification
variable {v : PointAt K p} (i : Identification v)

theorem scalar_map (x : ℤ_[p]) :
    i.e (algebraMap (localField v) (Ω v.v)
      (algebraMap (PlaceRing.O v.v) (localField v) (scalar v x))) = base p x := by
  let f := i.integers.toRingHom.comp ((algebraMap (PlaceRing.O v.v) (D v.v)).comp (scalar v))
  have he := congrArg Subtype.val (unique_integral f (algebraMap ℤ_[p] (Inertial.O p)) x)
  change i.e (algebraMap (PlaceRing.O v.v) (Ω v.v) (scalar v x)) =
    algebraMap ℤ_[p] (A p) x at he
  rw [IsScalarTower.algebraMap_apply (PlaceRing.O v.v) (localField v) (Ω v.v),
    IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (A p)] at he
  exact he

end Identification
end BUFM.PositiveBG.Crystalline.Rational

end
end


-- Positive.AFilteredSubspaceIsDetectedByLinearForms
section


/-! # Detecting rational subspaces by the forms vanishing on them -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
namespace Symbols
variable {k : Type v} [Field k] {W Y : Type u} [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y]
    {D : Type u} [Field D] [Algebra k D] {B : Type w} [Field B] [Algebra k B]

variable {K L V R : Type u} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [CommRing R] [Algebra K R] [Algebra k R] [Algebra K D]
    {i : R →ₐ[K] D} {j : R →ₐ[k] D} {l : L →ₐ[K] D}
    {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)} {d : (D ⊗[K] V) ≃ₗ[D] (D ⊗[k] W)}
    {C : Submodule K V} {U : Submodule k W}

variable [Algebra L B] {Λ : ℤ → Set D}

theorem detected {L X : Type u} [Field L] [AddCommGroup X] [Module L X]
    {C : Submodule L X} {x : X}
    (h : ∀ p : X →ₗ[L] L, (∀ y ∈ C, p y = 0) → p x = 0) : x ∈ C := by
  let b := Module.Free.chooseBasis L (X ⧸ C)
  apply (Submodule.Quotient.mk_eq_zero C).mp
  apply b.repr.injective
  rw [map_zero]
  ext i
  have ht := h ((b.coord i).comp C.mkQ) (by
    intro y hy
    rw [LinearMap.comp_apply,Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero C).mpr hy,map_zero])
  exact ht

end Symbols
end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.EvaluationOfALocalLinearFormOverThePeriodField
section


/-! # Extending a local linear form to the period field -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
namespace Symbols
variable {k : Type v} [Field k] {W Y : Type u} [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y]
    {D : Type u} [Field D] [Algebra k D] {B : Type w} [Field B] [Algebra k B]

variable {K L V R : Type u} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [CommRing R] [Algebra K R] [Algebra k R] [Algebra K D]
    {i : R →ₐ[K] D} {j : R →ₐ[k] D} {l : L →ₐ[K] D}
    {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)} {d : (D ⊗[K] V) ≃ₗ[D] (D ⊗[k] W)}
    {C : Submodule K V} {U : Submodule k W}

variable [Algebra L B] {Λ : ℤ → Set D}

def extend (l : L →ₐ[K] D) (p : (L ⊗[K] V) →ₗ[L] L) :
    (D ⊗[K] V) →ₗ[D] D :=
  LinearMap.liftBaseChange D (l.toLinearMap.comp
    ((p.restrictScalars K).comp (TensorProduct.mk K L V 1)))

theorem extend_apply (l : L →ₐ[K] D) (p : (L ⊗[K] V) →ₗ[L] L) (z : L ⊗[K] V) :
    extend l p (push l z) = l (p z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp [push]
  | tmul a v =>
    have h : a ⊗ₜ[K] v = a • ((1:L) ⊗ₜ[K] v) := by
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    rw [h,Canonical.push_smul,push_one,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
      map_mul,extend,LinearMap.liftBaseChange_tmul,one_smul]
    rfl
  | add x y hx hy => unfold push at *; rw [map_add,map_add,map_add,map_add,hx,hy]

end Symbols
end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.TheIdentificationMatrixOnTheSemistableComponent
section



/-! # The identification of the two coefficient spaces is invertible -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent
open Matrix Module TensorProduct
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 500000
variable {k : Type v} {K R V W : Type u} [Field k] [Field K] [CommRing R]
    [Algebra K R] [Algebra k R] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module k W]

variable {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)}
    {C : Submodule K V} {U : Submodule k W}

variable {E ι G H : Type u} [Field E] [Algebra k E]
    [Group G] [Group H]

open ComparisonMaps


namespace CoordinateComparison

variable {C D F : Type u} [CommRing C] [CommRing D] [Field F]
    [Algebra k C] {n : ℕ} (d : Fin n ≃ ι)
    (i : E →ₐ[k] C) (j : R →ₐ[k] C)
    {Z : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] (ι → E))}
    {a : E → V → V}


variable [Algebra K F] [Algebra F D] [Algebra K D] [Algebra R D]
    [IsScalarTower K R D] [IsScalarTower K F D]
    (Z : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] (ι → E)))
    (Y : V →ₗ[K] (Fin n → F))

variable [Algebra E F]
    (p : C →+* D)
    (hc : ∀ x b, operate (AlgHom.id k R) (scalarOp k ι b) (value Z x) = value Z (a b x))
    (hy : ∀ b x, Y (a b x) = algebraMap E F b • Y x)

variable [DecidableEq ι] [Fintype ι]
    (hi : ∀ b, p (i b) = algebraMap F D (algebraMap E F b))
    (hj : ∀ r, p (j r) = algebraMap R D r)

include hc hy hi hj in
theorem identified (hs : Submodule.span F (Set.range Y) = ⊤) :
    ∃ U : GL (Fin n) D, ∀ x,
      algebraMap F D ∘ Y x = U.val *ᵥ (p ∘ project d i j (value Z x)) := by
  have ht := frame_projection d i j Z Y p hc hy hi hj
  obtain ⟨U,hU⟩ := unit_of_spanning hs (U:=frame d Z Y)
    (fun x ↦ ⟨_,(ht x).symm⟩)
  exact ⟨U,by rw [hU];exact ht⟩

end CoordinateComparison
end BUFM.Periods.Weil.RationalDescent

end
end


-- Positive.TheProductRuleOnTheSemistablePeriodComparison
section


/-! # The product rule on the tensor space of a rational representation -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
variable {k : Type v} {R D W Y I : Type u} [Field k] [CommRing R] [CommRing D]
    [Algebra k R] [Algebra k D] [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y] [Fintype I]

variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V] [Algebra K R] [Algebra K D]
    {C : Submodule K V} {U : Submodule k W}
    {φ : R →ₐ[k] R} {j : R →ₐ[k] D} {i : R →ₐ[K] D} {Λ : ℤ → Set D}
    {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)} {d : (D ⊗[K] V) ≃ₗ[D] (D ⊗[k] W)}

variable {T : (R ⊗[K] V) → (R ⊗[K] V)} {P : ℤ → Set (D ⊗[K] V)}


namespace Monodromy
theorem leibniz (δ : R →ₗ[k] R)
    (hδ : ∀ a b, δ (a*b) = δ a * b + a * δ b) (a : R) (x : R ⊗[k] W) :
    diff δ (a • x) = (δ a) • x + a • diff δ x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b y =>
    rw [on_factor,TensorProduct.smul_tmul',smul_eq_mul,on_factor,hδ,add_tmul,
      TensorProduct.smul_tmul',smul_eq_mul,TensorProduct.smul_tmul',smul_eq_mul]
  | add x y hx hy => rw [smul_add,map_add,hx,hy,map_add,smul_add,smul_add,add_add_add_comm]

def transported (δ : R →ₗ[k] R) (e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)) (x : R ⊗[K] V) :=
  e.symm (diff δ (e x))

theorem transported_add (δ : R →ₗ[k] R) (e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W))
    (x y : R ⊗[K] V) : transported δ e (x+y) = transported δ e x + transported δ e y := by
  simp only [transported,map_add]

end Monodromy
end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.MonodromyOnTheSemistableTensorViaTheComparison
section



/-! # The total monodromy is the sum of its two tensor operators -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000
variable {k : Type v} {R D W Y I : Type u} [Field k] [CommRing R] [CommRing D]
    [Algebra k R] [Algebra k D] [AddCommGroup W] [Module k W]
    [AddCommGroup Y] [Module k Y] [Fintype I]

variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V] [Algebra K R] [Algebra K D]
    {C : Submodule K V} {U : Submodule k W}
    {φ : R →ₐ[k] R} {j : R →ₐ[k] D} {i : R →ₐ[K] D} {Λ : ℤ → Set D}
    {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)} {d : (D ⊗[K] V) ≃ₗ[D] (D ⊗[k] W)}

variable {T : (R ⊗[K] V) → (R ⊗[K] V)} {P : ℤ → Set (D ⊗[K] V)}


namespace Monodromy
theorem transported_pure (δ : R →ₗ[k] R)
    (hδ : ∀ a b, δ (a*b) = δ a * b + a * δ b)
    (e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)) (A : V →ₗ[K] V)
    (h : ∀ x, value e (A x) = diff δ (value e x))
    (a : R) (x : V) :
    transported δ e (a ⊗ₜ[K] x) = δ a ⊗ₜ[K] x + a ⊗ₜ[K] A x := by
  have he (b : R) (y : V) : e (b ⊗ₜ[K] y) = b • value e y := by
    rw [value,← map_smul,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
  apply e.injective
  rw [transported,LinearEquiv.apply_symm_apply,map_add,he,he,he,h,leibniz δ hδ]

end Monodromy
end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.TheFilteredSemistableCriterionOnBothOperators
section



/-! # The two operator test with no restriction on the range of the filtration -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000

open BUFM.Periods.Weil.Splitting BUFM.PositiveBG.Crystalline
variable {K L V R D : Type u} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [CommRing R] [Algebra K R] [Field D] [Algebra K D]

variable {k : Type v} [Field k] [Algebra k R] [Algebra k K]


namespace Monodromy
def weak [FiniteDimensional K V] (v : K → ℚ) (ψ : V → V) (A : V →ₗ[K] V)
    (f : ℤ → Submodule L (L ⊗[K] V)) (C : Submodule K V) : Prop :=
  ∃ h : preserved ψ C, preserved A C ∧ hodge f C = newton v ψ C h ∧
    ∀ B ≤ C, ∀ hb : preserved ψ B, preserved A B → hodge f B ≤ newton v ψ B hb

def tests (p : ℕ) (δ : R →ₗ[k] R) (φ : R →ₐ[k] R) (i : R →ₐ[K] D) (l : L →ₐ[K] D)
    (Λ : ℤ → Set D) (σ : K ≃ₐ[k] K) (v : K → ℚ) : Prop :=
  letI := scalarRing i k
  ∀ (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ψ : V → V) (A : V →ₗ[K] V) (f : ℤ → Submodule L (L ⊗[K] V)),
    Function.Injective ψ → (∀ x y, ψ (x+y) = ψ x + ψ y) →
    (∀ a x, ψ (a • x) = σ a • ψ x) →
    (∀ x, A (ψ x) = (p:K) • ψ (A x)) →
    Antitone f → (∃ a, f a = ⊤) → (∃ b, f b = ⊥) →
    ∀ T : (R ⊗[K] V) → (R ⊗[K] V),
      (∀ x y, T (x+y) = T x + T y) →
      (∀ a x, T (a ⊗ₜ[K] x) = φ a ⊗ₜ[K] ψ x) →
      ∀ N : (R ⊗[K] V) → (R ⊗[K] V),
      (∀ x y, N (x+y) = N x + N y) →
      (∀ a x, N (a ⊗ₜ[K] x) = δ a ⊗ₜ[K] x + a ⊗ₜ[K] A x) →
      ∀ C : Submodule K V, weak v ψ A f C ↔
        framed δ φ (overGround i k) i Λ T (periodStep l Λ f) N C

end Monodromy

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.TheMonodromyOnTheInducedSubobject
section



/-! # Monodromy restricts to the tensor space of a stable subspace -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000

open BUFM.Periods.Weil.Splitting BUFM.PositiveBG.Crystalline
variable {K L V R D : Type u} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [CommRing R] [Algebra K R] [Field D] [Algebra K D]

namespace Monodromy
open Induced
variable {f : ℤ → Submodule L (L ⊗[K] V)}
    (C : Submodule K V)

variable {k : Type v} [Field k] [Algebra k R]
    {φ : R →ₐ[k] R} {ψ : V → V}
    {T : (R ⊗[K] V) → (R ⊗[K] V)}

variable {δ : R →ₗ[k] R} {A : V →ₗ[K] V}
    {N : (R ⊗[K] V) → (R ⊗[K] V)}
    (hA : preserved A C) (hN : ∀ x y, N (x+y) = N x + N y)
    (hm : ∀ a x, N (a ⊗ₜ[K] x) = δ a ⊗ₜ[K] x + a ⊗ₜ[K] A x)

def restriction : C →ₗ[K] C where
  toFun x := ⟨A x,hA x x.property⟩
  map_add' x y := Subtype.ext (A.map_add x y)
  map_smul' b x := Subtype.ext (A.map_smul b x)

include hA hN hm in
theorem stable (x : R ⊗[K] C) :
    N (C.subtype.baseChange R x) ∈ C.baseChange R := by
  induction x using TensorProduct.induction_on with
  | zero =>
    have hz : N 0 = 0 := by simpa using hN 0 0
    rw [map_zero,hz]
    exact Submodule.zero_mem _
  | tmul a x =>
    rw [LinearMap.baseChange_tmul,hm]
    exact Submodule.add_mem _ (Submodule.tmul_mem_baseChange_of_mem _ x.property)
      (Submodule.tmul_mem_baseChange_of_mem _ (hA _ x.property))
  | add x y hx hy =>
    rw [map_add,hN]
    exact Submodule.add_mem _ hx hy

def induced (x : R ⊗[K] C) : R ⊗[K] C :=
  (Integral.inclusionIso R C).symm ⟨N (C.subtype.baseChange R x),stable C hA hN hm x⟩

theorem include_action (x : R ⊗[K] C) :
    C.subtype.baseChange R (induced C hA hN hm x) = N (C.subtype.baseChange R x) :=
  Integral.inclusionIso_back C _

end Monodromy

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.TheTwoTermsOfTheInducedMonodromy
section


/-! # The two terms of the induced monodromy on pure tensors -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000

open BUFM.Periods.Weil.Splitting BUFM.PositiveBG.Crystalline
variable {K L V R D : Type u} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [CommRing R] [Algebra K R] [Field D] [Algebra K D]

namespace Monodromy
open Induced
variable {f : ℤ → Submodule L (L ⊗[K] V)}
    (C : Submodule K V)

variable {k : Type v} [Field k] [Algebra k R]
    {φ : R →ₐ[k] R} {ψ : V → V}
    {T : (R ⊗[K] V) → (R ⊗[K] V)}

variable {δ : R →ₗ[k] R} {A : V →ₗ[K] V}
    {N : (R ⊗[K] V) → (R ⊗[K] V)}
    (hA : preserved A C) (hN : ∀ x y, N (x+y) = N x + N y)
    (hm : ∀ a x, N (a ⊗ₜ[K] x) = δ a ⊗ₜ[K] x + a ⊗ₜ[K] A x)

theorem induced_add (x y : R ⊗[K] C) :
    induced C hA hN hm (x+y) = induced C hA hN hm x + induced C hA hN hm y := by
  apply Integral.inject R C
  rw [include_action,map_add,hN,map_add,include_action,include_action]

theorem induced_pure (a : R) (x : C) :
    induced C hA hN hm (a ⊗ₜ[K] x) =
      δ a ⊗ₜ[K] x + a ⊗ₜ[K] restriction C hA x := by
  apply Integral.inject R C
  rw [include_action,LinearMap.baseChange_tmul,hm,map_add,
    LinearMap.baseChange_tmul,LinearMap.baseChange_tmul]
  rfl

end Monodromy

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.TheSolutionDimensionCriterionInPositiveRank
section



/-! # The Colmez and Fontaine dimension criterion in positive rank -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000

open BUFM.Periods.Weil.Splitting BUFM.PositiveBG.Crystalline
variable {K L V R D : Type u} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [CommRing R] [Algebra K R] [Field D] [Algebra K D]

variable {k : Type v} [Field k] [Algebra k R] [Algebra k K]


namespace Monodromy
open Canonical
attribute [local instance] Canonical.restricted Canonical.tower

def solutionDimension (p : ℕ) (δ : R →ₗ[k] R) (φ : R →ₐ[k] R) (i : R →ₐ[K] D) (l : L →ₐ[K] D)
    (Λ : ℤ → Set D) (σ : K ≃ₐ[k] K) (v : K → ℚ) : Prop :=
  ∀ (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V],
    0 < finrank K V → ∀ (ψ : V → V) (A : V →ₗ[K] V) (f : ℤ → Submodule L (L ⊗[K] V)),
    Function.Injective ψ → (∀ x y, ψ (x+y) = ψ x + ψ y) →
    (∀ a x, ψ (a • x) = σ a • ψ x) →
    (∀ x, A (ψ x) = (p:K) • ψ (A x)) →
    Antitone f → (∃ a, f a = ⊤) → (∃ b, f b = ⊥) →
    ∀ T : (R ⊗[K] V) → (R ⊗[K] V),
      (∀ x y, T (x+y) = T x + T y) →
      (∀ a x, T (a ⊗ₜ[K] x) = φ a ⊗ₜ[K] ψ x) →
      ∀ N : (R ⊗[K] V) → (R ⊗[K] V),
      (∀ x y, N (x+y) = N x + N y) →
      (∀ a x, N (a ⊗ₜ[K] x) = δ a ⊗ₜ[K] x + a ⊗ₜ[K] A x) →
      ∀ S : Submodule k (R ⊗[K] V),
        solutions T N i (periodStep l Λ f) S → FiniteDimensional k S →
        (weak v ψ A f ⊤ ↔ finrank k S = finrank K V)

end Monodromy

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.InducedWeakAdmissibilityWithASecondStabilityCondition
section



/-! # The induced weak admissibility test with two stability conditions -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000

open BUFM.Periods.Weil.Splitting BUFM.PositiveBG.Crystalline
variable {K L V R D : Type u} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [CommRing R] [Algebra K R] [Field D] [Algebra K D]

namespace Monodromy
open Induced
variable {f : ℤ → Submodule L (L ⊗[K] V)}
    (C : Submodule K V)

variable {k : Type v} [Field k] [Algebra k R] [Algebra k K]
    {σ : K ≃ₐ[k] K} {φ : R →ₐ[k] R} {ψ : V → V}
    {T : (R ⊗[K] V) → (R ⊗[K] V)}

variable {v : K → ℚ}
    (hv : ∀ a b, a ≠ 0 → b ≠ 0 → v (a*b) = v a + v b) (hi : ∀ a, v (σ a) = v a)
    (hp : ∀ x y, ψ (x+y) = ψ x + ψ y) (hs : ∀ a x, ψ (a • x) = σ a • ψ x)
    {α : Type w} [Fintype α] [DecidableEq α]

variable {M : V →ₗ[K] V}

include hv hi hp hs in
theorem weak_image [FiniteDimensional K V] (h : preserved ψ C) (hm : preserved M C) (hf : Antitone f) :
    weak v (subOp C h) (restriction C hm) (steps C f) ⊤ ↔ weak v ψ M f C := by
  have ht : (⊤ : Submodule K C).map C.subtype = C := by
    rw [Submodule.map_top,C.range_subtype]
  have h₀ : preserved (subOp C h) (⊤ : Submodule K C) := fun _ _ ↦ Submodule.mem_top
  have he : hodge (steps C f) ⊤ = newton v (subOp C h) ⊤ h₀ ↔
      hodge f C = newton v ψ C h := by
    rw [hodge_image C hf,newton_image C hv hi hp hs h]
    have aux (A : Submodule K V) (eq : A = C) (ha : preserved ψ A) :
        (hodge f A = newton v ψ A ha) ↔ hodge f C = newton v ψ C h := by
      subst A
      rfl
    exact aux _ ht _
  constructor
  · rintro ⟨_,_,hh,hsub⟩
    refine ⟨h,hm,he.mp hh,?_⟩
    intro A hAC
    have ha : (A.comap C.subtype).map C.subtype = A := by
      rw [Submodule.map_comap_eq,C.range_subtype,inf_eq_right.mpr hAC]
    rw [← ha]
    intro hb hN
    have hx := hsub _ le_top ((preserved_image C h _).mpr hb) ((preserved_image C hm _).mpr hN)
    rwa [hodge_image C hf,newton_image C hv hi hp hs h] at hx
  · rintro ⟨_,_,hh,hsub⟩
    refine ⟨h₀,fun _ _ ↦ Submodule.mem_top,he.mpr hh,?_⟩
    intro A _ ha hb
    rw [hodge_image C hf,newton_image C hv hi hp hs h]
    exact hsub _ (le_trans (Submodule.map_mono le_top) ht.le) _ ((preserved_image C hm _).mp hb)

end Monodromy

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.TheSolutionSpaceOfASubmoduleInTheFullSemistableComparison
section





/-! # The rational part is the full solution space on a stable filtered subspace -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000

open BUFM.Periods.Weil.Splitting BUFM.PositiveBG.Crystalline
variable {K L V R D : Type u} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [CommRing R] [Algebra K R] [Field D] [Algebra K D]

namespace Monodromy
open Induced
variable {f : ℤ → Submodule L (L ⊗[K] V)}
    (C : Submodule K V)

variable {k : Type v} [Field k] [Algebra k R]
    {φ : R →ₐ[k] R} {ψ : V → V}
    {T : (R ⊗[K] V) → (R ⊗[K] V)}

variable {δ : R →ₗ[k] R} {A : V →ₗ[K] V}
    {N : (R ⊗[K] V) → (R ⊗[K] V)}
    (hA : preserved A C) (hN : ∀ x y, N (x+y) = N x + N y)
    (hm : ∀ a x, N (a ⊗ₜ[K] x) = δ a ⊗ₜ[K] x + a ⊗ₜ[K] A x)

variable [Algebra k D] {j : R →ₐ[k] D} {l : L →ₐ[K] D} {i : R →ₐ[K] D} {Λ : ℤ → Set D}
    {Y : Type u} [AddCommGroup Y] [Module k Y]
    (h : preserved ψ C) (hT : ∀ x y, T (x+y) = T x + T y)
    (he : ∀ a x, T (a ⊗ₜ[K] x) = φ a ⊗ₜ[K] ψ x)


open Canonical
attribute [local instance] Canonical.restricted Canonical.tower
variable {W : Type u} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)} {d : (D ⊗[K] V) ≃ₗ[D] (D ⊗[k] W)}
theorem all_solutions [FiniteDimensional K V] (hc : constants δ φ j Λ)
    (H : Compatible φ j i Λ T (periodStep l Λ f) e d)
    (HN : ∀ x, e (N x) = diff δ (e x))
    (hf : Antitone f) (lo : ∃ a, f a = ⊤) (hi : ∃ b, f b = ⊥) :
    solutions (onPeriods C h hT he) (induced C hA hN hm) i
      (periodStep l Λ (steps C f)) (rationalPart e C) := by
  intro x
  rw [in_part,← horizontal_fixed hc,← H.frobenius,← HN,← H.extend,← H.filtered,
    ← onPeriods_val C h hT he,← include_action C hA hN hm,e.injective.eq_iff,
    map_eq_zero_iff _ e.injective,(Integral.inject R C).eq_iff,
    map_eq_zero_iff _ (Integral.inject R C),push_base,strict C l Λ hf lo hi]

end Monodromy

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.TheTwoNumericalDegreesOfTheZeroSubspace
section


/-! # The two numerical degrees on the zero subspace -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000

open BUFM.Periods.Weil.Splitting BUFM.PositiveBG.Crystalline
variable {K L V R D : Type u} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [CommRing R] [Algebra K R] [Field D] [Algebra K D]

variable {k : Type v} [Field k] [Algebra k R] [Algebra k K]


namespace Monodromy
theorem hodge_zero [FiniteDimensional K V] (f : ℤ → Submodule L (L ⊗[K] V)) :
    hodge f ⊥ = 0 := by
  unfold hodge
  have hz (A B : Submodule L (L ⊗[K] V)) :
      Coefficient.Source.AllSteps.size (Submodule.baseChange L (⊥ : Submodule K V)) A B = 0 := by
    rw [Submodule.baseChange_bot]
    unfold Coefficient.Source.AllSteps.size
    rw [bot_inf_eq,bot_inf_eq]
    have he := Coefficient.Source.AllSteps.same_size (⊥ : Submodule L (L ⊗[K] V)) ⊥
    unfold Coefficient.Source.AllSteps.size at he
    rw [bot_inf_eq] at he
    exact he
  simp only [hz,Nat.cast_zero,mul_zero,finsum_zero]

theorem newton_zero [FiniteDimensional K V] {v : K → ℚ} (hv : v 1 = 0) (ψ : V → V)
    (h : preserved ψ ⊥) : newton v ψ ⊥ h = 0 := by
  unfold newton
  have hs : Subsingleton (↥(⊥ : Submodule K V)) := inferInstance
  have aux {I : Type} [Fintype I] [DecidableEq I] (b : Basis I K (↥(⊥ : Submodule K V)))
      (c : I → ↥(⊥ : Submodule K V)) : v (b.det c) = 0 := by
    rw [show c = b from funext fun _ ↦ hs.allEq _ _,Basis.det_self,hv]
  exact aux (Module.finBasis K (↥(⊥ : Submodule K V))) _

end Monodromy

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end
