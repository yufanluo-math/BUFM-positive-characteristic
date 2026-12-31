import CoreBatch10902
import CoreBatch16143
import CoreBatch16124
import CoreBatch16146


-- JrRecAbClosure
section


/-! The Hausdorff abelianization is the Galois group of the maximal abelian extension. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Journal
open Primes NormSymbol Reduction IsLocalRing
open PlaceRing PlaceRing.DirectArtin
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 500000
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open IntermediateField InfiniteGalois
attribute [local instance] local_top
open LocalSymbols
open FiniteComparison.FiniteExtensions FiniteComparison.FiniteExtensions.Independent
open Step LocalSymbols.Comparison
namespace Maximal

variable (K : Type u) [Field K] [CharZero K]

abbrev derived (K : Type u) [Field K] := (commutator (GK K)).topologicalClosure

abbrev ab (K : Type u) [Field K] : IntermediateField K (AlgebraicClosure K) :=
  fixedField (derived K)

abbrev Aut (K : Type u) [Field K] := ab K ≃ₐ[K] ab K

instance ab_galois : IsGalois K (ab K) :=
  IsGalois.of_fixedField_normal_subgroup (K := K) (L := AlgebraicClosure K) (derived K)
    (hn := Subgroup.is_normal_topologicalClosure (commutator (GK K)))

abbrev restrict : GK K →* Aut K :=
  AlgEquiv.restrictNormalHom (F:=K) (ab K)

theorem ker_restrict : (restrict K).ker = derived K := by
  rw [restrict,IntermediateField.restrictNormalHom_ker]
  exact InfiniteGalois.fixingSubgroup_fixedField
    ⟨derived K,Subgroup.isClosed_topologicalClosure _⟩

theorem onto_restrict : Function.Surjective (restrict K) :=
  AlgEquiv.restrictNormalHom_surjective (F:=K) (K₁:=ab K) (AlgebraicClosure K)

def idAb : TopologicalAbelianization (GK K) ≃* Aut K :=
  (QuotientGroup.quotientMulEquivOfEq (ker_restrict K).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (restrict K) (onto_restrict K))

theorem idAb_projection (x : GK K) :
    idAb K (projection _ x) = restrict K x := rfl

theorem commutative (a b : Aut K) : a*b = b*a := by
  obtain ⟨a,rfl⟩ := (idAb K).surjective a
  obtain ⟨b,rfl⟩ := (idAb K).surjective b
  rw [← map_mul, ← map_mul, mul_comm]

theorem restrict_cont : Continuous (restrict K) :=
  InfiniteGalois.restrictNormalHom_continuous (ab K)

theorem idAb_cont : Continuous (idAb K) :=
  (QuotientGroup.isQuotientMap_mk (derived K)).continuous_iff.mpr (restrict_cont K)

theorem idAb_symm_cont : Continuous (idAb K).symm := by
  haveI : CompactSpace (GK K) :=
    inferInstanceAs (CompactSpace (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  have he : Continuous (idAb K).toEquiv := idAb_cont K
  exact he.homeoOfEquivCompactToT2.symm.continuous

theorem largest (E : IntermediateField K (AlgebraicClosure K)) [IsGalois K E]
    (h : ∀ x y : E ≃ₐ[K] E, x*y = y*x) : E ≤ ab K := by
  let f : GK K →* (E ≃ₐ[K] E) := AlgEquiv.restrictNormalHom (F:=K) (K₁:=AlgebraicClosure K) E
  have hf : Continuous f := InfiniteGalois.restrictNormalHom_continuous E
  have hs : derived K ≤ f.ker := by
    refine Subgroup.topologicalClosure_minimal _ ?_ (isClosed_eq hf continuous_const)
    rw [commutator,Subgroup.commutator_le]
    intro a _ b _
    rw [MonoidHom.mem_ker,commutatorElement_def,map_mul,map_mul,map_mul,map_inv,map_inv]
    erw [h (f a) (f b),mul_inv_cancel_right,mul_inv_cancel]
  have hh : derived K ≤ E.fixingSubgroup :=
    hs.trans (IntermediateField.restrictNormalHom_ker E).le
  exact (IntermediateField.le_iff_le _ _).mpr hh

end Maximal
end BUFM.PositiveBG.Journal
end






end


-- JrRecAbTransport
section


/-! Field restrictions on maximal and finite abelian extensions. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Journal
open Primes NormSymbol Reduction IsLocalRing
open PlaceRing PlaceRing.DirectArtin
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 500000
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open IntermediateField InfiniteGalois
attribute [local instance] local_top
open LocalSymbols
open FiniteComparison.FiniteExtensions FiniteComparison.FiniteExtensions.Independent
open Step LocalSymbols.Comparison
namespace Maximal

variable {K L : Type u} [Field K] [Field L] [CharZero K] [CharZero L]

theorem restrict_apply (g : GK K) (x : ab K) :
    (restrict K g x).val = actOn g x.val :=
  (actOn g).restrictNormal_commutes (ab K) x

omit [CharZero K] in
theorem derived_iff (g : GK K) : g ∈ derived K ↔ projection _ g = 1 :=
  (QuotientGroup.eq_one_iff (N:=derived K) g).symm

omit [CharZero K] [CharZero L] in
/-- A field embedding carries the maximal abelian extension into the maximal
abelian extension whenever it intertwines a continuous Galois restriction. -/
theorem carries (j : AlgebraicClosure K →+* AlgebraicClosure L)
    (f : GK L →* GK K) (hf : Continuous f)
    (h : ∀ g x, actOn g (j x) = j (actOn (f g) x))
    (x : ab K) : j x.val ∈ ab L := by
  apply (mem_fixedField_iff (derived L) _).mpr
  intro g hg
  have hg' : f g ∈ derived K := by
    rw [derived_iff, ← apply_ab f hf, (derived_iff g).mp hg, map_one]
  exact (h g _).trans (congrArg j ((mem_fixedField_iff (derived K) _).mp x.property (f g) hg'))

/-- The restriction of B to the subfield Kab is A, along the embedding j. -/
def Extends (j : AlgebraicClosure K →+* AlgebraicClosure L) (A : Aut K) (B : Aut L) : Prop :=
  ∀ x : ab K, ∃ y : ab L, y.val = j x.val ∧ (B y).val = j (A x).val

theorem extends_iff (j : AlgebraicClosure K →+* AlgebraicClosure L)
    (f : GK L →* GK K) (hf : Continuous f)
    (h : ∀ g x, actOn g (j x) = j (actOn (f g) x))
    (a : TopologicalAbelianization (GK K)) (b : TopologicalAbelianization (GK L)) :
    Extends j (idAb K a) (idAb L b) ↔ mapAb f hf b = a := by
  obtain ⟨g,rfl⟩ := Global.projection_onto L b
  rw [apply_ab, idAb_projection]
  constructor
  · intro hh
    apply (idAb K).injective
    rw [idAb_projection]
    apply AlgEquiv.ext
    intro x
    apply Subtype.ext
    apply j.injective
    obtain ⟨y,he,hy⟩ := hh x
    rw [restrict_apply, he, h] at hy
    exact (congrArg j (restrict_apply (f g) x)).trans hy
  · rintro rfl x
    rw [idAb_projection]
    refine ⟨⟨_,carries j f hf h x⟩,rfl,?_⟩
    rw [restrict_apply, restrict_apply]
    exact h g x.val

variable {E : Type u} [Field E] [Algebra K E] [FiniteDimensional K E] [IsGalois K E]

/-- Restriction to a Galois layer, along its actual embedding. -/
def Restricts (j : E →ₐ[K] AlgebraicClosure K) (a : Aut K) (s : E ≃ₐ[K] E) : Prop :=
  ∀ x : E, ∃ y : ab K, y.val = j x ∧ (a y).val = j (s x)

omit [CharZero K] in
theorem finite_mem (Z : FieldView K E) (hc : ∀ g t : E ≃ₐ[K] E, g * t = t * g)
    (x : E) : Z.subfield x ∈ ab K := by
  apply (mem_fixedField_iff (derived K) _).mpr
  intro g hg
  have h : Step.restriction Z g = Step.restriction Z 1 :=
    restrict_eq_of_projection Z hc ((derived_iff g).mp hg |>.trans (map_one _).symm)
  rw [map_one] at h
  exact (Step.commutes Z g x).symm.trans (by rw [h]; rfl)

theorem restricts_iff (Z : FieldView K E) (hc : ∀ g t : E ≃ₐ[K] E, g * t = t * g)
    (g : GK K) (s : E ≃ₐ[K] E) :
    Restricts Z.subfield (restrict K g) s ↔ Step.restriction Z g = s := by
  constructor
  · intro hh
    apply AlgEquiv.ext
    intro x
    obtain ⟨y,he,hy⟩ := hh x
    apply Z.subfield.injective
    rw [restrict_apply, he] at hy
    exact (Step.commutes Z g x).trans hy
  · rintro rfl x
    exact ⟨⟨_,finite_mem Z hc x⟩,rfl,(restrict_apply g _).trans (Step.commutes Z g x).symm⟩

end Maximal
end BUFM.PositiveBG.Journal
end






end


-- JrRecAbInertia
section


/-! Triviality of the derived subgroup on the whole algebraic residue extension. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Journal
open Primes NormSymbol Reduction IsLocalRing
open PlaceRing PlaceRing.DirectArtin
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 500000
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open IntermediateField InfiniteGalois
attribute [local instance] local_top
open LocalSymbols
open FiniteComparison.FiniteExtensions FiniteComparison.FiniteExtensions.Independent
open Step LocalSymbols.Comparison
namespace Maximal

theorem over_finite {k E : Type u} [Field k] [Field E] [Algebra k E]
    [Finite k] [Algebra.IsIntegral k E] (g h : E ≃ₐ[k] E) (x : E) :
    g (h x) = h (g x) := by
  let F := IntermediateField.adjoin k ({x} : Set E)
  haveI : FiniteDimensional k F :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  haveI : Finite F := Module.finite_of_finite k
  let y : F := ⟨x,IntermediateField.subset_adjoin k _ (Set.mem_singleton x)⟩
  let f := AlgEquiv.restrictNormalHom (F:=k) (K₁:=E) F
  have hh := (IsCyclic.commGroup (α := F ≃ₐ[k] F)).mul_comm (f g) (f h)
  have hh' : f g (f h y) = f h (f g y) := DFunLike.congr_fun hh y
  have hf (a : E ≃ₐ[k] E) (z : F) : (f a z).val = a z.val :=
    a.restrictNormal_commutes F z
  have he := congrArg Subtype.val hh'
  rw [hf,hf,hf,hf] at he
  exact he

variable {R : Type u} [CommRing R] [IsDomain R]

def onRing (g : LocalGroup R) : ValRing R ≃+* ValRing R :=
  { (integralAction g) with
    invFun := integralAction g⁻¹
    left_inv := fun x ↦ Subtype.ext (AlgEquiv.symm_apply_apply g x.val)
    right_inv := fun x ↦ Subtype.ext (AlgEquiv.apply_symm_apply g x.val) }

variable [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]

theorem residue_commutes [Finite (ResidueField R)] (g h : LocalGroup R) (x : ValRing R) :
    letI := integral_local R (ValRing R)
    residue (ValRing R) (integralAction g (integralAction h x)) =
      residue (ValRing R) (integralAction h (integralAction g x)) := by
  letI := integral_local R (ValRing R)
  let B := ValRing R
  let j := algebraMap R B
  haveI : IsLocalHom j := FiniteDVR.is_local (show j.IsIntegral from
    fun a ↦ Algebra.IsIntegral.isIntegral a)
  letI : Algebra (ResidueField R) (ResidueField B) := (ResidueField.map j).toAlgebra
  haveI : Algebra.IsIntegral (ResidueField R) (ResidueField B) := by
    constructor
    intro y
    obtain ⟨z,rfl⟩ := residue_surjective y
    exact IsIntegral.map_of_comp_eq (residue R) (residue B)
      (ResidueField.map_comp_residue j) (Algebra.IsIntegral.isIntegral z)
  let e (a : LocalGroup R) : ResidueField B ≃ₐ[ResidueField R] ResidueField B :=
    { ResidueField.mapEquiv (onRing a) with
      commutes' := fun y ↦ by
        obtain ⟨z,rfl⟩ := residue_surjective y
        exact congrArg (residue B) (over_ring a z) }
  exact over_finite (e g) (e h) (residue B x)

def inertia (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] : Subgroup (GK (FractionRing R)) where
  carrier := {g | ResiduePower R g 1}
  one_mem' := by
    intro x
    rw [pow_one]
    rfl
  mul_mem' := by
    intro g h hg hh x
    exact (hg (integralAction h x)).trans ((pow_one _).trans (hh x))
  inv_mem' := by
    intro g hg x
    have hx : integralAction g (integralAction (g⁻¹) x) = x :=
      Subtype.ext (AlgEquiv.apply_symm_apply (actOn g) x.val)
    have he := hg (integralAction (g⁻¹) x)
    rw [hx,pow_one] at he
    exact he.symm.trans (pow_one _).symm

theorem derived_le [Finite (ResidueField R)] :
    derived (FractionRing R) ≤ inertia R := by
  refine Subgroup.topologicalClosure_minimal _ ?_ (FiniteComparison.residue_closed 1)
  rw [commutator,Subgroup.commutator_le]
  intro g _ h _ x
  rw [pow_one]
  let y := integralAction (g⁻¹) (integralAction (h⁻¹) x)
  have h₁ : integralAction g y = integralAction (h⁻¹) x :=
    Subtype.ext (AlgEquiv.apply_symm_apply (actOn g) _)
  have h₂ : integralAction h (integralAction (h⁻¹) x) = x :=
    Subtype.ext (AlgEquiv.apply_symm_apply (actOn h) _)
  have e : integralAction h (integralAction g y) = x := by rw [h₁,h₂]
  exact (residue_commutes g h y).trans (congrArg _ e)

theorem same_on_residue [Finite (ResidueField R)] {g h : LocalGroup R} {q : ℕ}
    (he : projection _ g = projection _ h) (hp : ResiduePower R h q) :
    ResiduePower R g q := by
  have hd : g * h⁻¹ ∈ derived (FractionRing R) :=
    (derived_iff (K:=FractionRing R) (g * h⁻¹)).mpr (by rw [map_mul,map_inv]; erw [he,mul_inv_cancel])
  have hi : ResiduePower R (g * h⁻¹) 1 := derived_le hd
  intro x
  have hx : integralAction (g * h⁻¹) (integralAction h x) = integralAction g x := by
    apply Subtype.ext
    exact congrArg g (AlgEquiv.symm_apply_apply h x.val)
  have ht := hi (integralAction h x)
  rw [hx,pow_one] at ht
  exact ht.trans (hp x)

end Maximal
end BUFM.PositiveBG.Journal
end






end


-- JrRecAbUnramified
section


/-! Arithmetic Frobenius on the actual unramified layers and the change of reciprocity convention. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Journal
open Primes NormSymbol Reduction IsLocalRing
open PlaceRing PlaceRing.DirectArtin
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 500000
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open IntermediateField InfiniteGalois
attribute [local instance] local_top
open LocalSymbols
open FiniteComparison.FiniteExtensions FiniteComparison.FiniteExtensions.Independent
open Step LocalSymbols.Comparison
namespace Maximal

section Unramified
open Polynomial
variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)] [CharZero R]
local notation "F₀" => FractionRing R
local notation "q₀" => Nat.card (ResidueField R)

/-- The n-th unramified field of Yoshida, §2.2, p. 414. -/
def unramified (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (n : ℕ) : IntermediateField (FractionRing R) (AlgebraicClosure (FractionRing R)) :=
  IntermediateField.adjoin (FractionRing R)
    {z | z ^ (Nat.card (ResidueField R)^n - 1) = 1}

omit [CharZero R] in
theorem exponent {n : ℕ} (hn : 0 < n) :
    letI := integral_local R (ValRing R)
    0 < q₀ ^ n - 1 ∧ ((q₀ ^ n - 1 : ℕ) : ResidueField (ValRing R)) ≠ 0 := by
  letI := integral_local R (ValRing R)
  let j := algebraMap R (ValRing R)
  haveI : IsLocalHom j := FiniteDVR.is_local (show j.IsIntegral from
    fun a ↦ Algebra.IsIntegral.isIntegral a)
  letI : Fintype (ResidueField R) := Fintype.ofFinite _
  have hq : 1 < q₀ := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  have h₁ := Nat.one_lt_pow hn.ne' hq
  have hzero : (q₀ : ResidueField (ValRing R)) = 0 := by
    rw [Nat.card_eq_fintype_card, ← map_natCast (ResidueField.map j),
      FiniteField.cast_card_eq_zero, map_zero]
  refine ⟨Nat.sub_pos_of_lt h₁,?_⟩
  rw [Nat.cast_sub h₁.le, Nat.cast_pow, hzero,zero_pow hn.ne',Nat.cast_one,zero_sub]
  exact neg_ne_zero.mpr one_ne_zero

theorem primitive {n : ℕ} (hn : 0 < n) :
    letI := integral_local R (ValRing R)
    ∃ z : ValRing R, IsPrimitiveRoot z (q₀ ^ n - 1) ∧
      IsPrimitiveRoot (residue (ValRing R) z) (q₀ ^ n - 1) := by
  letI := integral_local R (ValRing R)
  obtain ⟨ht,hc⟩ := exponent (R:=R) hn
  letI : NeZero (q₀ ^ n - 1) := ⟨ht.ne'⟩
  letI : NeZero ((q₀ ^ n - 1 : ℕ) : ResidueField (ValRing R)) := ⟨hc⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Coefficient.Closure R) (q₀ ^ n - 1)
  let u : ValRing R := ⟨z,IsIntegral.of_pow (R:=R) ht (by rw [hz.pow_eq_one]; exact isIntegral_one)⟩
  have hu : IsPrimitiveRoot u (q₀ ^ n - 1) := IsPrimitiveRoot.of_map_of_injective
    (f:=(ValRing R).val) hz Subtype.val_injective
  refine ⟨u,hu,?_⟩
  have h := Polynomial.IsRoot.map (f:=residue (ValRing R)) (hu.isRoot_cyclotomic ht)
  rw [map_cyclotomic] at h
  exact isRoot_cyclotomic_iff.mp h

theorem unramified_le {n : ℕ} (hn : 0 < n) : unramified R n ≤ ab F₀ := by
  letI := integral_local R (ValRing R)
  obtain ⟨ht,_⟩ := exponent (R:=R) hn
  letI : NeZero (q₀ ^ n - 1) := ⟨ht.ne'⟩
  obtain ⟨a,ha,hb⟩ := primitive (R:=R) hn
  apply IntermediateField.adjoin_le_iff.mpr
  intro z hz
  change z ^ (q₀ ^ n - 1) = 1 at hz
  let t : ValRing R := ⟨z,IsIntegral.of_pow (R:=R) ht (by rw [hz]; exact isIntegral_one)⟩
  apply (mem_fixedField_iff (derived F₀) _).mpr
  intro g hg
  have hg' : ResiduePower R g 1 := derived_le hg
  have ht' : t ^ (q₀ ^ n - 1) = 1 := Subtype.ext hz
  have h₁ : integralAction g t = t := by
    obtain ⟨i,hi,he⟩ := ha.eq_pow_of_pow_eq_one (show (integralAction g t) ^ (q₀ ^ n - 1) = 1 by
      rw [← map_pow,ht',map_one])
    obtain ⟨j,hj,hf⟩ := ha.eq_pow_of_pow_eq_one ht'
    have hh : residue _ (a ^ i) = residue _ (a ^ j) := by rw [he,hf,hg',pow_one]
    rw [map_pow,map_pow] at hh
    rw [← he,← hf,hb.pow_inj hi hj hh]
  exact congrArg Subtype.val h₁

theorem unramified_lift (x : ValRing R) :
    letI := integral_local R (ValRing R)
    ∃ (n : ℕ) (_ : 0 < n) (z : ValRing R), z.val ∈ unramified R n ∧
      residue (ValRing R) z = residue (ValRing R) x := by
  letI := integral_local R (ValRing R)
  let B := ValRing R
  let j := algebraMap R B
  haveI : IsLocalHom j := FiniteDVR.is_local (show j.IsIntegral from
    fun a ↦ Algebra.IsIntegral.isIntegral a)
  letI := (ResidueField.map j).toAlgebra
  let y := residue B x
  by_cases h : y = 0
  · exact ⟨1,one_pos,0,(unramified R 1).zero_mem,(map_zero _).trans h.symm⟩
  have hi : IsIntegral (ResidueField R) y :=
    IsIntegral.map_of_comp_eq (residue R) (residue B)
      (ResidueField.map_comp_residue j) (Algebra.IsIntegral.isIntegral x)
  let k := ResidueField R
  let E := IntermediateField.adjoin k {y}
  letI : FiniteDimensional k E := IntermediateField.adjoin.finiteDimensional hi
  letI : Finite E := Module.finite_of_finite k
  letI : Fintype E := Fintype.ofFinite E
  let t : E := ⟨y,IntermediateField.mem_adjoin_simple_self k y⟩
  have ht : t ≠ 0 := fun he ↦ h (congrArg E.val he)
  let n := Module.finrank k E
  have hn : 0 < n := Module.finrank_pos
  have hq : Fintype.card E = q₀ ^ n := by
    rw [← Nat.card_eq_fintype_card,Module.natCard_eq_pow_finrank (K:=k)]
  have hp : y ^ (q₀ ^ n - 1) = 1 := by
    rw [← hq]
    exact congrArg Subtype.val (FiniteField.pow_card_sub_one_eq_one t ht)
  obtain ⟨a,ha,hb⟩ := primitive (R:=R) hn
  letI : NeZero (q₀ ^ n - 1) := ⟨(exponent (R:=R) hn).1.ne'⟩
  obtain ⟨i,_,he⟩ := hb.eq_pow_of_pow_eq_one hp
  refine ⟨n,hn,a^i,?_,(map_pow _ _ _).trans he⟩
  apply IntermediateField.subset_adjoin
  change (a.val ^ i) ^ (q₀ ^ n - 1) = 1
  rw [← pow_mul,mul_comm,pow_mul]
  exact (congrArg (fun z : AlgebraicClosure F₀ ↦ z ^ i) (congrArg Subtype.val ha.pow_eq_one)).trans
    (one_pow i)

/-- The restriction of an element of Gal(Kab/K) acts as arithmetic
Frobenius on the residue fields of all the fields K(μ_{q^n−1}). -/
def Frobenius (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)] [CharZero R]
    (s : Aut (FractionRing R)) : Prop :=
  letI := integral_local R (ValRing R)
  ∀ (n : ℕ) (hn : 0 < n) (x : ValRing R) (hx : x.val ∈ unramified R n),
    ∃ y : ValRing R, y.val = (s ⟨x.val,unramified_le hn hx⟩).val ∧
      residue (ValRing R) y = residue (ValRing R) x ^ Nat.card (ResidueField R)

theorem frobenius_iff (g : LocalGroup R) :
    Frobenius R (restrict F₀ g) ↔ ResiduePower R g q₀ := by
  letI := integral_local R (ValRing R)
  constructor
  · intro hf x
    obtain ⟨n,hn,z,hz,he⟩ := unramified_lift x
    obtain ⟨y,hy,h⟩ := hf n hn z hz
    have h₁ : y = integralAction g z := Subtype.ext (hy.trans (restrict_apply g _))
    have h₂ := congrArg (ResidueField.mapEquiv (onRing g)) he
    change residue (ValRing R) (integralAction g z) =
      residue (ValRing R) (integralAction g x) at h₂
    rw [h₁,he,h₂] at h
    exact h
  · intro hh n hn x hx
    exact ⟨integralAction g x,(restrict_apply (K:=F₀) g ⟨x.val,unramified_le hn hx⟩).symm,hh x⟩

end Unramified

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)] [CharZero R]
local notation "F₀" => FractionRing R

abbrev Symbol (R : Type u) [CommRing R] [IsDomain R] :=
  (FractionRing R)ˣ →* Aut (FractionRing R)

def normLaw (s : Symbol R) : Prop :=
  ∀ (A : Layer F₀) (x : F₀ˣ), x ∈ A.normGroup → Restricts A.E.val (s x) 1

/-- Yoshida uses geometric Frobenius. Its inverse is the q-th power
on every residue field of the unramified extension. -/
def Geometric (s : Symbol R) : Prop :=
  (∀ π : R, ∀ hπ : Irreducible π, Frobenius R (s (parameterUnit π hπ))⁻¹) ∧ normLaw s

/-- The arithmetic convention for the local factors of global reciprocity. -/
def Positive (s : Symbol R) : Prop :=
  (∀ π : R, ∀ hπ : Irreducible π, Frobenius R (s (parameterUnit π hπ))) ∧ normLaw s

def reverse (s : Symbol R) : Symbol R := s.comp (MulEquiv.inv F₀ˣ).toMonoidHom

omit [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R] in
theorem reverse_apply (s : Symbol R) (x : F₀ˣ) : reverse s x = (s x)⁻¹ := map_inv s x

omit [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R] in
theorem reverse_twice (s : Symbol R) : reverse (reverse s) = s := by
  apply MonoidHom.ext
  intro x
  rw [reverse_apply,reverse_apply,inv_inv]

omit [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] in
theorem reverse_norm {s : Symbol R} (h : normLaw s) : normLaw (reverse s) := by
  intro A x hx y
  obtain ⟨z,hz,he⟩ := h A x hx y
  have hh : s x z = z := Subtype.ext (he.trans hz.symm)
  refine ⟨z,hz,?_⟩
  rw [reverse_apply]
  have hi : (s x)⁻¹ z = z := by
    calc
      _ = (s x)⁻¹ (s x z) := congrArg (fun t : ab F₀ ↦ (s x)⁻¹ t) hh.symm
      _ = z := (s x).symm_apply_apply z
  rw [hi]
  exact hz

theorem sign (s : Symbol R) : Geometric s ↔ Positive (reverse s) := by
  constructor
  · rintro ⟨hf,hn⟩
    refine ⟨fun π hπ ↦ ?_,reverse_norm hn⟩
    rw [reverse_apply]
    exact hf π hπ
  · rintro ⟨hf,hn⟩
    constructor
    · intro π hπ
      rw [← reverse_apply]
      exact hf π hπ
    · have h := reverse_norm hn
      rwa [reverse_twice] at h

def asClasses : Symbol R ≃ Arithmetic R where
  toFun s := (idAb F₀).symm.toMonoidHom.comp s
  invFun t := (idAb F₀).toMonoidHom.comp t
  left_inv s := MonoidHom.ext fun x ↦ (idAb F₀).apply_symm_apply (s x)
  right_inv t := MonoidHom.ext fun x ↦ (idAb F₀).symm_apply_apply (t x)

omit [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] in
theorem lift_iff (s : Symbol R) (x : F₀ˣ) (g : LocalGroup R) :
    projection _ g = asClasses s x ↔ restrict F₀ g = s x :=
  by
    change projection _ g = (idAb F₀).symm (s x) ↔ _
    rw [← (idAb F₀).injective.eq_iff, (idAb F₀).apply_symm_apply]
    rfl

omit [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] in
theorem layer_iff (s : Symbol R) (x : F₀ˣ) (g : LocalGroup R)
    (hg : projection _ g = asClasses s x) (A : Layer F₀) (σ : A.Automorphism) :
    Restricts A.E.val (s x) σ ↔ A.res g = σ := by
  rw [← (lift_iff s x g).mp hg,← FieldView.natural_map A.E]
  exact restricts_iff (FieldView.fromSubfield A.E) A.ab g σ

theorem positive_iff (s : Symbol R) : Positive s ↔ IsArtin (asClasses s) := by
  constructor
  · rintro ⟨hf,hn⟩
    constructor
    · intro π hπ
      obtain ⟨g,hg⟩ := onto_restrict F₀ (s (parameterUnit π hπ))
      exact ⟨g,(frobenius_iff g).mp (hg.symm ▸ hf π hπ),(lift_iff s _ _).mpr hg⟩
    · exact fun A x hx g hg ↦ (layer_iff s x g hg A 1).mp (hn A x hx)
  · rintro ⟨hf,hn⟩
    constructor
    · intro π hπ
      obtain ⟨g,hg,he⟩ := hf π hπ
      rw [← (lift_iff s _ _).mp he]
      exact (frobenius_iff g).mpr hg
    · intro A x hx
      obtain ⟨g,hg⟩ := Global.projection_onto F₀ (asClasses s x)
      exact (layer_iff s x g hg A 1).mpr (hn A x hx g hg)

end Maximal

/-- Yoshida, Theorem A(i)–(ii) and the existence assertion (iv),
pp. 411–412, 428. All maps use his geometric convention. -/
structure LocalArticle.{a} : Prop where
  characterization : ∀ (R : Type a) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)] [CharZero R],
    ∃! s : Maximal.Symbol R, Maximal.Geometric s
  quotient : ∀ {R : Type a} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)] [CharZero R]
    {s : Maximal.Symbol R}, Maximal.Geometric s → ∀ A : Layer (FractionRing R),
    ∃ e : Iso A, ∀ x : (FractionRing R)ˣ,
      Maximal.Restricts A.E.val (s x) (art e x)
  transfer : ∀ {R S : Type a}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [IsAdicComplete (maximalIdeal S) S]
    [Finite (ResidueField S)] [CharZero S]
    {s : Maximal.Symbol R} {t : Maximal.Symbol S}, Maximal.Geometric s → Maximal.Geometric t →
    ∀ (j : R →+* S) [IsLocalHom j] (f : FractionRing R →+* FractionRing S),
    f.Finite → (∀ x, f (into R x) = into S (j x)) →
    letI := f.toAlgebra
    ∀ (J : FieldView (FractionRing R) (FractionRing S)) (x : (FractionRing S)ˣ),
      Maximal.Extends J.e.toAlgHom.toRingHom (s (Units.map (Algebra.norm (FractionRing R)) x)) (t x)
  existence : ∀ (R : Type a) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)] [CharZero R]
    (D : Subgroup (FractionRing R)ˣ), D.FiniteIndex →
    (∃ k : ℕ, 0 < k ∧ ∀ x : Rˣ, x.val - 1 ∈ (maximalIdeal R)^k → unitsInto R x ∈ D) →
    ∃ B : Layer (FractionRing R), B.normGroup = D

namespace LocalArticle

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)] [CharZero R]
local notation "F₀" => FractionRing R

/-- Invert the geometric map before passing to classes. -/
def notationChange : Maximal.Symbol R ≃ Arithmetic R :=
  (Equiv.mk Maximal.reverse Maximal.reverse Maximal.reverse_twice Maximal.reverse_twice).trans
    Maximal.asClasses

theorem corresponds (s : Maximal.Symbol R) :
    Maximal.Geometric s ↔ IsArtin (notationChange s) :=
  (Maximal.sign s).trans (Maximal.positive_iff (Maximal.reverse s))

theorem fromClasses {s : Arithmetic R} (hs : IsArtin s) :
    Maximal.Geometric (notationChange.symm s) :=
  (corresponds _).mpr (by rw [Equiv.apply_symm_apply]; exact hs)

theorem laws (Y : LocalArticle.{u}) : ∃! s : Arithmetic R, IsArtin s := by
  obtain ⟨s,hs,h⟩ := Y.characterization R
  refine ⟨notationChange s,(corresponds s).mp hs,?_⟩
  intro t ht
  have hh : notationChange.symm t = s := h _ (fromClasses ht)
  exact (notationChange.apply_symm_apply t).symm.trans (congrArg notationChange hh)

theorem induces (Y : LocalArticle.{u}) {s : Arithmetic R} (hs : IsArtin s)
    (A : Layer F₀) :
    ∃ e : Iso A, ∀ (x : F₀ˣ) (g : LocalGroup R), projection _ g = s x → A.res g = art e x := by
  obtain ⟨s,rfl⟩ := notationChange.surjective s
  obtain ⟨e,he⟩ := Y.quotient ((corresponds s).mpr hs) A
  refine ⟨(MulEquiv.inv (F₀ˣ ⧸ A.normGroup)).trans e,?_⟩
  intro x g hg
  have hh : A.res g = art e x⁻¹ :=
    (Maximal.layer_iff (Maximal.reverse s) x g hg A _).mp (he x⁻¹)
  change A.res g = e ((QuotientGroup.mk' A.normGroup x)⁻¹)
  rw [hh]
  change e (QuotientGroup.mk' A.normGroup x⁻¹) = _
  rw [map_inv]

theorem toYoshida (Y : LocalArticle.{u}) : Yoshida.{u} where
  characterization _ _ _ _ _ _ _ := Y.laws
  quotient hs := Y.induces hs
  transfer := by
    intro R S _ _ _ _ _ _ _ _ _ _ _ _ s t hs ht j _ f hf he
    letI := f.toAlgebra
    intro J x
    obtain ⟨s,rfl⟩ := notationChange.surjective s
    obtain ⟨t,rfl⟩ := notationChange.surjective t
    apply (Maximal.extends_iff J.e.toAlgHom.toRingHom J.emb J.continuous
      (fun g y ↦ (J.compat g y).symm) _ _).mp
    let N : (FractionRing S)ˣ →* (FractionRing R)ˣ := Units.map (Algebra.norm (FractionRing R))
    change Maximal.Extends _ (Maximal.idAb _ ((Maximal.idAb _).symm (s ((N x)⁻¹))))
      (Maximal.idAb _ ((Maximal.idAb _).symm (t x⁻¹)))
    rw [MulEquiv.apply_symm_apply,MulEquiv.apply_symm_apply,← map_inv]
    exact Y.transfer ((corresponds s).mpr hs) ((corresponds t).mpr ht) j f hf he J x⁻¹
  existence := Y.existence

end LocalArticle

end BUFM.PositiveBG.Journal
end








end


-- JrRecAbFields
section



/-! Local and global reciprocity with one arbitrary embedding for each pair of fields. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG.Journal
open Primes NormSymbol Reduction IsLocalRing
open PlaceRing PlaceRing.DirectArtin
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 2450000
set_option synthInstance.maxHeartbeats 500000
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open IntermediateField InfiniteGalois
attribute [local instance] local_top
open LocalSymbols
open FiniteComparison.FiniteExtensions FiniteComparison.FiniteExtensions.Independent
open Step LocalSymbols.Comparison
namespace Maximal

section Transport

variable {K L E : Type u} [Field K] [Field L] [Field E]

/-- Two realizations of the same algebraic closure in any overfield
differ by an automorphism over the ground field. -/
theorem compare_embeddings (i j : AlgebraicClosure K →+* E)
    (h : ∀ a : K, i (algebraMap K (AlgebraicClosure K) a) =
      j (algebraMap K (AlgebraicClosure K) a)) :
    ∃ g : GK K, ∀ x, i (actOn g x) = j x := by
  letI := i.toAlgebra
  letI := (i.comp (algebraMap K (AlgebraicClosure K))).toAlgebra
  haveI : IsScalarTower K (AlgebraicClosure K) E :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let f : AlgebraicClosure K →ₐ[K] E := ⟨j,fun a ↦ (h a).symm⟩
  exact ⟨f.restrictNormal' (AlgebraicClosure K),f.restrictNormal_commutes (AlgebraicClosure K)⟩

/-- This ambiguity disappears on abelian extensions. Only a single
compatible choice of a field embedding is needed for norm restriction. -/
theorem change_embedding [CharZero K] (i j : AlgebraicClosure K →+* AlgebraicClosure L)
    (h : ∀ a : K, i (algebraMap K (AlgebraicClosure K) a) =
      j (algebraMap K (AlgebraicClosure K) a))
    {a : Aut K} {b : Aut L} (he : Extends j a b) : Extends i a b := by
  obtain ⟨g,hg⟩ := compare_embeddings i j h
  have hh (x : ab K) : i (restrict K g x).val = j x.val :=
    (congrArg i (restrict_apply g x)).trans (hg _)
  intro x
  obtain ⟨t,rfl⟩ := (restrict K g).surjective x
  obtain ⟨y,hy,hz⟩ := he t
  have hc : a (restrict K g t) = restrict K g (a t) :=
    DFunLike.congr_fun (commutative K a (restrict K g)) t
  refine ⟨y,hy.trans (hh _).symm,?_⟩
  rw [hc,hh]
  exact hz

theorem extend_embedding [Algebra K L] (d : L →ₐ[K] AlgebraicClosure K) :
    ∃ Z : FieldView K L, Z.subfield = d := by
  letI := d.toRingHom.toAlgebra
  haveI : IsScalarTower K L (AlgebraicClosure K) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (d.commutes x).symm
  haveI : IsAlgClosure L (AlgebraicClosure K) :=
    ⟨inferInstance,Algebra.IsAlgebraic.tower_top (K:=K) L⟩
  let Z : FieldView K L :=
    ⟨(IsAlgClosure.equiv L (AlgebraicClosure K) (AlgebraicClosure L)).restrictScalars K⟩
  refine ⟨Z,?_⟩
  apply AlgHom.ext
  intro x
  apply Z.e.injective
  rw [FieldView.over]
  exact ((IsAlgClosure.equiv L (AlgebraicClosure K) (AlgebraicClosure L)).commutes x).symm

end Transport


end Maximal

/-- Yoshida, Theorem A(i)–(ii) and existence (iv). Both the finite
quotient and the norm formula use actual field restriction. -/
structure LocalCFT.{a} : Prop where
  characterization : ∀ (R : Type a) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)] [CharZero R],
    ∃! s : Maximal.Symbol R, Maximal.Geometric s
  quotient : ∀ {R : Type a} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)] [CharZero R]
    {s : Maximal.Symbol R}, Maximal.Geometric s → ∀ A : Layer (FractionRing R),
    ∃ e : Iso A, ∀ x : (FractionRing R)ˣ,
      Maximal.Restricts A.E.val (s x) (art e x)
  transfer : ∀ {R S : Type a}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [IsAdicComplete (maximalIdeal S) S]
    [Finite (ResidueField S)] [CharZero S]
    {s : Maximal.Symbol R} {t : Maximal.Symbol S}, Maximal.Geometric s → Maximal.Geometric t →
    ∀ (j : R →+* S) [IsLocalHom j] (f : FractionRing R →+* FractionRing S),
    f.Finite → (∀ x, f (into R x) = into S (j x)) →
    letI := f.toAlgebra
    ∃ i : AlgebraicClosure (FractionRing R) →ₐ[FractionRing R] AlgebraicClosure (FractionRing S),
      ∀ x : (FractionRing S)ˣ, Maximal.Extends i.toRingHom (s (Units.map (Algebra.norm (FractionRing R)) x)) (t x)
  existence : ∀ (R : Type a) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)] [CharZero R]
    (D : Subgroup (FractionRing R)ˣ), D.FiniteIndex →
    (∃ k : ℕ, 0 < k ∧ ∀ x : Rˣ, x.val - 1 ∈ (maximalIdeal R)^k → unitsInto R x ∈ D) →
    ∃ B : Layer (FractionRing R), B.normGroup = D

namespace LocalCFT

theorem toArticle (Y : LocalCFT.{u}) : LocalArticle.{u} where
  characterization := Y.characterization
  quotient := Y.quotient
  existence := Y.existence
  transfer := by
    intro R S _ _ _ _ _ _ _ _ _ _ _ _ s t hs ht j _ f hf he
    letI := f.toAlgebra
    intro J x
    obtain ⟨i,hi⟩ := Y.transfer hs ht j f hf he
    exact Maximal.change_embedding J.e.toAlgHom.toRingHom i.toRingHom
      (fun a ↦ (J.e.commutes a).trans (i.commutes a).symm) (hi x)

theorem toYoshida (Y : LocalCFT.{u}) : Yoshida.{u} := Y.toArticle.toYoshida

end LocalCFT

open SinglePlace.BaseChange.Satake.Cuspidal
open SinglePlace.Induction.CMNorm GlobalArtin Completions
open Dwork.Hecke NormClasses FiniteComparison

/-- The norm quotient map is the restriction of reciprocity. -/
def normRestriction {G K L : Type u} [CommGroup G] [Field K] [Field L] [Algebra K L]
    (D : Subgroup G) (j : L →ₐ[K] AlgebraicClosure K) (Ψ : G →* Maximal.Aut K) : Prop :=
  ∃ e : (G ⧸ D) ≃* (L ≃ₐ[K] L),
    ∀ a : G, Maximal.Restricts j (Ψ a) (e (QuotientGroup.mk' D a))

/-- Fesenko, EMS Surveys in Mathematical Sciences 8 (2021),
pp. 110–111, §3, Parts I–II. A single slot is the local factor of the
global product of reciprocity maps. Norms here are the images of idèles,
formed by multiplying all the Galois conjugates, including at infinity. -/
structure GlobalCFT.{a} : Prop where
  reciprocity : ∀ (K : Type a) [Field K] [NumberField K],
    ∃ Ψ : classes K →* Maximal.Aut K, Continuous Ψ ∧
      (∀ v : Place K, ∃ s : Maximal.Symbol (O v), Maximal.Positive s ∧
        ∃ i : AlgebraicClosure K →+* Ω v,
          (∀ t : K, i (algebraMap K (AlgebraicClosure K) t) = ground v t) ∧
          ∀ x : (panel v).Fˣ, Maximal.Extends i (Ψ (project K (finitePart K (slot v x)))) (s x)) ∧
      (∀ (L : Type a) [Field L] [NumberField L] [Algebra K L] [IsGalois K L],
        commutative K L → ∃ j : L →ₐ[K] AlgebraicClosure K,
          BUFM.PositiveBG.Journal.normRestriction (G:=classes K) (K:=K) (L:=L)
            (NormClasses.image K L) j Ψ)
  existence : ∀ (K : Type a) [Field K] [NumberField K] (D : Subgroup (classes K)),
    D.FiniteIndex → IsOpen (D : Set (classes K)) →
      ∃ (L : Type a) (_ : Field L) (_ : NumberField L) (_ : Algebra K L)
        (_ : IsGalois K L), commutative K L ∧ D = NormClasses.image K L

namespace GlobalCFT

/-- The auxiliary embedding used in the product formula may differ
from the chosen embedding at the place. Both restrictions agree. -/
theorem toFesenko (F : GlobalCFT.{u}) : Fesenko.{u} where
  reciprocity K _ _ := by
    obtain ⟨Ψ,hΨ,hl,hg⟩ := F.reciprocity K
    refine ⟨(Maximal.idAb K).symm.toMonoidHom.comp Ψ,
      (Maximal.idAb_symm_cont K).comp hΨ,?_,?_⟩
    · intro v
      obtain ⟨s,hs,i,hi,h⟩ := hl v
      refine ⟨Maximal.asClasses s,(Maximal.positive_iff s).mp hs,?_⟩
      intro x
      let C := (chart v).2
      have he : Maximal.Extends C.i (Ψ (project K (finitePart K (slot v x)))) (s x) :=
        Maximal.change_embedding C.i i (fun t ↦ (C.onK t).trans (hi t).symm) (h x)
      apply Eq.symm
      apply (Maximal.extends_iff C.i C.ρ C.cont C.ρ_apply _ _).mp
      change Maximal.Extends C.i
        (Maximal.idAb K ((Maximal.idAb K).symm (Ψ (project K (finitePart K (slot v x))))))
        (Maximal.idAb _ ((Maximal.idAb _).symm (s x)))
      rwa [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    · intro L _ _ _ _ hc
      obtain ⟨j,e,he⟩ := hg L hc
      obtain ⟨Z,rfl⟩ := Maximal.extend_embedding j
      refine ⟨Z,e,?_⟩
      intro a σ hσ
      apply (Maximal.restricts_iff Z hc σ _).mp
      have h₁ : Maximal.restrict K σ = Ψ a :=
        (congrArg (Maximal.idAb K) hσ).trans ((Maximal.idAb K).apply_symm_apply _)
      rw [h₁]
      exact he a
  existence := F.existence

end GlobalCFT

end BUFM.PositiveBG.Journal
end






end


-- PencilMapStalks
section



/-! # Specialization of projective endomorphisms on both pencils -/

noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {A : Generators pr} {hz : IsPrimitiveRoot ζ D.m}

open Coefficient Crystalline
variable {Φ : RationalTheory.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

open Integral Integral.Diagonal RealCohomology.Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open scoped Classical

open CyclicCover

open BUFM.PositiveBG.Based
open LinePaths.GeometricLine.Base.GeometricPoint

open Monodromy IntegralStalk RadicalCover.Generic
variable {O : Operators e hz} {R : RootLoops pr D.m} {F : FermatAction O Q p}

open Splitting Splitting.OpenLine Splitting.Unramified Splitting.Branch

variable {C : PointedLine L D.m} {S : RootLoops C.pr D.m}
open GoodPencil

open Integral.Diagonal.Ground

open Crystalline.Rational Crystalline.Rational.Logarithm.Change
variable (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀)

open SinglePlace.Hodge.TateFixed.Inertial

open Integral.Diagonal.Ground.Projective

open RealCohomology.Descent.ProjectiveBetti

open LinePaths.GeometricLine.Base.GeometricPoint.Meridians

open IntegralLine.SeparateLevels

open Hypersurface RealCohomology.IntegralPencil.PrimeAction
open Geometric PadicInt
attribute [local instance] Middle.movingResidue Middle.fullResidue
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 720000

open Meridians.ComplexPoints
variable {β : AlgebraicClosure L →+* ℂ} {X : Compass.Integral D.m O.W}
    {T : Levels β X p}

def Operators.mapOrigin (O : Operators e hz) {p : ℕ} [Fact p.Prime] {a : ℕ} (A : Matrix O.W O.W (ZMod (p^a)))
    {v : Place N} (hv : v ∉ atPrime N D.m) : Prop := by
  haveI := res_max v
  exact FixedWord.geometricOrigin p a D.m (Primes.norm v)
    (0 : AlgebraicClosure (residueAt v))
    (Hypersurface.diagonal (m:=D.m) (I:=Slots (labels D e))) A
    (fun z ↦ O.a (matchRoots (PositiveBG.Orientation.tag_primitive hz hv) (anchor_primitive hz) ∘ z))

def Operators.mapMoving (O : Operators e hz) {β t : K} {v : Place K} {p : ℕ} [Fact p.Prime]
    (hb : IsPrimitiveRoot β D.m) (r : ReductionAt v t D.m) (A : Matrix O.W O.W ℤ_[p]) :
    Prop := by
  haveI := res_max v
  exact FixedWord.geometricPullbacks p D.m (Primes.norm v) r.geometric
    (fun z : Diagonal.symmetry (labels D e) _ ↦ Hypersurface.diagonal z.val) A
    (fun z ↦ O.a (matchRoots (PositiveBG.Orientation.tag_primitive hb r.good)
        (anchor_primitive hz) ∘ z.val))

def oddMapsOrigin (O : Operators e hz)
    {β : AlgebraicClosure L →+* ℂ}
    {X : Compass.Integral D.m O.W}
    (Q : FieldView L N) {p : ℕ} [Fact p.Prime] (T : Levels β X p) : Prop :=
  ∀ a ha, ∀ z : Frobenius N, z.v ∉ atPrime N p → ∀ hv : z.v ∉ atPrime N D.m,
      O.mapOrigin ((T a ha).columns (Q.emb z.φ⁻¹)) hv

def oddMapsTrace (O : Operators e hz)
    {β : AlgebraicClosure L →+* ℂ}
    {X : Compass.Integral D.m O.W}
    (Q : FieldView L N) {p : ℕ} [Fact p.Prime] (T : Levels β X p) (c : T.Tower) : Prop :=
  ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [IsGalois L H] [Algebra N K] [Algebra H K] [Algebra L K]
    [IsScalarTower L H K] [IsScalarTower L N K]
    (w : FieldView L H) (Q' : FieldView H K),
    RealBase H → finrank H K = 2 →
    FieldView.Rigidity.Constants Q w Q' →
    ∀ (t : H) (ht : t ^ D.m ≠ 1),
      let η := Between.chosenPath w t ht
      letI := matrixOrder ι
      let ht' := hz.map_of_injective (algebraMap N K).injective
      ∀ z : Frobenius K, z.v ∉ atPrime K p →
        ∀ r : ReductionAt z.v (algebraMap H K t) D.m,
          O.mapMoving ht' r (c.stalk η (Q'.emb z.φ⁻¹))




omit [DecidableEq ι] in
theorem oddMapsOrigin.charts (h : oddMapsOrigin O Q T) : oddAtlasOrigin O Q T := by
  intro a ha z hp hv
  haveI := res_max z.v
  haveI := res_finite z.v
  apply FixedWord.geometricOrigin.words (h a ha z hp hv)
  exact ⟨CoordinatePower.residuePower_zero (algebraMap (residueAt z.v) _),
    fun t ↦ CoordinatePower.plain t (Or.inl rfl)⟩

omit [NumberField N] [DecidableEq ι] in
theorem oddMapsTrace.charts (c : T.Tower) (h : oddMapsTrace O Q T c) :
    oddAtlasTrace O Q T c := by
  intro H K _ _ _ _ _ _ _ _ _ _ _ w Q' hH hK hs z hx η ht' f hp r
  haveI := res_max f.v
  haveI := res_finite f.v
  apply FixedWord.geometricPullbacks.words (h w Q' hH hK hs z hx f hp r)
  exact ⟨CoordinatePower.residuePower (algebraMap (residueAt f.v) _) r.value,
    fun t ↦ CoordinatePower.plain t.val (Or.inr t.property)⟩
end CharacterPair
end BUFM.PositiveBG
end

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
universe u v
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 510000
namespace IntegralLine
open Polynomial
variable {L N : Type u} [Field L] [Field N] [NumberField L] [Algebra L N] [FiniteDimensional L N]
    {m p : ℕ} [NeZero m] {U : Base L m} {Q : FieldView L N}

open BUFM.PositiveBG.Based
open Matrix

variable {P : PointedLine L m} {W : Type u} [Fintype W] [DecidableEq W]
    {a b : ℕ} [Fact p.Prime]
open Specialization.RadicalCover.Generic.Splitting

open CharacterPair PadicInt
namespace SeparateLevels
variable {I : Type v} {c : I → P.pr.ker} {B : I → Matrix W W ℤ}
    {R : GK L → Matrix W W ℤ_[p]}

open Dwork.DualPair.Integral.Diagonal
open RealCohomology.Descent RealCohomology.Descent.TwistedTrace
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
variable {α K : Type u} [Fintype α] [Field K] {n : ℕ} [NeZero n]
    {ζ : Kˣ} {j : K →+* Cplx.{u}}
    {r : (α → rootsOfUnity n K) →* Matrix W W ℤ}

variable {D : Observations L (α → rootsOfUnity n K) W}

open Meridians.ComplexPoints
variable {β : AlgebraicClosure L →+* ℂ} {g₀ : Compass.AnalyticAt β m} {h : 2 < m}
    {V : Compass.Integral m W} {M : ZMod m → Matrix W W ℤ}

open Hypersurface Completions
open GoodPencil
open Geometric
open scoped BigOperators

variable {r₁ : (α → rootsOfUnity m K) →* Matrix W W ℤ} {φ : K →+* AlgebraicClosure L}
    {J : Matrix W W ℤ} {T : Levels β V p}

namespace Levels
def fullMapsOrigin (T : Levels β V p) (φ : K →+* AlgebraicClosure L)
    (r₁ : (α → rootsOfUnity m K) →* Matrix W W ℤ) : Prop :=
  ∀ a ha, ∀ z : Frobenius L, z.v ∉ Reduction.atPrime L p → z.v ∉ Reduction.atPrime L m →
      fixesRoots m z.φ⁻¹ →
        FixedWord.geometricOrigin p a m (Primes.norm z.v) 0 (residueAction z φ)
          ((T a ha).columns z.φ⁻¹) (fun t ↦ r₁ t)


theorem fullMapsOrigin.charts (h : T.fullMapsOrigin φ r₁) :
    T.fullAtlasOrigin φ r₁ := by
  intro a ha z hp hv hf
  haveI := res_max z.v
  haveI := res_finite z.v
  letI := Ideal.Quotient.field z.v.val
  apply FixedWord.geometricOrigin.words (h a ha z hp hv hf)
  exact ⟨CoordinatePower.residuePower_zero (Mirror.down z),
    fun t ↦ CoordinatePower.plain _ (Or.inl rfl)⟩

end Levels
end SeparateLevels
end IntegralLine
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
end

noncomputable section
namespace BUFM.PositiveBG.RealCohomology
open Matrix Module IsLocalRing Reduction Primes SinglePlace Dwork.DualPair.Integral
open Dwork.DualPair.Integral.Diagonal Dwork.Correction Coefficient Middle Mirror
open AtCoefficient Control.Adeles.Pieces Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 470000
variable {K ι Γ : Type u} [Field K] [Fintype ι] [LinearOrder ι]
    [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K}
    {p m : ℕ} [Fact p.Prime] [NeZero m] {V : Curves.Valuation.{u} p}
namespace IntegralPencil
open Completions Specialization SingleBlock OrderedFlag CutAt Reduction.Avoidance
    Dwork.Binary AuxiliaryPrime Isometries GoodPencil RelativeFrobenius
open Crystalline PlaceRing OrdinaryGrading
variable {C : Betti m K} {ω : AlgebraicClosure K}
    {G : Loops C π}
open CharacterPair

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}

open Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

open CharacterPair.CyclicCover

open BUFM.PositiveBG.Based
variable {U : Circles C π} {Z : LinePaths π m}

open LinePaths.GeometricLine.Base.GeometricPoint

open PlaceRing.DirectArtin

open Descent.ProjectiveBetti

open Meridians

open IntegralLine.SeparateLevels

attribute [local instance] Sheaf.atPrimeField Sheaf.residueField
open PadicInt
open ComplexPoints
open Levels.Transport
variable [NumberField K] {β : AlgebraicClosure K →+* ℂ} {X : Compass.Integral m C.W} {T : Levels β X p}


def evenMapsTrace {β : AlgebraicClosure K →+* ℂ}
    {X : Compass.Integral m C.W} {p : ℕ} [Fact p.Prime] (T : Levels β X p)
    (hω : IsPrimitiveRoot ω m) (c : T.Tower) : Prop :=
  ∀ {L : Type u} [Field L] [NumberField L] [Algebra K L] (Y : FieldView K L),
    RealBase L → ∀ (x : L) (hx : x ^ m ≠ 1),
      let η := Between.chosenPath Y x hx
      ∀ z : Frobenius L, z.v ∉ atPrime L p →
        ∀ h : ReductionAt z.v x m,
          Hypersurface.Geometric.FixedWord.geometricPullbacks p m (Primes.norm z.v) (down z h.value)
            (Hypersurface.reversed (m:=m)) (c.stalk η z.φ⁻¹)
            (fun g ↦ C.symmetryMatrix
              (Mirror.reindex (primitive z h (hω.map_of_injective Y.e.injective)) hω g))



theorem evenMapsTrace.charts {hω : IsPrimitiveRoot ω m} (c : T.Tower)
    (h : evenMapsTrace (C:=C) T hω c) : evenAtlasTrace (C:=C) T hω c := by
  intro L _ _ _ Y hr t ht η f hp r
  haveI := res_max f.v
  haveI := res_finite f.v
  apply Hypersurface.Geometric.FixedWord.geometricPullbacks.words (h Y hr t ht f hp r)
  exact ⟨Hypersurface.Geometric.CoordinatePower.residuePower (Mirror.down f) r.value,
    fun t ↦ Hypersurface.Geometric.CoordinatePower.mirror t⟩

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

end


-- PencilMapPaths
section




/-! # Both geometric comparisons over the selected residue fields -/

noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {A : Generators pr} {hz : IsPrimitiveRoot ζ D.m}

open Coefficient Crystalline
variable {Φ : RationalTheory.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

open Integral Integral.Diagonal RealCohomology.Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open scoped Classical

open CyclicCover

open BUFM.PositiveBG.Based
open LinePaths.GeometricLine.Base.GeometricPoint

open Monodromy IntegralStalk RadicalCover.Generic
variable {O : Operators e hz} {R : RootLoops pr D.m} {F : FermatAction O Q p}

open Splitting Splitting.OpenLine Splitting.Unramified Splitting.Branch

variable {C : PointedLine L D.m} {S : RootLoops C.pr D.m}
open GoodPencil

open Integral.Diagonal.Ground

open Crystalline.Rational Crystalline.Rational.Logarithm.Change
variable (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀)

open SinglePlace.Hodge.TateFixed.Inertial

open Integral.Diagonal.Ground.Projective

open RealCohomology.Descent.ProjectiveBetti

open LinePaths.GeometricLine.Base.GeometricPoint.Meridians

open IntegralLine.SeparateLevels

set_option maxHeartbeats 4400000

open Integral.NodalOrbit Control.Adeles.Pieces SinglePlace.Middle


inductive OddPencilMapsPaths (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) : Prop
  | sheaves
    (hb : ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz).KatzAtZero (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U.integral)
    (atTwo : Hypersurface.Charts.RelativePencil (OK L) D.m 2 → ∃ (Y₀ : FiniteBettiCovers (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U 2),
        let C₀ := Y₀.betti (oddOrigin hD D e) (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        BettiCovers.natural (oddOrigin hD D e) C₀ (Equiv.refl _) Q.subfield.toRingHom ∧
        let T := BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        oddMapsOrigin ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T ∧
        ∀ c : T.Tower, oddMapsTrace ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T c)
    (atSplit : ∃ (P : Fin (D.m-1) → Piece (Integral.Diagonal.Ground.Line N D.m)
      (symmetry (labels D e) N)) (s : Piece.sequence P),
      let C := Piece.graded P s
      ∃ (r : FermatRank.ScalarChange.Full C)
      (hC : BUFM.Singular.Central.Fourier.AtPole (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective C r) (b : ℕ),
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2 * (D.n+1) < ℓ → D.m ∣ ℓ-1 →
      Hypersurface.Charts.RelativePencil (OK L) D.m ℓ →
      ∃ (Y₀ : FiniteBettiCovers (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U ℓ),
        let C₀ := Y₀.betti (oddOrigin hD D e) (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        BettiCovers.natural (oddOrigin hD D e) C₀ (Equiv.refl _) Q.subfield.toRingHom ∧
        let T := BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        oddMapsOrigin ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T ∧
        ∀ c : T.Tower, oddMapsTrace ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T c ∧
        oddStalkLocalPeriods ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T R₀ H₀ h₀ P₀ ((hC.origin).marked (slot_count (admissible D e).injective)) c)

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime

def OddPencilMaps (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u})
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      OddPencilMapsPaths hF hD F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) Q hr hn d hz e





theorem OddPencilMaps.terms {hF : BUFM.Singular.Central.Fourier.Chenevert.{u}}
    {hD : BUFM.Singular.Central.FermatTopology.{u}}
    {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (X : OddPencilMaps hF hD T H) :
    OddHodgeTerms hF hD T H := by
  intro H₀ h₀ m hs i c d₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  obtain ⟨hb,t,w⟩ := X H₀ h₀ m hs i d₀ Q hr hn d D ζ hz e
  obtain ⟨P,s,r,hC,b,hw⟩ := w
  refine .sheaves hb ?_ ⟨P,s,r,hC,b,?_⟩
  · intro h
    obtain ⟨Y₀,hnat,h0,hf⟩ := t h
    exact ⟨Y₀,hnat,oddMapsOrigin.charts h0,fun c ↦ oddMapsTrace.charts c (hf c)⟩
  · intro ℓ _ hℓ hk hd h
    obtain ⟨Y₀,hnat,h0,hf⟩ := hw ℓ hℓ hk hd h
    exact ⟨Y₀,hnat,oddMapsOrigin.charts h0,fun c ↦
      ⟨oddMapsTrace.charts c (hf c).1,(hf c).2⟩⟩

end CharacterPair
end BUFM.PositiveBG
end

noncomputable section
namespace BUFM.PositiveBG.RealCohomology
open Matrix Module IsLocalRing Reduction Primes SinglePlace Dwork.DualPair.Integral
open Dwork.DualPair.Integral.Diagonal Dwork.Correction Coefficient Middle Mirror
open AtCoefficient Control.Adeles.Pieces Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 470000
variable {K ι Γ : Type u} [Field K] [Fintype ι] [LinearOrder ι]
    [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K}
    {p m : ℕ} [Fact p.Prime] [NeZero m] {V : Curves.Valuation.{u} p}
namespace IntegralPencil
open Completions Specialization SingleBlock OrderedFlag CutAt Reduction.Avoidance
    Dwork.Binary AuxiliaryPrime Isometries GoodPencil RelativeFrobenius
open Crystalline PlaceRing OrdinaryGrading
variable {C : Betti m K} {ω : AlgebraicClosure K}
    {G : Loops C π}
open CharacterPair

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}

open Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

open CharacterPair.CyclicCover

open BUFM.PositiveBG.Based
variable {U : Circles C π} {Z : LinePaths π m}

open LinePaths.GeometricLine.Base.GeometricPoint

open PlaceRing.DirectArtin

open Descent.ProjectiveBetti

open Meridians

open IntegralLine.SeparateLevels

set_option maxHeartbeats 14000000

open Dwork.DualPair.Integral.NodalOrbit Dwork.Fermat

inductive EvenPencilMapsPaths (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (M : Rational.Models)
    (m : ℕ) [NeZero m] (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m)
    (he : Even (Fintype.card ι)) (hm : 2 < m) : Prop
  | sheaves
    (s : Circles.residualImage ht.choose_spec.1 ((evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal.ranked ht.choose_spec.1) (Fintype.card ι) (evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).U.integral)
    (atPrime : ∀ (p : ℕ) [Fact p.Prime], 2 < p → ¬ p ∣ m →
      Hypersurface.Charts.RelativePencil (OK K) m p →
      ∃ (Y₀ : FiniteBettiCovers (evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal.L.j (evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).U p),
        let C₀ := Y₀.betti (evenOrigin hD m hm ho) (BUFM.Singular.Central.Orientation.odd_degree hm ho)
        BettiCovers.natural (evenOrigin hD m hm ho) C₀ (BUFM.Singular.Central.evenLabels m) (RingHom.id (AlgebraicClosure K)) ∧
        (∀ a ha, BettiLevel.reversed (evenOrigin hD m hm ho) (C₀ a ha) (Circles.Nodal.reverseSlots (Circles.Nodal.coordinates m))) ∧
        let T := BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree hm ho)
        T.fullMapsOrigin (RingHom.id _) ((evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal.entire ht.choose_spec.1).a ∧
        ∀ c : T.Tower, evenMapsTrace (C:=(evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal.betti) T ht.choose_spec.1 c ∧
        evenStalkLocalPeriods (C:=(evenMark hF ht hm ho ((evenOrigin hD m hm ho).middle hm ho)).reversal.betti) T M ht.choose_spec.1 (Fintype.card ι) c)

def EvenPencilMaps (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (M : Rational.Models) : Prop :=
  ∀ {m : ℕ} [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    ∀ hm : 2 < m, 0 < Fintype.card ι → ∀ he : Even (Fintype.card ι), RealBase K →
    ∀ (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m),
      EvenPencilMapsPaths hF hD M m K ι ht dim ho he hm

theorem EvenPencilMaps.sheets {hF : BUFM.Singular.Central.Fourier.Chenevert.{u}}
    {hD : BUFM.Singular.Central.FermatTopology.{u}}
    {M : Rational.Models} (e : EvenPencilMaps hF hD M) :
    EvenFiniteSheets hF hD M := by
  intro m hp K ι _ _ _ _ hm hn he hr ht dim ho
  obtain ⟨s,t⟩ := e (ι:=ι) hm hn he hr ht dim ho
  refine .sheaves s ?_
  intro p _ hp hm' h
  obtain ⟨Y₀,hnat,hrev,h0,hf⟩ := t p hp hm' h
  exact ⟨Y₀,hnat,hrev,Levels.fullMapsOrigin.charts h0,fun c ↦
    ⟨evenMapsTrace.charts c (hf c).1,(hf c).2⟩⟩

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

end
