import CoreBatch00364
import CoreBatch10415
import CoreBatch00360
import CoreBatch00335
import CoreBatch00332
import CoreBatch00327
import BUFM.IntegralDimension


-- Positive.ThreeGeneratorsOnlyForTheRationalLocalField
section



/-! # Three topological generators over the rational local field suffice -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 340000

/-- The rational case of Jarden and Shusterman, Theorem 1.1. -/
def RationalGenerators : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∃ l : Fin 3 → GK ℚ_[p], Marked.Generates l

theorem RationalGenerators.finite (h : RationalGenerators) :
    PlaceRing.DirectArtin.AlgebraicUnits.LocalFinite.{u} := by
  intro p _ F _ _ _
  obtain ⟨l,hl⟩ := h p
  exact FiniteExtension.generators F hl

open Primes Primes.Marking TameGeometry Geometry Incidence Series

structure RationalLocalSources.{a} (P : PlaceRing.DirectArtin.Family.{a}) : Prop where
  split : ∀ (F : Type a) [Field F] [NumberField F], Chebotarev F
  tame : PlaceRing.DirectArtin.AlgebraicUnits.LocalTameTheorem.{a}
  localGen : RationalGenerators
  dual : ∀ (K : Type a) [Field K] [NumberField K], PlaceRing.DirectArtin.ShiftedDuality P K
  powers : Patch.OpenPowers.{a}
  borel : SingleBlock.BorelLaws.{a}
  regular : FlatCut.LocalizationRegular.{a}
  series : SeriesInputs.{a}
  dimension : DimensionFormulas.{a}
  cohomology : Geometry.Parameters.Punctured.LocalCohomology.{a}
  normalize : Geometry.Canonical.Nagata.{a}
  old : ∀ (p : ℕ) [Fact p.Prime], MatrixTheorem.Thorne.{a} p
  products : TensorCompletion.BLGHT.{a}

theorem RationalLocalSources.shifted {P : PlaceRing.DirectArtin.Family.{u}}
    (E : RationalLocalSources P) : ShiftedSources P :=
  ⟨E.split,E.tame,E.localGen.finite,E.dual,E.powers,E.borel,E.regular,
    E.series,E.dimension,E.cohomology,E.normalize,E.old,E.products⟩

end BUFM.PositiveBG

end
end


-- Positive.RemovingTheHeightAndCatenarityInputs
section



/-! # The height theorem and local dimension formula are consequences -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 340000

open Primes Primes.Marking TameGeometry Geometry Incidence Series

structure HeightSources.{a} (P : PlaceRing.DirectArtin.Family.{a}) : Prop where
  split : ∀ (F : Type a) [Field F] [NumberField F], Chebotarev F
  tame : PlaceRing.DirectArtin.AlgebraicUnits.LocalTameTheorem.{a}
  localGen : RationalGenerators
  dual : ∀ (K : Type a) [Field K] [NumberField K], PlaceRing.DirectArtin.ShiftedDuality P K
  powers : Patch.OpenPowers.{a}
  borel : SingleBlock.BorelLaws.{a}
  regular : FlatCut.LocalizationRegular.{a}
  series : NormalAscent.{a} ∧ Fibres.RegularMaps.{a}
  dimension : DimensionFormulas.{a}
  cohomology : Geometry.Parameters.Punctured.LocalCohomology.{a}
  normalize : Geometry.Canonical.Nagata.{a}
  old : ∀ (p : ℕ) [Fact p.Prime], MatrixTheorem.Thorne.{a} p
  products : TensorCompletion.BLGHT.{a}

theorem HeightSources.rational {P : PlaceRing.DirectArtin.Family.{u}}
    (E : HeightSources P) : RationalLocalSources P :=
  ⟨E.split,E.tame,E.localGen,E.dual,E.powers,E.borel,E.regular,
    ⟨E.series.1,Parameters.HeightBound.dimensions E.cohomology,E.series.2⟩,
    E.dimension,E.cohomology,E.normalize,E.old,E.products⟩

end BUFM.PositiveBG

end
end


-- Positive.TheFiniteTypePartOfTheDimensionInputs
section



/-! # Completion preserves dimension at a closed point -/
noncomputable section
namespace BUFM.Incidence
open Geometry IsLocalRing
universe u

def FiniteTypeDimension.{a} : Prop :=
  ∀ {R S : Type a} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] [CommRing S] (j : R →+* S), j.FiniteType →
    ∀ p q : PrimeSpectrum S, q.asIdeal.IsMaximal → Ideal.comap j q.asIdeal = maximalIdeal R →
    p ≤ q → finiteAt j p →
      ringKrullDim (layer p.asIdeal q.asIdeal) = ringKrullDim (R ⧸ Ideal.comap j p.asIdeal)
theorem FiniteTypeDimension.all (h : FiniteTypeDimension.{u}) : DimensionFormulas.{u} :=
  ⟨fun hq hf ↦ Completion.Dim.completion hq hf,h⟩

end BUFM.Incidence

namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000

open Primes Primes.Marking TameGeometry Geometry Incidence Series

structure ClosedSources.{a} (P : PlaceRing.DirectArtin.Family.{a}) : Prop where
  split : ∀ (F : Type a) [Field F] [NumberField F], Chebotarev F
  tame : PlaceRing.DirectArtin.AlgebraicUnits.LocalTameTheorem.{a}
  localGen : RationalGenerators
  dual : ∀ (K : Type a) [Field K] [NumberField K], PlaceRing.DirectArtin.ShiftedDuality P K
  powers : Patch.OpenPowers.{a}
  borel : SingleBlock.BorelLaws.{a}
  regular : FlatCut.LocalizationRegular.{a}
  series : NormalAscent.{a} ∧ Fibres.RegularMaps.{a}
  dimension : FiniteTypeDimension.{a}
  cohomology : Geometry.Parameters.Punctured.LocalCohomology.{a}
  normalize : Geometry.Canonical.Nagata.{a}
  old : ∀ (p : ℕ) [Fact p.Prime], MatrixTheorem.Thorne.{a} p
  products : TensorCompletion.BLGHT.{a}

theorem ClosedSources.height {P : PlaceRing.DirectArtin.Family.{u}}
    (E : ClosedSources P) : HeightSources P :=
  ⟨E.split,E.tame,E.localGen,E.dual,E.powers,E.borel,E.regular,
    E.series,FiniteTypeDimension.all E.dimension,E.cohomology,E.normalize,E.old,E.products⟩

end BUFM.PositiveBG

end
end


-- Positive.HeightsOfMinimalPrimesUnderFlatMaps
section


/-! # Heights of the minimal primes of an extended prime ideal -/
noncomputable section
namespace BUFM.Incidence.Completion.Dim
open Geometry Geometry.Parameters Geometry.Parameters.Punctured
open Geometry.Parameters.HeightBound IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 2500000
variable {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    {I P Q : Ideal R} {J : Ideal S} {f : R →+* S}
    {a : R →+* A} {b : R →+* B} {n : ℕ}

variable [P.IsPrime] [J.IsPrime]

theorem flat_contract_minimal (hf : Flat f) (hm : J ∈ (P.map f).minimalPrimes) :
    J.comap f = P := by
  obtain ⟨D,hD,hd,he⟩ := flat_down hf (J:=J) (P:=P) (Ideal.map_le_iff_le_comap.mp hm.1.2)
  rw [le_antisymm (hm.2 ⟨hD,Ideal.map_le_iff_le_comap.mpr he.ge⟩ hd) hd,he]

variable [IsNoetherianRing R] [IsNoetherianRing S]

theorem flat_height_minimal (hf : Flat f) (hm : J ∈ (P.map f).minimalPrimes) :
    ringKrullDim (Localization.AtPrime J) = ringKrullDim (Localization.AtPrime P) := by
  have hJ : Ideal.comap (localMap J) (maximalIdeal (Localization.AtPrime J)) = J :=
    IsLocalization.AtPrime.comap_maximalIdeal _ J
  have hq : (maximalIdeal (Localization.AtPrime J)).comap ((localMap J).comp f) = P := by
    rw [← Ideal.comap_comap,hJ,flat_contract_minimal hf hm]
  have hc : ∀ L : Ideal (Localization.AtPrime J), L.IsPrime →
      P ≤ L.comap ((localMap J).comp f) → L = maximalIdeal _ := by
    intro L hL hl
    rw [← Ideal.comap_comap] at hl
    have h : L.comap (localMap J) ≤ J :=
      (Ideal.comap_mono (le_maximalIdeal hL.ne_top)).trans hJ.le
    have e : L.comap (localMap J) = J := le_antisymm h
      (hm.2 ⟨inferInstance,Ideal.map_le_iff_le_comap.mpr hl⟩ h)
    have w := congrArg (Ideal.map (localMap J)) (e.trans hJ.symm)
    simp only [localMap,IsLocalization.map_comap J.primeCompl] at w
    exact w
  haveI : IsNoetherianRing (Localization.AtPrime J) :=
    IsLocalization.isNoetherianRing J.primeCompl _ inferInstance
  have h := dimensions (Fibres.localized_flat hf J) hq hc (I:=⊥) bot_le
  unfold layer at h
  rw [Ideal.map_bot,Ideal.map_bot,
    ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot (Localization.AtPrime J)),
    ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot (Localization.AtPrime P))] at h
  exact h

end BUFM.Incidence.Completion.Dim

end
end


-- Positive.DimensionAlongEveryMinimalBranchOfAFlatMap
section


/-! # Dimension of a flat pullback in a complete local domain -/
noncomputable section
namespace BUFM.Incidence.Completion.Dim
open Geometry Geometry.Parameters Geometry.Parameters.Punctured
open Geometry.Parameters.HeightBound IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 2500000
variable {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    {I P Q : Ideal R} {J : Ideal S} {f : R →+* S}
    {a : R →+* A} {b : R →+* B} {n : ℕ}

variable [IsNoetherianRing R] [IsNoetherianRing S] [IsLocalRing S] [IsDomain S]
    [IsAdicComplete (maximalIdeal S) S] [P.IsPrime]

theorem flat_dimension_minimal (C : LocalCohomology.{u}) {d : ℕ}
    (hf : Flat f) (hp : P.map f ≤ maximalIdeal S)
    (hs : ringKrullDim S = ↑(n+d)) (ht : ringKrullDim (Localization.AtPrime P) = n) :
    ringKrullDim (S ⧸ P.map f) = d := by
  refine dimension_on_branches ⟨_,inferInstanceAs (maximalIdeal S).IsPrime,hp⟩ ?_
  intro Q hQ h
  obtain ⟨J,hm,hj⟩ := Ideal.exists_minimalPrimes_le h
  refine ⟨J,hm.1.2,hj,?_⟩
  haveI : J.IsPrime := hm.1.1
  haveI : IsLocalRing (S ⧸ J) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  obtain ⟨m,he⟩ := HeightBound.finite_dimension (R:=S ⧸ J)
  have t := formula C J
  rw [hs,flat_height_minimal hf hm,ht,he] at t
  have e : n + d = n + m := by exact_mod_cast t
  rw [he,Nat.add_left_cancel e]

end BUFM.Incidence.Completion.Dim

end
end


-- Positive.PowerSeriesAtThePolynomialOrigin
section




/-! # The closed fibre of power series at the polynomial origin -/
noncomputable section
namespace BUFM.Incidence.Completion.Dim
open Geometry Geometry.Parameters Geometry.Parameters.Punctured
open Geometry.Parameters.HeightBound IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 2500000
variable {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    {I P Q : Ideal R} {J : Ideal S} {f : R →+* S}
    {a : R →+* A} {b : R →+* B} {n : ℕ}
open TameGeometry Series
variable {σ : Type u} [Fintype σ] {M N : Ideal (MvPolynomial σ R)}

variable [IsLocalRing R]

omit [Fintype σ] in
theorem comap_origin (hm : M.comap MvPolynomial.C = maximalIdeal R)
    (hx : ∀ i, MvPolynomial.X i ∈ M) :
    (maximalIdeal (MvPowerSeries σ R)).comap (includePolys σ R) = M := by
  let c := (MvPowerSeries.constantCoeff σ R).comp (includePolys σ R)
  have h : ((Ideal.Quotient.mk M).comp MvPolynomial.C).comp c = Ideal.Quotient.mk M := by
    apply MvPolynomial.ringHom_ext
    · intro a
      have he : c (MvPolynomial.C a) = a := by
        change MvPowerSeries.constantCoeff σ R (includePolys σ R (scalar σ a)) = a
        rw [include_scalar,MvPowerSeries.constantCoeff_C]
      rw [RingHom.comp_apply,he,RingHom.comp_apply]
    · intro i
      have he : c (MvPolynomial.X i) = 0 := by
        simp [c,include_var]
      rw [RingHom.comp_apply,he,map_zero,(Ideal.Quotient.eq_zero_iff_mem.mpr (hx i))]
  ext x
  change ¬ IsUnit (includePolys σ R x) ↔ x ∈ M
  rw [MvPowerSeries.isUnit_iff_constantCoeff]
  change c x ∈ maximalIdeal R ↔ x ∈ M
  rw [← hm,Ideal.mem_comap,← Ideal.Quotient.eq_zero_iff_mem,
    ← RingHom.comp_apply (Ideal.Quotient.mk M) MvPolynomial.C,← RingHom.comp_apply _ c,h,
    Ideal.Quotient.eq_zero_iff_mem]

theorem closed_origin (hm : M.comap MvPolynomial.C = maximalIdeal R)
    (hx : ∀ i, MvPolynomial.X i ∈ M) (L : Ideal (MvPowerSeries σ R)) (hL : L.IsPrime)
    (h : M ≤ L.comap (includePolys σ R)) : L = maximalIdeal _ := by
  refine le_antisymm (le_maximalIdeal hL.ne_top) ?_
  intro x hx'
  have hc : MvPowerSeries.constantCoeff σ R x ∈ maximalIdeal R :=
    fun hu ↦ hx' (MvPowerSeries.isUnit_iff_constantCoeff.mpr hu)
  rw [← hm] at hc
  obtain ⟨g,hg⟩ := Series.expand x
  rw [hg]
  apply L.add_mem
  · rw [← include_scalar]
    exact h hc
  · apply Ideal.sum_mem
    intro i _
    apply Ideal.mul_mem_right
    rw [← include_var]
    exact h (hx i)

end BUFM.Incidence.Completion.Dim

end
end


-- Positive.OriginDimensionFromGenericHeight
section



/-! # Dimension at the origin from the height in the generic fibre -/
noncomputable section
namespace BUFM.Incidence.Completion.Dim
open Geometry Geometry.Parameters Geometry.Parameters.Punctured
open Geometry.Parameters.HeightBound IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 2500000
variable {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    {I P Q : Ideal R} {J : Ideal S} {f : R →+* S}
    {a : R →+* A} {b : R →+* B} {n : ℕ}
open TameGeometry Series
variable {σ : Type u} [Fintype σ] {M N : Ideal (MvPolynomial σ R)}

variable [IsNoetherianRing R] [IsLocalRing R]

theorem series_size (C : LocalCohomology.{u}) {d : ℕ} (hr : ringKrullDim R = d) :
    ringKrullDim (MvPowerSeries σ R) = ↑(Fintype.card σ + d) := by
  letI := Variables.noetherian (σ:=σ) (A:=R)
  let e := (Fintype.equivFin σ).symm
  obtain ⟨a,ha,h⟩ := FlatCut.dimension (HeightBound.dimensions C)
    (Variables.regular (A:=R) e)
  rw [← Variables.augmentation_eq e,Variables.augmentation,
    ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective Variables.constant_onto),
    hr] at ha
  have hh : d = a := by exact_mod_cast ha
  rw [Nat.add_comm,hh,h]

variable [IsDomain R] [IsAdicComplete (maximalIdeal R) R] [M.IsPrime] [N.IsPrime]

theorem origin_dimension (C : LocalCohomology.{u})
    (hm : M.comap MvPolynomial.C = maximalIdeal R) (hx : ∀ i, MvPolynomial.X i ∈ M)
    (hi : N ≤ M) (ht : ringKrullDim (Localization.AtPrime N) = ↑(Fintype.card σ)) :
    ringKrullDim (layer N M) = ringKrullDim R := by
  letI := Variables.noetherian (σ:=σ) (A:=R)
  letI := Filtration.series_complete (σ:=σ) (A:=R)
  haveI : IsDomain (MvPowerSeries σ R) := NoZeroDivisors.to_isDomain _
  obtain ⟨d,hd⟩ := HeightBound.finite_dimension (R:=R)
  have he := comap_origin hm hx
  rw [← dimensions Variables.inclusion_flat he (closed_origin hm hx) hi,hd]
  exact flat_dimension_minimal C Variables.inclusion_flat
    (Ideal.map_le_iff_le_comap.mpr (hi.trans he.ge)) (series_size C hd) ht

end BUFM.Incidence.Completion.Dim

end
end


-- Positive.MinimalityFromSeparateAlgebraicEquations
section


/-! # Minimality of an algebraic point over the equations in separate variables -/
noncomputable section
namespace BUFM.Incidence.Completion.Dim
open Geometry Geometry.Parameters Geometry.Parameters.Punctured
open Geometry.Parameters.HeightBound IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 2500000
variable {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    {I P Q : Ideal R} {J : Ideal S} {f : R →+* S}
    {a : R →+* A} {b : R →+* B} {n : ℕ}
open MvPolynomial
variable {σ : Type u} {z : σ → S} {y : σ → Polynomial R}
    {D : Ideal (MvPolynomial σ R)}

def relationAt (i : σ) (y : Polynomial R) : MvPolynomial σ R :=
  y.eval₂ C (X i)

theorem relation_value (i : σ) (y : Polynomial R) :
    eval₂Hom f z (relationAt i y) = y.eval₂ f (z i) := by
  have h : (eval₂Hom f z).comp C = f := RingHom.ext (eval₂Hom_C f z)
  unfold relationAt
  rw [Polynomial.hom_eval₂,h]
  simp

variable [IsDomain R]

theorem separate_minimal (hf : Function.Injective f) (hy : ∀ i, y i ≠ 0)
    [D.IsPrime] (hd : ∀ i, relationAt i (y i) ∈ D)
    (hle : D ≤ RingHom.ker (eval₂Hom f z)) :
    RingHom.ker (eval₂Hom f z) ≤ D := by
  let t := Ideal.Quotient.mk D
  letI := (t.comp C).toAlgebra
  have ha (x : MvPolynomial σ R) : IsAlgebraic R (t x) := by
    induction x using MvPolynomial.induction_on with
    | C a => exact isAlgebraic_algebraMap (A:=MvPolynomial σ R ⧸ D) a
    | add p q h k => rw [map_add]; exact h.add k
    | mul_X p i h =>
      rw [map_mul]
      refine h.mul ⟨y i,hy i,?_⟩
      rw [Polynomial.aeval_def]
      change Polynomial.eval₂ (t.comp C) (t (X i)) (y i) = 0
      rw [← Polynomial.hom_eval₂]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hd i)
  intro x hx
  by_contra h
  have hn : t x ≠ 0 := fun e ↦ h (Ideal.Quotient.eq_zero_iff_mem.mp e)
  obtain ⟨r,hr,w,hw⟩ := (ha x).exists_nonzero_dvd (mem_nonZeroDivisors_iff_ne_zero.mpr hn)
  let l := Ideal.Quotient.lift D (eval₂Hom f z) (fun _ hi ↦ hle hi)
  change t (C r) = t x * w at hw
  have e := congrArg l hw
  rw [map_mul] at e
  change eval₂Hom f z (C r) = eval₂Hom f z x * l w at e
  rw [eval₂Hom_C,show eval₂Hom f z x = 0 from hx,zero_mul] at e
  exact hr (hf (e.trans (map_zero f).symm))

end BUFM.Incidence.Completion.Dim

end
end


-- Positive.PartialSubstitutionAndItsFactorization
section


/-! # Factoring a substitution through a partial substitution -/
noncomputable section
namespace BUFM.Incidence.Completion.Dim
open Geometry Geometry.Parameters Geometry.Parameters.Punctured
open Geometry.Parameters.HeightBound IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 2500000
variable {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    {I P Q : Ideal R} {J : Ideal S} {f : R →+* S}
    {a : R →+* A} {b : R →+* B} {n : ℕ}
open MvPolynomial
variable {σ : Type u} {z : σ → S} {y : σ → Polynomial R}
    {D : Ideal (MvPolynomial σ R)}

def partialEval (f : R →+* S) (z : σ → S) (s : Finset σ) :
    MvPolynomial σ R →+* MvPolynomial σ S :=
  eval₂Hom (C.comp f) (fun i ↦ if i ∈ s then C (z i) else X i)

theorem partial_ker (s : Finset σ) (g : S →+* A) (w : σ → A)
    (hw : ∀ i ∈ s, w i = g (z i)) :
    RingHom.ker (partialEval f z s) ≤ RingHom.ker (eval₂Hom (g.comp f) w) := by
  have h : (eval₂Hom g w).comp (partialEval f z s) = eval₂Hom (g.comp f) w := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [partialEval]
    · intro i
      by_cases hi : i ∈ s
      · simp [partialEval,hi,hw i hi]
      · simp [partialEval,hi]
  rw [← h]
  intro x hx
  rw [RingHom.mem_ker,RingHom.comp_apply,RingHom.mem_ker.mp hx,map_zero]

theorem partial_mono {s t : Finset σ} (h : s ⊆ t) :
    RingHom.ker (partialEval f z s) ≤ RingHom.ker (partialEval f z t) :=
  partial_ker s C (fun i ↦ if i ∈ t then C (z i) else X i) fun _ hi ↦ if_pos (h hi)

theorem partial_final (s : Finset σ) :
    RingHom.ker (partialEval f z s) ≤ RingHom.ker (eval₂Hom f z) :=
  partial_ker (f:=f) s (RingHom.id S) z (fun _ _ ↦ rfl)

end BUFM.Incidence.Completion.Dim

end
end


-- Positive.StrictPrimeChainAtAnAlgebraicPoint
section


/-! # Strict growth of the prime chain at an algebraic point -/
noncomputable section
namespace BUFM.Incidence.Completion.Dim
open Geometry Geometry.Parameters Geometry.Parameters.Punctured
open Geometry.Parameters.HeightBound IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 2500000
variable {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    {I P Q : Ideal R} {J : Ideal S} {f : R →+* S}
    {a : R →+* A} {b : R →+* B} {n : ℕ}
open MvPolynomial
variable {σ : Type u} {z : σ → S} {y : σ → Polynomial R}
    {D : Ideal (MvPolynomial σ R)}

theorem free_coordinate {i : σ} {p : Polynomial R} (hf : Function.Injective f)
    (hp : p ≠ 0) {s : Finset σ} (hi : i ∉ s) :
    relationAt i p ∉ RingHom.ker (partialEval f z s) := by
  intro h
  have he := RingHom.mem_ker.mp h
  rw [partialEval,relation_value,if_neg hi] at he
  let g := eval₂Hom (Polynomial.C : S →+* Polynomial S) (fun _ : σ ↦ Polynomial.X)
  have hc : g.comp (C.comp f) = Polynomial.C.comp f := by
    ext a
    simp [g]
  have hv : g (X i) = Polynomial.X := eval₂Hom_X' _ _ _
  have e := congrArg g he
  rw [Polynomial.hom_eval₂,hc,hv,map_zero] at e
  have hmap : p.map f = 0 := by
    rw [Polynomial.map]
    exact e
  exact hp (Polynomial.map_injective f hf (hmap.trans (Polynomial.map_zero f).symm))

theorem step_strict (hf : Function.Injective f) (hy : ∀ i, y i ≠ 0)
    (hz : ∀ i, (y i).eval₂ f (z i) = 0) {s : Finset σ} {i : σ} (hi : i ∉ s) :
    RingHom.ker (partialEval f z s) < RingHom.ker (partialEval f z (insert i s)) := by
  refine ⟨partial_mono (Finset.subset_insert _ _),?_⟩
  intro h
  apply free_coordinate (z:=z) hf (hy i) hi
  apply h
  apply RingHom.mem_ker.mpr
  rw [partialEval,relation_value,if_pos (Finset.mem_insert_self _ _),
    ← Polynomial.hom_eval₂,hz,map_zero]

end BUFM.Incidence.Completion.Dim

end
end


-- Positive.ExactHeightOfTheAlgebraicEvaluationKernel
section


/-! # The height of the evaluation kernel at an algebraic point -/
noncomputable section
namespace BUFM.Incidence.Completion.Dim
open Geometry Geometry.Parameters Geometry.Parameters.Punctured
open Geometry.Parameters.HeightBound IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 2500000
variable {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    {I P Q : Ideal R} {J : Ideal S} {f : R →+* S}
    {a : R →+* A} {b : R →+* B} {n : ℕ}
open MvPolynomial
variable {σ : Type u} {z : σ → S} {y : σ → Polynomial R}
    {D : Ideal (MvPolynomial σ R)}

attribute [local instance] RingHom.ker_isPrime

variable [IsDomain S]

theorem partial_lower (hf : Function.Injective f) (hy : ∀ i, y i ≠ 0)
    (hz : ∀ i, (y i).eval₂ f (z i) = 0) (s : Finset σ) :
    (s.card : ℕ∞) ≤ (RingHom.ker (partialEval f z s)).primeHeight := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_not_mem hi,Nat.cast_succ]
    exact (add_le_add_right ih 1).trans
      (Ideal.primeHeight_add_one_le_of_lt (step_strict hf hy hz hi))

variable [IsDomain R] [IsNoetherianRing R] [Fintype σ]

theorem evaluation_height (hf : Function.Injective f)
    (ha : ∀ i, ∃ p : Polynomial R, p ≠ 0 ∧ p.eval₂ f (z i) = 0) :
    ringKrullDim (Localization.AtPrime (RingHom.ker (eval₂Hom f z))) = ↑(Fintype.card σ) := by
  choose y hy hz using ha
  let e := (Fintype.equivFin σ).symm
  apply le_antisymm
  · apply HeightBound.height _ (fun j ↦ relationAt (e j) (y (e j)))
    refine ⟨⟨inferInstance,equations_le.mpr ?_⟩,?_⟩
    · intro j
      rw [RingHom.mem_ker,relation_value,hz]
    · intro D hd h
      haveI : D.IsPrime := hd.1
      refine separate_minimal hf hy ?_ h
      intro i
      simpa using (equations_le.mp hd.2 (e.symm i))
  · have hh := (partial_lower hf hy hz Finset.univ).trans
      (Ideal.primeHeight_mono (partial_final (f:=f) (z:=z) _))
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height (RingHom.ker (eval₂Hom f z)),Ideal.height_eq_primeHeight,
      ← WithBot.coe_natCast,WithBot.coe_le_coe]
    exact hh

end BUFM.Incidence.Completion.Dim

end
end


-- Positive.SpectrumIntervalForTheLocalDimension
section



/-! # Spectrum of a localized quotient as an interval of primes -/
noncomputable section
namespace BUFM.Incidence.Completion.Dim
open Geometry Geometry.Parameters Geometry.Parameters.Punctured
open Geometry.Parameters.HeightBound IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 2500000
variable {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    {I P Q : Ideal R} {J : Ideal S} {f : R →+* S}
    {a : R →+* A} {b : R →+* B} {n : ℕ}

abbrev intervalPrimes (I Q : Ideal R) :=
  {P : PrimeSpectrum R // I ≤ P.asIdeal ∧ P.asIdeal ≤ Q}

variable [Q.IsPrime]

def intervalEquiv (hi : I ≤ Q) :
    PrimeSpectrum (layer I Q) ≃o intervalPrimes I Q := by
  haveI := localBase hi
  let g : PrimeSpectrum (layer I Q) → intervalPrimes I Q := fun x ↦
    ⟨⟨x.asIdeal.comap (project I Q),Ideal.comap_isPrime _ _⟩,
      above_equations I (localMap Q) x.asIdeal,
      (Ideal.comap_mono (le_maximalIdeal x.isPrime.ne_top)).trans local_point.le⟩
  have he (x y : PrimeSpectrum (layer I Q)) : g x ≤ g y ↔ x ≤ y :=
    ⟨fun h ↦ reflect_le _ _ h,fun h ↦ Ideal.comap_mono h⟩
  have hinj : Function.Injective g := fun x y e ↦
    le_antisymm ((he x y).mp e.le) ((he y x).mp e.ge)
  have hsur : Function.Surjective g := by
    intro y
    obtain ⟨D,hD,hd⟩ := from_interval y.2.1 y.2.2
    exact ⟨⟨D,hD⟩,Subtype.ext (PrimeSpectrum.ext hd)⟩
  exact ⟨Equiv.ofBijective g ⟨hinj,hsur⟩,he _ _⟩

theorem interval_dimension (hi : I ≤ Q) :
    ringKrullDim (layer I Q) = Order.krullDim (intervalPrimes I Q) :=
  Order.krullDim_eq_of_orderIso (intervalEquiv hi)

end BUFM.Incidence.Completion.Dim

end
end


-- Positive.LiftingPrimeChainsBelowAnIsolatedPoint
section


/-! # Lifting chains below the unique point in an integral fibre -/
noncomputable section
namespace BUFM.Incidence.Completion.Dim
open Geometry Geometry.Parameters Geometry.Parameters.Punctured
open Geometry.Parameters.HeightBound IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 2500000
variable {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    {I P Q : Ideal R} {J : Ideal S} {f : R →+* S}
    {a : R →+* A} {b : R →+* B} {n : ℕ}

variable [J.IsMaximal]

theorem below_unique_point (hf : f.IsIntegral) (hJ : J ≤ (J.comap f).map f)
    {D : Ideal S} [D.IsPrime] (h : D.comap f ≤ J.comap f) : D ≤ J := by
  letI := f.toAlgebra
  haveI : Algebra.IsIntegral R S := ⟨hf⟩
  obtain ⟨E,hE,he,he'⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime
    (J.comap f) D h
  have e := Ideal.IsMaximal.eq_of_le (inferInstanceAs J.IsMaximal) he.ne_top
    (hJ.trans (Ideal.map_le_iff_le_comap.mpr he'.ge))
  exact hE.trans e.ge

theorem dimension_unique_point (hf : f.IsIntegral) (hJ : J ≤ (J.comap f).map f) :
    ringKrullDim (layer ⊥ J) = ringKrullDim (layer (RingHom.ker f) (J.comap f)) := by
  letI := f.toAlgebra
  haveI : Algebra.IsIntegral R S := ⟨hf⟩
  have hk (D : Ideal S) : RingHom.ker f ≤ D.comap f := by
    rw [RingHom.ker_eq_comap_bot]
    exact Ideal.comap_mono bot_le
  rw [interval_dimension bot_le,interval_dimension (hk J)]
  let g : intervalPrimes ⊥ J → intervalPrimes (RingHom.ker f) (J.comap f) :=
    fun x ↦ ⟨⟨x.val.asIdeal.comap f,Ideal.comap_isPrime _ _⟩,hk _,Ideal.comap_mono x.2.2⟩
  have hs : StrictMono g := by
    intro x y hxy
    have ht : x.val.asIdeal < y.val.asIdeal := hxy
    obtain ⟨a,ha,hb⟩ := SetLike.exists_of_lt ht
    exact Ideal.comap_lt_comap_of_integral_mem_sdiff ht.le ⟨ha,hb⟩
      (Algebra.IsIntegral.isIntegral a)
  refine le_antisymm (Order.krullDim_le_of_strictMono _ hs) (dimension_le_by_going_up g ?_ ?_)
  · intro y
    have h : Ideal.comap f ⊥ ≤ y.val.asIdeal := y.2.1
    obtain ⟨D,_,hD,e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral _ _ h
    exact ⟨⟨⟨D,hD⟩,bot_le,below_unique_point hf hJ (e.le.trans y.2.2)⟩,
      Subtype.ext (PrimeSpectrum.ext e)⟩
  · intro x y hxy
    have h : x.val.asIdeal.comap f ≤ y.val.asIdeal := hxy.le
    obtain ⟨D,hd,hD,e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime _ _ h
    let z : intervalPrimes ⊥ J := ⟨⟨D,hD⟩,bot_le,below_unique_point hf hJ (e.le.trans y.2.2)⟩
    have he : g z = y := Subtype.ext (PrimeSpectrum.ext e)
    exact ⟨z,lt_of_le_of_ne hd (fun hh ↦ hxy.ne ((congrArg g hh).trans he)),he⟩

end BUFM.Incidence.Completion.Dim

end
end


-- Positive.IntegralPolynomialsOverTheClosedPoint
section


/-! # Monic equations in the residue field of a closed point -/
noncomputable section
namespace BUFM.Incidence.Completion.Dim
open Geometry Geometry.Parameters Geometry.Parameters.Punctured
open Geometry.Parameters.HeightBound IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 2500000
variable {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    {I P Q : Ideal R} {J : Ideal S} {f : R →+* S}
    {a : R →+* A} {b : R →+* B} {n : ℕ}

variable [IsLocalRing R] [J.IsMaximal]

theorem finite_residue_of_closed (hf : f.FiniteType) (h : J.comap f = maximalIdeal R) :
    ((Ideal.Quotient.mk J).comp f).Finite := by
  let q := Ideal.Quotient.mk (maximalIdeal R)
  let g := Ideal.quotientMap J f h.ge
  letI := Ideal.Quotient.field J
  letI := Ideal.Quotient.field (maximalIdeal R)
  have e : (Ideal.Quotient.mk J).comp f = g.comp q := rfl
  have ht : (g.comp q).FiniteType := e ▸
    (RingHom.FiniteType.of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective).comp hf
  have hg : g.Finite := RingHom.finite_iff_finiteType_of_isJacobsonRing.mpr
    (RingHom.FiniteType.of_comp_finiteType ht)
  rw [e]
  exact hg.comp (RingHom.Finite.of_surjective q Ideal.Quotient.mk_surjective)

open Polynomial in
theorem closed_equation (hf : f.FiniteType) (h : J.comap f = maximalIdeal R) (x : S) :
    ∃ p : Polynomial R, p.Monic ∧ 0 < p.natDegree ∧ p.eval₂ f x ∈ J := by
  obtain ⟨p,hp,he⟩ := (finite_residue_of_closed hf h).to_isIntegral (Ideal.Quotient.mk J x)
  refine ⟨X * p,monic_X.mul hp,?_,?_⟩
  · rw [natDegree_X_mul hp.ne_zero]
    exact Nat.zero_lt_succ _
  · rw [← Ideal.Quotient.eq_zero_iff_mem,Polynomial.hom_eval₂,Polynomial.eval₂_mul,he,mul_zero]

end BUFM.Incidence.Completion.Dim

end
end


-- Positive.IntegralityAfterAdjoiningPolynomialValues
section


/-! # A monic polynomial value as a new coordinate -/
noncomputable section
namespace BUFM.Incidence.Completion.Dim
open Geometry Geometry.Parameters Geometry.Parameters.Punctured
open Geometry.Parameters.HeightBound IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 2500000
variable {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    {I P Q : Ideal R} {J : Ideal S} {f : R →+* S}
    {a : R →+* A} {b : R →+* B} {n : ℕ}

open Polynomial in
theorem integral_at_value [Nontrivial A] (g : R →+* A) (l : A →+* S) (he : l.comp g = f)
    {x : S} {p : Polynomial R} (hp : p.Monic) (hd : 0 < p.natDegree)
    {b : A} (hb : l b = p.eval₂ f x) : l.IsIntegralElem x := by
  refine ⟨p.map g - C b,(hp.map g).sub_of_left (degree_C_le.trans_lt ?_),?_⟩
  · rw [degree_eq_natDegree (hp.map g).ne_zero,hp.natDegree_map]
    exact_mod_cast hd
  · rw [eval₂_sub,eval₂_C,eval₂_map,he,hb,sub_self]

theorem integral_from_generators [Algebra R S] {s : Finset S}
    (hs : Algebra.adjoin R (s : Set S) = ⊤) (g : R →+* A) (l : A →+* S)
    (he : l.comp g = algebraMap R S) (hl : ∀ x ∈ s, l.IsIntegralElem x) :
    l.IsIntegral := by
  letI := l.toAlgebra
  intro x
  have h : x ∈ Algebra.adjoin R (s : Set S) := by rw [hs]; exact Algebra.mem_top
  change IsIntegral A x
  induction h using Algebra.adjoin_induction with
  | mem x hx => exact hl _ hx
  | algebraMap r =>
    rw [← he,RingHom.comp_apply]
    exact RingHom.isIntegralElem_map l
  | add _ _ _ _ hx hy => exact hx.add hy
  | mul _ _ _ _ hx hy => exact hx.mul hy

end BUFM.Incidence.Completion.Dim

end
end


-- Positive.IntegralCoordinatesInsideTheChosenMaximalIdeal
section


/-! # Choosing integral coordinates in the given maximal ideal -/
noncomputable section
namespace BUFM.Incidence.Completion.Dim
open Geometry Geometry.Parameters Geometry.Parameters.Punctured
open Geometry.Parameters.HeightBound IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 2500000
variable {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    {I P Q : Ideal R} {J : Ideal S} {f : R →+* S}
    {a : R →+* A} {b : R →+* B} {n : ℕ}

open MvPolynomial
variable [IsLocalRing R] [IsNoetherianRing R] [J.IsMaximal]

theorem coordinates_inside (hf : f.FiniteType) (h : J.comap f = maximalIdeal R) :
    ∃ w : Finset S, (w : Set S) ⊆ J ∧ Ideal.span (w : Set S) = J ∧
      (eval₂Hom f (fun i : w ↦ i.val)).IsIntegral := by
  letI := f.toAlgebra
  haveI : Algebra.FiniteType R S := hf
  haveI := Algebra.FiniteType.isNoetherianRing R S
  obtain ⟨s,hs⟩ := (inferInstanceAs (Algebra.FiniteType R S)).out
  obtain ⟨t,ht⟩ := (isNoetherianRing_iff_ideal_fg S).mp inferInstance J
  choose p hp hd hv using closed_equation hf h
  let u := fun x : S ↦ (p x).eval₂ f x
  let w := t ∪ s.image u
  have hw : (w : Set S) ⊆ J := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha|ha
    · rw [← ht]
      exact Ideal.subset_span ha
    · obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha
      exact hv x
  refine ⟨w,hw,le_antisymm (Ideal.span_le.mpr hw) ?_,?_⟩
  · rw [← ht]
    exact Ideal.span_mono (fun _ hx ↦ Finset.mem_union_left _ hx)
  · let l := eval₂Hom f (fun i : w ↦ i.val)
    have he : l.comp C = f := RingHom.ext (eval₂Hom_C _ _)
    refine integral_from_generators hs C l he ?_
    intro x hx
    let i : w := ⟨u x,Finset.mem_union_right _ (Finset.mem_image_of_mem u hx)⟩
    exact integral_at_value C l he (hp x) (hd x) (b:=X i) (eval₂Hom_X' _ _ i)

end BUFM.Incidence.Completion.Dim

end
end
