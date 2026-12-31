import CoreBatch10009
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.NormedSpace.FunctionSeries
import CoreBatch00731
import CoreBatch00134
import CoreBatch00332
import BUFM.FiniteCoordinates
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.EquationalCriterion


-- ChebBranch
section




/-! # The continuous choice of logarithm on a right interval

The argument for prime sums follows the number field lifting project,
GroundTheory.GlobalFields.TateThesis.PrimeSumBounded. Here a bound
on the imaginary part and the intermediate value theorem replace
the covering space lemma. No analytic continuation is needed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 350000
set_option Elab.async false
noncomputable section
open scoped BigOperators Classical Topology
open Filter Set
namespace BUFM.PositiveBG.PrimeSums
open Rankin
universe u v w

theorem small_period {x : ℂ} (h : Complex.exp x = 1) (hx : ‖x‖ ≤ 1) : x = 0 := by
  have hπ := Real.two_le_pi
  have ha := Complex.abs_im_le_norm x
  apply (Complex.exp_inj_of_neg_pi_lt_of_le_pi (x:=x) (y:=0)
    (by linarith [(abs_le.mp (ha.trans hx)).1]) (by linarith [(abs_le.mp (ha.trans hx)).2])
    (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le]))
  rwa [Complex.exp_zero]

theorem unique_branch {f : ℝ → ℂ} {s : Set ℝ} (hs : IsPreconnected s)
    (hf : ContinuousOn f s) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s)
    (he : ∀ t ∈ s, Complex.exp (f t) = Complex.exp (f x)) : f y = f x := by
  have ht (t) (h : t ∈ s) (h₁ : ‖f t - f x‖ ≤ 1) : f t - f x = 0 :=
    small_period (Complex.exp_eq_exp_iff_exp_sub_eq_one.mp (he t h)) h₁
  rcases le_total ‖f y - f x‖ 1 with hl | hl
  · exact sub_eq_zero.mp (ht y hy hl)
  obtain ⟨w,hw,h⟩ := hs.intermediate_value₂ hx hy
    (hf.sub (continuousOn_const (c:=f x))).norm (continuousOn_const (c:=(1:ℝ))) (by simp) hl
  rw [ht w hw h.le,norm_zero] at h
  exact (zero_ne_one h).elim

open Complex in
theorem logarithm_limit {f : ℝ → ℂ} (hf : ContinuousOn f (Ioi 1)) {L₁ : ℂ} (hL₁ : L₁ ≠ 0)
    (hL : Tendsto (fun s ↦ exp (f s)) (𝓝[>] 1) (𝓝 L₁)) :
    ∃ c : ℂ, Tendsto f (𝓝[>] 1) (𝓝 c) := by
  have hw1 : Tendsto (fun s : ℝ ↦ exp (f s) / L₁) (𝓝[>] 1) (𝓝 1) := by
    have := hL.div_const L₁
    rwa [div_self hL₁] at this
  have hball : ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ), exp (f s) / L₁ ∈ Metric.ball (1 : ℂ) 1 :=
    hw1 (Metric.ball_mem_nhds _ one_pos)
  obtain ⟨u, hu1, hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hball
  have hu1' : (1 : ℝ) < u := hu1
  have hslit : ∀ s ∈ Ioo (1 : ℝ) u, exp (f s) / L₁ ∈ slitPlane := fun s hs ↦ by
    have h : exp (f s) / L₁ ∈ Metric.ball (1 : ℂ) 1 := hu hs
    rw [Metric.mem_ball, dist_eq_norm] at h
    have := mem_slitPlane_of_norm_lt_one h
    rwa [add_sub_cancel] at this
  have hs₀ : (1 + u) / 2 ∈ Ioo (1 : ℝ) u := ⟨by linarith, by linarith⟩
  set s₀ := (1 + u) / 2
  let g (s : ℝ) := Complex.log (exp (f s) / L₁)
  have hg : ContinuousOn g (Ioo 1 u) := by
    intro t ht
    exact (((hf t ht.1).mono Ioo_subset_Ioi_self).cexp.div_const L₁).clog (hslit t ht)
  have he (s : ℝ) (hs : s ∈ Ioo 1 u) : exp (f s - g s) = L₁ := by
    rw [exp_sub, show exp (g s) = _ from exp_log (slitPlane_ne_zero (hslit s hs))]
    field_simp [exp_ne_zero]
  let c := f s₀ - g s₀
  refine ⟨c, ?_⟩
  have hlim : Tendsto (fun s ↦ g s + c) (𝓝[>] 1) (𝓝 (Complex.log 1 + c)) :=
    ((continuousAt_clog (by simp)).tendsto.comp hw1).add tendsto_const_nhds
  rw [Complex.log_one,zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hu1'] with s hs
  have e : f s - g s = c := unique_branch isPreconnected_Ioo
    ((hf.mono Ioo_subset_Ioi_self).sub hg) hs₀ hs (fun t ht ↦ (he t ht).trans (he s₀ hs₀).symm)
  exact (sub_eq_iff_eq_add'.mp e).symm

end BUFM.PositiveBG.PrimeSums
end

end


-- RedGSmooth
section


/-! # Smooth maps have geometrically regular fibres -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.RegularAscent
open Module IsLocalRing FlatCut
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000

open Algebra
variable {K A B : Type u} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] {f : A →ₐ[K] B}

open Conormal Fibres Fibres.Change TameGeometry.TensorCompletion

theorem local_surjection (Q : Ideal B) [Q.IsPrime] (hf : Function.Surjective f) :
    ∃ g : Localization.AtPrime (Q.comap f.toRingHom) →ₐ[K] Localization.AtPrime Q,
      Function.Surjective g := by
  let P := Q.comap f.toRingHom
  let l := Localization.localRingHom P Q f.toRingHom rfl
  have he (x : A) : l (localMap P x) = localMap Q (f x) :=
    Localization.localRingHom_to_map P Q f.toRingHom rfl x
  have hc (a : K) : l (algebraMap K (Localization.AtPrime P) a) =
      algebraMap K (Localization.AtPrime Q) a := by
    rw [IsScalarTower.algebraMap_apply K A,IsScalarTower.algebraMap_apply K B (Localization.AtPrime Q)]
    exact (he _).trans (congrArg (localMap Q) (f.commutes a))
  refine ⟨⟨l,hc⟩,?_⟩
  intro z
  obtain ⟨⟨x,y⟩,h⟩ := IsLocalization.surj Q.primeCompl z
  obtain ⟨a,rfl⟩ := hf x
  obtain ⟨b,hb⟩ := hf y.val
  let d : P.primeCompl := ⟨b,show f b ∉ Q from by rw [hb];exact y.property⟩
  let c := IsLocalization.mk' (Localization.AtPrime P) a d
  refine ⟨c,?_⟩
  apply (IsLocalization.map_units (Localization.AtPrime Q) y).mul_right_cancel
  change l c * localMap Q y.val = z * localMap Q y.val
  rw [← hb,← he,← map_mul,show c * localMap P b = localMap P a from
    IsLocalization.mk'_spec _ a d,he,he,hb]
  exact h.symm

theorem smooth_quotient [FormallySmooth K B] (hf : Function.Surjective f)
    (h : Everywhere A) : Everywhere B := by
  intro Q hQ
  haveI : FormallySmooth B (Localization.AtPrime Q) :=
    FormallySmooth.of_isLocalization Q.primeCompl
  haveI := FormallySmooth.comp K B (Localization.AtPrime Q)
  obtain ⟨g,hg⟩ := local_surjection Q hf
  exact quotient hg (h _)

theorem smooth_field (K B : Type u) [Field K] [CommRing B] [Algebra K B] [Smooth K B] :
    Everywhere B := by
  obtain ⟨n,f,hf⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R:=K) (S:=B)).mp inferInstance
  exact smooth_quotient hf (affine K n)

theorem smooth (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] [Smooth A B] :
    TensorFibres (algebraMap A B) := by
  apply (tensor_iff _).mp
  intro E T _ _ k j i _ h
  letI := k.toAlgebra
  obtain ⟨e⟩ := pushout_equiv (ordinary (Λ:=A) (R:=E) (K:=B)) (swap h)
  exact Everywhere.transport e (smooth_field E _)

end BUFM.Geometry.RegularAscent
end
#print axioms BUFM.Geometry.RegularAscent.smooth

end


-- RedGSeparablePower
section








/-! # A common inseparability exponent over a finite field extension -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.FiniteResidueNormalization
open Module IsLocalRing
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000

variable {A R : Type u} [CommRing A] [CommRing R] {K L : Type u} [Field K] [Field L]


theorem common_exponent [Algebra K L] [FiniteDimensional K L]
    (q : ℕ) [ExpChar K q] [ExpChar L q] :
    ∃ n : ℕ, ∀ x : L, x ^ q ^ n ∈ separableClosure K L := by
  let S := separableClosure K L
  haveI : ExpChar S q := expChar_of_injective_ringHom (algebraMap K S).injective q
  let b := Module.finBasis K L
  choose n hn using fun i ↦ IsPurelyInseparable.pow_mem S q (b i)
  let d := Finset.univ.sup n
  have hv (i) : b i ^ q ^ d ∈ S := by
    obtain ⟨y,hy⟩ := hn i
    have ht : n i ≤ d := Finset.le_sup (f:=n) (Finset.mem_univ i)
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le ht
    rw [hk,pow_add,pow_mul,← hy]
    exact pow_mem y.property (q ^ k)
  refine ⟨d,?_⟩
  intro x
  rw [← iterateFrobenius_def,← b.sum_repr x,map_sum]
  apply S.sum_mem
  intro i _
  rw [iterateFrobenius_def,Algebra.smul_def,mul_pow]
  exact S.mul_mem (pow_mem (S.algebraMap_mem ((b.repr x) i)) (q ^ d)) (hv i)

theorem finite_algebraMap_iff [Algebra A R] :
    (algebraMap A R).Finite ↔ Module.Finite A R := by
  have he : (algebraMap A R).toAlgebra = (inferInstance : Algebra A R) :=
    Algebra.algebra_ext _ _ fun _ ↦ rfl
  unfold RingHom.Finite
  rw [he]

theorem finite_source [IsNoetherianRing A] [Algebra A R] {D : Type u} [CommRing D]
    (φ : R →+* D) (hi : Function.Injective φ) (hf : (φ.comp (algebraMap A R)).Finite) :
    Module.Finite A R := by
  letI := (φ.comp (algebraMap A R)).toAlgebra
  haveI : Module.Finite A D := hf
  let f : R →ₐ[A] D := ⟨φ,fun _ ↦ rfl⟩
  exact Module.Finite.of_injective f.toLinearMap hi

theorem finite_frobenius [IsLocalRing A] [IsNoetherianRing A] [Finite (ResidueField A)]
    [IsAdicComplete (maximalIdeal A) A] (q : ℕ) [ExpChar A q] (n : ℕ) :
    (iterateFrobenius A q n).Finite := by
  haveI := Series.toward_finite (iterateFrobenius A q n)
  apply Series.finite_radical
  intro x hx
  exact ⟨q^n,Ideal.mem_map_of_mem (iterateFrobenius A q n) hx⟩

end BUFM.Geometry.FiniteResidueNormalization
end

end


-- RedGTraceNormalization
section


/-! # Trace and Frobenius bound the normalization of a complete normal base

Pass first to the maximal separable subextension. A suitable power of
Frobenius sends the entire integral closure injectively into its finite
separable counterpart. The scalar twist is itself finite by the closed
fibre criterion.
-/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.FiniteResidueNormalization
open Module IsLocalRing
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000

theorem trace_bound (A K L : Type u) [CommRing A] [Field K] [Field L]
    [IsDomain A] [IsNoetherianRing A] [IsLocalRing A] [Finite (ResidueField A)]
    [IsAdicComplete (maximalIdeal A) A] [IsIntegrallyClosed A]
    [Algebra A K] [IsFractionRing A K] [Algebra K L] [Algebra A L]
    [IsScalarTower A K L] [FiniteDimensional K L] :
    Module.Finite A (integralClosure A L) := by
  let S := separableClosure K L
  haveI : Module.Finite A (integralClosure A S) :=
    IsIntegralClosure.finite A K S (integralClosure A S)
  obtain ⟨q,hq⟩ := ExpChar.exists A
  haveI : ExpChar K q := expChar_of_injective_ringHom (IsFractionRing.injective A K) q
  haveI : ExpChar L q := expChar_of_injective_ringHom (algebraMap K L).injective q
  obtain ⟨n,hn⟩ := common_exponent (K:=K) (L:=L) q
  let t : L →+* S := (iterateFrobenius L q n).codRestrict S.toSubring hn
  let u : S →ₐ[A] L := ⟨algebraMap S L,fun _ ↦ rfl⟩
  have hi (x : integralClosure A L) : t x.val ∈ integralClosure A S := by
    change IsIntegral A (t x.val)
    apply (isIntegral_algHom_iff u u.injective).mp
    exact (show IsIntegral A x.val from x.property).pow (q^n)
  let g := t.comp (integralClosure A L).val.toRingHom
  let φ : integralClosure A L →+* integralClosure A S :=
    g.codRestrict (integralClosure A S).toSubring hi
  have inj : Function.Injective φ := fun x y h ↦
    Subtype.ext (t.injective (congrArg Subtype.val h))
  apply finite_source φ inj
  have he : φ.comp (algebraMap A (integralClosure A L)) =
      (algebraMap A (integralClosure A S)).comp (iterateFrobenius A q n) := by
    ext a
    change (algebraMap A L a) ^ q ^ n = algebraMap A L (a ^ q ^ n)
    rw [map_pow]
  rw [he]
  exact (finite_algebraMap_iff.mpr inferInstance).comp (finite_frobenius q n)

end BUFM.Geometry.FiniteResidueNormalization
end

end


-- RedGFiniteExtension
section


/-! # Normalization after a finite injective map from a normal complete base -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.FiniteResidueNormalization
open Module IsLocalRing
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000

variable {A R : Type u} [CommRing A] [CommRing R] {K L : Type u} [Field K] [Field L]

variable [IsDomain A] [IsDomain R]

omit [IsDomain A] in
theorem fraction_finite [Algebra A R] [Algebra A K] [Algebra A L]
    [Algebra K L] [Algebra R L] [IsScalarTower A K L] [IsScalarTower A R L]
    [IsFractionRing R L] [Module.Finite A R] : Module.Finite K L := by
  let j := algebraMap R L
  obtain ⟨S,hS,he⟩ := Submodule.fg_def.mp (Module.Finite.fg_top (R:=A) (M:=R))
  apply RegularAscent.fractions (L:=K) j _ S hS
  · intro x
    have hx : x ∈ Submodule.span A S := by rw [he];trivial
    let V := Submodule.span K (j '' S)
    refine Submodule.span_induction (p:=fun z _ ↦ j z ∈ V) ?_ ?_ ?_ ?_ hx
    · exact fun y hy ↦ Submodule.subset_span ⟨y,hy,rfl⟩
    · simpa only [map_zero] using V.zero_mem
    · intro y z _ _ hy hz
      rw [map_add];exact V.add_mem hy hz
    · intro a y _ hy
      rw [Algebra.smul_def,map_mul,show j (algebraMap A R a) = algebraMap A L a from
        (IsScalarTower.algebraMap_apply A R L a).symm,IsScalarTower.algebraMap_apply A K L,
        ← Algebra.smul_def]
      exact V.smul_mem _ hy
  · intro x
    obtain ⟨a,b,hb,h⟩ := IsFractionRing.div_surjective (A:=R) x
    have h' : j b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
    exact ⟨a,b,h',((div_eq_iff h').mp h).symm⟩

variable [IsNoetherianRing A] [IsLocalRing A] [Finite (ResidueField A)]
    [IsAdicComplete (maximalIdeal A) A] [IsIntegrallyClosed A]

theorem extension (f : A →+* R) (hi : Function.Injective f) (hf : f.Finite) :
    Module.Finite R (Canonical.closure R) := by
  let K := FractionRing A
  let L := FractionRing R
  letI := f.toAlgebra
  haveI : IsScalarTower A R L := inferInstance
  have hj : Function.Injective (algebraMap A L) := (IsFractionRing.injective R L).comp hi
  letI := (IsFractionRing.lift (K:=K) hj).toAlgebra
  haveI : IsScalarTower A K L :=
    IsScalarTower.of_algebraMap_eq (fun a ↦ (IsFractionRing.lift_algebraMap (K:=K) hj a).symm)
  haveI : Module.Finite A R := hf
  haveI : Module.Finite K L := fraction_finite (A:=A) (R:=R)
  haveI := trace_bound A K L
  let C := Canonical.closure R
  let D := integralClosure A L
  let ι : C →+* D := C.val.toRingHom.codRestrict D.toSubring fun x ↦
    isIntegral_trans (R:=A) x.val (show IsIntegral R x.val from x.property)
  letI : Algebra A C := ((algebraMap R C).comp f).toAlgebra
  have h : Module.Finite A C := finite_source ι (fun _ _ he ↦ Subtype.ext (congrArg (fun d : D ↦ d.val) he))
    (show (algebraMap A D).Finite from finite_algebraMap_iff.mpr inferInstance)
  exact finite_algebraMap_iff.mp (RingHom.Finite.of_comp_finite
    (f:=f) (g:=algebraMap R C) (finite_algebraMap_iff.mpr h))

end BUFM.Geometry.FiniteResidueNormalization
end

end


-- RedGPowerSeriesBase
section


/-! # A regular power-series source and injectivity in the expected dimension -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.FiniteResidueNormalization
open Module IsLocalRing
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000

variable {A R : Type u} [CommRing A] [CommRing R] {K L : Type u} [Field K] [Field L]

open Series Series.Variables MvPowerSeries
variable {n d : ℕ}

theorem injective_of_dimension [IsDomain A] (hd : ringKrullDim R = d)
    (hu : ringKrullDim A ≤ d) (f : A →+* R) (hf : f.Finite) : Function.Injective f := by
  let q := Ideal.Quotient.mk (RingHom.ker f)
  letI := f.kerLift.toAlgebra
  have hl : f.kerLift.Finite := RingHom.Finite.of_comp_finite (f:=q) (g:=f.kerLift) hf
  haveI : Algebra.IsIntegral (A ⧸ RingHom.ker f) R := ⟨hl.to_isIntegral⟩
  have he := integral_dimension (S:=A ⧸ RingHom.ker f) (T:=R) (RingHom.kerLift_injective f)
  rw [RingHom.injective_iff_ker_eq_bot,eq_bot_iff]
  intro x hx
  by_contra hn
  have h := (ringKrullDim_succ_le_of_surjective q Ideal.Quotient.mk_surjective
    (mem_nonZeroDivisors_iff_ne_zero.mpr (show x ≠ 0 from hn))
    (Ideal.Quotient.eq_zero_iff_mem.mpr hx)).trans hu
  rw [← he,hd] at h
  exact Nat.not_succ_le_self d (by exact_mod_cast h)

variable [IsLocalRing A] [IsNoetherianRing A] {σ : Type u} [Fintype σ]

theorem regular_series (ha : RegularLocal A) : RegularLocal (MvPowerSeries σ A) := by
  haveI := Series.Variables.noetherian (A:=A) (σ:=σ)
  let e := (Fintype.equivFin σ).symm
  apply RegularAscent.lift_regular (Series.Variables.regular e)
  rw [← augmentation_eq e,augmentation]
  exact Series.Variables.transfer
    (RingHom.quotientKerEquivOfSurjective constant_onto).symm ha

theorem series_bound {v : Fin d → A} (hv : maximalIdeal A = equations v) (e : Fin n ≃ σ) :
    ringKrullDim (MvPowerSeries σ A) ≤ ↑(d+n) := by
  haveI := Series.Variables.noetherian (A:=A) (σ:=σ)
  let q := constantCoeff σ A
  let w := C σ A ∘ v
  let z : Fin n → MvPowerSeries σ A := fun i ↦ X (e i)
  have hq : Function.Surjective q := constant_onto
  have he : Ideal.map q (equations w) = equations v := by
    rw [equations_map,show q ∘ w = v from funext fun i ↦ constantCoeff_C _]
  apply Syzygy.generated (v:=Fin.append w z)
  rw [← eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective q hq (K:=maximalIdeal A)),
    hv,← he,Ideal.comap_map_of_surjective q hq,Parameters.appended]
  exact congrArg (fun J ↦ equations w ⊔ J) (augmentation_eq e)

end BUFM.Geometry.FiniteResidueNormalization
end

end


-- RedGFiniteParameters
section


/-! # Finiteness of a parameter subring with finite residue field -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.FiniteResidueNormalization
open Module IsLocalRing
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000

variable {A R : Type u} [CommRing A] [CommRing R] {K L : Type u} [Field K] [Field L]

open Parameters Parameters.Punctured Series MvPowerSeries
variable [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
    [Finite (ResidueField R)] [IsAdicComplete (maximalIdeal R) R]
    [IsLocalRing A] [IsNoetherianRing A] [Finite (ResidueField A)]
    [IsAdicComplete (maximalIdeal A) A] {n d : ℕ}

theorem from_parameters (f : A →+* R) (ha : RegularLocal A)
    {v : Fin d → A} (hv : maximalIdeal A = equations v)
    (hd : ringKrullDim R = ↑(d+n)) (hl : Lower (Ideal.map f (maximalIdeal A)) d) :
    Module.Finite R (Canonical.closure R) := by
  obtain ⟨z,hz,hcut⟩ := cut (k:=n) hd hl le_rfl
  let σ := ULift.{u} (Fin n)
  let e : Fin n ≃ σ := Equiv.ulift.symm
  let S := MvPowerSeries σ A
  obtain ⟨g,hg,hx⟩ := Series.at_complete (maximalIdeal R) f (z ∘ e.symm)
    (fun i ↦ equations_le.mp hz _)
  haveI := Filtration.series_complete (A:=A) (σ:=σ)
  haveI := Filtration.series_noetherian (A:=A) (σ:=σ)
  haveI := Polar.residue_series (τ:=σ) (Λ:=A)
  haveI := toward_finite g
  have h₁ : Ideal.map f (maximalIdeal A) ≤ Ideal.map g (maximalIdeal S) := by
    rw [show f = g.comp (C σ A) from (RingHom.ext hg).symm,← Ideal.map_map]
    apply Ideal.map_mono
    apply Ideal.map_le_iff_le_comap.mpr
    exact (Variables.closed_ideal (σ:=σ) (A:=A)).symm.le
  have h₂ : equations z ≤ Ideal.map g (maximalIdeal S) := by
    apply equations_le.mpr
    intro i
    simpa only [hx,Function.comp_apply,Equiv.symm_apply_apply] using
      Ideal.mem_map_of_mem g (variable_mem (L:=A) (e i))
  have hfin : g.Finite := by
    apply Series.finite_radical
    rw [Ideal.radical_eq_sInf]
    apply le_sInf
    intro P hp
    haveI := hp.2
    exact (hcut P ((sup_le h₁ h₂).trans hp.1)).symm.le
  obtain ⟨_,hdom,hn⟩ := RegularAscent.normal (regular_series (σ:=σ) ha)
  exact extension g (injective_of_dimension hd (series_bound hv e) g hfin) hfin

end BUFM.Geometry.FiniteResidueNormalization
end

end


-- RedGPadicCoefficients
section


/-! # Maps from the two prime coefficient rings -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.FiniteResidueNormalization
open Module IsLocalRing
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000

variable {A R : Type u} [CommRing A] [CommRing R] {K L : Type u} [Field K] [Field L]

open Polar
variable [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    {p : ℕ} [Fact p.Prime]

theorem padic_map (hp : (p : R) ∈ maximalIdeal R) :
    Nonempty (ULift.{u} ℤ_[p] →+* R) := by
  let m := maximalIdeal R
  have hn (n : ℕ) : ringChar (Lower m n) ∣ p^n := by
    apply ringChar.dvd
    rw [← map_natCast (πn m n),Nat.cast_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hp n)
  let j (n : ℕ) := ZMod.castHom (hn n) (Lower m n)
  let v (n : ℕ) := (PadicInt.toZModPow (p:=p) n).comp
    (ULift.ringEquiv (R:=ℤ_[p])).toRingHom
  let w (n : ℕ) : ULift.{u} ℤ_[p] →+* Lower m n := (j n).comp (v n)
  have h {a b : ℕ} (hab : a ≤ b) : (lower m hab).comp (w b) = w a := by
    let z := ZMod.castHom (pow_dvd_pow p hab) (ZMod (p^a))
    have h₁ : (lower m hab).comp (j b) = (j a).comp z := Subsingleton.elim _ _
    have h₂ : z.comp (v b) = v a := RingHom.ext fun x ↦
      PadicInt.cast_toZModPow a b hab x.down
    unfold w
    rw [← RingHom.comp_assoc,h₁,RingHom.comp_assoc,h₂]
  obtain ⟨f,_⟩ := Series.assemble m w h
  exact ⟨f⟩

omit [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R] in
theorem prime_map (hp : (p : R) = 0) : Nonempty (ULift.{u} (ZMod p) →+* R) :=
  ⟨(ZMod.castHom (ringChar.dvd hp) R).comp ULift.ringEquiv.toRingHom⟩

end BUFM.Geometry.FiniteResidueNormalization
end

end


-- RedGCompleteTransport
section


/-! # Completeness and residue finiteness under a change of universe -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.FiniteResidueNormalization
open Module IsLocalRing
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000

universe v
variable {A : Type u} {R : Type v} [CommRing A] [CommRing R] [IsLocalRing A] [IsLocalRing R]

theorem maximal (e : A ≃+* R) :
    Ideal.map e.toRingHom (maximalIdeal A) = maximalIdeal R := by
  rw [← eq_maximalIdeal
      (Ideal.comap_isMaximal_of_surjective e.toRingHom e.surjective (K:=maximalIdeal R)),
    Ideal.map_comap_of_surjective e.toRingHom e.surjective]

theorem powers (e : A ≃+* R) {x y : A} {n : ℕ} :
    x ≡ y [SMOD maximalIdeal A ^ n • (⊤ : Submodule A A)] ↔
      e x ≡ e y [SMOD maximalIdeal R ^ n • (⊤ : Submodule R R)] := by
  rw [SModEq.sub_mem,SModEq.sub_mem,← map_sub]
  change x - y ∈ (maximalIdeal A)^n • (⊤ : Ideal A) ↔
    e (x-y) ∈ (maximalIdeal R)^n • (⊤ : Ideal R)
  rw [Ideal.smul_eq_mul,Ideal.smul_eq_mul,Ideal.mul_top,Ideal.mul_top,
    ← maximal e,← Ideal.map_pow,Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
  exact ⟨fun h ↦ ⟨_,h,rfl⟩,fun ⟨z,hz,h⟩ ↦ e.injective h ▸ hz⟩

theorem complete [IsNoetherianRing A] (e : A ≃+* R)
    [IsAdicComplete (maximalIdeal R) R] : IsAdicComplete (maximalIdeal A) A := by
  haveI := IsHausdorff.of_isLocalRing (maximalIdeal A) A (maximalIdeal.isMaximal A).ne_top
  haveI : IsPrecomplete (maximalIdeal A) A := by
    constructor
    intro f hf
    obtain ⟨z,hz⟩ := IsPrecomplete.prec (I:=maximalIdeal R) (M:=R) inferInstance
      (f:=e ∘ f) (fun h ↦ (powers e).mp (hf h))
    exact ⟨e.symm z,fun n ↦ (powers e).mpr (by rw [e.apply_symm_apply];exact hz n)⟩
  exact IsAdicComplete.mk

theorem residue_finite [Finite (ResidueField R)] (e : A ≃+* R) :
    Finite (ResidueField A) := by
  haveI := IsLocalHom.of_surjective e.toRingHom e.surjective
  exact Finite.of_injective (ResidueField.map e.toRingHom) (ResidueField.map e.toRingHom).injective

end BUFM.Geometry.FiniteResidueNormalization
end

end


-- RedGNormalization
section


/-! # Finite normalization for complete local domains with finite residue field -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.FiniteResidueNormalization
open Module IsLocalRing
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000


open Parameters Parameters.Punctured
variable {A R : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsLocalRing A]
    [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
    [Finite (ResidueField R)] [IsAdicComplete (maximalIdeal R) R] {p : ℕ} [Fact p.Prime]

theorem principal_base {x : A}
    (hx : x ≠ 0) (he : maximalIdeal A = Ideal.span {x}) : RegularLocal A := by
  have hr : FlatCut.RegularMod (⊥ : Ideal A) x := fun _ h ↦
    Ideal.mem_bot.mpr ((mul_eq_zero.mp (Ideal.mem_bot.mp (FlatCut.mem_colon.mp h))).resolve_right hx)
  apply Syzygy.regular_across hr
  rw [← he]
  letI : Field (A ⧸ maximalIdeal A) := Ideal.Quotient.field _
  exact Syzygy.regular_at_field (isField_iff_maximalIdeal_eq.mp (Field.toIsField _))

theorem positive_height {P : Ideal A} [P.IsPrime] {x : A} (hx : x ≠ 0)
    (hp : x ∈ P) : (1 : ℕ∞) ≤ P.primeHeight := by
  have h : (⊥ : Ideal A) < P :=
    lt_of_le_of_ne bot_le (fun he ↦ hx (Ideal.mem_bot.mp (he.symm ▸ hp)))
  haveI : (⊥ : Ideal A).IsPrime := Ideal.bot_prime
  have hh := Ideal.primeHeight_add_one_le_of_lt h
  exact le_trans (le_add_of_nonneg_left (bot_le : (0 : ℕ∞) ≤ _)) hh

theorem equal_case (hp : (p : R) = 0) : Module.Finite R (Canonical.closure R) := by
  let A := ULift.{u} (ZMod p)
  let e : A ≃+* ZMod p := ULift.ringEquiv
  haveI := IsLocalRing.of_surjective' e.symm.toRingHom e.symm.surjective
  haveI := isNoetherianRing_of_surjective _ _ e.symm.toRingHom e.symm.surjective
  have hm : maximalIdeal A = ⊥ := by
    rw [← maximal e.symm,isField_iff_maximalIdeal_eq.mp (Field.toIsField _),Ideal.map_bot]
  haveI : IsAdicComplete (maximalIdeal A) A := by rw [hm];infer_instance
  haveI : Finite (ResidueField A) := Finite.of_surjective (residue A) residue_surjective
  obtain ⟨f⟩ := prime_map hp
  obtain ⟨d,hd⟩ := HeightBound.finite_dimension (R:=R)
  apply from_parameters (n:=d) (d:=0) (v:=Fin.elim0) f (Syzygy.regular_at_field hm)
  · rw [FlatCut.empty_equations,hm]
  · rwa [zero_add]
  · intro P _ _ _
    rw [Nat.cast_zero]
    exact bot_le

theorem mixed_case (hp : (p : R) ∈ maximalIdeal R) (hn : (p : R) ≠ 0) :
    Module.Finite R (Canonical.closure R) := by
  let A := ULift.{u} ℤ_[p]
  let e : A ≃+* ℤ_[p] := ULift.ringEquiv
  haveI := IsLocalRing.of_surjective' e.symm.toRingHom e.symm.surjective
  haveI := isNoetherianRing_of_surjective _ _ e.symm.toRingHom e.symm.surjective
  haveI := Function.Injective.isDomain e.toRingHom e.injective
  haveI := complete e
  haveI : Finite (ResidueField ℤ_[p]) := Finite.of_injective
    (PadicInt.residueField (p:=p)) PadicInt.residueField.injective
  haveI := residue_finite e
  have hm : maximalIdeal A = Ideal.span {(p : A)} := by
    rw [← maximal e.symm,PadicInt.maximalIdeal_eq_span_p,Ideal.map_span,
      Set.image_singleton,map_natCast]
  obtain ⟨f⟩ := padic_map hp
  have hna : (p : A) ≠ 0 := fun h ↦ hn (by rw [← map_natCast f,h,map_zero])
  obtain ⟨d,hd⟩ := HeightBound.finite_dimension (R:=R)
  have hh := positive_height hn hp
  rw [max_height hd] at hh
  have h1 : 1 ≤ d := by exact_mod_cast hh
  apply from_parameters (d:=1) (n:=d-1) (v:=fun _ ↦ (p : A)) f (principal_base hna hm)
  · rw [hm,equations,Set.range_const]
  · rwa [show 1+(d-1)=d by omega]
  · intro P _ hP _
    rw [Nat.cast_one]
    apply positive_height hn
    exact hP (by rw [hm,Ideal.map_span,Set.image_singleton,map_natCast]
                 exact Ideal.subset_span (Set.mem_singleton _))

theorem finite : Module.Finite R (Canonical.closure R) := by
  obtain ⟨p,hp⟩ := CharP.exists (ResidueField R)
  haveI : Fact p.Prime := ⟨CharP.char_is_prime (ResidueField R) p⟩
  have hm : (p : R) ∈ maximalIdeal R := (residue_eq_zero_iff _).mp
    (by rw [map_natCast];exact CharP.cast_eq_zero _ _)
  by_cases hn : (p : R) = 0
  · exact equal_case hn
  exact mixed_case hm hn

theorem normalizations : Normalizations.{u} := fun A _ _ _ _ _ _ ↦ Canonical.from_finite A finite

theorem pass (h : Normalizations.{u}) : Normalizations.{u} := h

#print axioms normalizations

end BUFM.Geometry.FiniteResidueNormalization
end

end


-- RedGDescent
section





/-! # Regularity descends through faithfully flat homomorphisms -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.SeriesFibres
open Module IsLocalRing
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000


open Conormal Fibres RegularAscent Syzygy
variable {A B U T : Type u} [CommRing A] [CommRing B] [CommRing U] [CommRing T]
    {E K L : Type u} [Field E] [Field K] [Field L]
variable {M : Type u} [AddCommGroup M] [Module A M] {n : ℕ}

theorem descend_flat [Algebra A B] [FaithfullyFlat A B]
    [Module.Flat B (B ⊗[A] M)] : Module.Flat A M := by
  haveI := Module.Flat.trans A B (B ⊗[A] M)
  apply Module.Flat.iff_lTensor_preserves_injective_linearMap.mpr
  intro P Q _ _ _ _ f hf
  apply (FaithfullyFlat.lTensor_injective_iff_injective A B _).mp
  have he : (f.lTensor M).lTensor B =
      (TensorProduct.assoc A B M Q).toLinearMap ∘ₗ f.lTensor (B ⊗[A] M) ∘ₗ
        (TensorProduct.assoc A B M P).symm.toLinearMap := by
    ext b m p
    rfl
  rw [he]
  exact (TensorProduct.assoc A B M Q).injective.comp
    ((Module.Flat.lTensor_preserves_injective_linearMap f hf).comp
      (TensorProduct.assoc A B M P).symm.injective)

theorem descend_bound [Algebra A B] [FaithfullyFlat A B] [IsNoetherianRing A]
    [IsNoetherianRing B] [Module.Finite A M]
    (h : Bound B n (B ⊗[A] M)) : Bound A n M := by
  induction n generalizing M with
  | zero =>
    haveI := bound_zero.mp h
    haveI := descend_flat (A:=A) (B:=B) (M:=M)
    haveI : FinitePresentation A M := Module.finitePresentation_of_finite A M
    exact bound_zero.mpr Module.Flat.projective_of_finitePresentation
  | succ n ih =>
    obtain ⟨d,f,hf⟩ := Module.Finite.exists_fin' A M
    apply Bound.up f hf
    apply ih
    have hi : Function.Injective ((LinearMap.ker f).subtype.baseChange B) :=
      Module.Flat.lTensor_preserves_injective_linearMap _ (Submodule.injective_subtype _)
    exact (h.down (f.baseChange B) (f.lTensor_surjective B hf)).congr
      (changeKernel B f hf hi).symm

theorem descend_local [IsLocalRing A] [IsNoetherianRing A] [IsLocalRing B]
    {f : A →+* B} (hf : Flat f) (hl : IsLocalHom f) (hr : RegularLocal B) :
    RegularLocal A := by
  letI := f.toAlgebra
  haveI : Module.Flat A B := hf
  haveI : IsLocalHom (algebraMap A B) := hl
  haveI : FaithfullyFlat A B := FaithfullyFlat.of_flat_of_isLocalHom
  obtain ⟨hn,hs,n,hd,v,hv⟩ := hr
  haveI := hn
  exact criterion (R:=A) (n:=n) (descend_bound (B:=B) (resolve hd v hv))

theorem descend [Algebra A B] [FaithfullyFlat A B] [IsNoetherianRing A]
    (h : Everywhere B) : Everywhere A := by
  intro P hp
  haveI : IsNoetherianRing (Localization.AtPrime P) :=
    IsLocalization.isNoetherianRing P.primeCompl _ inferInstance
  obtain ⟨Q,hQ,he⟩ := Ideal.exists_isPrime_liesOver_of_faithfullyFlat (B:=B) P
  have hf : Flat (algebraMap A B) := by
    unfold Flat
    rw [show (algebraMap A B).toAlgebra = (inferInstance : Algebra A B) from
      Algebra.algebra_ext _ _ (fun _ ↦ rfl)]
    infer_instance
  have he' : P = Ideal.comap (algebraMap A B) Q := he.over
  subst P
  obtain ⟨hf',hl,_⟩ := at_local_maps hf Q
  exact descend_local hf' hl (h Q)

end BUFM.Geometry.SeriesFibres
end

end


-- RedGSeriesRelations
section


/-! # Relations for the extension of a finite coefficient algebra to formal series -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.SeriesFibres
open Module IsLocalRing
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000


open Conormal Fibres RegularAscent Syzygy
variable {A B U T : Type u} [CommRing A] [CommRing B] [CommRing U] [CommRing T]
    {E K L : Type u} [Field E] [Field K] [Field L]
open MvPowerSeries
variable {σ : Type u} {f : A →+* B} {j : B →+* U} {i : MvPowerSeries σ A →+* U}
    {n : ℕ} {v : Fin n → B}

theorem generators {M : Type u} [AddCommGroup M] [Module A M] [Module.Finite A M] :
    ∃ n : ℕ, ∃ v : Fin n → M, ∀ x : M, ∃ c : Fin n → A, (∑ a, c a • v a) = x := by
  obtain ⟨n,v,hv⟩ := Module.Finite.exists_fin (R:=A) (M:=M)
  exact ⟨n,v,fun x ↦ (Submodule.mem_span_range_iff_exists_fun A).mp (by rw [hv];trivial)⟩

theorem combine (hf : f.Finite) :
    ∃ n : ℕ, ∃ v : Fin n → B, ∀ x : B, ∃ c : Fin n → A,
      (∑ a, v a * f (c a)) = x := by
  letI := f.toAlgebra
  haveI : Module.Finite A B := hf
  obtain ⟨n,v,hv⟩ := generators (A:=A) (M:=B)
  refine ⟨n,v,fun x ↦ ?_⟩
  obtain ⟨c,hc⟩ := hv x
  exact ⟨c,(Finset.sum_congr rfl fun a _ ↦ mul_comm _ _).trans hc⟩

theorem lift_coefficients (hv : ∀ x : B, ∃ c : Fin n → A, (∑ a, v a * f (c a)) = x)
    (x : MvPowerSeries σ B) :
    ∃ w : Fin n → MvPowerSeries σ A, (∑ a, C σ B (v a) * map σ f (w a)) = x := by
  choose c hc using fun d ↦ hv (coeff B d x)
  refine ⟨fun a d ↦ c d a,MvPowerSeries.ext fun d ↦ ?_⟩
  simp only [map_sum,coeff_C_mul,coeff_map]
  exact hc d

theorem lift_relations [IsNoetherianRing A] (w : Fin n → MvPowerSeries σ A)
    (hw : (∑ a, C σ B (v a) * map σ f (w a)) = 0) :
    ∃ m : ℕ, ∃ r : Fin m → Fin n → A, ∃ b : Fin m → MvPowerSeries σ A,
      (∀ s, (∑ a, v a * f (r s a)) = 0) ∧
      (∀ a, (∑ s, C σ A (r s a) * b s) = w a) := by
  letI := f.toAlgebra
  let g := Fintype.linearCombination A v
  have he (c : Fin n → A) : g c = ∑ a, v a * f (c a) := by
    rw [Fintype.linearCombination_apply]
    exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
  let u (d : σ →₀ ℕ) : LinearMap.ker g := ⟨fun a ↦ coeff A d (w a),by
    rw [LinearMap.mem_ker,he]
    simpa only [map_sum,coeff_C_mul,coeff_map,map_zero] using congrArg (coeff B d) hw⟩
  obtain ⟨m,r,hr⟩ := generators (A:=A) (M:=LinearMap.ker g)
  choose b hb using fun d ↦ hr (u d)
  refine ⟨m,fun s ↦ (r s).val,fun s d ↦ b d s,fun s ↦ ?_,fun a ↦ ?_⟩
  · rw [← he]
    exact (r s).property
  · apply MvPowerSeries.ext
    intro d
    have hh := congrFun (congrArg (LinearMap.ker g).subtype (hb d)) a
    simp only [map_sum,LinearMap.map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hh
    simp only [map_sum,coeff_C_mul]
    exact (Finset.sum_congr rfl fun s _ ↦ mul_comm _ _).trans hh

end BUFM.Geometry.SeriesFibres
end

end


-- RedGSeriesPushout
section


/-! # Base change of formal series along a finite ring homomorphism -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.SeriesFibres
open Module IsLocalRing
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000


open Conormal Fibres RegularAscent Syzygy
variable {A B U T : Type u} [CommRing A] [CommRing B] [CommRing U] [CommRing T]
    {E K L : Type u} [Field E] [Field K] [Field L]
open MvPowerSeries
variable {σ : Type u} {f : A →+* B} {j : B →+* U} {i : MvPowerSeries σ A →+* U}
    {n : ℕ} {v : Fin n → B}

theorem transport {g : A →+* T} {u : T →+* U} {V : Type u} [CommRing V]
    {a : B →+* V} {b : T →+* V} (h : Pushout f g j u)
    (e : U ≃+* V) (he : ∀ x, e (j x) = a x) (he' : ∀ y, e (u y) = b y) :
    Pushout f g a b := by
  refine ⟨fun x ↦ by rw [← he,← he',h.comm],?_⟩
  intro W _ α β hc
  obtain ⟨φ,hφ,hu⟩ := h.univ α β hc
  refine ⟨φ.comp e.symm.toRingHom,
    ⟨fun x ↦ by rw [← he];exact (congrArg φ (e.symm_apply_apply _)).trans (hφ.1 x),
     fun y ↦ by rw [← he'];exact (congrArg φ (e.symm_apply_apply _)).trans (hφ.2 y)⟩,?_⟩
  rintro ψ ⟨hψ,hψ'⟩
  have ht : ψ.comp e.toRingHom = φ := hu _
    ⟨fun x ↦ (congrArg ψ (he x)).trans (hψ x),fun y ↦ (congrArg ψ (he' y)).trans (hψ' y)⟩
  rw [← ht]
  exact RingHom.ext fun x ↦ congrArg ψ (e.apply_symm_apply x).symm

theorem tensor_series (h : Pushout f (C σ A) j i)
    (hv : ∀ x : B, ∃ c : Fin n → A, (∑ a, v a * f (c a)) = x)
    (t : U) : ∃ w : Fin n → MvPowerSeries σ A, (∑ a, j (v a) * i (w a)) = t := by
  refine RegularAscent.induction h (C:=fun t ↦
    ∃ w : Fin n → MvPowerSeries σ A, (∑ a, j (v a) * i (w a)) = t) ?_ ?_ ?_ t
  · exact ⟨0,by simp⟩
  · intro x y
    obtain ⟨c,hc⟩ := hv x
    refine ⟨fun a ↦ C σ A (c a) * y,?_⟩
    rw [← hc,map_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [map_mul,map_mul,h.comm,mul_assoc]
  · rintro x y ⟨w,rfl⟩ ⟨w',rfl⟩
    exact ⟨fun a ↦ w a + w' a,by simp only [map_add,mul_add,Finset.sum_add_distrib]⟩

theorem finite_change [IsNoetherianRing A] (hf : f.Finite) (σ : Type u) :
    Pushout f (C σ A) (C σ B) (map σ f) := by
  obtain ⟨U,_,j,i,h⟩ := exists_pushout f (C σ A)
  obtain ⟨φ,⟨hφ,hφ'⟩,_⟩ := h.univ (C σ B) (map σ f) (fun a ↦ (map_C f a).symm)
  obtain ⟨n,v,hv⟩ := combine hf
  have hs : Function.Surjective φ := by
    intro t
    obtain ⟨w,hw⟩ := lift_coefficients hv t
    exact ⟨∑ a, j (v a) * i (w a),by simp only [map_sum,map_mul,hφ,hφ'];exact hw⟩
  have hi : Function.Injective φ := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨w,rfl⟩ := tensor_series h hv x
    simp only [map_sum,map_mul,hφ,hφ'] at hx
    obtain ⟨m,r,b,hr,hb⟩ := lift_relations w hx
    simp_rw [← hb,map_sum,map_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro s _
    simp_rw [← mul_assoc,← h.comm,← map_mul]
    rw [← Finset.sum_mul,← map_sum,hr,map_zero,zero_mul]
  exact transport h (RingEquiv.ofBijective φ ⟨hi,hs⟩) hφ hφ'

end BUFM.Geometry.SeriesFibres
end

end


-- RedGSeparableFibre
section


/-! # Extension of a regular generic fibre to a separable field -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.SeriesFibres
open Module IsLocalRing
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000


open Conormal Fibres RegularAscent Syzygy
variable {A B U T : Type u} [CommRing A] [CommRing B] [CommRing U] [CommRing T]
    {E K L : Type u} [Field E] [Field K] [Field L]
open scoped nonZeroDivisors
open Fibres.Change TameGeometry.TensorCompletion

theorem field_descent [IsNoetherianRing U] {k : K →+* E} {r : K →+* U}
    {j : U →+* T} {i : E →+* T} (h : Pushout r k j i) (hr : Everywhere T) :
    Everywhere U := by
  letI := k.toAlgebra
  letI := r.toAlgebra
  obtain ⟨e⟩ := pushout_equiv h (ordinary (Λ:=K) (R:=U) (K:=E))
  exact descend (B:=U ⊗[K] E) (Everywhere.transport e hr)

variable [IsDomain A] [Algebra A K] [IsFractionRing A K]
    [Algebra K E] [FiniteDimensional K E] [Algebra.IsSeparable K E]

theorem over_fraction {r : A →+* L} {j : E →+* T} {i : L →+* T}
    (h : Pushout ((algebraMap K E).comp (algebraMap A K)) r j i) : Everywhere T := by
  intro P hp
  haveI : Nontrivial T := ⟨⟨1,0,fun h ↦ (Ideal.ne_top_iff_one P).mp hp.ne_top (by rw [h];exact P.zero_mem)⟩⟩
  have hi : Function.Injective r := by
    intro x y he
    apply IsFractionRing.injective A K
    apply (algebraMap K E).injective
    apply j.injective
    exact (h.comm x).trans ((congrArg i he).trans (h.comm y).symm)
  let g := IsFractionRing.lift (K:=K) hi
  letI := g.toAlgebra
  have ht : Pushout (algebraMap K E) g j i := by
    have he : j.comp (algebraMap K E) = i.comp g := by
      apply IsLocalization.ringHom_ext A⁰
      exact RingHom.ext fun x ↦ (h.comm x).trans (congrArg i
        (IsFractionRing.lift_algebraMap (K:=K) hi x).symm)
    refine ⟨fun x ↦ RingHom.congr_fun he x,?_⟩
    intro W _ a b hab
    exact h.univ a b fun x ↦ (hab (algebraMap A K x)).trans
      (congrArg b (IsFractionRing.lift_algebraMap (K:=K) hi x))
  haveI : Algebra.Etale K E := ⟨Algebra.FormallyEtale.of_isSeparable K E,
    (Algebra.FinitePresentation.of_finiteType).mp inferInstance⟩
  haveI : Algebra.Smooth K E := ⟨inferInstance,inferInstance⟩
  obtain ⟨e⟩ := pushout_equiv (ordinary (Λ:=K) (R:=L) (K:=E)) (swap ht)
  exact Everywhere.transport e (smooth_field L _) P

omit [IsDomain A] [Algebra A K] [IsFractionRing A K] [Algebra K E]
    [FiniteDimensional K E] [Algebra.IsSeparable K E] in
theorem flat_algebra [Algebra A B] [Module.Flat A B] : Flat (algebraMap A B) := by
  unfold Flat
  rw [show (algebraMap A B).toAlgebra = (inferInstance : Algebra A B) from
    Algebra.algebra_ext _ _ (fun _ ↦ rfl)]
  infer_instance

theorem separable [IsNoetherianRing B] {f : A →+* B} {j : B →+* T}
    {i : E →+* T} (h : Pushout f ((algebraMap K E).comp (algebraMap A K)) j i)
    (hr : Everywhere B) : Everywhere T := by
  haveI := (denominators h
    (Incidence.FiniteFibre.denominators A K (fun r ↦ ⟨r,rfl⟩))).noetherian
  haveI : Module.Flat A K := IsLocalization.flat K A⁰
  apply along_fibres (base_flat (swap h) (Ordinary.flat_comp flat_algebra flat_algebra)) hr
  intro P _ D _ r s ht
  exact over_fraction (swap (paste h (swap ht)))

end BUFM.Geometry.SeriesFibres
end

end


-- RedGGenericFibre
section


/-! # Generic fibres over a complete regular base with finite residue field

After scalar extension along a power of Frobenius, a finite field
extension factors through its separable closure. Frobenius on the base
is finite, so this twist commutes with forming formal series. Faithful
flatness then descends regularity to the original generic fibre. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.SeriesFibres
open Module IsLocalRing
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000


open Conormal Fibres RegularAscent Syzygy
variable {A B U T : Type u} [CommRing A] [CommRing B] [CommRing U] [CommRing T]
    {E K L : Type u} [Field E] [Field K] [Field L]
open MvPowerSeries FiniteResidueNormalization
variable [IsNoetherianRing A] [IsLocalRing A] [Finite (ResidueField A)]
    [IsAdicComplete (maximalIdeal A) A] {σ : Type u} [Fintype σ]

theorem generic_fibre [IsDomain A] [Algebra A K] [IsFractionRing A K]
    [Algebra K E] [FiniteDimensional K E] (hr : RegularLocal A)
    {j : MvPowerSeries σ A →+* T} {i : E →+* T}
    (h : Pushout (C σ A) ((algebraMap K E).comp (algebraMap A K)) j i) :
    Everywhere T := by
  haveI := Series.Variables.noetherian (A:=A) (σ:=σ)
  haveI := (denominators h
    (Incidence.FiniteFibre.denominators A K (fun r ↦ ⟨r,rfl⟩))).noetherian
  let L := separableClosure K E
  obtain ⟨q,hq⟩ := ExpChar.exists A
  haveI : ExpChar K q := expChar_of_injective_ringHom (IsFractionRing.injective A K) q
  haveI : ExpChar E q := expChar_of_injective_ringHom (algebraMap K E).injective q
  obtain ⟨n,hn⟩ := common_exponent (K:=K) (L:=E) q
  let t : E →+* L := (iterateFrobenius E q n).codRestrict L.toSubring hn
  obtain ⟨V,_,p,r,hv⟩ := exists_pushout i t
  apply field_descent hv
  have hg := paste (swap h) (swap hv)
  have he : t.comp ((algebraMap K E).comp (algebraMap A K)) =
      ((algebraMap K L).comp (algebraMap A K)).comp (iterateFrobenius A q n) := by
    refine RingHom.ext fun a ↦ Subtype.ext ?_
    change (algebraMap K E (algebraMap A K a)) ^ q ^ n =
      algebraMap K E (algebraMap A K (a ^ q ^ n))
    rw [map_pow,map_pow]
  rw [he] at hg
  obtain ⟨b,hb⟩ := cancel (finite_change (finite_frobenius q n) σ) hg
  exact separable (swap hb) (fun P _ ↦ Syzygy.localization (regular_series hr) P)

end BUFM.Geometry.SeriesFibres
end

end


-- RedGParameterRing
section


/-! # A finite injective map from a complete regular parameter ring -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.SeriesFibres
open Module IsLocalRing
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000


open FiniteResidueNormalization
def HasBase (R : Type u) [CommRing R] : Prop :=
  ∃ (B : Type u) (_ : CommRing B) (_ : IsDomain B) (_ : IsNoetherianRing B)
    (_ : IsLocalRing B) (_ : Finite (ResidueField B)) (_ : IsAdicComplete (maximalIdeal B) B)
    (g : B →+* R), RegularLocal B ∧ Function.Injective g ∧ g.Finite

section
variable {A R : Type u} [CommRing A] [CommRing R] {K L : Type u} [Field K] [Field L]

open Parameters Parameters.Punctured Series MvPowerSeries
variable [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
    [Finite (ResidueField R)] [IsAdicComplete (maximalIdeal R) R]
    [IsLocalRing A] [IsNoetherianRing A] [Finite (ResidueField A)]
    [IsAdicComplete (maximalIdeal A) A] {n d : ℕ}

theorem from_parameters (f : A →+* R) (ha : RegularLocal A)
    {v : Fin d → A} (hv : maximalIdeal A = equations v)
    (hd : ringKrullDim R = ↑(d+n)) (hl : Lower (Ideal.map f (maximalIdeal A)) d) :
    HasBase R := by
  obtain ⟨z,hz,hcut⟩ := cut (k:=n) hd hl le_rfl
  let σ := ULift.{u} (Fin n)
  let e : Fin n ≃ σ := Equiv.ulift.symm
  let S := MvPowerSeries σ A
  obtain ⟨g,hg,hx⟩ := Series.at_complete (maximalIdeal R) f (z ∘ e.symm)
    (fun i ↦ equations_le.mp hz _)
  haveI := Filtration.series_complete (A:=A) (σ:=σ)
  haveI := Filtration.series_noetherian (A:=A) (σ:=σ)
  haveI := Polar.residue_series (τ:=σ) (Λ:=A)
  haveI := toward_finite g
  have h₁ : Ideal.map f (maximalIdeal A) ≤ Ideal.map g (maximalIdeal S) := by
    rw [show f = g.comp (C σ A) from (RingHom.ext hg).symm,← Ideal.map_map]
    apply Ideal.map_mono
    apply Ideal.map_le_iff_le_comap.mpr
    exact (Variables.closed_ideal (σ:=σ) (A:=A)).symm.le
  have h₂ : equations z ≤ Ideal.map g (maximalIdeal S) := by
    apply equations_le.mpr
    intro i
    simpa only [hx,Function.comp_apply,Equiv.symm_apply_apply] using
      Ideal.mem_map_of_mem g (variable_mem (L:=A) (e i))
  have hfin : g.Finite := by
    apply Series.finite_radical
    rw [Ideal.radical_eq_sInf]
    apply le_sInf
    intro P hp
    haveI := hp.2
    exact (hcut P ((sup_le h₁ h₂).trans hp.1)).symm.le
  obtain ⟨_,hdom,hn⟩ := RegularAscent.normal (regular_series (σ:=σ) ha)
  exact ⟨S,inferInstance,hdom,inferInstance,inferInstance,inferInstance,inferInstance,
    g,regular_series ha,injective_of_dimension hd (series_bound hv e) g hfin,hfin⟩


end

open Parameters Parameters.Punctured
variable {A R : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsLocalRing A]
    [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
    [Finite (ResidueField R)] [IsAdicComplete (maximalIdeal R) R] {p : ℕ} [Fact p.Prime]


theorem equal_case (hp : (p : R) = 0) : HasBase R := by
  let A := ULift.{u} (ZMod p)
  let e : A ≃+* ZMod p := ULift.ringEquiv
  haveI := IsLocalRing.of_surjective' e.symm.toRingHom e.symm.surjective
  haveI := isNoetherianRing_of_surjective _ _ e.symm.toRingHom e.symm.surjective
  have hm : maximalIdeal A = ⊥ := by
    rw [← maximal e.symm,isField_iff_maximalIdeal_eq.mp (Field.toIsField _),Ideal.map_bot]
  haveI : IsAdicComplete (maximalIdeal A) A := by rw [hm];infer_instance
  haveI : Finite (ResidueField A) := Finite.of_surjective (residue A) residue_surjective
  obtain ⟨f⟩ := prime_map hp
  obtain ⟨d,hd⟩ := HeightBound.finite_dimension (R:=R)
  apply from_parameters (n:=d) (d:=0) (v:=Fin.elim0) f (Syzygy.regular_at_field hm)
  · rw [FlatCut.empty_equations,hm]
  · rwa [zero_add]
  · intro P _ _ _
    rw [Nat.cast_zero]
    exact bot_le

theorem mixed_case (hp : (p : R) ∈ maximalIdeal R) (hn : (p : R) ≠ 0) :
    HasBase R := by
  let A := ULift.{u} ℤ_[p]
  let e : A ≃+* ℤ_[p] := ULift.ringEquiv
  haveI := IsLocalRing.of_surjective' e.symm.toRingHom e.symm.surjective
  haveI := isNoetherianRing_of_surjective _ _ e.symm.toRingHom e.symm.surjective
  haveI := Function.Injective.isDomain e.toRingHom e.injective
  haveI := complete e
  haveI : Finite (ResidueField ℤ_[p]) := Finite.of_injective
    (PadicInt.residueField (p:=p)) PadicInt.residueField.injective
  haveI := residue_finite e
  have hm : maximalIdeal A = Ideal.span {(p : A)} := by
    rw [← maximal e.symm,PadicInt.maximalIdeal_eq_span_p,Ideal.map_span,
      Set.image_singleton,map_natCast]
  obtain ⟨f⟩ := padic_map hp
  have hna : (p : A) ≠ 0 := fun h ↦ hn (by rw [← map_natCast f,h,map_zero])
  obtain ⟨d,hd⟩ := HeightBound.finite_dimension (R:=R)
  have hh := positive_height hn hp
  rw [max_height hd] at hh
  have h1 : 1 ≤ d := by exact_mod_cast hh
  apply from_parameters (d:=1) (n:=d-1) (v:=fun _ ↦ (p : A)) f (principal_base hna hm)
  · rw [hm,equations,Set.range_const]
  · rwa [show 1+(d-1)=d by omega]
  · intro P _ hP _
    rw [Nat.cast_one]
    apply positive_height hn
    exact hP (by rw [hm,Ideal.map_span,Set.image_singleton,map_natCast]
                 exact Ideal.subset_span (Set.mem_singleton _))

theorem has_base : HasBase R := by
  obtain ⟨p,hp⟩ := CharP.exists (ResidueField R)
  haveI : Fact p.Prime := ⟨CharP.char_is_prime (ResidueField R) p⟩
  have hm : (p : R) ∈ maximalIdeal R := (residue_eq_zero_iff _).mp
    (by rw [map_natCast];exact CharP.cast_eq_zero _ _)
  by_cases hn : (p : R) = 0
  · exact equal_case hn
  exact mixed_case hm hn



end BUFM.Geometry.SeriesFibres
end

end
