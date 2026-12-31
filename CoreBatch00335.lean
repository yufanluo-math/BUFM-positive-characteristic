import CoreBatch00332
import CoreBatch00329
import BUFM.FlagRing
import BUFM.JetCompletion
import BUFM.DomainProducts


-- Positive.VariableParameters
section



/-! # Regularity of the coordinate system over an arbitrary local base -/
noncomputable section
namespace BUFM.Series

universe u v w
set_option maxHeartbeats 1200000

open IsLocalRing MvPowerSeries Finset Geometry TameGeometry
open scoped Classical
namespace Variables

variable {A σ : Type u} [CommRing A] {n m : ℕ} {f g : MvPowerSeries σ A}
set_option maxHeartbeats 2600000

abbrev augmentation (σ A : Type u) [CommRing A] :=
  RingHom.ker (constantCoeff σ A)

theorem one_variable (i : σ) : (X i : MvPowerSeries σ A) ∈ augmentation σ A :=
  constantCoeff_X i

theorem augmentation_eq [Fintype σ] (e : Fin n ≃ σ) :
    augmentation σ A = equations (fun i ↦ X (e i)) := by
  refine le_antisymm ?_ (equations_le.mpr fun i ↦ one_variable _)
  intro f hf
  obtain ⟨g,hg⟩ := no_constant f hf
  rw [hg]
  apply Ideal.sum_mem
  intro i _
  apply Ideal.mul_mem_right
  exact Ideal.subset_span ⟨e.symm i,by simp⟩

theorem regular [Fintype σ] [Nontrivial A] (e : Fin n ≃ σ) :
    Sequence (fun i ↦ (X (e i) : MvPowerSeries σ A)) := by
  refine ⟨?_,?_⟩
  · rw [← augmentation_eq e]
    exact RingHom.ker_ne_top _
  intro i y hy
  let S := e '' Set.Iio i
  have he : Ideal.span ((fun i ↦ (X (e i) : MvPowerSeries σ A)) '' Set.Iio i) =
      restriction S A := by
    unfold S
    rw [← variable_ideal,Set.image_image]
  rw [he] at hy ⊢
  intro d hd
  have hv : avoid S (d + Finsupp.single (e i) 1) := by
    rintro _ ⟨j,hj,rfl⟩
    have h₀ := hd (e j) ⟨j,hj,rfl⟩
    rw [Finsupp.add_apply,h₀,Finsupp.single_eq_of_ne (e.injective.ne (ne_of_gt hj)),zero_add]
  have h := hy _ hv
  dsimp only at h
  rwa [X,coeff_add_mul_monomial,mul_one] at h

theorem constant_onto : Function.Surjective (constantCoeff σ A) :=
  fun a ↦ ⟨C σ A a,constantCoeff_C a⟩

theorem dimension [Fintype σ] [IsLocalRing A] [IsNoetherianRing (MvPowerSeries σ A)]
    (H : RegularTheory.{u}) (h : ringKrullDim A = n) :
    ringKrullDim (MvPowerSeries σ A) = ↑(n + Fintype.card σ) := by
  let e := (Fintype.equivFin σ).symm
  obtain ⟨d,hd,he⟩ := H.dimension _ (regular (A := A) e)
  rw [← augmentation_eq e,augmentation,
    ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective constant_onto),h] at hd
  have eq : n = d := by exact_mod_cast hd
  exact eq.symm ▸ he

end Variables
end BUFM.Series

end
end


-- Positive.CompleteInVariables
section


/-! # Completeness for the variable ideal without any completeness of coefficients -/
noncomputable section
namespace BUFM.Series

universe u v w
set_option maxHeartbeats 1200000

open IsLocalRing MvPowerSeries Finset Geometry TameGeometry
open scoped Classical
namespace Variables

variable {A σ : Type u} [CommRing A] {n m : ℕ} {f g : MvPowerSeries σ A}
set_option maxHeartbeats 2600000

def high (σ A : Type u) [CommRing A] (n : ℕ) : Ideal (MvPowerSeries σ A) where
  carrier := {f | ∀ d : σ →₀ ℕ, d.degree < n → coeff A d f = 0}
  zero_mem' := by intros d _; simp
  add_mem' := by
    intro x y hx hy d hd
    rw [map_add,hx _ hd,hy _ hd,zero_add]
  smul_mem' := by
    intro a y hy d hd
    rw [smul_eq_mul,coeff_mul]
    apply sum_eq_zero
    intro p hp
    rw [← mem_antidiagonal.mp hp,Finsupp.degree_add] at hd
    rw [hy p.2 (by omega),mul_zero]

theorem high_of_mem : augmentation σ A ^ n ≤ high σ A n := by
  induction n with
  | zero => exact fun _ _ _ hd ↦ (Nat.not_lt_zero _ hd).elim
  | succ n ih =>
    rw [pow_succ]
    apply Ideal.mul_le.mpr
    intro x hx y hy d hd
    rw [coeff_mul]
    apply sum_eq_zero
    intro p hp
    rw [← mem_antidiagonal.mp hp,Finsupp.degree_add] at hd
    by_cases ht : p.1.degree < n
    · rw [ih hx p.1 ht,zero_mul]
    rw [(Finsupp.degree_eq_zero_iff p.2).mp (by omega),coeff_zero_eq_constantCoeff_apply,
      show constantCoeff σ A y = 0 from hy,mul_zero]

theorem powers [Fintype σ] : augmentation σ A ^ n = high σ A n := by
  refine le_antisymm high_of_mem ?_
  induction n with
  | zero => simp
  | succ n ih =>
    intro f hf
    have sel (d : σ →₀ ℕ) (hd : coeff A d f ≠ 0) : ∃ i, d i ≠ 0 := by
      by_contra! he
      have hz : d = 0 := Finsupp.ext he
      exact hd (hf d (by simp [hz]))
    obtain ⟨g,hg,h₁⟩ := divide (f := f) _root_.id sel
    rw [hg,pow_succ']
    apply Ideal.sum_mem
    intro i _
    apply Ideal.mul_mem_mul (one_variable i)
    apply ih
    intro d hd
    rcases h₁ i d with h|h
    · exact h
    exact h.trans (hf _ (by rw [Finsupp.degree_add,Finsupp.degree_single]; omega))

theorem augmentation_complete [Fintype σ] :
    IsAdicComplete (augmentation σ A) (MvPowerSeries σ A) where
  haus' f hf := by
    apply MvPowerSeries.ext
    intro d
    have h := hf (d.degree+1)
    rw [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top,sub_zero,powers] at h
    exact (h d (Nat.lt_succ_self _)).trans (map_zero _).symm
  prec' x hx := by
    let y : MvPowerSeries σ A := fun d ↦ coeff A d (x (d.degree+1))
    refine ⟨y,fun n ↦ ?_⟩
    rw [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top,powers]
    intro d hd
    have h := hx (show d.degree + 1 ≤ n from hd)
    rw [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top,powers] at h
    have he := h d (Nat.lt_succ_self _)
    rw [map_sub,sub_eq_zero] at he ⊢
    exact he.symm

end Variables
end BUFM.Series

end
end


-- Positive.PolynomialAtVariables
section


/-! # The finite quotients for completion at the variable ideal -/
noncomputable section
namespace BUFM.Series

universe u v w
set_option maxHeartbeats 1200000

open IsLocalRing MvPowerSeries Finset Geometry TameGeometry
open scoped Classical
namespace Variables

variable {A σ : Type u} [CommRing A] {n m : ℕ} {f g : MvPowerSeries σ A}
set_option maxHeartbeats 2600000

abbrev polynomials (σ A : Type u) [CommRing A] :=
  Ideal.comap (includePolys σ A) (augmentation σ A)

theorem maps [Fintype σ] :
    Ideal.map (includePolys σ A) (polynomials σ A) = augmentation σ A := by
  apply le_antisymm Ideal.map_comap_le
  intro f hf
  obtain ⟨g,hg⟩ := Series.no_constant f hf
  rw [hg]
  apply Ideal.sum_mem
  intro i _
  apply Ideal.mul_mem_right
  rw [← include_var]
  apply Ideal.mem_map_of_mem
  change includePolys σ A (MvPolynomial.X i) ∈ augmentation σ A
  rw [include_var]
  exact one_variable i

variable [Fintype σ]

theorem approximate (g : MvPowerSeries σ A) (n : ℕ) :
    ∃ y, g - includePolys σ A y ∈ augmentation σ A ^ n := by
  induction n generalizing g with
  | zero => exact ⟨0,by rw [pow_zero,Ideal.one_eq_top]; trivial⟩
  | succ n ih =>
    obtain ⟨v,hv⟩ := Series.expand g
    choose p hp using fun i ↦ ih (v i)
    refine ⟨scalar σ (constantCoeff σ A g) + ∑ i, MvPolynomial.X i * p i,?_⟩
    rw [map_add,include_scalar,map_sum]
    nth_rw 1 [hv]
    rw [add_sub_add_left_eq_sub,← Finset.sum_sub_distrib,pow_succ']
    apply Ideal.sum_mem
    intro i _
    rw [map_mul,include_var,← mul_sub]
    exact Ideal.mul_mem_mul (one_variable i) (hp i)

theorem recovers (m : Ideal (MvPolynomial σ A)) (hm : Ideal.map (includePolys σ A) m =
    augmentation σ A) {n : ℕ} {q : MvPowerSeries σ A →+* MvPolynomial σ A ⧸ m^n}
    (hq : q.comp (includePolys σ A) = Ideal.Quotient.mk _) :
    RingHom.ker q = augmentation σ A ^ n := by
  have hk : augmentation σ A ^ n ≤ RingHom.ker q := by
    rw [← hm,← Ideal.map_pow,← Ideal.map_eq_bot_iff_le_ker,Ideal.map_map,hq,
      Ideal.map_eq_bot_iff_le_ker,Ideal.mk_ker]
  refine le_antisymm ?_ hk
  intro g hg
  obtain ⟨a,ha⟩ := approximate g n
  have he : a ∈ m^n := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [← hq,RingHom.comp_apply]
    have hv := RingHom.mem_ker.mp (hk ha)
    rwa [map_sub,RingHom.mem_ker.mp hg,zero_sub,neg_eq_zero] at hv
  have hy := Ideal.mem_map_of_mem (includePolys σ A) he
  rw [Ideal.map_pow,hm] at hy
  simpa using Ideal.add_mem _ ha hy

theorem jets (σ : Type u) [Fintype σ] :
    SameJets (includePolys σ A) (polynomials σ A) (augmentation σ A) := by
  intro n
  let π := Ideal.Quotient.mk (polynomials σ A ^ n)
  have small (i : σ) : IsNilpotent (π (MvPolynomial.X i)) := by
    have hv : MvPolynomial.X i ∈ polynomials σ A := by
      rw [polynomials,Ideal.mem_comap,include_var]
      exact one_variable i
    exact ⟨n,by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hv _)⟩
  obtain ⟨q,hc,hx⟩ := at_nilpotents (π.comp MvPolynomial.C) _ small
  have hq : q.comp (includePolys σ A) = π := by
    apply MvPolynomial.ringHom_ext
    · intro b
      rw [RingHom.comp_apply,includePolys,MvPolynomial.eval₂Hom_C,hc]
      rfl
    intro i
    rw [RingHom.comp_apply,include_var,hx]
  exact ⟨q,hq,recovers _ maps hq⟩



end Variables
end BUFM.Series

end
end


-- Positive.FlatOverCoefficients
section



/-! # Power series flatness by completion of the polynomial ring -/
noncomputable section
namespace BUFM.Series

universe u v w
set_option maxHeartbeats 1200000

open IsLocalRing MvPowerSeries Finset Geometry TameGeometry
open scoped Classical
namespace Variables

variable {A σ : Type u} [CommRing A] {n m : ℕ} {f g : MvPowerSeries σ A}
set_option maxHeartbeats 2600000

variable [Fintype σ] [IsNoetherianRing A]

theorem noetherian : IsNoetherianRing (MvPowerSeries σ A) := by
  letI := augmentation_complete (σ := σ) (A := A)
  exact Incidence.Completion.Initial.noetherian (jets (A := A) σ)

theorem inclusion_flat : Flat (includePolys σ A) := by
  letI := augmentation_complete (σ := σ) (A := A)
  obtain ⟨e,he⟩ := (jets (A := A) σ).equiv
  letI := (includePolys σ A).toAlgebra
  let a : AdicCompletion (polynomials σ A) (MvPolynomial σ A) ≃ₐ[MvPolynomial σ A]
      MvPowerSeries σ A := AlgEquiv.ofRingEquiv (f := e) he
  exact Module.Flat.of_linearEquiv a.symm.toLinearEquiv

theorem flat : Flat (C σ A) := by
  have he : C σ A = (includePolys σ A).comp MvPolynomial.C :=
    RingHom.ext fun a ↦ (include_scalar σ a).symm
  have ht : Flat (MvPolynomial.C : A →+* MvPolynomial σ A) := by
    rw [← MvPolynomial.algebraMap_eq]
    have aux : (algebraMap A (MvPolynomial σ A)).toAlgebra =
        (inferInstance : Algebra A (MvPolynomial σ A)) :=
      Algebra.algebra_ext _ _ (fun _ ↦ rfl)
    unfold Geometry.Flat
    simp only [aux]
    infer_instance
  rw [he]
  exact Ordinary.flat_comp ht inclusion_flat

theorem dimension_formula [IsLocalRing A] (H : RegularTheory.{u}) (h : ringKrullDim A = n) :
    ringKrullDim (MvPowerSeries σ A) = ↑(n + Fintype.card σ) := by
  letI := noetherian (σ := σ) (A := A)
  exact dimension H h

end Variables
end BUFM.Series

end
end


-- Positive.ReductionOfSeries
section


/-! # Reduction of power series modulo a finitely generated ideal -/
noncomputable section
namespace BUFM.Series

universe u v w
set_option maxHeartbeats 1200000

open IsLocalRing MvPowerSeries Finset Geometry TameGeometry
open scoped Classical
namespace Variables

variable {A σ : Type u} [CommRing A] {n m : ℕ} {f g : MvPowerSeries σ A}
set_option maxHeartbeats 2600000

variable {B : Type u} [CommRing B] {q : A →+* B}

theorem surjective (hq : Function.Surjective q) :
    Function.Surjective (MvPowerSeries.map σ q) := by
  intro g
  choose a ha using fun d ↦ hq (coeff B d g)
  exact ⟨fun d ↦ a d,MvPowerSeries.ext fun d ↦ by rw [coeff_map]; exact ha d⟩

theorem kernel [IsNoetherianRing A] (q : A →+* B) :
    RingHom.ker (MvPowerSeries.map σ q) = Ideal.map (C σ A) (RingHom.ker q) := by
  refine le_antisymm ?_ (Ideal.map_le_iff_le_comap.mpr ?_)
  · intro f hf
    obtain ⟨n,y,hy⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
      (IsNoetherian.noetherian (RingHom.ker q))
    have hy' : Ideal.span (Set.range y) = RingHom.ker q := hy
    have hc (d) : coeff A d f ∈ Ideal.span (Set.range y) := by
      rw [hy',RingHom.mem_ker,← coeff_map,RingHom.mem_ker.mp hf,map_zero]
    choose a ha using fun d ↦ Ideal.mem_span_range_iff_exists_fun.mp (hc d)
    let v (i : Fin n) : MvPowerSeries σ A := fun d ↦ a d i
    have hv : f = ∑ i, v i * C σ A (y i) := by
      apply MvPowerSeries.ext
      intro d
      rw [map_sum]
      simp_rw [coeff_mul_C]
      exact (ha d).symm
    rw [hv]
    apply Ideal.sum_mem
    intro i _
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hy' ▸ Ideal.subset_span ⟨i,rfl⟩))
  · intro a ha
    rw [Ideal.mem_comap,RingHom.mem_ker,map_C,RingHom.mem_ker.mp ha,map_zero]

end Variables
end BUFM.Series

end
end


-- Positive.ClosedPowerSeriesFibre
section


/-! # Regular closed fibre of a formal power series ring -/
noncomputable section
namespace BUFM.Series

universe u v w
set_option maxHeartbeats 1200000

open IsLocalRing MvPowerSeries Finset Geometry TameGeometry
open scoped Classical
namespace Variables

variable {A σ : Type u} [CommRing A] {n m : ℕ} {f g : MvPowerSeries σ A}
set_option maxHeartbeats 2600000

theorem transfer {B : Type u} [CommRing B] (e : A ≃+* B) (hr : RegularLocal A) :
    RegularLocal B := by
  obtain ⟨hn,hl,d,hd,x,hx⟩ := hr
  letI : Nontrivial B := e.symm.toEquiv.nontrivial
  letI := IsLocalRing.of_surjective' e.toRingHom e.surjective
  refine ⟨isNoetherianRing_of_surjective A B e.toRingHom e.surjective,inferInstance,d,
    (ringKrullDim_eq_of_ringEquiv e).symm.trans hd,e.toRingHom ∘ x,?_⟩
  rw [← equations_map,← hx,← eq_maximalIdeal
    (Ideal.comap_isMaximal_of_surjective e.toRingHom e.surjective (K := maximalIdeal B)),
    Ideal.map_comap_of_surjective e.toRingHom e.surjective]

theorem regular_field (H : RegularTheory.{u}) {k : Type u} [Field k] [Fintype σ] :
    RegularLocal (MvPowerSeries σ k) := by
  have hd : ringKrullDim k = ↑(0 : ℕ) := by
    rw [Nat.cast_zero]
    exact Order.krullDim_eq_zero_of_unique
  let e := (Fintype.equivFin σ).symm
  refine ⟨noetherian,inferInstance,Fintype.card σ,?_,fun i ↦ X (e i),?_⟩
  · simpa only [zero_add] using dimension_formula (σ := σ) H hd
  rw [← augmentation_eq e]
  exact (eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ constant_onto)).symm

theorem closed_ideal [IsLocalRing A] : closed (C σ A) = maximalIdeal A := by
  ext a
  change ¬ IsUnit (C σ A a) ↔ ¬ IsUnit a
  rw [isUnit_iff_constantCoeff,constantCoeff_C]

def fibre [IsLocalRing A] [IsNoetherianRing A] :
    residueRing (C σ A) ≃+* MvPowerSeries σ (ResidueField A) :=
  (Ideal.quotEquivOfEq (by rw [closed_ideal,kernel,ker_residue])).trans
    (RingHom.quotientKerEquivOfSurjective (surjective residue_surjective))

theorem on_constants (H : RegularTheory.{u}) : DepthCriteria.{u} :=
  ⟨fun _ _ _ _ _ _ ↦ ⟨flat,transfer fibre.symm (regular_field H)⟩,
    H.reg,H.cut,H.localize,H.depth,H.dimension,H.serre⟩

end Variables
end BUFM.Series

end
end


-- Positive.MapsFromResidue
section


/-! # Universal properties of a residue field and of a quotient at a prime -/
noncomputable section
namespace BUFM.Geometry
open IsLocalRing Conormal
universe u v w
set_option maxHeartbeats 1200000

namespace Fibres
open scoped Classical
local notation "loc" => Localization.AtPrime
variable {A R S T V : Type u} [CommRing A] [CommRing R] [CommRing S] [CommRing T] [CommRing V]
    {l : A →+* R} {I P : Ideal R} [P.IsPrime]
set_option maxHeartbeats 2400000

theorem on_local_quotients (f : R →+* T) (ha : ∀ x ∈ I, f x = 0)
    (hu : ∀ y : P.primeCompl, IsUnit (f y)) :
    ∃ g : layer I P →+* T, ∀ x, g (project I P x) = f x := by
  let a : loc P →+* T := IsLocalization.lift hu
  have hk : Ideal.map (localMap P) I ≤ RingHom.ker a := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    show a (localMap P x) = 0
    exact (IsLocalization.lift_eq hu _).trans (ha _ hx)
  refine ⟨Ideal.Quotient.lift _ a (fun x hx ↦ hk hx),fun x ↦ ?_⟩
  rw [project,RingHom.comp_apply,Ideal.Quotient.lift_mk]
  exact IsLocalization.lift_eq hu _

theorem local_ext {g h : layer I P →+* T} (he : ∀ x, g (project I P x) = h (project I P x)) :
    g = h :=
  Ideal.Quotient.ringHom_ext (IsLocalization.ringHom_ext P.primeCompl (RingHom.ext he))

abbrev point (P : Ideal R) [P.IsPrime] : R →+* ResidueField (loc P) :=
  (residue _).comp (localMap P)

theorem vanishes (x : R) : point P x = 0 ↔ x ∈ P :=
  (residue_eq_zero_iff _).trans (IsLocalization.AtPrime.to_map_mem_maximal_iff _ P x)

theorem finite : FiniteResidue (point P) := by
  refine ⟨1,fun _ ↦ 1,?_⟩
  intro t
  obtain ⟨x,rfl⟩ := residue_surjective t
  obtain ⟨⟨a,b⟩,h⟩ := IsLocalization.surj P.primeCompl x
  refine ⟨b,fun _ ↦ a,mt (vanishes _).mp b.property,?_⟩
  rw [Fin.sum_univ_one,mul_one,mul_comm,point,RingHom.comp_apply,RingHom.comp_apply,
    ← map_mul]
  exact congrArg (residue _) h

theorem point_ext {g h : ResidueField (loc P) →+* T}
    (he : ∀ x, g (point P x) = h (point P x)) : g = h :=
  Ideal.Quotient.ringHom_ext (IsLocalization.ringHom_ext P.primeCompl (RingHom.ext he))

theorem on_point (f : R →+* T) (ha : ∀ x ∈ P, f x = 0)
    (hu : ∀ y : P.primeCompl, IsUnit (f y)) :
    ∃ g : ResidueField (loc P) →+* T, ∀ x, g (point P x) = f x := by
  obtain ⟨g,hg⟩ := on_local_quotients f ha hu
  have hm : Ideal.map (localMap P) P = maximalIdeal (loc P) := by
    exact Localization.AtPrime.map_eq_maximalIdeal
  refine ⟨g.comp (Ideal.quotEquivOfEq hm.symm).toRingHom,fun x ↦ ?_⟩
  exact hg x

end Fibres
end BUFM.Geometry

end
end


-- Positive.ResiduePushouts
section


/-! # Pushouts and uniqueness on extension to the residue field -/
noncomputable section
namespace BUFM.Geometry
open IsLocalRing Conormal
universe u v w
set_option maxHeartbeats 1200000

namespace Fibres
open scoped Classical
variable {A R S T V : Type u} [CommRing A] [CommRing R] [CommRing S] [CommRing T] [CommRing V]
    {l : A →+* R} {I P : Ideal R} [P.IsPrime]
set_option maxHeartbeats 2400000

open scoped TensorProduct

theorem exists_pushout (l : A →+* R) (k : A →+* S) :
    ∃ (T : Type u) (_ : CommRing T) (j : R →+* T) (i : S →+* T), Pushout l k j i := by
  letI := l.toAlgebra
  letI := k.toAlgebra
  let D := R ⊗[A] S
  let j := algebraMap R D
  let i : S →+* D := Algebra.TensorProduct.includeRight.toRingHom
  have hj (x : R) : j x = x ⊗ₜ[A] (1 : S) := rfl
  have hi (y : S) : i y = (1 : R) ⊗ₜ[A] y := rfl
  refine ⟨D,inferInstance,j,i,fun x ↦ Algebra.TensorProduct.tmul_one_eq_one_tmul x,?_⟩
  intro V _ a b h
  letI := (a.comp l).toAlgebra
  let f : R →ₐ[A] V := ⟨a,fun _ ↦ rfl⟩
  let g : S →ₐ[A] V := ⟨b,fun x ↦ (h x).symm⟩
  let w := Algebra.TensorProduct.lift f g (fun _ _ ↦ Commute.all _ _)
  have hw : (∀ x, w.toRingHom (j x) = a x) ∧ ∀ y, w.toRingHom (i y) = b y := by
    constructor
    · intro x
      change w (x ⊗ₜ[A] (1 : S)) = f x
      unfold w
      rw [Algebra.TensorProduct.lift_tmul,map_one,mul_one]
    · intro y
      change w ((1 : R) ⊗ₜ[A] y) = g y
      unfold w
      rw [Algebra.TensorProduct.lift_tmul,map_one,one_mul]
  refine ⟨w.toRingHom,hw,?_⟩
  rintro u ⟨hu,hv⟩
  ext t
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero]
  | tmul x y =>
    have he : x ⊗ₜ[A] y = j x * i y := by rw [hj,hi,Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
    rw [he,map_mul,map_mul,hu,hv,hw.1,hw.2]
  | add x y hx hy => rw [map_add,map_add,hx,hy]

theorem base_ext {q : Ideal A} [q.IsPrime] {j : R →+* T}
    {i : ResidueField (Localization.AtPrime q) →+* T} (H : Pushout l (point q) j i)
    {f g : T →+* V} (he : ∀ x, f (j x) = g (j x)) : f = g := by
  have hi : f.comp i = g.comp i := point_ext fun a ↦ by
    change f (i (point q a)) = g (i (point q a))
    rw [← H.comm]
    exact he _
  have hx := H.univ (g.comp j) (g.comp i) (fun a ↦ congrArg g (H.comm a))
  exact hx.unique ⟨he,fun y ↦ DFunLike.congr_fun hi y⟩ ⟨fun _ ↦ rfl,fun _ ↦ rfl⟩

end Fibres
end BUFM.Geometry

end
end


-- Positive.LocalPowerQuotients
section




/-! # Local rings modulo powers of a maximal ideal in a possibly non-Noetherian ring -/
noncomputable section
namespace BUFM.TameGeometry.TensorCompletion
open Geometry Series IsLocalRing
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 230000

variable {Λ R K A B T : Type u} [CommRing Λ] [CommRing R] [CommRing K]
    [CommRing A] [CommRing B] [CommRing T]
    {I : Ideal A} {n : ℕ}


theorem maximal_over (hI : I.IsMaximal) {J : Ideal (A ⧸ I^n)} (hJ : J.IsMaximal) :
    J = Ideal.map (Ideal.Quotient.mk (I^n)) I := by
  let f := Ideal.Quotient.mk (I^n)
  have h := Ideal.comap_isMaximal_of_surjective f Ideal.Quotient.mk_surjective (K:=J)
  have he : I = Ideal.comap f J := by
    apply hI.eq_of_le h.ne_top
    intro x hx
    apply h.isPrime.mem_of_pow_mem n
    change f (x^n) ∈ J
    rw [show f (x^n) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hx n)]
    exact J.zero_mem
  exact ((Ideal.map_comap_of_surjective f Ideal.Quotient.mk_surjective J).symm.trans
    (congrArg (Ideal.map f) he.symm))

theorem quotient_local (hI : I.IsMaximal) (hn : n ≠ 0) : IsLocalRing (A ⧸ I^n) := by
  haveI := Ideal.Quotient.nontrivial (ne_top_of_le_ne_top hI.ne_top
    (Ideal.pow_le_self (I:=I) hn))
  obtain ⟨J,hJ⟩ := Ideal.exists_maximal (A ⧸ I^n)
  exact IsLocalRing.of_unique_max_ideal ⟨J,hJ,fun _ h ↦
    (maximal_over hI h).trans (maximal_over hI hJ).symm⟩

theorem nil_index (hI : I.IsMaximal) [IsLocalRing (A ⧸ I^n)] :
    maximalIdeal (A ⧸ I^n) ^ n = ⊥ := by
  rw [maximal_over hI (maximalIdeal.isMaximal _), ← Ideal.map_pow,Ideal.map_quotient_self]

theorem nil_complete (h : I^n = ⊥) : IsAdicComplete I A where
  haus' x hx := by
    have ht := hx n
    simpa only [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top,h,Ideal.mem_bot,sub_zero] using ht
  prec' x hx := by
    refine ⟨x n,fun i ↦ ?_⟩
    rcases le_total i n with hi|hi
    · exact hx hi
    have ht := hx hi
    rw [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top,h,Ideal.mem_bot,sub_eq_zero] at ht
    rw [ht]

end BUFM.TameGeometry.TensorCompletion

end
end


-- Positive.TensorClosedPoint
section


/-! # Generation of the closed fiber of the algebraic tensor product -/
noncomputable section
namespace BUFM.TameGeometry.TensorCompletion
open Geometry Series IsLocalRing
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 230000

variable {Λ R K A B T : Type u} [CommRing Λ] [CommRing R] [CommRing K]
    [CommRing A] [CommRing B] [CommRing T]
    {I : Ideal A} {n : ℕ}
variable {l : Λ →+* R} {k : Λ →+* K} {j : R →+* B} {i : K →+* B}
    {u₀ : R →+* A} {v₀ : K →+* A} {w : A →+* B}


theorem tensor_ext (P : Pushout l k u₀ v₀) (f g : A →+* T)
    (hu : f.comp u₀ = g.comp u₀) (hv : f.comp v₀ = g.comp v₀) : f = g := by
  have h := P.univ (g.comp u₀) (g.comp v₀) (fun x ↦ congrArg g (P.comm x))
  exact h.unique ⟨DFunLike.congr_fun hu, DFunLike.congr_fun hv⟩
    ⟨fun _ ↦ rfl,fun _ ↦ rfl⟩

theorem generate (P : Pushout l k u₀ v₀) (g : A →+* T)
    (S : Subring T) (ha : ∀ r, g (u₀ r) ∈ S) (hb : ∀ t, g (v₀ t) ∈ S) :
    ∀ z, g z ∈ S := by
  let f := (g.comp u₀).codRestrict S ha
  let f' := (g.comp v₀).codRestrict S hb
  obtain ⟨t,⟨hf,hf'⟩,-⟩ := P.univ f f' (fun x ↦ Subtype.ext (congrArg g (P.comm x)))
  have he : S.subtype.comp t = g := by
    apply tensor_ext P
    · exact RingHom.ext fun r ↦ congrArg Subtype.val (hf r)
    exact RingHom.ext fun r ↦ congrArg Subtype.val (hf' r)
  exact fun z ↦ he ▸ (show (S.subtype.comp t) z ∈ S from (t z).property)

theorem congruent [IsLocalRing R] (h : OverRing l) (f : R →+* A)
    (hf : maximalIdeal R ≤ Ideal.comap f I) (r : R) :
    ∃ z, Ideal.Quotient.mk I (f (l z)) = Ideal.Quotient.mk I (f r) := by
  obtain ⟨z,hz⟩ := h.onto (residue R r)
  refine ⟨z, Ideal.Quotient.eq.mpr ?_⟩
  rw [← map_sub]
  exact hf (show l z - r ∈ maximalIdeal R by
    rw [← residue_eq_zero_iff,map_sub]
    exact sub_eq_zero.mpr hz)

theorem closed_scalar [IsLocalRing R] [IsLocalRing K] (P : Pushout l k u₀ v₀)
    (h : OverRing l) (h' : OverRing k) (x : A) :
    ∃ a, u₀ (l a) - x ∈ box u₀ v₀ (maximalIdeal R) (maximalIdeal K) := by
  let M := box u₀ v₀ (maximalIdeal R) (maximalIdeal K)
  let π := Ideal.Quotient.mk M
  let b := π.comp (u₀.comp l)
  obtain ⟨hu,hv⟩ := box_le.mp (le_refl M)
  have he : π x ∈ b.range := by
    apply generate P π b.range _ _ x
    · exact congruent h u₀ hu
    intro t
    obtain ⟨a,ha⟩ := congruent h' v₀ hv t
    exact ⟨a,(congrArg π (P.comm a)).trans ha⟩
  obtain ⟨a,ha⟩ := he
  exact ⟨a,Ideal.Quotient.eq.mp ha⟩

end BUFM.TameGeometry.TensorCompletion

end
end


-- Positive.TensorResidueMap
section


/-! # The residue homomorphism and its kernel on the ordinary tensor product -/
noncomputable section
namespace BUFM.TameGeometry.TensorCompletion
open Geometry Series IsLocalRing
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 230000

variable {Λ R K A B T : Type u} [CommRing Λ] [CommRing R] [CommRing K]
    [CommRing A] [CommRing B] [CommRing T]
    {I : Ideal A} {n : ℕ}
variable {l : Λ →+* R} {k : Λ →+* K} {j : R →+* B} {i : K →+* B}
    {u₀ : R →+* A} {v₀ : K →+* A} {w : A →+* B}
variable [IsLocalRing R] [IsLocalRing K] [IsLocalRing B]


structure Diagram (l : Λ →+* R) (k : Λ →+* K) (j : R →+* B) (i : K →+* B)
    (u₀ : R →+* A) (v₀ : K →+* A) (w : A →+* B) : Prop where
  pair : CompletedPair l k j i
  algebraic : Pushout l k u₀ v₀
  first : w.comp u₀ = j
  second : w.comp v₀ = i

abbrev center (u₀ : R →+* A) (v₀ : K →+* A) := box u₀ v₀ (maximalIdeal R) (maximalIdeal K)

namespace Diagram
variable (D : Diagram l k j i u₀ v₀ w)
include D

theorem onto : Function.Surjective ((residue B).comp w) := by
  intro x
  obtain ⟨r,hr⟩ := D.pair.both.onto x
  refine ⟨u₀ (l r),?_⟩
  rw [RingHom.comp_apply,← RingHom.comp_apply w u₀,D.first]
  exact hr

theorem over : center u₀ v₀ ≤ Ideal.comap w (maximalIdeal B) := by
  haveI := D.pair.both.finite
  haveI := toward_finite j
  haveI := toward_finite i
  apply box_le.mpr
  rw [Ideal.comap_comap,Ideal.comap_comap,D.first,D.second]
  exact ⟨fun x hx ↦ map_nonunit j x hx,fun x hx ↦ map_nonunit i x hx⟩

theorem closed : center u₀ v₀ = RingHom.ker ((residue B).comp w) := by
  haveI := D.pair.both.finite
  haveI := toward_finite j
  have hl : center u₀ v₀ ≤ RingHom.ker ((residue B).comp w) :=
    fun x hx ↦ (residue_eq_zero_iff _).mpr (D.over hx)
  apply le_antisymm hl
  intro x hx
  obtain ⟨a,ha⟩ := closed_scalar D.algebraic D.pair.left D.pair.right x
  have hb := (RingHom.ker ((residue B).comp w)).add_mem (hl ha) hx
  rw [sub_add_cancel,RingHom.mem_ker,RingHom.comp_apply,← RingHom.comp_apply w u₀,D.first,
    residue_eq_zero_iff,mem_maximalIdeal,mem_nonunits_iff,isUnit_map_iff] at hb
  have hu : u₀ (l a) ∈ center u₀ v₀ :=
    (box_le.mp (le_refl (center u₀ v₀))).1 hb
  simpa only [sub_sub_cancel] using (center u₀ v₀).sub_mem hu ha

end Diagram

end BUFM.TameGeometry.TensorCompletion

end
end


-- Positive.TensorFiberPowers
section


/-! # Finiteness and local universal maps to all truncated tensor products -/
noncomputable section
namespace BUFM.TameGeometry.TensorCompletion
open Geometry Series IsLocalRing
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 230000

variable {Λ R K A B T : Type u} [CommRing Λ] [CommRing R] [CommRing K]
    [CommRing A] [CommRing B] [CommRing T]
    {I : Ideal A} {n : ℕ}
variable {l : Λ →+* R} {k : Λ →+* K} {j : R →+* B} {i : K →+* B}
    {u₀ : R →+* A} {v₀ : K →+* A} {w : A →+* B}
variable [IsLocalRing R] [IsLocalRing K] [IsLocalRing B]


namespace Diagram
variable (D : Diagram l k j i u₀ v₀ w)
include D


theorem finite : Finite (A ⧸ center u₀ v₀) := by
  haveI := D.pair.both.finite
  rw [D.closed]
  exact Finite.of_equiv _ (RingHom.quotientKerEquivOfSurjective D.onto).symm.toEquiv

theorem maximal : (center u₀ v₀).IsMaximal := by
  rw [D.closed]
  exact RingHom.ker_isMaximal_of_surjective _ D.onto

theorem generated : (center u₀ v₀).FG := by
  haveI := D.pair.left.noeth
  haveI := D.pair.right.noeth
  exact Submodule.FG.sup (Ideal.FG.map (IsNoetherian.noetherian (maximalIdeal R)) u₀)
    (Ideal.FG.map (IsNoetherian.noetherian (maximalIdeal K)) v₀)

theorem extension (hn : n ≠ 0) :
    ∃ q : B →+* A ⧸ center u₀ v₀ ^ n, q.comp w = Ideal.Quotient.mk _ ∧
      maximalIdeal B ^ n ≤ RingHom.ker q := by
  let I := center u₀ v₀
  haveI := D.finite
  haveI := Ideal.finite_quotient_pow D.generated n
  haveI := quotient_local D.maximal hn
  haveI := nil_complete (nil_index (n:=n) D.maximal)
  haveI : Finite (ResidueField (A ⧸ I^n)) :=
    Finite.of_surjective _ (residue_surjective (R:=A ⧸ I^n))
  let p := Ideal.Quotient.mk (I ^ n)
  obtain ⟨q,⟨hq,hq'⟩,-⟩ := D.pair.univ (p.comp u₀) (p.comp v₀)
    (RingHom.ext fun x ↦ congrArg p (D.algebraic.comm x))
  refine ⟨q,tensor_ext D.algebraic _ p ?_ ?_,?_⟩
  · rw [RingHom.comp_assoc,D.first,hq]
  · rw [RingHom.comp_assoc,D.second,hq']
  haveI := toward_finite q
  apply (Ideal.map_eq_bot_iff_le_ker q).mp
  rw [Ideal.map_pow]
  have h : Ideal.map q (maximalIdeal B) ≤ maximalIdeal _ :=
    Ideal.map_le_iff_le_comap.mpr fun x hx ↦ map_nonunit q x hx
  exact le_bot_iff.mp ((Ideal.pow_right_mono h n).trans_eq (nil_index D.maximal))

end Diagram

end BUFM.TameGeometry.TensorCompletion

end
end


-- Positive.TensorJetKernels
section


/-! # Uniqueness at every finite order determines the kernel -/
noncomputable section
namespace BUFM.TameGeometry.TensorCompletion
open Geometry Series IsLocalRing
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 230000

variable {Λ R K A B T : Type u} [CommRing Λ] [CommRing R] [CommRing K]
    [CommRing A] [CommRing B] [CommRing T]
    {I : Ideal A} {n : ℕ}
variable {l : Λ →+* R} {k : Λ →+* K} {j : R →+* B} {i : K →+* B}
    {u₀ : R →+* A} {v₀ : K →+* A} {w : A →+* B}
variable [IsLocalRing R] [IsLocalRing K] [IsLocalRing B]


namespace Diagram
variable (D : Diagram l k j i u₀ v₀ w)
include D


theorem agree [IsLocalRing T] [IsNoetherianRing T] [IsAdicComplete (maximalIdeal T) T]
    [Finite (ResidueField T)] {f g : B →+* T} (h : f.comp w = g.comp w) : f = g := by
  apply (D.pair.univ (g.comp j) (g.comp i) (by
    rw [RingHom.comp_assoc,RingHom.comp_assoc,D.pair.comm])).unique _ ⟨rfl,rfl⟩
  rw [← D.first,← D.second,← RingHom.comp_assoc,← RingHom.comp_assoc,
    ← RingHom.comp_assoc,← RingHom.comp_assoc,h]
  exact ⟨rfl,rfl⟩

theorem upper_kernel {q : B →+* A ⧸ center u₀ v₀ ^ n}
    (he : q.comp w = Ideal.Quotient.mk _) (hn : n ≠ 0) : RingHom.ker q ≤ maximalIdeal B ^ n := by
  let P := maximalIdeal B ^ n
  let p := Ideal.Quotient.mk P
  haveI := D.pair.both.noeth
  haveI := D.pair.both.finite
  haveI := D.pair.both.complete
  haveI : IsLocalRing (B ⧸ P) := quotient_local (maximalIdeal.isMaximal _) hn
  haveI : IsAdicComplete (maximalIdeal (B ⧸ P)) (B ⧸ P) :=
    nil_complete (nil_index (n:=n) (maximalIdeal.isMaximal _))
  haveI := IsLocalHom.of_surjective p Ideal.Quotient.mk_surjective
  haveI : Finite (ResidueField (B ⧸ P)) :=
    Finite.of_surjective _ (Curves.surj_residue p Ideal.Quotient.mk_surjective)
  have hl : center u₀ v₀ ^ n ≤ RingHom.ker (p.comp w) := by
    have ht : Ideal.map w (center u₀ v₀ ^ n) ≤ P := by
      rw [Ideal.map_pow]
      exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr D.over) n
    exact fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr
      (show w x ∈ P from Ideal.map_le_iff_le_comap.mp ht hx)
  let f := Ideal.Quotient.lift _ (p.comp w) (fun _ hx ↦ hl hx)
  have hh : f.comp q = p := D.agree (by
    rw [RingHom.comp_assoc,he]
    exact Ideal.Quotient.lift_comp_mk _ _ _)
  intro x hx
  apply (Ideal.Quotient.eq_zero_iff_mem (I:=P)).mp
  change p x = 0
  rw [← hh,RingHom.comp_apply,RingHom.mem_ker.mp hx,map_zero]

end Diagram

end BUFM.TameGeometry.TensorCompletion

end
end


-- Positive.AlgebraicToCompletedTensor
section


/-! # The universal product is the adic completion at the sum of the two maximal ideals -/
noncomputable section
namespace BUFM.TameGeometry.TensorCompletion
open Geometry Series IsLocalRing
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 230000

variable {Λ R K A B T : Type u} [CommRing Λ] [CommRing R] [CommRing K]
    [CommRing A] [CommRing B] [CommRing T]
    {I : Ideal A} {n : ℕ}
variable {l : Λ →+* R} {k : Λ →+* K} {j : R →+* B} {i : K →+* B}
    {u₀ : R →+* A} {v₀ : K →+* A} {w : A →+* B}
variable [IsLocalRing R] [IsLocalRing K] [IsLocalRing B]


namespace Diagram
variable (D : Diagram l k j i u₀ v₀ w)
include D


theorem jets : SameJets w (center u₀ v₀) (maximalIdeal B) := by
  intro n
  by_cases hn : n = 0
  · subst n
    obtain ⟨q,he,_⟩ := D.extension (n:=1) one_ne_zero
    let f := Ideal.Quotient.factor
      (Ideal.pow_le_pow_right (I:=center u₀ v₀) (show 0 ≤ (1:ℕ) from Nat.zero_le _))
    refine ⟨f.comp q,?_,?_⟩
    · rw [RingHom.comp_assoc,he]
      rfl
    rw [pow_zero (maximalIdeal B),Ideal.one_eq_top]
    apply top_unique
    intro x _
    obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective ((f.comp q) x)
    rw [RingHom.mem_ker,← ha,Ideal.Quotient.eq_zero_iff_mem,pow_zero,Ideal.one_eq_top]
    trivial
  obtain ⟨q,he,hk⟩ := D.extension hn
  exact ⟨q,he,le_antisymm (D.upper_kernel he hn) hk⟩

theorem completion :
    ∃ e : AdicCompletion (center u₀ v₀) A ≃+* B,
      ∀ a, e (AdicCompletion.of (center u₀ v₀) A a) = w a := by
  haveI := D.pair.both.complete
  exact D.jets.equiv

end Diagram

end BUFM.TameGeometry.TensorCompletion

end
end


-- Positive.QuotientsAtAPrime
section


/-! # Putting the local quotient on the fibre over a prime -/
noncomputable section
namespace BUFM.Geometry
open IsLocalRing Conormal
universe u v w
set_option maxHeartbeats 1200000

namespace Fibres
open scoped Classical
variable {A R S T V : Type u} [CommRing A] [CommRing R] [CommRing S] [CommRing T] [CommRing V]
    {l : A →+* R} {I P : Ideal R} [P.IsPrime]
set_option maxHeartbeats 2400000

abbrev base (l : A →+* R) (P : Ideal R) := P.comap l
abbrev equation (l : A →+* R) (P : Ideal R) := Ideal.map l (base l P)

theorem beneath (l : A →+* R) (P : Ideal R) : equation l P ≤ P :=
  Ideal.map_le_iff_le_comap.mpr le_rfl

theorem nonzero (h : I ≤ P) : Nontrivial (layer I P) := by
  apply Ideal.Quotient.nontrivial
  refine ne_top_of_le_ne_top (maximalIdeal.isMaximal (Localization.AtPrime P)).ne_top ?_
  rw [Ideal.map_le_iff_le_comap,localMap,Localization.AtPrime.comap_maximalIdeal]
  exact h

theorem project_comap [Nontrivial (layer I P)] [IsLocalRing (layer I P)] :
    Ideal.comap (project I P) (maximalIdeal (layer I P)) = P := by
  rw [project,← Ideal.comap_comap,eq_maximalIdeal
      (Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk (Ideal.map (localMap P) I))
        Ideal.Quotient.mk_surjective (K := maximalIdeal (layer I P))),
    localMap,Localization.AtPrime.comap_maximalIdeal]

theorem kills (l : A →+* R) (P : Ideal R) [P.IsPrime] (a : A) (ha : a ∈ base l P) :
    project (equation l P) P (l a) = 0 := by
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ ha))

theorem factor {j : R →+* T}
    {i : ResidueField (Localization.AtPrime (base l P)) →+* T}
    (H : Pushout l (point (base l P)) j i) :
    ∃ v : T →+* layer (equation l P) P, ∀ x, v (j x) = project (equation l P) P x := by
  let p := project (equation l P) P
  have hu (a : (base l P).primeCompl) : IsUnit ((p.comp l) a) :=
    ((IsLocalization.AtPrime.isUnit_to_map_iff _ P (l a)).mpr a.property).map (Ideal.Quotient.mk _)
  obtain ⟨b,hb⟩ := on_point (p.comp l) (kills l P) hu
  obtain ⟨v,hv,-⟩ := H.univ p b (fun x ↦ (hb x).symm)
  exact ⟨v,hv.1⟩

theorem downstairs {j : R →+* T}
    {i : ResidueField (Localization.AtPrime (base l P)) →+* T}
    (H : Pushout l (point (base l P)) j i) (x : R) (hx : x ∈ equation l P) : j x = 0 := by
  suffices e : equation l P ≤ RingHom.ker j from e hx
  apply Ideal.map_le_iff_le_comap.mpr
  intro a ha
  show j (l a) = 0
  rw [H.comm,(vanishes a).mpr ha,map_zero]

end Fibres
end BUFM.Geometry

end
end
