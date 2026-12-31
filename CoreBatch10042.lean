import CoreBatch00525
import CoreBatch00332
import CoreBatch00134
import CoreBatch10032
import CoreBatch00544
import CoreBatch10031
import CoreBatch10021
import CoreBatch00122
import CoreBatch00136
import BUFM.AdicSurjection


-- Positive.TheFormalDiscOverACompleteStrictlyLocalBase
section





/-! # The formal disc over a complete strictly local base -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting
open Polynomial IsLocalRing BUFM.Patch.CompleteAlgebra
open scoped TensorProduct
universe u v w
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 390000
def variablesEquiv (R : Type u) [CommRing R] {σ : Type v} {τ : Type w} (e : σ ≃ τ) :
    MvPowerSeries σ R ≃+* MvPowerSeries τ R := by
  classical
  let f : (τ →₀ ℕ) ≃+ (σ →₀ ℕ) := Finsupp.domCongr e.symm
  refine
    { toFun := fun x n ↦ x (f n)
      invFun := fun y m ↦ y (f.symm m)
      left_inv := ?_
      right_inv := ?_
      map_add' := fun _ _ ↦ rfl
      map_mul' := ?_ }
  · intro x
    funext m
    exact congrArg x (f.apply_symm_apply m)
  · intro y
    funext n
    exact congrArg y (f.symm_apply_apply n)
  · intro x y
    apply MvPowerSeries.ext
    intro n
    change MvPowerSeries.coeff R (f n) (x*y) = _
    rw [MvPowerSeries.coeff_mul,MvPowerSeries.coeff_mul]
    symm
    refine Finset.sum_equiv (Equiv.prodCongr f.toEquiv f.toEquiv) ?_ (fun _ _ ↦ rfl)
    intro i
    rw [Finset.mem_antidiagonal,Finset.mem_antidiagonal]
    change i.1 + i.2 = n ↔ f i.1 + f i.2 = f n
    rw [← map_add,f.injective.eq_iff]

variable {R B : Type u} [CommRing R] [CommRing B]

theorem finite_local_complete [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] [IsLocalRing B] {f : R →+* B}
    (hf : f.Finite) : IsNoetherianRing B ∧ IsAdicComplete (maximalIdeal B) B := by
  letI := f.toAlgebra
  haveI : Module.Finite R B := hf
  haveI := IsNoetherianRing.of_finite R B
  haveI : IsAdicComplete (Ideal.map f (maximalIdeal R)) B := complete_fibre (R:=R) (B:=B)
  have h := closed_prime hf.to_isIntegral
  obtain ⟨a,ha⟩ := Ideal.exists_pow_le_of_le_radical_of_fg h (IsNoetherian.noetherian _)
  haveI := cofinal_prec (le_maximalIdeal (proper hf.to_isIntegral)) ha
  haveI := IsHausdorff.of_isLocalRing (maximalIdeal B) B (maximalIdeal.isMaximal B).ne_top
  exact ⟨inferInstance,IsAdicComplete.mk⟩

theorem residue_closed_of_quotient [IsLocalRing R] {k : Type u} [Field k] [IsAlgClosed k]
    (f : R →+* k) (hf : Function.Surjective f) : IsAlgClosed (ResidueField R) := by
  have h := eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective f hf)
  let e : R ⧸ maximalIdeal R ≃+* k :=
    (Ideal.quotEquivOfEq h.symm).trans (RingHom.quotientKerEquivOfSurjective hf)
  exact IsAlgClosed.of_ringEquiv _ _ e.symm

theorem disc_properties [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] [IsAlgClosed (ResidueField R)] :
    IsNoetherianRing (PowerSeries R) ∧
    IsAdicComplete (maximalIdeal (PowerSeries R)) (PowerSeries R) ∧
    IsAlgClosed (ResidueField (PowerSeries R)) ∧
    (PowerSeries.X : PowerSeries R) ∈ maximalIdeal (PowerSeries R) := by
  let e := variablesEquiv R (Equiv.ulift.{u} (α:=Unit))
  haveI := BUFM.Series.Filtration.series_complete (σ:=ULift.{u} Unit) (A:=R)
  haveI := BUFM.Series.Filtration.series_noetherian (σ:=ULift.{u} Unit) (A:=R)
  obtain ⟨h₁,h₂⟩ := finite_local_complete
    (RingHom.Finite.of_surjective e.toRingHom e.surjective)
  let f := (residue R).comp (PowerSeries.constantCoeff R)
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨r,rfl⟩ := residue_surjective (R:=R) x
    exact ⟨PowerSeries.C R r, by simp [f]⟩
  refine ⟨h₁,h₂,residue_closed_of_quotient f hf,?_⟩
  rw [← eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective f hf),RingHom.mem_ker]
  simp [f]
end BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting

end
end


-- Positive.TheRootOfAParameterHasAUniqueClosedPoint
section


/-! # A root of a parameter in the maximal ideal has a unique closed point -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting
open Polynomial IsLocalRing BUFM.Patch.CompleteAlgebra
open scoped TensorProduct
universe u v w
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 390000
variable {R B : Type u} [CommRing R] [CommRing B]
theorem reduce_root [IsLocalRing R] {d : ℕ} {z : R} (hd : d ≠ 0)
    (hz : z ∈ maximalIdeal R) : ∃ f : RootRing d z →+* ResidueField R,
      Function.Surjective f ∧ (∀ a, f (algebraMap R _ a) = residue R a) ∧
      f (radical d z) = 0 := by
  have h : eval₂ (residue R) 0 (equation d z) = 0 := by
    rw [equation,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,zero_pow hd,
      residue_def,Ideal.Quotient.eq_zero_iff_mem.mpr hz,sub_zero]
  refine ⟨AdjoinRoot.lift _ _ h,?_,fun a ↦ AdjoinRoot.lift_of h,AdjoinRoot.lift_root h⟩
  intro t
  obtain ⟨a,rfl⟩ := residue_surjective (R:=R) t
  exact ⟨AdjoinRoot.of _ a,AdjoinRoot.lift_of h⟩

theorem root_constant {d : ℕ} {z : R} (x : RootRing d z) :
    ∃ (a : R) (y : RootRing d z), x = radical d z * y + algebraMap R _ a := by
  induction x using AdjoinRoot.induction_on with
  | ih p =>
    refine ⟨p.coeff 0,AdjoinRoot.mk _ p.divX,?_⟩
    have h := congrArg (AdjoinRoot.mk (equation d z)) p.X_mul_divX_add
    rw [map_add,map_mul,AdjoinRoot.mk_X,AdjoinRoot.mk_C] at h
    exact h.symm

theorem unique_root_ideal [IsLocalRing R] {d : ℕ} {z : R} (hd : d ≠ 0)
    (hz : z ∈ maximalIdeal R) : IsLocalRing (RootRing d z) := by
  obtain ⟨f,hf,hc,hr⟩ := reduce_root hd hz
  have hm := RingHom.ker_isMaximal_of_surjective f hf
  haveI : Module.Finite R (RootRing d z) :=
    (AdjoinRoot.powerBasis' (monic_X_pow_sub_C z hd)).finite
  refine IsLocalRing.of_unique_max_ideal ⟨RingHom.ker f,hm,?_⟩
  intro J hJ
  have h := eq_maximalIdeal
    (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R:=R) J)
  have ha : radical d z ∈ J := hJ.isPrime.mem_of_pow_mem d (by
    rw [satisfies]
    exact (show z ∈ J.comap (algebraMap R _) by rw [h]; exact hz))
  apply (hm.eq_of_le hJ.ne_top _).symm
  intro y hy
  obtain ⟨a,x,rfl⟩ := root_constant y
  rw [RingHom.mem_ker,map_add,map_mul,hr,zero_mul,zero_add,hc,
    residue_def,Ideal.Quotient.eq_zero_iff_mem,← h] at hy
  exact J.add_mem (J.mul_mem_right x ha) hy
end BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting

end
end


-- Positive.SplittingOverTheCompleteLocalRingWithTheAdjoinedRoot
section


/-! # Splitting over the complete ring obtained by adjoining the root -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting
open Polynomial IsLocalRing BUFM.Patch.CompleteAlgebra
open scoped TensorProduct
universe u v w
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 390000
variable {R B : Type u} [CommRing R] [CommRing B]
theorem root_splitting [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] [IsAlgClosed (ResidueField R)]
    {d : ℕ} {z : R} (hd : d ≠ 0) (hz : z ∈ maximalIdeal R)
    [Algebra (RootRing d z) B] [Module.Finite (RootRing d z) B]
    [Module.Flat (RootRing d z) B] [Algebra.Etale (RootRing d z) B]
    (T : Type u) [CommRing T] [Algebra (RootRing d z) T] :
    ∃ (I : Type u) (_ : Fintype I), Nonempty ((T ⊗[RootRing d z] B) ≃ₐ[T] (I → T)) := by
  haveI := unique_root_ideal hd hz
  obtain ⟨f,hf,_⟩ := reduce_root hd hz
  haveI := residue_closed_of_quotient f hf
  have hm : (algebraMap R (RootRing d z)).Finite := by
    have he : (algebraMap R (RootRing d z)).toAlgebra = (inferInstance : Algebra R (RootRing d z)) := by
      ext r x
      exact (Algebra.smul_def r x).symm
    unfold RingHom.Finite
    rw [he]
    exact (AdjoinRoot.powerBasis' (monic_X_pow_sub_C z hd)).finite
  obtain ⟨h₁,h₂⟩ := finite_local_complete hm
  exact split_any_base T
end BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting

end
end


-- Positive.TheRestrictionOfTheAdjoinedRootToThePuncturedDisc
section


/-! # The restriction of the root to the punctured disc -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting
open Polynomial IsLocalRing BUFM.Patch.CompleteAlgebra
open scoped TensorProduct
universe u v w
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 390000
variable {R B : Type u} [CommRing R] [CommRing B]
abbrev ClosedRoot (A : Type u) [CommRing A] (d : ℕ) :=
  RootRing d (PowerSeries.X : PowerSeries A)

abbrev OpenRoot (A : Type u) [CommRing A] (d : ℕ) :=
  RootRing d (parameter A (Punctured A))

def restrictRoot (A : Type u) [CommRing A] (d : ℕ) :
    ClosedRoot A d →+* OpenRoot A d :=
  let j := (algebraMap (Punctured A) (OpenRoot A d)).comp
    (algebraMap (PowerSeries A) (Punctured A))
  let w := radical d (parameter A (Punctured A))
  AdjoinRoot.lift (f:=equation d (PowerSeries.X : PowerSeries A)) j w (by
    change eval₂ j w (X^d - C (PowerSeries.X : PowerSeries A)) = 0
    rw [eval₂_sub,eval₂_X_pow,eval₂_C]
    exact sub_eq_zero.mpr (satisfies d _))

theorem restrict_root_value (A : Type u) [CommRing A] (d : ℕ) :
    restrictRoot A d (radical d (PowerSeries.X : PowerSeries A)) =
      radical d (parameter A (Punctured A)) :=
  by simp only [restrictRoot,radical,AdjoinRoot.lift_root]

theorem root_hom_ext {d : ℕ} {z : R} {f g : RootRing d z →+* B}
    (h : ∀ r, f (algebraMap R _ r) = g (algebraMap R _ r))
    (h' : f (radical d z) = g (radical d z)) : f = g := by
  apply RingHom.ext
  intro x
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective x
  induction p using Polynomial.induction_on' with
  | add p q a b => rw [map_add,map_add,map_add,a,b]
  | monomial n r =>
    rw [← C_mul_X_pow_eq_monomial, map_mul,map_pow,AdjoinRoot.mk_C,AdjoinRoot.mk_X,
      map_mul,map_mul,map_pow,map_pow]
    exact congrArg₂ (· * ·) (h r) (congrArg (· ^ n) h')

theorem restrict_scalar (A : Type u) [CommRing A] (d : ℕ) (b : PowerSeries A) :
    restrictRoot A d (algebraMap (PowerSeries A) _ b) =
      algebraMap (Punctured A) _ (algebraMap (PowerSeries A) (Punctured A) b) := by
  simp only [restrictRoot,AdjoinRoot.algebraMap_eq,AdjoinRoot.lift_of,RingHom.comp_apply]
end BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting

end
end


-- Positive.ExtendingMapsOutOfTheRingWithTheAdjoinedRoot
section


/-! # The universal property upon inverting the parameter -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting
open Polynomial IsLocalRing BUFM.Patch.CompleteAlgebra
open scoped TensorProduct
universe u v w
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 390000
variable {R B : Type u} [CommRing R] [CommRing B]
abbrev oldParameter (A : Type u) [CommRing A] (d : ℕ) :=
  algebraMap (PowerSeries A) (ClosedRoot A d) PowerSeries.X

theorem parameter_unit (A : Type u) [CommRing A] (d : ℕ) :
    IsUnit (restrictRoot A d (oldParameter A d)) := by
  rw [oldParameter,restrict_scalar]
  exact (IsLocalization.Away.algebraMap_isUnit (S:=Punctured A) PowerSeries.X).map _

theorem extend_map {A : Type u} [CommRing A] {d : ℕ} (h : ClosedRoot A d →+* B)
    (hu : IsUnit (h (oldParameter A d))) :
    ∃ f : OpenRoot A d →+* B, ∀ r, f (restrictRoot A d r) = h r := by
  let j := h.comp (algebraMap (PowerSeries A) (ClosedRoot A d))
  let a : Punctured A →+* B := IsLocalization.Away.lift PowerSeries.X (g:=j) hu
  have ha (s : PowerSeries A) : a (algebraMap _ (Punctured A) s) = j s :=
    IsLocalization.Away.lift_eq PowerSeries.X hu s
  let w := radical d (PowerSeries.X : PowerSeries A)
  have hw : eval₂ a (h w) (equation d (parameter A (Punctured A))) = 0 := by
    change eval₂ a (h w) (X^d-C (algebraMap (PowerSeries A) (Punctured A) PowerSeries.X)) = 0
    rw [eval₂_sub,eval₂_X_pow,eval₂_C,ha,← map_pow]
    dsimp only [w]
    rw [satisfies]
    exact sub_self _
  let f := AdjoinRoot.lift _ _ hw
  have he : f.comp (restrictRoot A d) = h := by
    apply root_hom_ext
    · intro s
      rw [RingHom.comp_apply,restrict_scalar]
      exact (AdjoinRoot.lift_of hw).trans (ha s)
    · rw [RingHom.comp_apply,restrict_root_value]
      exact AdjoinRoot.lift_root hw
  exact ⟨f,DFunLike.congr_fun he⟩

theorem unique_extension {A : Type u} [CommRing A] {d : ℕ} {f g : OpenRoot A d →+* B}
    (h : ∀ x, f (restrictRoot A d x) = g (restrictRoot A d x)) : f = g := by
  apply root_hom_ext
  · suffices he : f.comp (algebraMap (Punctured A) _) = g.comp (algebraMap (Punctured A) _) from
      DFunLike.congr_fun he
    apply IsLocalization.ringHom_ext (Submonoid.powers (PowerSeries.X : PowerSeries A))
    apply RingHom.ext
    intro x
    simp only [RingHom.comp_apply,← restrict_scalar,h]
  · rw [← restrict_root_value,h]
end BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting

end
end


-- Positive.SplittingOfTheGenericAndDiscBaseChanges
section



/-! # Splitting of both base changes of a finite étale cover -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.Split
open scoped TensorProduct Classical
universe u v w
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 320000
open IsLocalRing Specialization.RadicalCover.Generic.Splitting
variable {R A k : Type u} [CommRing R] [CommRing A] [Algebra R A]
  [Module.Finite R A] [Algebra.Etale R A] [Field k] [IsAlgClosed k]
omit [Module.Finite R A] in
theorem generic_split [Algebra R k] : trivialOver R k A :=
  split_closed_field k (k ⊗[R] A)

theorem disc_split [Algebra R (PowerSeries k)] [Module.Flat R A] :
    trivialOver R (PowerSeries k) A := by
  haveI : IsAdicComplete (maximalIdeal k) k := by
    rw [maximalIdeal_eq_bot]
    infer_instance
  haveI : IsAlgClosed (ResidueField k) :=
    residue_closed_of_quotient (RingHom.id k) Function.surjective_id
  obtain ⟨hn,hc,ha,-⟩ := disc_properties (R := k)
  haveI : Module.Flat (PowerSeries k) (PowerSeries k ⊗[R] A) :=
    Module.Flat.baseChange R (PowerSeries k) A
  exact split_strictly_local (R := PowerSeries k) (B := PowerSeries k ⊗[R] A)
end BUFM.PositiveBG.LinePaths.Split

end
end


-- Positive.APathFromTheGenericPointToEachSectionOfTheOpenLine
section






/-! # A natural isomorphism from the generic fibre to any section -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open CategoryTheory CategoryTheory.PreGaloisCategory CategoryTheory.Limits
open scoped TensorProduct Polynomial Classical
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 490000
theorem section_iso {K H : Type u} [Field K] [CharZero K] [Field H] [Algebra K H]
    {m : ℕ} [NeZero m] (U : Base K m) {t : H} (ht : t^m ≠ 1) :
    Nonempty (fibre U ≅ sectionFibre U ht) := by
  let k := AlgebraicClosure H
  letI := (U.evaluate ht).toRingHom.toAlgebra
  obtain ⟨j,hj,hp⟩ := Split.shifted_section ((Polynomial.X : K[X])^m - 1)
    (U.evaluate ht).toRingHom
  letI := j.toAlgebra
  let p : PowerSeries k →ₐ[U.R] k :=
    { PowerSeries.constantCoeff k with commutes' := fun a ↦ DFunLike.congr_fun hp a }
  haveI : FaithfulSMul U.R U.Ω := (Orbits.coordinate K U).2.1
  obtain ⟨D,hD,aD,⟨u⟩,⟨i⟩⟩ := Split.common_field (R := U.R) (Ω := U.Ω)
    (S := PowerSeries k) hj
  have h (C : CoverOn U) : Split.trivialOver U.R U.Ω C.A := Split.generic_split
  have g (C : CoverOn U) : Split.trivialOver U.R (PowerSeries k) C.A := Split.disc_split
  let e (C : CoverOn U) := Split.through_disc u i p (h C) (g C)
  refine ⟨NatIso.ofComponents (fun C ↦
    FintypeCat.equivEquivIso (Equiv.ulift.trans ((e C).trans Equiv.ulift.symm))) ?_⟩
  intro C B f
  funext x
  exact ULift.ext _ _ (Split.natural u i p (h C) (g C) (h B) (g B)
    (show B.A →ₐ[U.R] C.A from f) (show ULift.{u+1} (C.A →ₐ[U.R] U.Ω) from x).down)
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Positive.AdjoiningTheRootCommutesWithPuncturing
section


/-! # Adjoining a root commutes with removing the divisor -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting
open Polynomial IsLocalRing BUFM.Patch.CompleteAlgebra
open scoped TensorProduct
universe u v w
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 390000
variable {R B : Type u} [CommRing R] [CommRing B]
theorem open_localization (A : Type u) [CommRing A] (d : ℕ) :
    letI := (restrictRoot A d).toAlgebra
    IsLocalization.Away (oldParameter A d) (OpenRoot A d) := by
  letI := (restrictRoot A d).toAlgebra
  let z := oldParameter A d
  let T := Localization.Away z
  let j := algebraMap (ClosedRoot A d) T
  let f : T →+* OpenRoot A d := IsLocalization.Away.lift z (parameter_unit A d)
  have hf (x) : f (j x) = restrictRoot A d x :=
    IsLocalization.Away.lift_eq z (parameter_unit A d) x
  obtain ⟨g,hg⟩ := extend_map j (IsLocalization.Away.algebraMap_isUnit z)
  have h₁ : g.comp f = RingHom.id T := by
    apply IsLocalization.ringHom_ext (Submonoid.powers z)
    ext x
    exact (congrArg g (hf x)).trans (hg x)
  have h₂ : f.comp g = RingHom.id (OpenRoot A d) := by
    apply unique_extension
    intro x
    exact (congrArg f (hg x)).trans (hf x)
  let e : T ≃+* OpenRoot A d :=
    { f with
      invFun := g
      left_inv := DFunLike.congr_fun h₁
      right_inv := DFunLike.congr_fun h₂ }
  let a : T ≃ₐ[ClosedRoot A d] OpenRoot A d := AlgEquiv.ofRingEquiv (f:=e) hf
  exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers z) a
end BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting

end
end


-- Positive.AllSectionFibreFunctorsFromTheGenericOne
section


/-! # Transport of the fibre functor axioms to each section -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open CategoryTheory CategoryTheory.PreGaloisCategory CategoryTheory.Limits
open scoped TensorProduct Polynomial Classical
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 490000
theorem transport_fibre {C : Type (u+1)} [Category.{u} C] [PreGaloisCategory C]
    {F G : C ⥤ FintypeCat.{u+1}} (h : FiberFunctor F) (e : F ≅ G) :
    FiberFunctor G where
  preservesTerminalObjects := by
    letI := h.preservesTerminalObjects
    exact preservesLimitsOfShape_of_natIso e
  preservesPullbacks := by
    letI := h.preservesPullbacks
    exact preservesLimitsOfShape_of_natIso e
  preservesFiniteCoproducts := by
    exact ⟨fun n ↦ by
      letI := h.preservesFiniteCoproducts.preserves n
      exact preservesColimitsOfShape_of_natIso e⟩
  preservesEpis := by
    letI := h.preservesEpis
    exact Functor.preservesEpimorphisms.of_iso e
  preservesQuotientsByFiniteGroups Q _ _ := by
    letI := h.preservesQuotientsByFiniteGroups Q
    exact preservesColimitsOfShape_of_natIso e
  reflectsIsos := by
    letI := h.reflectsIsos
    constructor
    intro X Y f hf
    haveI : IsIso (F.map f) := by
      rw [← Category.comp_id (F.map f), ← e.hom_inv_id_app Y, ← Category.assoc,
        e.hom.naturality f]
      infer_instance
    exact isIso_of_reflects_iso f F

theorem generic_gives_all (s : AffineSites.{u}) : AllPoints.{u} := by
  intro K _ _ m _
  refine ⟨s K m, ?_⟩
  intro H _ _ _ t ht
  letI := (s K m).category
  obtain ⟨e⟩ := section_iso (chosen K m) ht
  exact transport_fibre (s K m).geometric e
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Positive.TheOneDivisorExtensionBeforeTrivializingTheCover
section


/-! # The one divisor theorem before choosing a trivialization -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting
open Polynomial IsLocalRing BUFM.Patch.CompleteAlgebra
open scoped TensorProduct
universe u v w
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 390000
variable {R B : Type u} [CommRing R] [CommRing B]
/-- Finite flat étale extension after the prime-to-residue-characteristic
root construction, as in SGA 1, XIII, Proposition 5.2. -/
def DiscExtension : Prop :=
  ∀ (A : Type u) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CharZero A]
    [IsAdicComplete (maximalIdeal A) A] [IsAlgClosed (ResidueField A)],
    ringChar (ResidueField A) ≠ 0 →
    ∀ (V : Type u) [CommRing V] [Algebra (Punctured A) V] [Module.Finite (Punctured A) V]
    [Module.Flat (Punctured A) V] [Algebra.Etale (Punctured A) V],
    ∃ d : ℕ, (d : ResidueField A) ≠ 0 ∧
      ∃ (B : Type u) (_ : CommRing B) (_ : Algebra (ClosedRoot A d) B)
        (_ : Module.Finite (ClosedRoot A d) B) (_ : Module.Flat (ClosedRoot A d) B)
        (_ : Algebra.Etale (ClosedRoot A d) B),
        ∀ (T : Type u) [CommRing T] [Algebra (Punctured A) T]
          [Algebra (ClosedRoot A d) T] [IsLocalization.Away (oldParameter A d) T],
          (∀ r : PowerSeries A,
            algebraMap (ClosedRoot A d) T (algebraMap (PowerSeries A) _ r) =
            algebraMap (Punctured A) T (algebraMap (PowerSeries A) _ r)) →
          Nonempty ((T ⊗[Punctured A] V) ≃ₐ[T] (T ⊗[ClosedRoot A d] B))

theorem DiscExtension.raynaud (h : DiscExtension.{u}) : Raynaud.{u} := by
  intro A _ _ _ _ _ _ hc V _ _ _ _ _
  obtain ⟨d,hd,B,i,j,a,b,c,he⟩ := h A hc V
  letI := (restrictRoot A d).toAlgebra
  haveI : IsLocalization.Away (oldParameter A d) (OpenRoot A d) := open_localization A d
  obtain ⟨e⟩ := he (OpenRoot A d) (restrict_scalar A d)
  have hn : d ≠ 0 := fun ht ↦ hd (by rw [ht,Nat.cast_zero])
  obtain ⟨h₁,h₂,h₃,hx⟩ := disc_properties (R:=A)
  obtain ⟨I,hI,⟨s⟩⟩ := root_splitting (B:=B) hn hx (OpenRoot A d)
  exact ⟨d,hd,I,hI,⟨e.trans s⟩⟩
end BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting

end
end


-- Positive.RootOfAUnitInACompleteStrictlyLocalRing
section


/-! # Extracting roots of units in a complete local ring with algebraically closed residue -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting.Branch
open scoped PowerSeries Classical
open Polynomial IsLocalRing
universe u
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 410000
variable {k : Type u} [Field k]
variable {A : Type u} [CommRing A] [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A]
    [IsAlgClosed (ResidueField A)] {d : ℕ} [NeZero d]
theorem unit_root (hd : (d : ResidueField A) ≠ 0) (a : Aˣ) :
    ∃ b : Aˣ, b.val ^ d = a.val := by
  obtain ⟨ξ,hξ⟩ := IsAlgClosed.exists_pow_nat_eq (residue A a.val) (NeZero.pos d)
  have hξ₀ : ξ ≠ 0 := by
    intro hz
    apply (a.isUnit.map (residue A)).ne_zero
    rw [← hξ,hz,zero_pow (NeZero.ne d)]
  obtain ⟨x,hx⟩ := residue_surjective (R:=A) ξ
  let f := X^d - C a.val
  have h₀ : f.eval x ∈ maximalIdeal A := by
    rw [← residue_eq_zero_iff]
    simp only [f,eval_sub,eval_pow,eval_X,eval_C,map_sub,map_pow,hx,hξ,sub_self]
  have h₁ : IsUnit (residue A (f.derivative.eval x)) := by
    simp only [f,Polynomial.derivative_sub,derivative_X_pow,derivative_C,sub_zero,
      eval_mul,eval_C,eval_natCast,eval_pow,eval_X,map_mul,map_pow,map_natCast,hx]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero hd (pow_ne_zero _ hξ₀))
  obtain ⟨y,hy,-⟩ := HenselianRing.is_henselian f
    (monic_X_pow_sub_C a.val (NeZero.ne d)) x h₀ h₁
  have he : y ^ d = a.val := by
    simpa only [Polynomial.IsRoot,f,eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero] using hy
  have hu : IsUnit y := (isUnit_pow_iff (NeZero.ne d)).mp (he.symm ▸ a.isUnit)
  exact ⟨hu.unit,he⟩
end BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting.Branch

end
end


-- Positive.EveryNonzeroSeriesVanishingAtTheOriginIsAPowerOfAParameter
section



/-! # Straightening the equation of the pole in residue characteristic zero -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting.Branch
open scoped PowerSeries Classical
open PowerSeries
universe u
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 410000
variable {k : Type u} [Field k]
open IsLocalRing
theorem disc_unit_root [IsAlgClosed k] [CharZero k] {d : ℕ} [NeZero d] (a : k⟦X⟧ˣ) :
    ∃ b : k⟦X⟧ˣ, b.val ^ d = a.val := by
  haveI : IsAdicComplete (maximalIdeal k) k := by
    rw [maximalIdeal_eq_bot]
    infer_instance
  haveI : IsAlgClosed (ResidueField k) :=
    residue_closed_of_quotient (RingHom.id k) Function.surjective_id
  obtain ⟨-,hc,ha,-⟩ := disc_properties (R:=k)
  have hd : (d : ResidueField k⟦X⟧) ≠ 0 := by
    let j := (residue k⟦X⟧).comp (C k)
    rw [← map_natCast j d]
    exact (map_ne_zero_iff j j.injective).mpr (Nat.cast_ne_zero.mpr (NeZero.ne d))
  exact unit_root hd a

theorem flatten [IsAlgClosed k] [CharZero k] (f : k⟦X⟧) (hf : f ≠ 0)
    (h₀ : constantCoeff k f = 0) :
    ∃ (d : ℕ) (_ : NeZero d) (b : k⟦X⟧ˣ), (b.val * X) ^ d = f := by
  let d := f.order.toNat
  have hu := isUnit_divided_by_X_pow_order hf
  have he : X ^ d * hu.unit.val = f := X_pow_order_mul_divXPowOrder
  have h : d ≠ 0 := by
    intro h
    rw [h,pow_zero,one_mul] at he
    have hv : IsUnit f := he ▸ hu.unit.isUnit
    exact (hv.map (constantCoeff k)).ne_zero h₀
  letI : NeZero d := ⟨h⟩
  obtain ⟨u,ht⟩ := disc_unit_root (d:=d) hu.unit
  exact ⟨d,inferInstance,u, by rw [mul_pow,ht,mul_comm,he]⟩
end BUFM.PositiveBG.Specialization.RadicalCover.Generic.Splitting.Branch

end
end


-- Positive.AUniformizerCoordinateOnAnEquicharacteristicCompleteCurve
section





/-! # A complete equicharacteristic discrete valuation ring over its finite residue field -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 350000
open scoped PowerSeries
open Geometry Curves
variable {p n : ℕ} [Fact p.Prime]

variable {A F : Type u} [CommRing A] [IsLocalRing A] [CharP A p]
    [Field F] [Finite F] [CharP F p]

include p in
theorem section_on_a_finite_residue_field [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A]
    [Finite (ResidueField A)] (q : F →+* ResidueField A) :
    ∃ a : F →+* A, (residue A).comp a = q := by
  let c := ZMod.castHom (dvd_refl p) F
  let c' := c.codRestrict c.fieldRange (fun x ↦ ⟨x,rfl⟩)
  have h : Function.Surjective c' := by
    rintro ⟨y,x,rfl⟩
    exact ⟨x,rfl⟩
  let e := (RingEquiv.ofBijective c' ⟨c'.injective,h⟩).symm
  let a := (ZMod.castHom (dvd_refl p) A).comp e.toRingHom
  let f := (ZMod.castHom (dvd_refl p) F).comp e.toRingHom
  have hh : q.comp f = (residue A).comp a :=
    congrArg (fun g : ZMod p →+* ResidueField A ↦ g.comp e.toRingHom) (RingHom.ext_zmod
      (q.comp (ZMod.castHom (dvd_refl p) F)) ((residue A).comp (ZMod.castHom (dvd_refl p) A)))
  obtain ⟨s,_,hs⟩ := EtaleConstruction.finite_fields f (T := A) a q hh
  exact ⟨s,hs⟩


end BUFM.PositiveBG

end

noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 350000
open scoped PowerSeries
open Geometry Curves
variable {p n : ℕ} [Fact p.Prime]

include p in
/-- A uniformizer gives a power series coordinate over the residue field.
The surjectivity argument uses completeness and finite closed fibre. -/
theorem coordinate_on_complete_curve (R : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharP R p] :
    Nonempty ((ResidueField R)⟦X⟧ ≃+* R) := by
  classical
  let k := ResidueField R
  haveI : CharP k p := CharP.of_ringHom_of_ne_zero (residue R) p (Fact.out : p.Prime).ne_zero
  obtain ⟨b,hb⟩ := section_on_a_finite_residue_field (p := p) (A := R) (RingHom.id k)
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hm := (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ
  have hv : π ∈ maximalIdeal R := hm.symm ▸ Ideal.subset_span (Set.mem_singleton π)
  obtain ⟨g,hc,hx⟩ := Specialization.RadicalCover.Generic.Splitting.SeriesPoint.evaluate hv
  let f := g.comp (PowerSeries.map b)
  have hf : f PowerSeries.X = π := by rw [RingHom.comp_apply,PowerSeries.map_X,hx]
  have hI : Ideal.map f (maximalIdeal k⟦X⟧) = maximalIdeal R := by
    rw [PowerSeries.maximalIdeal_eq_span_X,Ideal.map_span,Set.image_singleton,hf,hm]
  haveI : IsLocalHom f := by
    refine ⟨fun x hx' ↦ ?_⟩
    by_contra he
    have : f x ∈ maximalIdeal R := hI ▸ Ideal.mem_map_of_mem f (show x ∈ maximalIdeal k⟦X⟧ from he)
    exact this hx'
  haveI := FiniteDVR.complete_series k
  let j : ResidueField k⟦X⟧ ≃+* k := PowerSeries.residueFieldOfPowerSeries
  haveI : Finite (ResidueField k⟦X⟧) := Finite.of_injective j j.injective
  have hs : Function.Surjective f := by
    apply Series.onto_of_closed_fibre
    intro x
    refine ⟨PowerSeries.C k (residue R x),?_⟩
    rw [hI,← residue_eq_zero_iff,map_sub,RingHom.comp_apply,PowerSeries.map_C,hc,sub_eq_zero]
    exact (DFunLike.congr_fun hb (residue R x)).symm
  have hi : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro x h
    by_contra h'
    obtain ⟨n,u,he⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h'
      (PowerSeries.X_irreducible (R := k))
    rw [he,map_mul,map_pow,hf] at h
    exact mul_ne_zero (u.isUnit.map f).ne_zero (pow_ne_zero _ hπ.ne_zero) h
  exact ⟨RingEquiv.ofBijective f ⟨hi,hs⟩⟩

end BUFM.PositiveBG

end
end


-- Positive.TheLeastCounterexampleOnTheFormalDisc
section



/-! # A minimal counterexample on a formal disc with the same coefficient prime -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 350000
open scoped PowerSeries
open Geometry Curves
variable {p n : ℕ} [Fact p.Prime]

/-- The prime is fixed and the least rank is bounded by the original rank.
The generic span condition is over every field extension of the fraction field. -/
theorem counterexample_on_a_disc (C : GenericLaws.{u,v})
    {K : Type u} [Field K] [NumberField K] {A : Type v} [CommRing A] [IsLocalRing A]
    (hn : 0 < n) (hc : Coefficients A p) {S : Set (Place K)} (hS : S.Finite)
    {ρ : GK K →* GLn n A} (hr : AdicContinuous ρ)
    (hu : UnramifiedOutside S ρ) (ht : TorsionAt p ρ) (he : ¬(Set.range ρ).Finite) :
    ∃ m, 2 ≤ m ∧ m ≤ n ∧ Minimal.{u,v} p m ∧
      ∃ V : Witness.{u,v} p m, V.Trivial ∧ V.Dense ∧
        (∃ z : V.K, IsPrimitiveRoot z (p^2)) ∧
        Nonempty ((ResidueField V.D.D)⟦X⟧ ≃+* V.D.D) := by
  haveI := hc.noeth
  obtain ⟨D,f,hc',hl,hf⟩ := detect_all C.classBound C.endDensity hn hc (C.pit _)
    (C.normalize _ hc.prime) hS hr hu he
  have h : Nonempty (Witness.{u,v} p n) :=
    ⟨⟨K,D,hn,S,hS,change f ρ,change_continuous hr hl,change_ramification f hu,
      change_torsion f ht,hf⟩⟩
  obtain ⟨m,hm,hm',hmin,⟨U⟩⟩ := least C.classAway h
  haveI : NeZero (p^2) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨V,hV,hζ⟩ := U.kill_and_adjoin (p^2)
  exact ⟨m,hm,hm',hmin,V,hV,V.dense C hmin,hζ,coordinate_on_complete_curve (p:=p) V.D.D⟩

end BUFM.PositiveBG

end

noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 350000
open scoped PowerSeries
open Geometry Curves
variable {p n : ℕ} [Fact p.Prime]

/-- Lemma 2.1 in the absolute Galois formulation. -/
theorem disc_of_failure (C : GenericLaws.{u,v}) (h : ¬ Torsion.{u,v}) :
    ∃ (p n : ℕ) (_ : Fact p.Prime), 2 ≤ n ∧ Minimal.{u,v} p n ∧
      ∃ V : Witness.{u,v} p n, V.Trivial ∧ V.Dense ∧
        (∃ z : V.K, IsPrimitiveRoot z (p^2)) ∧
        Nonempty ((ResidueField V.D.D)⟦X⟧ ≃+* V.D.D) := by
  classical
  by_contra hf
  apply h
  intro K _ _ p n hn A _ _ hc S hS ρ hr hu ht
  by_contra he
  haveI : Fact p.Prime := ⟨hc.prime⟩
  obtain ⟨m,hm,_,hl,V,hV,hd,hζ,hc'⟩ := counterexample_on_a_disc C hn hc hS hr hu ht he
  exact hf ⟨p,m,‹Fact p.Prime›,hm,hl,V,hV,hd,hζ,hc'⟩

end BUFM.PositiveBG

end
end
