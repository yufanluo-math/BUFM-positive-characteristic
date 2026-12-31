import CoreBatch10168
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra


-- PencilTaylorJets
section




set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
namespace Purity.Taylor
open scoped nonZeroDivisors PowerSeries Polynomial
open Polynomial
variable {k F : Type u} [Field k] [Field F] {p : ℕ}
variable {R A D : Type u} [CommRing R] [CommRing A] [CommRing D] 
    [Algebra R A] [Algebra R D] [Algebra.Etale R A]
open Algebra

def project (R : Type u) [CommRing R] [Algebra R D] {I J : Ideal D} (h : I ≤ J) :
    (D ⧸ I) →ₐ[R] (D ⧸ J) :=
  { Ideal.Quotient.factor h with commutes' := fun _ => rfl }

theorem project_surjective {I J : Ideal D} (h : I ≤ J) : Surjective (project R h) := by
  intro y
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨Ideal.Quotient.mk I x,rfl⟩

theorem ideal_step (I : Ideal D) (n : ℕ) : I^(n+1) ≤ I := Ideal.pow_le_self (by omega)

theorem project_nil (I : Ideal D) (n : ℕ) :
    IsNilpotent (RingHom.ker (project R (ideal_step I n)).toRingHom) := by
  change IsNilpotent (RingHom.ker (Ideal.Quotient.factor (ideal_step I n)))
  rw [Ideal.Quotient.factor_ker]
  refine ⟨n+1,?_⟩
  rw [← Ideal.map_pow,Ideal.map_quotient_self]
  rfl

theorem project_chain {I J K : Ideal D} (h : I ≤ J) (h' : J ≤ K) (x : D ⧸ I) :
    project R h' (project R h x) = project R (h.trans h') x := by
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

variable {I : Ideal D}

def finiteLift (f : A →ₐ[R] D ⧸ I) (n : ℕ) : A →ₐ[R] D ⧸ (I^(n+1)) :=
  FormallySmooth.liftOfSurjective f (project R (ideal_step I n))
    (project_surjective (R:=R) _) (project_nil (R:=R) I n)

theorem finiteLift_reduce (f : A →ₐ[R] D ⧸ I) (n : ℕ) (x : A) :
    project R (ideal_step I n) (finiteLift f n x) = f x :=
  FormallySmooth.liftOfSurjective_apply f (project R (ideal_step I n))
    (project_surjective (R:=R) _) (project_nil (R:=R) I n) x

theorem finiteLift_project (f : A →ₐ[R] D ⧸ I) {n m : ℕ} (h : I^(n+1) ≤ I^(m+1)) (x : A) :
    project R h (finiteLift f n x) = finiteLift f m x := by
  suffices hh : (project R h).comp (finiteLift f n) = finiteLift f m from AlgHom.congr_fun hh x
  refine FormallyUnramified.ext' _ (project_nil (R:=R) I m) _ _ ?_
  intro y
  change project R (ideal_step I m) (project R h (finiteLift f n y)) =
    project R (ideal_step I m) (finiteLift f m y)
  exact (project_chain (R:=R) h (ideal_step I m) (finiteLift f n y)).trans
    ((finiteLift_reduce f n y).trans (finiteLift_reduce f m y).symm)

end Purity.Taylor
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
namespace Purity.Taylor
open scoped nonZeroDivisors PowerSeries Polynomial
open Polynomial
variable {k F : Type u} [Field k] [Field F] {p : ℕ}
variable {R A O : Type u} [CommRing R] [CommRing A] [CommRing O]
    [Algebra R A] [Algebra R O⟦X⟧] [Algebra.Etale R A]

def zero (O : Type u) [CommRing O] : Ideal O⟦X⟧ := Ideal.span {PowerSeries.X}

theorem through_order (m : ℕ) {x y : O⟦X⟧} :
    Ideal.Quotient.mk (zero O ^ (m+1)) x = Ideal.Quotient.mk (zero O ^ (m+1)) y ↔
      ∀ n, n ≤ m → PowerSeries.coeff O n x = PowerSeries.coeff O n y := by
  rw [Ideal.Quotient.eq,zero,Ideal.span_singleton_pow,Ideal.mem_span_singleton,
    PowerSeries.X_pow_dvd_iff]
  simp only [map_sub,sub_eq_zero,Nat.lt_succ_iff]

theorem series_ext {x y : O⟦X⟧} (h : ∀ n, Ideal.Quotient.mk (zero O ^ (n+1)) x =
    Ideal.Quotient.mk (zero O ^ (n+1)) y) : x = y :=
  PowerSeries.ext fun n => (through_order n).mp (h n) n le_rfl

variable (f : A →ₐ[R] O⟦X⟧ ⧸ zero O)

theorem series_lift (x : A) :
    ∃ y : O⟦X⟧, ∀ n, Ideal.Quotient.mk (zero O ^ (n+1)) y = finiteLift f n x := by
  choose z h using fun n => Ideal.Quotient.mk_surjective (finiteLift f n x)
  refine ⟨PowerSeries.mk fun n => PowerSeries.coeff O n (z n),fun m => ?_⟩
  rw [←h]
  apply (through_order m).mpr
  intro n hn
  rw [PowerSeries.coeff_mk]
  have he := finiteLift_project f (n:=m) (m:=n)
    (Ideal.pow_le_pow_right (Nat.succ_le_succ hn)) x
  rw [←h,←h] at he
  exact ((through_order n).mp he n le_rfl).symm

def limitLift : A →ₐ[R] O⟦X⟧ := by
  choose g hg using series_lift f
  exact {
    toFun := g
    map_zero' := series_ext fun n => by rw [hg,map_zero,map_zero]
    map_one' := series_ext fun n => by rw [hg,map_one,map_one]
    map_add' := fun a b => series_ext fun n => by rw [hg,map_add,map_add,hg,hg]
    map_mul' := fun a b => series_ext fun n => by rw [hg,map_mul,map_mul,hg,hg]
    commutes' := fun r => series_ext fun n => by rw [hg,(finiteLift f n).commutes]; rfl }

end Purity.Taylor
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
namespace Purity.Taylor
open scoped nonZeroDivisors PowerSeries Polynomial
open Polynomial
variable {k F : Type u} [Field k] [Field F] {p : ℕ}
variable {R A B O : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing O]
    [Algebra B[X] R] [Algebra R A] [Algebra.Etale R A]

theorem series_existence (M : Submonoid B[X]) [IsLocalization M R]
    (e : B →+* O) (f : A →+* O)
    (h : ∀ t : B[X], f (base (R:=R) t) = e (t.coeff 0)) :
    ∃ g : A →+* O⟦X⟧, ∀ t : B[X], g (base (R:=R) t) = (t.map e : O⟦X⟧) := by
  let q := coeToPowerSeries.ringHom.comp (mapRingHom e)
  have hq (x : M) : IsUnit (q x) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    change IsUnit (PowerSeries.constantCoeff O (x.val.map e))
    rw [constantCoeff_coe,coeff_map,← h]
    exact (IsLocalization.map_units R x).map (f.comp (algebraMap R A))
  let s : R →+* O⟦X⟧ := IsLocalization.lift hq
  letI := s.toAlgebra
  let T := Ideal.Quotient.mk (zero O)
  have ha : (T.comp ((PowerSeries.C O).comp f)).comp (algebraMap R A) = T.comp s := by
    apply IsLocalization.ringHom_ext M
    apply RingHom.ext
    intro t
    change T (PowerSeries.C O (f (base (R:=R) t))) = T (s (algebraMap B[X] R t))
    rw [h,show s (algebraMap B[X] R t) = q t from IsLocalization.lift_eq hq t]
    rw [Ideal.Quotient.eq,zero,Ideal.mem_span_singleton,PowerSeries.X_dvd_iff]
    change PowerSeries.constantCoeff O (PowerSeries.C O _ - ((t.map e) : O⟦X⟧)) = 0
    rw [map_sub,PowerSeries.constantCoeff_C,constantCoeff_coe,coeff_map,sub_self]
  let G : A →ₐ[R] O⟦X⟧ ⧸ zero O :=
    { T.comp ((PowerSeries.C O).comp f) with commutes' := RingHom.congr_fun ha }
  refine ⟨(limitLift G).toRingHom,fun t => ?_⟩
  exact ((limitLift G).commutes _).trans (IsLocalization.lift_eq hq t)

theorem series_inj [IsDomain A] [Nontrivial R] [Algebra.IsIntegral R A]
    (M : Submonoid B[X]) [IsLocalization M R] (e : B →+* O) (he : Injective e)
    (g : A →+* O⟦X⟧) (hg : ∀ t : B[X], g (base (R:=R) t) = (t.map e : O⟦X⟧)) :
    Injective g := by
  rw [RingHom.injective_iff_ker_eq_bot]
  refine Ideal.eq_bot_of_comap_eq_bot (R:=R) (eq_bot_iff.mpr ?_)
  intro x hx
  have h : g (algebraMap R A x) = 0 := hx
  obtain ⟨⟨a,b⟩,ha⟩ := IsLocalization.surj M x
  change x * algebraMap B[X] R b = algebraMap B[X] R a at ha
  have ha' : (a.map e : O⟦X⟧) = 0 := by
    rw [←hg]
    change g (algebraMap R A (algebraMap B[X] R a)) = _
    rw [←ha,map_mul,map_mul,h,zero_mul]
  have hz : a = 0 := (Polynomial.map_injective _ he) ((Polynomial.coe_injective O)
    (ha'.trans (by rw [Polynomial.map_zero]; exact (map_zero coeToPowerSeries.ringHom).symm)))
  apply (IsLocalization.map_units R b).mul_right_cancel
  change x * algebraMap B[X] R b = 0 * _
  rw [ha,hz,map_zero,zero_mul]

end Purity.Taylor
end BUFM.PoleProof
end
#print axioms BUFM.PoleProof.Purity.Taylor.series_existence

end


-- PencilTaylorCriterionResult
section


set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
namespace Purity.Taylor
open scoped nonZeroDivisors PowerSeries Polynomial
open Polynomial
variable {k F : Type u} [Field k] [Field F] {p : ℕ}
open IsLocalRing Algebra
open scoped TensorProduct
variable {R A D C : Type u} [CommRing R] [CommRing A] [CommRing D] [CommRing C]
    [Algebra R A] [IsDomain D] [IsDiscreteValuationRing D] [Algebra D C]

structure Over (D C : Type u) [CommRing D] [CommRing C] [Algebra D C] [IsLocalRing D] where
  O : Type u
  [ring : CommRing O]
  [domain : IsDomain O]
  [dvr : IsDiscreteValuationRing O]
  i : D →+* O
  injective : Injective i
  maximal : ∀ x ∈ maximalIdeal D, i x ∈ maximalIdeal O
  preserves : ∀ c, Irreducible c → Irreducible (i c)
  j : C →+* O
  lift : ∀ a, j (algebraMap D C a) = i a

attribute [instance] Over.ring Over.domain Over.dvr

theorem over_domain [Module.Finite D C] [FormallyUnramified D C] [IsDomain C]
    (hi : Injective (algebraMap D C)) : Nonempty (Over D C) := by
  obtain ⟨P,-,hp,h⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (maximalIdeal D) (⊥ : Ideal C)
    (by rw [Ideal.comap_bot_of_injective _ hi]; exact bot_le)
  let O := Localization.AtPrime P
  let j := algebraMap C O
  let i := algebraMap D O
  have hj : Injective j := IsLocalization.injective O P.primeCompl_le_nonZeroDivisors
  have hi' : Injective i := by
    rw [show i = j.comp (algebraMap D C) from IsScalarTower.algebraMap_eq D C O]
    exact hj.comp hi
  have hh (t : D) : i t ∈ maximalIdeal O ↔ t ∈ maximalIdeal D := by
    rw [show i = j.comp (algebraMap D C) from IsScalarTower.algebraMap_eq D C O,←h]
    exact IsLocalization.AtPrime.to_map_mem_maximal_iff O P _
  haveI : IsLocalHom (algebraMap D O) := ⟨fun t ht =>
    Classical.byContradiction fun hh' => ((hh t).mpr hh') ht⟩
  haveI : IsNoetherianRing C := IsNoetherianRing.of_finite D C
  haveI : IsNoetherianRing O := IsLocalization.isNoetherianRing P.primeCompl O inferInstance
  haveI : FormallyUnramified C O := FormallyUnramified.of_isLocalization P.primeCompl
  haveI := FormallyUnramified.comp D C O
  haveI : EssFiniteType C O := EssFiniteType.of_isLocalization O P.primeCompl
  haveI := EssFiniteType.comp D C O
  have hgen (c : D) (hc : Irreducible c) : maximalIdeal O = Ideal.span {i c} := by
    rw [←FormallyUnramified.map_maximalIdeal (R:=D),hc.maximalIdeal_eq,
      Ideal.map_span,Set.image_singleton]
  have hir (c : D) (hc : Irreducible c) : Irreducible (i c) :=
    IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal _
      ((map_ne_zero_iff _ hi').mpr hc.ne_zero) (hgen c hc)
  obtain ⟨c,hc⟩ := IsDiscreteValuationRing.exists_irreducible D
  have hO := IsLocalization.AtPrime.not_isField C (P:=P) (by
    intro hb
    have ht : algebraMap D C c ∈ P := show c ∈ P.comap (algebraMap D C)
      from (by rw [h]; exact hc.not_isUnit)
    rw [hb] at ht
    exact (map_ne_zero_iff _ hi).mpr hc.ne_zero ht) O
  have ht : IsDiscreteValuationRing O ↔ (maximalIdeal O).IsPrincipal :=
    (IsDiscreteValuationRing.TFAE O hO).out 0 4
  haveI : IsDiscreteValuationRing O := ht.mpr ⟨_,hgen c hc⟩
  exact ⟨⟨O,i,hi',fun t => (hh t).mpr,hir,j,fun a =>
    (IsScalarTower.algebraMap_apply D C O a).symm⟩⟩

end Purity.Taylor
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
namespace Purity.Taylor
open scoped nonZeroDivisors PowerSeries Polynomial
open Polynomial
variable {k F : Type u} [Field k] [Field F] {p : ℕ}
open IsLocalRing Algebra
open scoped TensorProduct
variable {R A D C : Type u} [CommRing R] [CommRing A] [CommRing D] [CommRing C]
    [Algebra R A] [IsDomain D] [IsDiscreteValuationRing D] [Algebra D C]

theorem over [Module.Finite D C] [FormallyUnramified D C]
    (hi : Injective (algebraMap D C)) : Nonempty (Over D C) := by
  haveI : (⊥ : Ideal D).IsPrime := Ideal.bot_prime
  obtain ⟨P,-,hp,h⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (⊥ : Ideal D) (⊥ : Ideal C)
    (by rw [Ideal.comap_bot_of_injective _ hi])
  have hi' : Injective (algebraMap D (C ⧸ P)) := by
    rw [RingHom.injective_iff_ker_eq_bot]
    refine eq_bot_iff.mpr ?_
    intro a ha
    have ha' : a ∈ P.comap (algebraMap D C) := show algebraMap D C a ∈ P
      from Ideal.Quotient.eq_zero_iff_mem.mp ha
    exact h ▸ ha'
  obtain ⟨T⟩ := over_domain hi'
  exact ⟨⟨T.O,T.i,T.injective,T.maximal,T.preserves,
    T.j.comp (Ideal.Quotient.mk P),T.lift⟩⟩

theorem integral_faithful [Module.Finite R A] [Module.Flat R A]
    (hi : Injective (algebraMap R A)) : Module.FaithfullyFlat R A := by
  apply Module.FaithfullyFlat.of_specComap_surjective
  intro p
  obtain ⟨P,-,hp,h⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p.asIdeal (⊥ : Ideal A)
    (by rw [Ideal.comap_bot_of_injective _ hi]; exact bot_le)
  exact ⟨⟨P,hp⟩,PrimeSpectrum.ext h⟩

theorem over_fibre [Module.Finite R A] [Module.Flat R A] [Algebra.FormallyUnramified R A]
    [Algebra R D] (hi : Injective (algebraMap R A)) :
    Nonempty (Over D (D ⊗[R] A)) := by
  haveI := integral_faithful hi
  apply over
  intro x y h
  apply Module.FaithfullyFlat.tensorProduct_mk_injective (A:=R) (B:=A) D
  exact congrArg (Algebra.TensorProduct.comm R D A) h

end Purity.Taylor
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
namespace Purity.Taylor
open scoped nonZeroDivisors PowerSeries Polynomial
open Polynomial
variable {k F : Type u} [Field k] [Field F] {p : ℕ}
open IsLocalRing
open scoped nonZeroDivisors
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [IsDomain R] [IsDomain A] [IsDomain B]
variable [IsDedekindDomain B] [IsNoetherianRing R] [IsIntegrallyClosed R]
    [Algebra B[X] R] [Algebra R A] 
    {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {K L E : Type u} [Field K] [Field L] [Field E]
    [Algebra R K] [IsFractionRing R K] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [FiniteDimensional K L] [IsGalois K L]
open scoped TensorProduct

theorem local_uniformizer (v : Ideal B) [v.IsMaximal] (hv : v ≠ ⊥) :
    ∃ c : B, Irreducible (algebraMap B (Localization.AtPrime v) c) := by
  let D := Localization.AtPrime v
  haveI := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B hv D
  obtain ⟨t,ht⟩ := IsDiscreteValuationRing.exists_irreducible D
  obtain ⟨⟨c,b⟩,hc⟩ := IsLocalization.surj v.primeCompl t
  obtain ⟨u,hu⟩ := IsLocalization.map_units D b
  exact ⟨c,Associated.irreducible (p:=t) ⟨u,by rw [hu]; exact hc⟩ ht⟩

variable [Algebra A L] [IsScalarTower R A L] [IsFractionRing A L]
    [Module.Finite R A] [Module.Flat R A] [Algebra.Etale R A]

include A in
theorem etale_series (M : Submonoid B[X]) [IsLocalization M R]
    (e : B →+* O) (he : Injective e)
    (f : A →+* O) (hf : ∀ t : B[X], f (base (R:=R) t) = e (t.coeff 0)) :
    ∃ u : L →+* FractionRing O⟦X⟧, ∀ t : B[X],
      u (algebraMap R L (algebraMap B[X] R t)) = algebraMap O⟦X⟧ _ (t.map e) := by
  obtain ⟨g,hg⟩ := series_existence M e f hf
  let i := algebraMap O⟦X⟧ (FractionRing O⟦X⟧)
  have hi : Injective (i.comp g) :=
    (IsFractionRing.injective O⟦X⟧ _).comp (series_inj M e he g hg)
  refine ⟨IsFractionRing.lift hi, fun t => ?_⟩
  rw [IsScalarTower.algebraMap_apply R A L, IsFractionRing.lift_algebraMap]
  exact congrArg i (hg t)

include A in
theorem etale_branch (M : Submonoid B[X]) [IsLocalization M R] (v : Ideal B) [v.IsMaximal]
    (hv : v ≠ ⊥) (h0 : ∀ t ∈ M, t.coeff 0 ∉ v) : Nonempty (Branch R K L v) := by
  let D := Localization.AtPrime v
  haveI := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B hv D
  let i := algebraMap B D
  let z := i.comp (evalRingHom 0)
  have hx (q : M) : IsUnit (z q) := by
    change IsUnit (algebraMap B D (Polynomial.eval 0 (q:B[X])))
    rw [←coeff_zero_eq_eval_zero]
    exact (IsLocalization.AtPrime.isUnit_to_map_iff D v _).mpr (h0 q q.2)
  let s : R →+* D := IsLocalization.lift hx
  letI := s.toAlgebra
  have hi : Injective (algebraMap R A) := by
    apply Injective.of_comp (f := algebraMap A L)
    have h : Injective (algebraMap R L) := by
      rw [IsScalarTower.algebraMap_eq R K L]
      exact (algebraMap K L).injective.comp (IsFractionRing.injective R K)
    rw [IsScalarTower.algebraMap_eq R A L] at h
    exact h
  obtain ⟨U⟩ := over_fibre (D:=D) hi
  let e := U.i.comp i
  have he : Injective e := U.injective.comp
    (IsLocalization.injective D v.primeCompl_le_nonZeroDivisors)
  let j : A →ₐ[R] D ⊗[R] A := Algebra.TensorProduct.includeRight
  have hf (t : B[X]) : U.j.comp j.toRingHom (base (R:=R) t) = e (t.coeff 0) := by
    change U.j (j (algebraMap R A (algebraMap B[X] R t))) = _
    rw [j.commutes,IsScalarTower.algebraMap_apply R D (D ⊗[R] A),U.lift]
    change U.i (IsLocalization.lift hx (algebraMap B[X] R t)) = U.i (i _)
    rw [IsLocalization.lift_eq,coeff_zero_eq_eval_zero]
    rfl
  obtain ⟨u,hu⟩ := etale_series (L:=L) M e he _ hf
  obtain ⟨c,hc⟩ := local_uniformizer v hv
  have h : ∀ a ∈ v, (residue U.O).comp e a = 0 := fun a ha => (residue_eq_zero_iff _).mpr
    (U.maximal _ ((IsLocalization.AtPrime.to_map_mem_maximal_iff D v a).mpr ha))
  refine ⟨⟨U.O,e,Ideal.Quotient.lift v _ h,fun _ => rfl,c,U.preserves _ hc,u,fun t => ?_⟩⟩
  exact (congrArg u (IsScalarTower.algebraMap_apply R K L (algebraMap B[X] R t)).symm).trans (hu t)

end Purity.Taylor
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
namespace Purity.Taylor
open scoped nonZeroDivisors PowerSeries Polynomial
open Polynomial
variable {k F : Type u} [Field k] [Field F] {p : ℕ}
variable {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    [IsDomain R] [IsDomain S] [IsDomain B] [Algebra R S] [Algebra S A]
    {K E : Type u} [Field K] [Field E] [Algebra R K] [Algebra S K] [IsScalarTower R S K]
    [Algebra K E] [Algebra S E] [Algebra R E] [IsScalarTower R S E] [IsScalarTower R K E]
    [IsScalarTower S K E] [IsFractionRing R K] [IsGalois K E] [IsAlgClosed E]

open IntermediateField

theorem normal_adjoin (X : Set E) (hx : ∀ σ : E →ₐ[K] E, ∀ x ∈ X, σ x ∈ X) :
    Normal K (adjoin K X) := by
  apply normal_iff_forall_map_le.mpr
  intro σ
  rw [adjoin_map]
  exact adjoin.mono _ _ _ (Set.image_subset_iff.mpr (hx _))

theorem inertia_adjoin (X : Set E) (hx : ∀ σ : E →ₐ[K] E, ∀ x ∈ X, σ x ∈ X)
    (g : E ≃ₐ[K] E) (hg : ∀ x ∈ X, g x = x)
    (σ : adjoin K X →ₐ[K] E) (a : adjoin K X) : g (σ a) = σ a := by
  obtain ⟨τ,hτ⟩ := extend_hom (adjoin K X).val σ
  rw [←hτ]
  have hu : τ a ∈ adjoin K X :=
    adjoin_induction K (p := fun x _ => τ x ∈ adjoin K X)
      (fun x h => subset_adjoin _ _ (hx τ.toAlgHom x h))
      (fun _ => by dsimp only at *; rw [τ.commutes]; exact (adjoin K X).algebraMap_mem _)
      (fun _ _ _ _ h h' => by dsimp only at *; rw [map_add]; exact add_mem h h')
      (fun _ _ h => by dsimp only at *; rw [map_inv₀]; exact inv_mem h)
      (fun _ _ _ _ h h' => by dsimp only at *; rw [map_mul]; exact mul_mem h h') a.prop
  exact adjoin_induction K (p := fun x _ => g x = x) hg (g.commutes)
    (fun _ _ _ _ h h' => by dsimp only at *; rw [map_add,h,h'])
    (fun _ _ h => by dsimp only at *; rw [map_inv₀,h])
    (fun _ _ _ _ h h' => by dsimp only at *; rw [map_mul,h,h']) hu

variable [IsDedekindDomain B] [Algebra B[X] R] {d : B[X]} [IsLocalization.Away d R]

theorem expand_adjoin [IsNoetherianRing R] [IsIntegrallyClosed R] (hd : d ≠ 0)
    (X : Set E) [Finite X] (hx : ∀ σ : E →ₐ[K] E, ∀ x ∈ X, σ x ∈ X)
    (hg : ∀ P : Ideal (integralClosure R E), P.IsPrime →
      CodimensionTest (base (S:=B[X]) (R:=R)) P → ∀ g : E ≃ₐ[K] E, Inertia P g → ∀ x ∈ X, g x = x)
    (v : Ideal B) [v.IsMaximal] (hv : v ≠ ⊥)
    (h0 : ∀ q ∈ Submonoid.powers d, q.coeff 0 ∉ v)
    {x : E} (h : x ∈ X) : Expands R K v x := by
  let L := adjoin K X
  haveI : FiniteDimensional K L := finiteDimensional_adjoin (fun _ _ =>
    Algebra.IsIntegral.isIntegral _)
  haveI : Normal K L := normal_adjoin X hx
  haveI : IsGalois K L := ⟨⟩
  letI : Algebra R L := Algebra.compHom L (algebraMap R K)
  haveI : IsScalarTower R K L := .of_algebraMap_eq' rfl
  have H : UnramifiedTest (algebraMap B[X] R) K L E := by
    intro P hp hP
    apply (separated_iff (K:=K) hp).mpr
    exact fun g h' => inertia_adjoin X hx g (hg P hp hP g h')
  obtain ⟨hfin,hflat,het⟩ := H.finite_etale hd
  haveI := normalization_fraction (R:=R) (K:=K) (L:=L) (A:=integralClosure R L)
  exact ⟨L,inferInstance,inferInstance,subset_adjoin _ _ h,
    etale_branch (A:=integralClosure R L) (Submonoid.powers d) v hv h0⟩

end Purity.Taylor
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
namespace Purity.Taylor
open scoped nonZeroDivisors PowerSeries Polynomial
open Polynomial
variable {k F : Type u} [Field k] [Field F] {p : ℕ}
variable {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    [IsDomain R] [IsDomain S] [IsDomain B] [Algebra R S] [Algebra S A]
    {K E : Type u} [Field K] [Field E] [Algebra R K] [Algebra S K] [IsScalarTower R S K]
    [Algebra K E] [Algebra S E] [Algebra R E] [IsScalarTower R S E] [IsScalarTower R K E]
    [IsScalarTower S K E] [IsFractionRing R K] [IsGalois K E] [IsAlgClosed E]

open scoped nonZeroDivisors
variable [IsDedekindDomain B] [Algebra B[X] R] {d : B[X]} [IsLocalization.Away d R]

theorem bounded_of_test [Finite (A →ₐ[S] E)]
    (hd : d ≠ 0) (hne : ∀ v : Ideal B, v.IsMaximal → v ≠ ⊥)
    (hval : ∀ v : Ideal B, v.IsMaximal → d.map (Ideal.Quotient.mk v) ≠ 0 → d.coeff 0 ∉ v)
    (H : Test (algebraMap B[X] R) (postcompose (S:=S) (E:=E) A)) :
    bounded R K S A E (Submonoid.powers d) := by
  haveI := IsLocalization.isNoetherianRing (Submonoid.powers d) R inferInstance
  haveI : IsIntegrallyClosed R := normal_open hd
  intro v hv hu χ a
  let X := Set.range fun ψ : A →ₐ[S] E => ψ a
  have hx (σ : E →ₐ[K] E) (x : E) (h : x ∈ X) : σ x ∈ X := by
    obtain ⟨ψ,rfl⟩ := h
    exact ⟨(σ.restrictScalars S).comp ψ,rfl⟩
  refine expand_adjoin hd X hx ?_ v (hne v hv) ?_ (show χ a ∈ X from ⟨χ,rfl⟩)
  · intro P hp hP g hg x h
    obtain ⟨ψ,rfl⟩ := h
    exact DFunLike.congr_fun (H.inertia P hp hP (g.restrictScalars S) hg ψ) a
  rintro q ⟨n,rfl⟩
  rw [coeff_zero_eq_eval_zero,eval_pow]
  intro h
  have hh := hv.isPrime.mem_of_pow_mem n h
  rw [←coeff_zero_eq_eval_zero] at hh
  exact hval v hv (hu d (Submonoid.mem_powers _)) hh

theorem bounded_iff [Finite (A →ₐ[S] E)] [Module.Finite S A] [Algebra.Etale S A]
    [IsFractionRing S K] [IsLocalization ((B⁰.map C).map (algebraMap B[X] R)) S]
    (hd : d ≠ 0) (hne : ∀ v : Ideal B, v.IsMaximal → v ≠ ⊥)
    (hfin : ∀ v : Ideal B, v.IsMaximal → Finite (B ⧸ v))
    (hval : ∀ v : Ideal B, v.IsMaximal → d.map (Ideal.Quotient.mk v) ≠ 0 → d.coeff 0 ∉ v) :
    bounded R K S A E (Submonoid.powers d) ↔
    Test (algebraMap B[X] R) (postcompose (S:=S) (E:=E) A) := by
  haveI := IsLocalization.isNoetherianRing (Submonoid.powers d) R inferInstance
  haveI : IsIntegrallyClosed R := normal_open hd
  refine ⟨fun h => (good_iff (S:=S) _).mp ?_, bounded_of_test hd hne hval⟩
  exact h.reduction _ (IsLocalization.injective R (Submonoid.powers_le.mpr
    (mem_nonZeroDivisors_of_ne_zero hd))) hfin

end Purity.Taylor
end BUFM.PoleProof
end
#print axioms BUFM.PoleProof.Purity.Taylor.bounded_iff

end
