import FormalLifts
import Mathlib.RingTheory.Ideal.GoingUp

/-! Integral points of a finite étale algebra in an arbitrary field extension. -/

set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Etale
open scoped Classical
open PowerSeries
universe u
set_option maxHeartbeats 1300000
set_option linter.unusedSectionVars false
variable {R A B K : Type u} [CommRing R] [CommRing A] [CommRing B] [Field K]
  [Algebra R A] [Algebra.Etale R A]

theorem residue [Nontrivial B] [IsAlgClosed K] [Algebra K⟦X⟧ B] [Module.Finite K⟦X⟧ B] :
    ∃ v : B →+* K, ∀ x, v (algebraMap K⟦X⟧ B x) = constantCoeff K x := by
  obtain ⟨M,hm,_⟩ := Ideal.exists_le_maximal (⊥ : Ideal B) bot_ne_top
  let Q := B ⧸ M
  let q : B →+* Q := Ideal.Quotient.mk M
  let i := algebraMap K⟦X⟧ B
  letI : Algebra K Q := ((q.comp i).comp (C K)).toAlgebra
  have em : M.comap i = RingHom.ker (constantCoeff K) :=
    (IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal
      (R:=K⟦X⟧) M)).trans ker_coeff_eq_max_ideal.symm
  have e (a : K⟦X⟧) : q (i a) = algebraMap K Q (constantCoeff K a) := by
    change Ideal.Quotient.mk M _ = Ideal.Quotient.mk M (i (C K (constantCoeff K a)))
    rw [Ideal.Quotient.eq,← map_sub,← Ideal.mem_comap,em,RingHom.mem_ker,map_sub,constantCoeff_C,sub_self]
  letI : RingHomSurjective (constantCoeff K) := ⟨constantCoeff_surj⟩
  let l : B →ₛₗ[constantCoeff K] Q :=
    { toFun := q
      map_add' := map_add q
      map_smul' := fun a b ↦ by
        rw [Algebra.smul_def, Algebra.smul_def]
        change q (i a * b) = algebraMap K Q (constantCoeff K a) * q b
        rw [map_mul,e] }
  letI : Module.Finite K Q := Module.Finite.of_surjective l Ideal.Quotient.mk_surjective
  let j : Q →ₐ[K] K := IsAlgClosed.lift
  refine ⟨j.toRingHom.comp q,fun x ↦ ?_⟩
  change j (q (i x)) = _
  rw [e,j.commutes]
  rfl

end BUFM.Motion.Etale
end




set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Etale
open scoped Classical
open PowerSeries
universe u
set_option maxHeartbeats 1300000
set_option linter.unusedSectionVars false
variable {R A B K : Type u} [CommRing R] [CommRing A] [CommRing B] [Field K]
  [Algebra R A] [Algebra.Etale R A]

theorem factor_on_disc [IsDomain B] [IsAlgClosed K]
    [Algebra K⟦X⟧ B] [Module.Finite K⟦X⟧ B]
    (t : R →+* K⟦X⟧) (f : A →+* B)
    (hf : ∀ r, f (algebraMap R A r) = algebraMap K⟦X⟧ B (t r)) :
    ∃ g : A →+* K⟦X⟧, (∀ r, g (algebraMap R A r) = t r) ∧
      ∀ a, f a = algebraMap K⟦X⟧ B (g a) := by
  haveI := IsNoetherianRing.of_finite K⟦X⟧ B
  obtain ⟨v,hv⟩ := residue (K:=K) (B:=B)
  obtain ⟨g,⟨hg,hg'⟩,_⟩ := formal t (v.comp f) (by intro r; rw [RingHom.comp_apply,hf,hv])
  refine ⟨g,hg,?_⟩
  let i := algebraMap K⟦X⟧ B
  have eq : f = i.comp g := by
    apply separated (i.comp t) _ _ hf (fun r ↦ congrArg i (hg r)) v
    intro a
    change _ = v (algebraMap K⟦X⟧ B (g a))
    rw [hv,hg']
    rfl
  exact DFunLike.congr_fun eq

/-- A geometric generic point of a finite étale algebra over a formal
disc comes from a uniquely determined integral branch. -/
theorem split [Module.Finite R A] [IsAlgClosed K] {L : Type u} [Field L]
    (t : R →+* K⟦X⟧) (i : K⟦X⟧ →+* L) (hi : Function.Injective i)
    (f : A →+* L) (hf : ∀ r, f (algebraMap R A r) = i (t r)) :
    ∃! g : A →+* K⟦X⟧, (∀ r, g (algebraMap R A r) = t r) ∧
      ∀ a, f a = i (g a) := by
  letI := i.toAlgebra
  obtain ⟨D,hD,hd⟩ := finite_factor (B:=K⟦X⟧) t f hf
  let F : A →+* D := f.codRestrict D hd
  obtain ⟨g,hg,hf'⟩ := factor_on_disc t F (fun r ↦ Subtype.ext (hf r))
  have e (a : A) : f a = i (g a) := congrArg (Subtype.val : D → L) (hf' a)
  refine ⟨g,⟨hg,e⟩,fun k hk ↦ ?_⟩
  exact RingHom.ext fun a ↦ hi ((hk.2 a).symm.trans (e a))

end BUFM.Motion.Etale
end



set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Etale
open scoped Classical
open PowerSeries
universe u
set_option maxHeartbeats 1300000
set_option linter.unusedSectionVars false
variable {R A B K : Type u} [CommRing R] [CommRing A] [CommRing B] [Field K]
  [Algebra R A] [Algebra.Etale R A]

theorem descend [Module.Finite R A] [IsAlgClosed K] {L : Type u} [Field L]
    (t : R →+* K) (i : K →+* L) (f : A →+* L)
    (hf : ∀ r, f (algebraMap R A r) = i (t r)) :
    ∃! g : A →+* K, (∀ r, g (algebraMap R A r) = t r) ∧
      ∀ a, f a = i (g a) := by
  letI := i.toAlgebra
  obtain ⟨D,hD,hd⟩ := finite_factor (B:=K) t f hf
  let F : A →+* D := f.codRestrict D hd
  let e := RingEquiv.ofBijective (algebraMap K D) (IsAlgClosed.algebraMap_bijective_of_isIntegral)
  let g := e.symm.toRingHom.comp F
  have hg (a : A) : f a = i (g a) :=
    congrArg (Subtype.val : D → L) (e.apply_symm_apply (F a)).symm
  refine ⟨g,⟨fun r ↦ i.injective ((hg _).symm.trans (hf r)),hg⟩,fun k hk ↦ ?_⟩
  exact RingHom.ext fun a ↦ i.injective ((hk.2 a).symm.trans (hg a))

theorem same_branch (t : R →+* K⟦X⟧)
    {f g : A →+* K⟦X⟧} (hf : ∀ r, f (algebraMap R A r) = t r)
    (hg : ∀ r, g (algebraMap R A r) = t r)
    (he : ∀ a, constantCoeff K (f a) = constantCoeff K (g a)) :
    f = g :=
  separated t f g hf hg (constantCoeff K) he

end BUFM.Motion.Etale
end



#print axioms BUFM.Motion.Etale.split
#print axioms BUFM.Motion.Etale.descend

