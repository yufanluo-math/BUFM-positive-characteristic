import PencilPoleLong
import Packed743.B0070


-- PencilPolePolynomial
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
open BUFM.PositiveBG.RealCohomology
open Transvection Transvection.Slice BUFM.SingleBlock Matrix Module
namespace Pole
variable {k W : Type u} [Field k] [Fintype W] [DecidableEq W]
    {Q P B C D : Matrix W W k} {m n : ℕ}
open IntegralPencil Polynomial
set_option maxHeartbeats 3000000

theorem polynomial {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (f : Module.End k V) (hf : Long (f-1)) (hd : finrank k V = n) :
    minpoly k f = (X-1)^n := by
  subst n
  have hd : minpoly k f ∣ (X - 1)^finrank k V := by
    apply minpoly.dvd
    rw [map_pow,map_sub,aeval_X,map_one,hf.zero]
  have hq : Prime (X - 1 : Polynomial k) := by simpa using prime_X_sub_C (1 : k)
  obtain ⟨i,hi,he⟩ := (dvd_prime_pow hq _).mp hd
  have hm : (X - 1 : Polynomial k).Monic := by simpa using monic_X_sub_C (1 : k)
  have hm' := minpoly.monic (Algebra.IsIntegral.isIntegral (R:=k) f)
  have h₁ := eq_of_monic_of_associated hm' (hm.pow i) he
  rw [h₁]
  have hh : i = finrank k V := by
    apply hi.eq_or_lt.resolve_right
    intro ht
    have hz := minpoly.aeval k f
    rw [h₁,map_pow,map_sub,aeval_X,map_one] at hz
    exact hf.lower i ht hz
  rw [hh]

theorem regular [CharZero k] (d : Data Q P B C D m n) (q : IsUnit Q)
    (hm : 0 < m) (ht : P.trace = n) {a : ℕ} (ha : 0 < a) :
    Summand.regular P ((D * B)^a) n := by
  obtain ⟨g,hg,hl⟩ := long d q hm
  have ht' : finrank k (Space P) = n := by
    have he := (Action.one P).trace d.idem
    change LinearMap.trace k (Space P) LinearMap.id = _ at he
    rw [LinearMap.trace_id,one_mul,ht] at he
    exact Nat.cast_injective (R:=k) he
  refine ⟨g.toLinearMap^a,?_,polynomial _ (hl.power ha) ht'⟩
  intro x
  clear ha
  have hh : g.toLinearMap ^ a = (g ^ a).toLinearMap := by
    induction a with
    | zero => rw [pow_zero,pow_zero];rfl
    | succ j ih => rw [pow_succ,pow_succ,ih];rfl
  rw [hh]
  exact hg.pow a x

end Pole
end BUFM.PoleProof
end


end


-- PencilPoleConjugate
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
open BUFM.PositiveBG.RealCohomology
open Transvection Transvection.Slice BUFM.SingleBlock Matrix Module
namespace Pole
variable {k W : Type u} [Field k] [Fintype W] [DecidableEq W]
    {Q P B C D : Matrix W W k} {m n : ℕ}
open IntegralPencil Polynomial
set_option maxHeartbeats 3000000

theorem transfer (h : Summand.regular P B n) (ht : Commute P C)
    (hc : IsUnit C) (he : D * C = C * B) : Summand.regular P D n := by
  obtain ⟨T,hT,hp⟩ := h
  let f : Space P →ₗ[k] Space P :=
    (C.toLin'.domRestrict (Space P)).codRestrict (Space P) (fun x ↦ by
      obtain ⟨y,hy⟩ := x.property
      refine ⟨C *ᵥ y,?_⟩
      rw [toLin'_apply,mulVec_mulVec,ht.eq,← mulVec_mulVec]
      exact congrArg C.mulVec hy)
  have hi : Function.Injective f := fun _ _ hh ↦
    Subtype.ext (mulVec_injective_of_isUnit hc (congrArg Subtype.val hh))
  let e := LinearEquiv.ofInjectiveEndo f hi
  refine ⟨e.algConj k T,?_,?_⟩
  · intro x
    obtain ⟨x,rfl⟩ := e.surjective x
    change (e.conj T (e x)).val = _
    rw [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply]
    change C *ᵥ (T x).val = D *ᵥ (C *ᵥ x.val)
    rw [hT,mulVec_mulVec,mulVec_mulVec,he]
  · exact (minpoly.algEquiv_eq (A:=k) (B:=Module.End k (Space P)) (B':=Module.End k (Space P)) (e.algConj k) T).trans hp

end Pole
end BUFM.PoleProof
end


end
