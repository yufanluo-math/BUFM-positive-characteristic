import BUFM.CompletionValues



/-! # Extending a ring isomorphism through adic completion -/
noncomputable section
namespace BUFM.TameGeometry
open AdicCompletion
universe u
set_option maxHeartbeats 1350000
variable {A B : Type u} [CommRing A] [CommRing B] {I : Ideal A} {J : Ideal B}

theorem change_sequence (e : A ≃+* B) (q : ∀ n : ℕ, A ⧸ I^n ≃+* B ⧸ J^n)
    (hq : ∀ n x, q n (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (e x))
    (x : AdicCompletion I A) :
    ∃ y : AdicCompletion J B, ∀ n, evalₐ J n y = q n (evalₐ I n x) := by
  obtain ⟨v,rfl⟩ := mk_surjective I A x
  have hw : e ∘ v.val ∈ AdicCauchySequence.submodule J B := by
    intro i j hij
    have hi := v.property hij
    rw [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top,← Ideal.Quotient.eq] at hi
    rw [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top,← Ideal.Quotient.eq]
    exact ((hq i _).symm.trans (congrArg (q i) hi)).trans (hq i _)
  exact ⟨mk J B ⟨_,hw⟩,fun n ↦ by rw [evalₐ_mk,evalₐ_mk]; exact (hq n _).symm⟩

theorem completion_congr (e : A ≃+* B) (h : J = I.map e.toRingHom) :
    ∃ f : AdicCompletion I A ≃+* AdicCompletion J B,
      ∀ x, f (AdicCompletion.of I A x) = AdicCompletion.of J B (e x) := by
  let q (n : ℕ) := Ideal.quotientEquiv (I^n) (J^n) e (by rw [h,Ideal.map_pow]; rfl)
  choose t ht using change_sequence e q (fun _ _ ↦ rfl)
  let f : AdicCompletion I A →+* AdicCompletion J B := {
    toFun := t
    map_zero' := same_values fun n ↦ by rw [ht,map_zero,map_zero,map_zero]
    map_one' := same_values fun n ↦ by rw [ht,map_one,map_one,map_one]
    map_add' := fun x y ↦ same_values fun n ↦ by rw [ht,map_add,map_add,map_add,ht,ht]
    map_mul' := fun x y ↦ same_values fun n ↦ by rw [ht,map_mul,map_mul,map_mul,ht,ht] }
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      apply same_values
      intro n
      exact (q n).injective ((ht x n).symm.trans ((congrArg (evalₐ J n) hxy).trans (ht y n)))
    intro y
    obtain ⟨x,hx⟩ := change_sequence e.symm (fun n ↦ (q n).symm) (fun _ _ ↦ rfl) y
    refine ⟨x,same_values (fun n ↦ ?_)⟩
    exact (ht x n).trans ((congrArg (q n) (hx n)).trans ((q n).apply_symm_apply _))
  refine ⟨RingEquiv.ofBijective f hf,fun x ↦ same_values fun n ↦ ?_⟩
  have ha : evalₐ I n (AdicCompletion.of I A x) = Ideal.Quotient.mk _ x :=
    (evalₐ I n).commutes x
  exact (ht _ n).trans ((congrArg (q n) ha).trans ((evalₐ J n).commutes (e x)).symm)

end BUFM.TameGeometry
end
