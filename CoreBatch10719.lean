import CoreBatch10692


-- PencilDworkNormal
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
open Finset
namespace Sand
variable {J : Type u} {m k : ℕ} {x y z : J → ℕ} {i l : J}

open MvPolynomial
variable [Fintype J] {R : Type v} [CommRing R] (t : R)

theorem normal_pure (x : J → ℕ) : normal m t (purePower R x) = resolve m t (purePower R) x := by
  rw [purePower,normal_monomial,one_smul]
  rfl

theorem normal_binomial [NeZero m] (P : MvPolynomial J R) (i : J) :
    normal m t (P * binomial m t i) = 0 := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hp hq => rw [add_mul,map_add,hp,hq,zero_add]
  | monomial b c =>
    rw [binomial_mul,map_smul,map_sub,map_smul,normal_pure,normal_pure,
      resolve_fired _ _ (legal_index b m i),sub_self,smul_zero]

theorem relation_normal [NeZero m] {P : MvPolynomial J R} (h : P ∈ relations J m t) :
    normal m t P = 0 := by
  obtain ⟨c,rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp h
  rw [map_sum]
  exact Finset.sum_eq_zero fun i _ ↦ normal_binomial _ _ _

theorem reduced_pure (x : J → ℕ) (b : J →₀ ℕ) (h : ¬stable m b) :
    coeff b (normal m t (purePower R x)) = 0 := by
  rw [normal_pure]
  by_cases ha : terminates m x
  · obtain ⟨y,k,hy⟩ := ha
    have he : expVec y ≠ b := by
      intro e
      exact h (e ▸ (show stable m (expVec y) from hy.stable))
    rw [resolve_finishes _ _ hy,coeff_smul,purePower,coeff_monomial,if_neg he,smul_zero]
  rw [resolve,dif_neg ha,coeff_zero]

def Reduced (m : ℕ) (P : MvPolynomial J R) :=
  ∀ b : J →₀ ℕ, ¬stable m b → coeff b P = 0

theorem normal_reduced (P : MvPolynomial J R) : Reduced m (normal m t P) := by
  intro b h
  induction P using MvPolynomial.induction_on' with
  | add P Q hp hq => rw [map_add,coeff_add,hp,hq,zero_add]
  | monomial c r =>
    rw [monomial_unit,map_smul,coeff_smul,reduced_pure _ _ b h,smul_zero]

theorem Reduced.fixed {P : MvPolynomial J R} (h : Reduced m P) :
    normal m t P = P := by
  conv => lhs; rw [P.as_sum]
  rw [map_sum]
  conv => rhs; rw [P.as_sum]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hs : stable m b := of_not_not (fun hn ↦ mem_support_iff.mp hb (h _ hn))
  rw [normal_monomial,resolve_stable _ _ hs,← monomial_unit]

theorem normal_congr [NeZero m] (hm : Fintype.card J = m) (hu : IsUnit (1-t^m))
    (P : MvPolynomial J R) : P - normal m t P ∈ relations J m t := by
  let I := (relations J m t).restrictScalars R
  let f := I.mkQ
  have hf (x : J → ℕ) (i : J) (h : ready m x i) :
      f (purePower R x) = t • f (purePower R (fire m i x)) := by
    rw [← map_smul,← sub_eq_zero,← map_sub]
    exact (Submodule.Quotient.mk_eq_zero I).mpr (firing_relation t h)
  have he (x : J → ℕ) : f (normal m t (purePower R x)) = f (purePower R x) := by
    rw [normal_pure]
    have h' := resolve_unique t (fun y ↦ f (purePower R y)) hm hu hf x
    unfold resolve at h' ⊢
    by_cases hx : terminates m x
    · rw [dif_pos hx,map_smul]
      rw [dif_pos hx] at h'
      exact h'
    rw [dif_neg hx,map_zero]
    rw [dif_neg hx] at h'
    exact h'
  apply (Submodule.Quotient.mk_eq_zero I).mp
  change f (P-normal m t P) = 0
  rw [map_sub,sub_eq_zero]
  induction P using MvPolynomial.induction_on' with
  | add P Q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | monomial b c => rw [monomial_unit,map_smul,map_smul,map_smul,he]

theorem normal_iff [NeZero m] (hm : Fintype.card J = m) (hu : IsUnit (1-t^m))
    (P : MvPolynomial J R) : normal m t P = 0 ↔ P ∈ relations J m t := by
  refine ⟨fun h ↦ ?_,relation_normal _⟩
  simpa only [h,sub_zero] using normal_congr t hm hu P


end Sand
end BUFM.PoleProof
end


end


-- PencilDworkDerivative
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
open Finset
namespace Sand
variable {J : Type u} {m k : ℕ} {x y z : J → ℕ} {i l : J}

open MvPolynomial
variable [Fintype J] {R : Type v} [CommRing R] (t : R)

def dwork (J : Type u) [Fintype J] (m : ℕ) (t : R) : MvPolynomial J R :=
  (∑ i, X i ^ m) - C ((m:R)*t) * ∏ i, X i

def gradient (J : Type u) [Fintype J] (m : ℕ) (t : R) : Ideal (MvPolynomial J R) :=
  Ideal.span (Set.range (fun i ↦ pderiv i (dwork J m t)))

theorem pderiv_sum (i : J) :
    pderiv i (∑ j, (X j:MvPolynomial J R)^m) =
      C (m:R) * monomial (Finsupp.single i (m-1)) 1 := by
  rw [map_sum,Finset.sum_eq_single i]
  · rw [X_pow_eq_monomial,pderiv_monomial,Finsupp.single_eq_same,one_mul]
    have h : Finsupp.single i m - Finsupp.single i 1 =
        Finsupp.single i (m-1) := by ext j; by_cases e : j = i <;> simp [e,Ne.symm]
    rw [h,MvPolynomial.C_mul',← map_smul,smul_eq_mul,mul_one]
  · intro j _ hji
    rw [X_pow_eq_monomial,pderiv_monomial,Finsupp.single_eq_of_ne hji,
      Nat.cast_zero,mul_zero,map_zero]
  simp

theorem prod_X : (∏ i, X i : MvPolynomial J R) = purePower R (fun _ ↦ 1) := by
  have he : expVec (fun _ : J ↦ 1) = ∑ j, Finsupp.single j 1 := by
    ext i
    simp [Finsupp.sum_apply,Finsupp.single_apply]
  rw [purePower,he,monomial_sum_index,map_one,one_mul]
  rfl

theorem pderiv_prod (i : J) :
    pderiv i (∏ j, X j : MvPolynomial J R) = monomial (others i) 1 := by
  rw [prod_X,purePower,pderiv_monomial,expVec_apply,Nat.cast_one,mul_one]
  have he : expVec (fun _ : J ↦ 1) - Finsupp.single i 1 = others i := by
    ext j
    by_cases e : j = i
    · subst j
      simp [others]
    simp [others,e,Ne.symm e]
  rw [he]

theorem dwork_partial (i : J) : pderiv i (dwork J m t) = C (m:R) * binomial m t i := by
  rw [dwork,map_sub,pderiv_sum,pderiv_C_mul,pderiv_prod,binomial,mul_sub,map_mul,
    mul_assoc,C_mul' (a:=t)]

theorem gradient_eq (hm : IsUnit (m:R)) : gradient J m t = relations J m t := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change pderiv i (dwork J m t) ∈ relations J m t
    rw [dwork_partial]
    exact (relations J m t).mul_mem_left _ (Ideal.subset_span (Set.mem_range_self i))
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have h : pderiv i (dwork J m t) ∈ gradient J m t :=
    Ideal.subset_span (Set.mem_range_self i)
  rw [dwork_partial] at h
  have hh := (gradient J m t).mul_mem_left (C (↑hm.unit⁻¹:R)) h
  rw [← mul_assoc,← map_mul,hm.val_inv_mul,map_one,one_mul] at hh
  exact hh


end Sand
end BUFM.PoleProof
end


end


-- PencilDworkGrading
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
open Finset
namespace Sand
variable {J : Type u} {m k : ℕ} {x y z : J → ℕ} {i l : J}

open MvPolynomial
variable [Fintype J] {R : Type v} [CommRing R] (t : R)

theorem expDegree (x : J → ℕ) : (expVec x).degree = ∑ j, x j :=
  Finsupp.sum_fintype (expVec x) (fun _ i ↦ i) (fun _ ↦ rfl)

theorem reduced_degree (hm : Fintype.card J = m) {d : ℕ} (hx : (∑ j, x j) = d) :
    resolve m t (purePower R) x ∈ homogeneousSubmodule J R d := by
  by_cases hs : terminates m x
  · obtain ⟨y,k,h⟩ := hs
    rw [resolve_finishes _ _ h]
    apply Submodule.smul_mem
    exact (mem_homogeneousSubmodule _ _).mpr
      (isHomogeneous_monomial 1 ((expDegree y).trans ((Finishes.sum hm h).symm.trans hx)))
  rw [resolve,dif_neg hs]
  exact Submodule.zero_mem _

theorem normal_degree (hm : Fintype.card J = m) {d : ℕ} (P : homogeneousSubmodule J R d) :
    normal m t P.val ∈ homogeneousSubmodule J R d := by
  rw [P.val.as_sum,map_sum]
  refine Submodule.sum_mem _ fun b hb ↦ ?_
  rw [normal_monomial]
  apply Submodule.smul_mem
  apply reduced_degree _ hm
  have e : (∑ j, b j) = b.degree :=
    (Finsupp.sum_fintype b (fun _ i ↦ i) (fun _ ↦ rfl)).symm
  rw [e]
  exact of_not_not fun hn ↦ mem_support_iff.mp hb
    (((mem_homogeneousSubmodule _ _).mp P.property).coeff_eq_zero hn)

def polynomial (hm : Fintype.card J = m) (d : ℕ) :
    Module.End R (homogeneousSubmodule J R d) where
  toFun P := ⟨normal m t P.val,normal_degree t hm P⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

theorem jacobian_kernel [NeZero m] (hm : Fintype.card J = m) (hu : IsUnit (1-t^m))
    (hc : IsUnit (m:R)) {d : ℕ} (P : homogeneousSubmodule J R d) :
    polynomial t hm d P = 0 ↔ P.val ∈ gradient J m t := by
  rw [gradient_eq _ hc,← normal_iff _ hm hu]
  exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩

theorem jacobian_congr [NeZero m] (hm : Fintype.card J = m) (hu : IsUnit (1-t^m))
    (hc : IsUnit (m:R)) (P : MvPolynomial J R) :
    P - normal m t P ∈ gradient J m t := by
  rw [gradient_eq _ hc]
  exact normal_congr _ hm hu P

#print axioms jacobian_kernel

end Sand
end BUFM.PoleProof
end


end


-- PencilDworkWeight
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
open Finset
namespace Sand
variable {J : Type u} {m k : ℕ} {x y z : J → ℕ} {i l : J}

open MvPolynomial
variable [Fintype J] {R : Type v} [CommRing R] (t : R)

variable (a : J → R) (ha : ∀ j, a j ^ m = 1) (hp : ∏ j, a j = 1)
include ha hp in
theorem weight_step (h : ready m x i) :
    ∏ j, a j ^ (fire m i x j) = ∏ j, a j ^ x j := by
  have hx (j) : a j ^ (fire m i x j) = a j ^ x j * a j := by
    rw [← pow_succ,← fire_equation h j,pow_add]
    by_cases e : j = i
    · rw [if_pos e,ha,mul_one]
    rw [if_neg e,pow_zero,mul_one]
  simp only [hx,Finset.prod_mul_distrib,hp,mul_one]

include ha hp in
theorem weight_path (h : Finishes m x y k) :
    ∏ j, a j ^ y j = ∏ j, a j ^ x j := by
  induction h with
  | normal => rfl
  | step hi _ ih => exact ih.trans (weight_step _ ha hp hi)

open BUFM.Singular.Central.Fourier.Residue

variable {K : Type v} [Field K] (s : K) (b : J → K)
  (hb : ∀ j, b j ^ m = 1) (hq : ∏ j, b j = 1)

theorem scale_pure (x : J → ℕ) : substitute b (purePower K x) =
    (∏ j, b j ^ x j) • purePower K x := by
  have h : indices x = expVec x := by ext; rfl
  simpa only [purePower,h,C_mul'] using monomial_pull b x

include hb hq in
theorem scale_resolve (x : J → ℕ) : substitute b (resolve m s (purePower K) x) =
    (∏ j, b j ^ x j) • resolve m s (purePower K) x := by
  by_cases hs : terminates m x
  · obtain ⟨y,k,hy⟩ := hs
    rw [resolve_finishes _ _ hy,map_smul,scale_pure,weight_path _ hb hq hy,smul_comm]
  rw [resolve,dif_neg hs,map_zero,smul_zero]

include hb hq in
theorem scale_normal (P : MvPolynomial J K) :
    substitute b (normal m s P) = normal m s (substitute b P) := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ => rw [map_add,map_add,hP,hQ,map_add,map_add]
  | monomial c l =>
    rw [monomial_unit,map_smul,map_smul,map_smul,map_smul,normal_pure,
      scale_pure,map_smul,normal_pure,scale_resolve _ _ hb hq]

end Sand
end BUFM.PoleProof
end


end


-- PencilDworkSymmetry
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
open Finset
namespace Sand
variable {J : Type u} {m k : ℕ} {x y z : J → ℕ} {i l : J}

open MvPolynomial
variable [Fintype J] {R : Type v} [CommRing R] (t : R)

variable (σ : Equiv.Perm J)

theorem fire_reindex (i : J) (x : J → ℕ) :
    fire m (σ i) (x ∘ σ.symm) = (fire m i x) ∘ σ.symm := by
  funext j
  obtain ⟨j,rfl⟩ := σ.surjective j
  simp [fire]

theorem Finishes.reindex (h : Finishes m x y k) :
    Finishes m (x ∘ σ.symm) (y ∘ σ.symm) k := by
  induction h with
  | normal hs => exact .normal fun i ↦ hs _
  | @step x y k i hi _ ih =>
    have h : ready m (x ∘ σ.symm) (σ i) := by simpa [ready] using hi
    exact .step h ((fire_reindex σ i x).symm ▸ ih)

theorem terminates_reindex : terminates m (x ∘ σ.symm) ↔ terminates m x := by
  constructor
  · rintro ⟨y,k,hy⟩
    refine ⟨y ∘ σ,k,?_⟩
    simpa [Function.comp_def] using Finishes.reindex σ.symm hy
  rintro ⟨y,k,hy⟩
  exact ⟨_,_,Finishes.reindex σ hy⟩

theorem rename_pure (x : J → ℕ) :
    rename σ (purePower R x) = purePower R (x ∘ σ.symm) := by
  have he : (expVec x).mapDomain σ = expVec (x ∘ σ.symm) := by
    ext i
    exact Finsupp.mapDomain_equiv_apply _ i
  rw [purePower,rename_monomial,he,purePower]

theorem permuted (x : J → ℕ) :
    rename σ (resolve m t (purePower R) x) =
      resolve m t (purePower R) (x ∘ σ.symm) := by
  by_cases h : terminates m x
  · obtain ⟨y,k,hy⟩ := h
    rw [resolve_finishes _ _ hy,map_smul,rename_pure,
      resolve_finishes _ _ (Finishes.reindex σ hy)]
  rw [resolve,dif_neg h,map_zero,resolve,dif_neg ((terminates_reindex σ).not.mpr h)]

theorem permute_normal (P : MvPolynomial J R) :
    rename σ (normal m t P) = normal m t (rename σ P) := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ => rw [map_add,map_add,hP,hQ,map_add,map_add]
  | monomial c l =>
    rw [monomial_unit,map_smul,map_smul,map_smul,map_smul,normal_pure,
      rename_pure,normal_pure,permuted]

theorem permute_coefficient (P : MvPolynomial J R) (b : J →₀ ℕ) :
    coeff (b.mapDomain σ) (normal m t (rename σ P)) = coeff b (normal m t P) := by
  rw [← permute_normal,coeff_rename_mapDomain _ σ.injective]


end Sand
end BUFM.PoleProof
end


end
