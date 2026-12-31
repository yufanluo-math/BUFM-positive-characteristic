import PencilBranchLimit

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000
set_option Elab.async false
set_option maxRecDepth 3000
noncomputable section
namespace BUFM.PoleProof.Branch
universe u v
open scoped Classical Topology PowerSeries
open PowerSeries Function Filter Set
variable {f g : ℂ → ℂ}

variable {x y : E}

variable (a b : ℂ⟦X⟧)
def digit := constantCoeff ℂ a / constantCoeff ℂ b
def nextTerm := PowerSeries.mk fun n => coeff ℂ (n+1) (a - C ℂ (digit a b) * b)
def quotient := PowerSeries.mk fun n =>
  digit ((fun x => nextTerm x b)^[n] a) b

theorem strip (hb : constantCoeff ℂ b ≠ 0) :
    a = X * nextTerm a b + C ℂ (digit a b) * b := by
  have h : constantCoeff ℂ (a - C ℂ (digit a b) * b) = 0 := by
    rw [map_sub,map_mul,constantCoeff_C,digit,div_mul_cancel₀ _ hb,sub_self]
  have e := eq_X_mul_shift_add_const (a - C ℂ (digit a b) * b)
  rw [h,map_zero,add_zero] at e
  exact (sub_eq_iff_eq_add.mp e)

theorem split_quotient : quotient a b = X * quotient (nextTerm a b) b + C ℂ (digit a b) := by
  apply PowerSeries.ext
  intro n
  rw [map_add]
  cases n with
  | zero =>
    rw [coeff_zero_X_mul,zero_add,coeff_zero_C,quotient,coeff_mk]
    rfl
  | succ n =>
    rw [coeff_succ_X_mul,coeff_C,if_neg (Nat.succ_ne_zero n),add_zero,
      quotient,quotient,coeff_mk,coeff_mk,iterate_succ_apply]

theorem quotient_eq (hb : constantCoeff ℂ b ≠ 0) : quotient a b * b = a := by
  apply PowerSeries.ext
  intro n
  induction n generalizing a with
  | zero =>
    rw [coeff_zero_eq_constantCoeff,map_mul,split_quotient,map_add,map_mul,
      constantCoeff_X,zero_mul,zero_add,constantCoeff_C,digit,div_mul_cancel₀ _ hb]
  | succ n ih =>
    have e := congrArg (coeff ℂ (n+1)) (strip a b hb)
    rw [map_add,coeff_succ_X_mul] at e
    rw [split_quotient,add_mul,mul_assoc,map_add,coeff_succ_X_mul,ih]
    exact e.symm

theorem strip_all {b : ℂ⟦X⟧} (hb : b ≠ 0) :
    ∃ d : ℕ, ∃ u : ℂ⟦X⟧, constantCoeff ℂ u ≠ 0 ∧ b = X^d * u := by
  have h : ∃ n, coeff ℂ n b ≠ 0 := by
    by_contra! h
    exact hb ((forall_coeff_eq_zero b).mp h)
  let d := Nat.find h
  let u := PowerSeries.mk fun n => coeff ℂ (n+d) b
  refine ⟨d,u,?_,?_⟩
  · rw [←coeff_zero_eq_constantCoeff]
    unfold u
    rw [coeff_mk,zero_add]
    exact Nat.find_spec h
  · apply PowerSeries.ext
    intro n
    rw [coeff_X_pow_mul']
    split_ifs with hn
    · unfold u
      rw [coeff_mk,Nat.sub_add_cancel hn]
    exact not_ne_iff.mp (Nat.find_min h (lt_of_not_ge hn))

theorem normal_form (x : E) :
    ∃ k : ℕ, ∃ a : ℂ⟦X⟧, x * embed X ^ k = embed a := by
  obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective (A:=ℂ⟦X⟧) x
  obtain ⟨k,u,hu,h⟩ := strip_all (nonZeroDivisors.ne_zero hb)
  have hn : embed u ≠ 0 :=
    (map_ne_zero_iff _ faithful).mpr (fun e => hu (e.symm ▸ map_zero _))
  refine ⟨k,quotient a u,mul_right_cancel₀ hn ?_⟩
  change embed a / embed b = x at he
  rw [←he,mul_assoc,←map_pow,←map_mul,←h,div_mul_cancel₀ _
    ((map_ne_zero_iff _ faithful).mpr (nonZeroDivisors.ne_zero hb)),←map_mul,quotient_eq _ _ hu]


end BUFM.PoleProof.Branch
end


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000
set_option Elab.async false
set_option maxRecDepth 3000
noncomputable section
namespace BUFM.PoleProof.Branch
universe u v
open scoped Classical Topology PowerSeries
open PowerSeries Function Filter Set
variable {f g : ℂ → ℂ}

universe w
variable {R : Type u} [CommRing R] {Ω : Type v} [Field Ω]

open scoped Polynomial
variable {n : ℕ} [NeZero n] {K : Type u} [Field K]

theorem translation (c : K) (x : ℂ) (β : K →+* ℂ)
    (h : letI := β.toAlgebra; Transcendental K x) :
    ∃ τ : ℂ →+* ℂ, (∀ a, τ (β a) = β a) ∧ τ x = x + β c := by
  letI := β.toAlgebra
  let F := FractionRing K[X]
  let i := algebraMap K[X] F
  let T (z : K) : K[X] →ₐ[K] K[X] := Polynomial.aeval (Polynomial.X + Polynomial.C z)
  have hT (z : K) : Injective (T z) := by
    have he : (T (-z)).comp (T z) = AlgHom.id K K[X] := by
      apply Polynomial.algHom_ext
      rw [AlgHom.comp_apply]
      unfold T
      rw [Polynomial.aeval_X,map_add,Polynomial.aeval_X,Polynomial.aeval_C,
        Polynomial.algebraMap_eq,Polynomial.C_neg,neg_add_cancel_right]
      rfl
    exact HasLeftInverse.injective ⟨T (-z),fun a => DFunLike.congr_fun he a⟩
  let f : K[X] →+* ℂ := (Polynomial.aeval x).toRingHom
  have hf : Injective f := transcendental_iff_injective.mp h
  let j : F →+* ℂ := IsFractionRing.lift (g:=f) hf
  have hi : Injective i := IsFractionRing.injective _ _
  let g : F →+* F := IsFractionRing.lift (g:=i.comp (T c).toRingHom) (hi.comp (hT c))
  have hj (a : K[X]) : j (i a) = Polynomial.aeval x a := IsFractionRing.lift_algebraMap hf a
  have hg (a : K[X]) : g (i a) = i (T c a) :=
    IsFractionRing.lift_algebraMap (g:=i.comp (T c).toRingHom) _ a
  obtain ⟨τ,hτ⟩ := extend_self j g
  have he (a : K[X]) : τ (Polynomial.aeval x a) = Polynomial.aeval x (T c a) := by
    rw [←hj,←hj,hτ,hg]
  refine ⟨τ,fun a => ?_,?_⟩
  · have e := he (Polynomial.C a)
    unfold T at e
    rw [Polynomial.aeval_C,Polynomial.aeval_C,Polynomial.algebraMap_eq,Polynomial.aeval_C] at e
    exact e
  · have e := he Polynomial.X
    unfold T at e
    rw [Polynomial.aeval_X,Polynomial.aeval_X,map_add,Polynomial.aeval_X,Polynomial.aeval_C] at e
    exact e

theorem finite_scalar [IsAlgClosed K] [Infinite K] (β : K →+* ℂ) (x : ℂ)
    (h : {y | ∃ τ : ℂ →+* ℂ, (∀ a, τ (β a) = β a) ∧ τ x = y}.Finite) :
    ∃ a, β a = x := by
  letI := β.toAlgebra
  have hn : IsAlgebraic K x := by
    by_contra e
    have hi : Injective (fun a => x + β a) := fun a b h => β.injective (add_left_cancel h)
    apply infinite_range_of_injective hi
    apply h.subset
    rintro y ⟨a,rfl⟩
    exact translation a x β e
  obtain ⟨a,ha⟩ := IsAlgClosed.algebraMap_bijective_of_isIntegral
    (k:=K) (K:=integralClosure K ℂ) |>.2 (⟨x,hn.isIntegral⟩ : integralClosure K ℂ)
  exact ⟨a,congrArg Subtype.val ha⟩


end BUFM.PoleProof.Branch
end


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000
set_option Elab.async false
set_option maxRecDepth 3000
noncomputable section
namespace BUFM.PoleProof.Branch
universe u v
open scoped Classical Topology PowerSeries
open PowerSeries Function Filter Set
variable {f g : ℂ → ℂ}

universe w
variable {R : Type u} [CommRing R] {Ω : Type v} [Field Ω]

open scoped Polynomial
variable {n : ℕ} [NeZero n] {K : Type u} [Field K]

theorem separates (S : Set ℂ⟦X⟧) (hs : S.Finite) :
    ∃ I : Set ℕ, I.Finite ∧ ∀ x ∈ S, ∀ y ∈ S,
      (∀ i ∈ I, coeff ℂ i x = coeff ℂ i y) → x = y := by
  have hh (z : ℂ⟦X⟧ × ℂ⟦X⟧) : ∃ i, coeff ℂ i z.1 = coeff ℂ i z.2 → z.1 = z.2 := by
    by_cases h : z.1 = z.2
    · exact ⟨0,fun _ => h⟩
    by_contra! he
    exact h (PowerSeries.ext fun n => (he n).1)
  choose i hi using hh
  exact ⟨i '' (S ×ˢ S),(hs.prod hs).image i,
    fun x hx y hy he => hi (x,y) (he _ ⟨(x,y),⟨hx,hy⟩,rfl⟩)⟩

theorem support [IsAlgClosed K] [Infinite K] (β : K →+* ℂ) (x : E)
    (T : Set (ℂ →+* ℂ)) (hT : ∀ τ, (∀ a, τ (β a) = β a) → τ ∈ T)
    (h : ((fun τ => conjugate τ x) '' T).Finite) :
    ∃ I : Set K, I.Finite ∧ ∀ τ ∈ T, ∀ δ ∈ T,
      (∀ i ∈ I, τ (β i) = δ (β i)) → conjugate τ x = conjugate δ x := by
  obtain ⟨k,a,ha⟩ := normal_form x
  let S := (fun τ => PowerSeries.map τ a) '' T
  have hs : S.Finite := by
    apply Set.Finite.of_finite_image (f:=embed) _ faithful.injOn
    apply (h.image (fun y => y * embed X ^ k)).subset
    rintro z ⟨b,⟨τ,hτ,rfl⟩,rfl⟩
    refine ⟨_,⟨τ,hτ,rfl⟩,?_⟩
    change conjugate τ x * embed X ^ k = embed _
    rw [←conjugate_val,←ha,map_mul,map_pow,conjugate_X]
  have he (n : ℕ) : ∃ c, β c = coeff ℂ n a := by
    apply finite_scalar
    apply (hs.image (coeff ℂ n)).subset
    rintro z ⟨τ,hτ,rfl⟩
    exact ⟨_,⟨τ,hT τ hτ,rfl⟩,coeff_map _ _ _⟩
  choose c hc using he
  obtain ⟨I,hI,hc'⟩ := separates S hs
  refine ⟨c '' I,hI.image c,fun τ hτ δ hδ e => ?_⟩
  have hh : PowerSeries.map τ a = PowerSeries.map δ a := by
    refine hc' _ ⟨τ,hτ,rfl⟩ _ ⟨δ,hδ,rfl⟩ (fun i hi => ?_)
    rw [coeff_map,coeff_map,←hc]
    exact e _ ⟨i,hi,rfl⟩
  have ht := congrArg embed hh
  rw [←conjugate_val,←conjugate_val,←ha,map_mul,map_pow,conjugate_X,map_mul,map_pow,conjugate_X] at ht
  exact mul_right_cancel₀ (pow_ne_zero _ ((map_ne_zero_iff _ faithful).mpr X_ne_zero)) ht


end BUFM.PoleProof.Branch
end

#print axioms BUFM.PoleProof.Branch.support
