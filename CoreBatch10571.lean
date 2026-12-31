import CoreBatch10086
import CoreBatch10429
import CoreBatch00136
import CoreBatch00504
import CoreBatch00134
import CoreBatch00525
import Mathlib.Algebra.Module.Injective
import Mathlib.RingTheory.Filtration
import CoreBatch00313
import CoreBatch00360


-- RedGSlice
section




/-! # Continuous linear tests on the second tensor factor -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.TensorCompletion.Direct
open Module IsLocalRing Geometry
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 325000

variable {O R K A B D : Type u} [CommRing O] [CommRing R] [CommRing K]
    [CommRing A] [CommRing B] [CommRing D] {n m : ℕ}


def tests [Algebra O A] [Algebra O B] (L : A →ₗ[O] B) (I : Ideal B) : Ideal A where
  carrier := {a | ∀ b, L (b*a) ∈ I}
  zero_mem' := by intro b;rw [mul_zero,map_zero];exact zero_mem _
  add_mem' := by
    intro a a' h h' b
    rw [mul_add,map_add]
    exact I.add_mem (h b) (h' b)
  smul_mem' := by
    intro r a h b
    rw [smul_eq_mul,← mul_assoc]
    exact h _

theorem tests_mem [Algebra O A] [Algebra O B] {L : A →ₗ[O] B} {I : Ideal B}
    {x : A} (h : x ∈ tests L I) : L x ∈ I := by
  simpa only [one_mul] using h 1

variable [Algebra O R] [Algebra O K]

def slice (R : Type u) [CommRing R] [Algebra O R] (f : K →ₗ[O] O) :
    R ⊗[O] K →ₗ[O] R :=
  (TensorProduct.rid O R).toLinearMap.comp (TensorProduct.map LinearMap.id f)

theorem slice_tmul (f : K →ₗ[O] O) (r : R) (b : K) :
    slice R f (r ⊗ₜ[O] b) = f b • r := by
  simp only [slice,LinearMap.comp_apply,TensorProduct.map_tmul,LinearMap.id_apply,
    LinearEquiv.coe_coe,TensorProduct.rid_tmul]

variable [IsLocalRing O] [IsLocalRing R] [IsLocalRing K]

def Small (f : K →ₗ[O] O) (m n : ℕ) : Prop :=
  ∀ x ∈ maximalIdeal K ^ m, f x ∈ maximalIdeal O ^ n

def Adic (f : K →ₗ[O] O) : Prop := ∀ n, ∃ m, Small f m n

theorem local_power [IsLocalHom (algebraMap O R)] {x : O} (hx : x ∈ maximalIdeal O ^ n) :
    algebraMap O R x ∈ maximalIdeal R ^ n := by
  have h : Ideal.map (algebraMap O R) (maximalIdeal O) ≤ maximalIdeal R :=
    ((local_hom_TFAE (algebraMap O R)).out 0 2).mp
      (inferInstanceAs (IsLocalHom (algebraMap O R)))
  have hh := Ideal.pow_right_mono h n
  rw [← Ideal.map_pow] at hh
  exact hh (Ideal.mem_map_of_mem _ hx)

omit [IsLocalRing O] [IsLocalRing R] [IsLocalRing K] in
theorem slice_left (f : K →ₗ[O] O) (I : Ideal R) :
    Ideal.map (firstMap O R K) I ≤ tests (slice R f) I := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro r hr
  change ∀ b : R ⊗[O] K, slice R f (b * (r ⊗ₜ[O] (1 : K))) ∈ I
  intro b
  induction b using TensorProduct.induction_on with
  | zero => rw [zero_mul,map_zero];exact zero_mem _
  | tmul x y =>
    rw [Algebra.TensorProduct.tmul_mul_tmul,slice_tmul,Algebra.smul_def]
    exact I.mul_mem_left _ (I.mul_mem_left _ hr)
  | add x y h₁ h₂ =>
    rw [add_mul,map_add]
    exact I.add_mem h₁ h₂

theorem slice_right [IsLocalHom (algebraMap O R)] {f : K →ₗ[O] O} (h : Small f m n) :
    Ideal.map (secondMap O R K) (maximalIdeal K ^ m) ≤
      tests (slice R f) (maximalIdeal R ^ n) := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro y hy
  change ∀ b : R ⊗[O] K, slice R f (b * ((1:R) ⊗ₜ[O] y)) ∈ maximalIdeal R ^ n
  intro b
  induction b using TensorProduct.induction_on with
  | zero => rw [zero_mul,map_zero];exact zero_mem _
  | tmul x z =>
    rw [Algebra.TensorProduct.tmul_mul_tmul,slice_tmul,Algebra.smul_def]
    exact (maximalIdeal R ^ n).mul_mem_right _ (local_power (h _ ((maximalIdeal K ^ m).mul_mem_left z hy)))
  | add x y h₁ h₂ =>
    rw [add_mul,map_add]
    exact (maximalIdeal R ^ n).add_mem h₁ h₂

theorem slice_small [IsLocalHom (algebraMap O R)] {f : K →ₗ[O] O} (h : Small f m n)
    {x : R ⊗[O] K} (hx : x ∈ joint O R K ^ (n+m)) :
    slice R f x ∈ maximalIdeal R ^ n := by
  apply tests_mem
  apply (sup_le (slice_left f _) (slice_right h : Ideal.map (secondMap O R K) _ ≤ _))
  rw [Ideal.map_pow,Ideal.map_pow]
  exact Ideal.sup_pow_add_le_pow_sup_pow hx

end BUFM.TameGeometry.TensorCompletion.Direct
end

end


-- RedGLinearTest
section



/-! # Linear contractions on an adic completion -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.TensorCompletion.Direct
open Module IsLocalRing Geometry
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 325000

variable {O R K A B D : Type u} [CommRing O] [CommRing R] [CommRing K]
    [CommRing A] [CommRing B] [CommRing D] {n m : ℕ}

open AdicCompletion BUFM.PositiveBG.Deformation.LocalTensor
variable {J : Ideal B} {M : Ideal A} {x : AdicCompletion J B} {a : B}

def Rep (x : AdicCompletion J B) (n : ℕ) (a : B) : Prop :=
  evalₐ J n x = Ideal.Quotient.mk (J^n) a

theorem rep (x : AdicCompletion J B) (n : ℕ) : ∃ a, Rep x n a := by
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (evalₐ J n x)
  exact ⟨a,ha.symm⟩

theorem Rep.down (h : Rep x n a) (hm : m ≤ n) : Rep x m a := earlier hm x a h

variable [Algebra O A] [Algebra O B] {f : B →ₗ[O] A}
def NearZero (J : Ideal B) (M : Ideal A) (f : B →ₗ[O] A) (m n : ℕ) : Prop :=
  ∀ a ∈ J^m, f a ∈ M^n

theorem NearZero.eq {k e : ℕ} {b : B} (ha : Rep x k a) (hb : Rep x m b)
    (hf : NearZero J M f k n) (hg : NearZero J M f m e) (he : n ≤ e) :
    Ideal.Quotient.mk (M^n) (f a) = Ideal.Quotient.mk (M^n) (f b) := by
  obtain ⟨t,ht⟩ := rep x (k+m)
  have ht₁ : a-t ∈ J^k :=
    Ideal.Quotient.eq.mp (ha.symm.trans (ht.down (by omega)))
  have ht₂ : t-b ∈ J^m :=
    Ideal.Quotient.eq.mp ((show Rep x m t from ht.down (by omega)).symm.trans hb)
  apply Ideal.Quotient.eq.mpr
  have hu := (M^n).add_mem (hf _ ht₁) (Ideal.pow_le_pow_right he (hg _ ht₂))
  rwa [map_sub,map_sub,sub_add_sub_cancel] at hu

def ExtendsTest (M : Ideal A) (f : B →ₗ[O] A) (g : AdicCompletion J B → A) : Prop :=
  ∀ {m n} (h : NearZero J M f m n) {x a}, Rep x m a →
    Ideal.Quotient.mk (M^n) (g x) = Ideal.Quotient.mk (M^n) (f a)

theorem values [IsAdicComplete M A] (hc : ∀ n, ∃ m, NearZero J M f m n) :
    ∃ g : AdicCompletion J B → A, ExtendsTest M f g := by
  choose k hk using hc
  choose t ht using fun (x : AdicCompletion J B) i ↦ rep x (k i)
  have one (x : AdicCompletion J B) :
      ∃ y : A, ∀ n, Ideal.Quotient.mk (M^n) (f (t x n)) = Ideal.Quotient.mk (M^n) y := by
    obtain ⟨y,hy⟩ := IsPrecomplete.prec' (I:=M) (f ∘ t x) (by
      intro i j hij
      rw [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top,← Ideal.Quotient.eq]
      exact NearZero.eq (ht x i) (ht x j) (hk i) (hk j) hij)
    refine ⟨y,fun i ↦ ?_⟩
    have hi := hy i
    rw [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top,← Ideal.Quotient.eq] at hi
    exact hi
  choose g hg using one
  refine ⟨g,?_⟩
  intro m n h x a ha
  exact (hg x n).symm.trans (NearZero.eq (ht x n) ha (hk n) h le_rfl)

theorem linear_extension [IsAdicComplete M A] (hc : ∀ n, ∃ m, NearZero J M f m n) :
    ∃ g : AdicCompletion J B →ₗ[O] A, ExtendsTest M f g := by
  obtain ⟨g,hg⟩ := values hc
  have hsum (x y) : g (x+y) = g x + g y := by
    apply Patch.eq_of_precisions M
    intro n
    obtain ⟨m,hm⟩ := hc n
    obtain ⟨a,ha⟩ := rep x m
    obtain ⟨b,hb⟩ := rep y m
    have h : Rep (x+y) m (a+b) := by
      unfold Rep at *
      rw [map_add,map_add,ha,hb]
    rw [hg hm h,map_add,map_add,map_add,hg hm ha,hg hm hb]
  have hsm (s : O) (x) : g (s • x) = s • g x := by
    apply Patch.eq_of_precisions M
    intro n
    obtain ⟨m,hm⟩ := hc n
    obtain ⟨a,ha⟩ := rep x m
    have h : Rep (s • x) m (s • a) := by
      unfold Rep at ha ⊢
      rw [Algebra.smul_def,IsScalarTower.algebraMap_apply O B (AdicCompletion J B),map_mul,
        ha,Algebra.smul_def,map_mul]
      rfl
    rw [hg hm h,map_smul,Algebra.smul_def,Algebra.smul_def,map_mul,map_mul,hg hm ha]
  exact ⟨⟨⟨g,hsum⟩,hsm⟩,hg⟩

end BUFM.TameGeometry.TensorCompletion.Direct
end

end


-- RedGSliceExtension
section


/-! # Finite rank continuous approximations separate points of the completed tensor -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.TensorCompletion.Direct
open Module IsLocalRing Geometry
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 325000

variable {O R K A B D : Type u} [CommRing O] [CommRing R] [CommRing K]
    [CommRing A] [CommRing B] [CommRing D] {n m : ℕ}

open AdicCompletion

theorem adic_ext {I : Ideal B} {x y : AdicCompletion I B}
    (h : ∀ n, evalₐ I n x = evalₐ I n y) : x = y := by
  apply AdicCompletion.ext
  intro n
  have e : (I^n • ⊤ : Ideal B) = I^n := by ext z;simp
  apply (Ideal.quotientEquivAlgOfEq B e).injective
  exact h n

theorem uniform_precision {ι : Type u} [Fintype ι] {p : ι → ℕ → Prop}
    (h : ∀ i, ∃ k, p i k) : ∃ N : ℕ, ∀ i, ∃ k ≤ N, p i k := by
  choose v hv using h
  exact ⟨Finset.univ.sup v,fun i ↦ ⟨v i,Finset.le_sup (Finset.mem_univ i),hv i⟩⟩

variable [Algebra O R] [Algebra O K] [IsLocalRing O] [IsLocalRing R] [IsLocalRing K]
    [IsLocalHom (algebraMap O R)] [IsAdicComplete (maximalIdeal R) R]


abbrev Test (O K : Type u) [CommRing O] [CommRing K] [Algebra O K]
    [IsLocalRing O] [IsLocalRing K] := {f : K →ₗ[O] O // Adic f}

def Approximable (O K : Type u) [CommRing O] [CommRing K] [Algebra O K]
    [IsLocalRing O] [IsLocalRing K] : Prop :=
  ∀ n : ℕ, ∃ (ι : Type u) (_ : Fintype ι) (f : ι → Test O K) (v : ι → K),
    ∀ b : K, b - ∑ i, (f i).val b • v i ∈ maximalIdeal K ^ n

theorem tested (φ : Test O K) :
    ∃ g : Completed O R K →ₗ[O] R, ExtendsTest (maximalIdeal R) (slice R φ.val) g := by
  apply linear_extension
  intro n
  obtain ⟨m,h⟩ := φ.property n
  exact ⟨n+m,fun _ hx ↦ slice_small h hx⟩

def probe (R : Type u) [CommRing R] [IsLocalRing R] [Algebra O R]
    [IsLocalHom (algebraMap O R)] [IsAdicComplete (maximalIdeal R) R]
    (φ : Test O K) : Completed O R K →ₗ[O] R := (tested (R:=R) φ).choose

theorem probe_rep (φ : Test O K) {x : Completed O R K} {a : R ⊗[O] K}
    (h : Small φ.val m n) (hx : Rep x (n+m) a) :
    probe R φ x - slice R φ.val a ∈ maximalIdeal R ^ n :=
  Ideal.Quotient.eq.mp ((tested (R:=R) φ).choose_spec (m:=n+m)
    (fun _ ha ↦ slice_small h ha) hx)

omit [IsLocalHom (algebraMap O R)] [IsAdicComplete (maximalIdeal R) R] in
theorem residual {ι : Type u} [Fintype ι] {f : ι → Test O K} {v : ι → K}
    (h : ∀ b : K, b - ∑ i, (f i).val b • v i ∈ maximalIdeal K ^ n) (a : R ⊗[O] K) :
    a - ∑ i, slice R (f i).val a ⊗ₜ[O] v i ∈ joint O R K ^ n := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add,TensorProduct.add_tmul,Finset.sum_add_distrib]
    convert (joint O R K ^ n).add_mem ha hb using 1
    abel
  | tmul r k =>
    have hk := Ideal.mem_map_of_mem (secondMap O R K) (h k)
    rw [Ideal.map_pow] at hk
    have hh : (secondMap O R K) (k - ∑ i, (f i).val k • v i) ∈ joint O R K ^ n :=
      Ideal.pow_right_mono (show (maximalIdeal K).map (secondMap O R K) ≤ joint O R K
        from le_sup_right) n hk
    have hr := (joint O R K ^ n).mul_mem_left (r ⊗ₜ[O] (1 : K)) hh
    change _ * ((1:R) ⊗ₜ[O] _) ∈ _ at hr
    rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul,
      TensorProduct.tmul_sub,TensorProduct.tmul_sum] at hr
    simpa only [slice_tmul,TensorProduct.smul_tmul] using hr

end BUFM.TameGeometry.TensorCompletion.Direct
end

end


-- RedGProbeSeparation
section


/-! # Point separation persists after a free scalar extension -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.TensorCompletion.Direct
open Module IsLocalRing Geometry
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 325000

variable {O R K A B D : Type u} [CommRing O] [CommRing R] [CommRing K]
    [CommRing A] [CommRing B] [CommRing D] {n m : ℕ}

open AdicCompletion (evalₐ)

theorem left_term [Algebra O R] [Algebra O K] [IsLocalRing R] [IsLocalRing K]
    {t : R} (ht : t ∈ maximalIdeal R ^ n) (v : K) :
    t ⊗ₜ[O] v ∈ joint O R K ^ n := by
  have hh := Ideal.mem_map_of_mem (firstMap O R K) ht
  rw [Ideal.map_pow] at hh
  have hr := Ideal.pow_right_mono
    (show (maximalIdeal R).map (firstMap O R K) ≤ joint O R K from le_sup_left) n hh
  have hy := (joint O R K ^ n).mul_mem_right ((1:R) ⊗ₜ[O] v) hr
  change t ⊗ₜ[O] (1:K) * _ ∈ _ at hy
  rwa [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul] at hy

variable [Algebra O R] [Algebra O K] [IsLocalRing O] [IsLocalRing R] [IsLocalRing K]
    [IsLocalHom (algebraMap O R)] [IsAdicComplete (maximalIdeal R) R]


theorem Approximable.separates (h : Approximable O K) {x : Completed O R K}
    (hz : ∀ φ : Test O K, probe R φ x = 0) : x = 0 := by
  apply adic_ext
  intro n
  obtain ⟨ι,_,f,v,hf⟩ := h n
  obtain ⟨N,hN⟩ := uniform_precision (fun i ↦ (f i).property n)
  obtain ⟨a,ha⟩ := rep x (n+N)
  rw [show evalₐ _ n x = _ from ha.down (Nat.le_add_right n N),map_zero,
    Ideal.Quotient.eq_zero_iff_mem]
  have hh (i : ι) : slice R (f i).val a ∈ maximalIdeal R ^ n := by
    obtain ⟨k,hk,he⟩ := hN i
    have hh := probe_rep (f i) he (ha.down (Nat.add_le_add_left hk _))
    rw [hz,zero_sub] at hh
    exact neg_mem_iff.mp hh
  have hb := residual hf a
  have hu : (∑ i, slice R (f i).val a ⊗ₜ[O] v i) ∈ joint O R K ^ n :=
    Ideal.sum_mem _ (fun i _ ↦ left_term (O:=O) (hh i) (v i))
  have hv := (joint O R K ^ n).add_mem hb hu
  rwa [sub_add_cancel] at hv

variable [Algebra O A]
def readTest (R A : Type u) [CommRing R] [CommRing A] [IsLocalRing R] [Algebra O R] [Algebra O A]
    [IsLocalHom (algebraMap O R)] [IsAdicComplete (maximalIdeal R) R]
    (φ : Test O K) : Completed O R K ⊗[O] A →ₗ[O] R ⊗[O] A :=
  TensorProduct.map (probe R φ) LinearMap.id

theorem readTest_tmul (φ : Test O K) (x : Completed O R K) (a : A) :
    readTest R A φ (x ⊗ₜ[O] a) = probe R φ x ⊗ₜ[O] a := by
  rw [readTest,TensorProduct.map_tmul,LinearMap.id_apply]

theorem readTest_slice (φ : Test O K) (g : A →ₗ[O] O) (x : Completed O R K ⊗[O] A) :
    probe R φ (slice (Completed O R K) g x) = slice R g (readTest R A φ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul z a => rw [readTest_tmul,slice_tmul,slice_tmul,map_smul]
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]

theorem Approximable.detect [Module.Free O A] (h : Approximable O K)
    {x : Completed O R K ⊗[O] A} (hx : x ≠ 0) :
    ∃ φ : Test O K, readTest R A φ x ≠ 0 := by
  by_contra! he
  let b := Module.Free.chooseBasis O A
  let e := TensorProduct.equivFinsuppOfBasisRight (M:=Completed O R K) b
  apply hx
  apply e.injective
  rw [map_zero]
  apply Finsupp.ext
  intro i
  have eq (t : Completed O R K ⊗[O] A) :
      e t i = slice (Completed O R K) (b.coord i) t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a t ha ht => rw [map_add,Finsupp.add_apply,map_add,ha,ht]
    | tmul y z =>
      rw [slice_tmul]
      exact TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply b _ _ _
  rw [eq,Finsupp.zero_apply]
  exact h.separates (fun φ ↦ by rw [readTest_slice,he,map_zero])

end BUFM.TameGeometry.TensorCompletion.Direct
end

end


-- RedGJointFinite
section




/-! # No further completion is required with a finite first factor -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.TensorCompletion.Direct
open Module IsLocalRing Geometry
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 325000
variable {O R K A B D : Type u} [CommRing O] [CommRing R] [CommRing K]
    [CommRing A] [CommRing B] [CommRing D] {n m : ℕ}
variable [Algebra O D] [Algebra O K] [IsLocalRing O] [IsLocalRing D] [IsLocalRing K]
    [IsLocalHom (algebraMap O K)] [Module.Finite O D]
    [IsNoetherianRing D] [IsNoetherianRing K] [IsAdicComplete (maximalIdeal K) K]


open Patch.CompleteAlgebra

theorem finite_alg {F L : Type u} [CommRing F] [CommRing L] [Algebra F L]
    [Module.Finite F L] : (algebraMap F L).Finite := by
  have he : (algebraMap F L).toAlgebra = (inferInstance : Algebra F L) :=
    Algebra.algebra_ext _ _ (fun _ ↦ rfl)
  unfold RingHom.Finite
  rw [he]
  exact inferInstanceAs (Module.Finite F L)

omit [IsLocalRing O] [IsLocalRing K] [IsLocalRing D] [IsLocalHom (algebraMap O K)]
    [IsNoetherianRing D] [IsNoetherianRing K] [IsAdicComplete (maximalIdeal K) K] in
theorem second_finite : (secondMap O D K).Finite := by
  let e := Algebra.TensorProduct.comm O K D
  have he : e.toRingEquiv.toRingHom.Finite := RingHom.Finite.of_surjective _ e.surjective
  have hf : (firstMap O K D).Finite := finite_alg (F:=K) (L:=K ⊗[O] D)
  exact he.comp hf

omit [IsNoetherianRing K] [IsAdicComplete (maximalIdeal K) K] in
theorem joint_bound :
    ∃ a : ℕ, joint O D K ^ (a+1) ≤ (maximalIdeal K).map (secondMap O D K) := by
  have hf : (algebraMap O D).Finite := finite_alg
  obtain ⟨a, ha⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (closed_prime hf.to_isIntegral)
    (IsNoetherian.noetherian _)
  refine ⟨a, le_trans Ideal.sup_pow_add_le_pow_sup_pow (sup_le ?_ (by rw [pow_one]))⟩
  rw [← Ideal.map_pow]
  apply le_trans (Ideal.map_mono ha)
  rw [Ideal.map_map]
  have e : (firstMap O D K).comp (algebraMap O D) =
      (secondMap O D K).comp (algebraMap O K) := by
    refine RingHom.ext fun t ↦ ?_
    exact ((Algebra.TensorProduct.includeRight (R:=O) (A:=D) (B:=K)).commutes t).symm
  rw [e,← Ideal.map_map]
  exact Ideal.map_mono (((local_hom_TFAE (algebraMap O K)).out 0 2).mp
    (inferInstanceAs (IsLocalHom (algebraMap O K))))

theorem joint_complete : IsAdicComplete (joint O D K) (D ⊗[O] K) := by
  let E := D ⊗[O] K
  letI : Algebra K E := (secondMap O D K).toAlgebra
  haveI : Module.Finite K E := second_finite
  haveI : IsNoetherianRing E := IsNoetherianRing.of_finite K E
  obtain ⟨a,ha⟩ := joint_bound (O:=O) (D:=D) (K:=K)
  let I := (maximalIdeal K).map (secondMap O D K)
  let J := joint O D K
  have hi : I ≤ (⊥ : Ideal E).jacobson :=
    PositiveBG.Specialization.RadicalCover.Generic.Splitting.mapped_ideal_le (R:=K)
  have hj : J ≤ (⊥ : Ideal E).jacobson := by
    have h := Ideal.radical_mono (ha.trans hi)
    rw [Ideal.radical_pow _ (Nat.succ_ne_zero _), (Ideal.isRadical_jacobson _).radical] at h
    exact Ideal.le_radical.trans h
  haveI : IsHausdorff J E := IsHausdorff.of_le_jacobson J E hj
  haveI : IsPrecomplete I E := extend_prec (I:=maximalIdeal K) (S:=E)
  haveI : IsPrecomplete J E := cofinal_prec (show I ≤ J from le_sup_right) ha
  exact IsAdicComplete.mk

end BUFM.TameGeometry.TensorCompletion.Direct
end

end


-- RedGSpecializeTensor
section

/-! # Specializing the first factor of the completed tensor product -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.TensorCompletion.Direct
open Module IsLocalRing Geometry
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 325000
variable {O R K A B D : Type u} [CommRing O] [CommRing R] [CommRing K]
    [CommRing A] [CommRing B] [CommRing D] {n m : ℕ}
variable [Algebra O R] [Algebra O D] [Algebra O K]

open PositiveBG.Deformation.LocalTensor

theorem slice_mul (u : D ⊗[O] K) (d : D) (φ : K →ₗ[O] O) :
    slice D φ (u * firstMap O D K d) = slice D φ u * d := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [add_mul,map_add,ha,hb,map_add,add_mul]
  | tmul r k =>
    change slice D φ ((r ⊗ₜ[O] k) * (d ⊗ₜ[O] (1 : K))) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,slice_tmul,slice_tmul,
      Algebra.smul_def,Algebra.smul_def,mul_assoc]

abbrev changeLeft (K : Type u) [CommRing K] [Algebra O K] (f : R →ₐ[O] D) :
    R ⊗[O] K →ₐ[O] D ⊗[O] K :=
  Algebra.TensorProduct.map f (AlgHom.id O K)

theorem slice_change (f : R →ₐ[O] D) (φ : K →ₗ[O] O) (x : R ⊗[O] K) :
    slice D φ (changeLeft K f x) = f (slice R φ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | tmul r k =>
    rw [changeLeft,Algebra.TensorProduct.map_tmul,slice_tmul,slice_tmul,AlgHom.id_apply,map_smul]

theorem pow_map [IsLocalRing R] [IsLocalRing D] {f : R →ₐ[O] D} [IsLocalHom f.toRingHom]
    {x : R} (hx : x ∈ maximalIdeal R ^ n) : f x ∈ maximalIdeal D ^ n := by
  letI : Algebra R D := f.toRingHom.toAlgebra
  haveI : IsLocalHom (algebraMap R D) := inferInstanceAs (IsLocalHom f.toRingHom)
  exact local_power hx

theorem change_joint [IsLocalRing R] [IsLocalRing D] [IsLocalRing K]
    (f : R →ₐ[O] D) [IsLocalHom f.toRingHom] :
    joint O R K ≤ (joint O D K).comap (changeLeft K f).toRingHom := by
  refine sup_le (Ideal.map_le_iff_le_comap.mpr ?_) (Ideal.map_le_iff_le_comap.mpr ?_)
  · intro r hr
    change changeLeft K f (r ⊗ₜ[O] (1 : K)) ∈ joint O D K
    rw [changeLeft,Algebra.TensorProduct.map_tmul,AlgHom.id_apply]
    exact (show (maximalIdeal D).map (firstMap O D K) ≤ joint O D K from le_sup_left)
      (Ideal.mem_map_of_mem _ (show f r ∈ maximalIdeal D from
        pow_one (maximalIdeal D) ▸ pow_map (f:=f) (n:=1) (by rwa [pow_one])))
  · intro k hk
    change changeLeft K f ((1 : R) ⊗ₜ[O] k) ∈ joint O D K
    rw [changeLeft,Algebra.TensorProduct.map_tmul,AlgHom.id_apply,map_one]
    exact (show (maximalIdeal K).map (secondMap O D K) ≤ joint O D K from le_sup_right)
      (Ideal.mem_map_of_mem _ hk)

variable [IsLocalRing O] [IsLocalRing D] [IsLocalRing K] [IsLocalRing R]
    [IsLocalHom (algebraMap O K)] [Module.Finite O D] [IsLocalHom (algebraMap O D)]
    [IsNoetherianRing D] [IsNoetherianRing K] [IsAdicComplete (maximalIdeal K) K]
    [IsLocalHom (algebraMap O R)] [IsAdicComplete (maximalIdeal R) R]

theorem specialization (f : R →ₐ[O] D) [IsLocalHom f.toRingHom] :
    ∃ g : Completed O R K →ₐ[O] D ⊗[O] K,
      ∀ (φ : Test O K) x, slice D φ.val (g x) = f (probe R φ x) := by
  haveI : IsAdicComplete (joint O D K) (D ⊗[O] K) := joint_complete
  obtain ⟨g,hg,-⟩ := extension (change_joint (K:=K) f)
  have hc (t : O) : g (algebraMap O (Completed O R K) t) = algebraMap O (D ⊗[O] K) t := by
    rw [IsScalarTower.algebraMap_apply O (R ⊗[O] K) (Completed O R K), hg.base]
    exact (changeLeft K f).commutes t
  refine ⟨{g with commutes' := hc}, ?_⟩
  intro φ x
  apply Patch.eq_of_precisions (maximalIdeal D)
  intro n
  obtain ⟨m,hm⟩ := φ.property n
  obtain ⟨a,ha⟩ := rep x (n+m)
  have h := Ideal.Quotient.eq.mp (hg (n+m) x a ha)
  have h₁ := slice_small (R:=D) hm h
  change slice D φ.val (g x - changeLeft K f a) ∈ _ at h₁
  rw [map_sub,slice_change] at h₁
  have h₂ := pow_map (f:=f) (probe_rep φ hm ha)
  rw [map_sub] at h₂
  exact (Ideal.Quotient.eq.mpr h₁).trans (Ideal.Quotient.eq.mpr h₂).symm

end BUFM.TameGeometry.TensorCompletion.Direct
end

end


-- RedGProductUnits
section

/-! # The unit survives completion whenever the second factor is approximable -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.TensorCompletion.Direct
open Module IsLocalRing Geometry
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 325000
variable {O R K A B D : Type u} [CommRing O] [CommRing R] [CommRing K]
    [CommRing A] [CommRing B] [CommRing D] {n m : ℕ}
variable [Algebra O R] [Algebra O K] [IsLocalRing O] [IsLocalRing R] [IsLocalRing K]
    [IsLocalHom (algebraMap O R)] [IsAdicComplete (maximalIdeal R) R]

theorem probe_of (φ : Test O K) (x : R ⊗[O] K) :
    probe R φ (algebraMap _ (Completed O R K) x) = slice R φ.val x := by
  apply Patch.eq_of_precisions (maximalIdeal R)
  intro n
  obtain ⟨m,hm⟩ := φ.property n
  exact Ideal.Quotient.eq.mpr (probe_rep φ hm rfl)

omit [IsLocalHom (algebraMap O R)] [IsAdicComplete (maximalIdeal R) R] in
theorem Approximable.has_unit [IsLocalHom (algebraMap O K)] (h : Approximable O K) :
    ∃ φ : Test O K, IsUnit (φ.val 1) := by
  obtain ⟨ι,hi,f,v,hv⟩ := h 1
  by_contra! hh
  have h₁ := hv 1
  rw [pow_one] at h₁
  have h₂ : ∑ i, (f i).val 1 • v i ∈ maximalIdeal K := by
    apply Ideal.sum_mem
    intro i _
    rw [Algebra.smul_def]
    apply (maximalIdeal K).mul_mem_right
    have ht : (f i).val 1 ∈ maximalIdeal O := hh (f i)
    have hu := local_power (R:=K) (n:=1) (x:=(f i).val 1) (by rwa [pow_one])
    rwa [pow_one] at hu
  have hl := (maximalIdeal K).add_mem h₁ h₂
  rw [sub_add_cancel] at hl
  exact (maximalIdeal.isMaximal K).ne_top ((Ideal.eq_top_iff_one _).mpr hl)

theorem Approximable.nontrivial [IsLocalHom (algebraMap O K)] (h : Approximable O K) :
    Nontrivial (Completed O R K) := by
  obtain ⟨φ,hφ⟩ := h.has_unit
  suffices (1 : Completed O R K) ≠ 0 from ⟨1,0,this⟩
  intro he
  have ht := probe_of φ ((1:R) ⊗ₜ[O] (1:K))
  rw [show ((1:R) ⊗ₜ[O] (1:K)) = 1 from rfl,map_one,he,map_zero] at ht
  change (0 : R) = slice R φ.val ((1:R) ⊗ₜ[O] (1:K)) at ht
  rw [slice_tmul,Algebra.smul_def,mul_one] at ht
  exact (hφ.map (algebraMap O R)).ne_zero ht.symm

end BUFM.TameGeometry.TensorCompletion.Direct
end

end


-- RedGDivisible
section



/-! # Continuous duals over a discrete valuation ring, the injective hull -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.TensorCompletion.Direct
open Module IsLocalRing Geometry
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 325000
variable {O K : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [CommRing K] [Algebra O K] {n m : ℕ} {t d : O}

open Submodule.IsPrincipal

abbrev integers (O : Type u) [CommRing O] [IsDomain O] :
    Submodule O (FractionRing O) := LinearMap.range (Algebra.linearMap O (FractionRing O))
abbrev Hull (O : Type u) [CommRing O] [IsDomain O] := FractionRing O ⧸ integers O
abbrev reduceHull (O : Type u) [CommRing O] [IsDomain O] :
    FractionRing O →ₗ[O] Hull O := (integers O).mkQ

omit [IsDiscreteValuationRing O] [IsDomain O] in
theorem denominator_ne_zero (ht : t ≠ 0) : algebraMap O (FractionRing O) t ≠ 0 :=
  fun e ↦ ht ((IsFractionRing.injective O (FractionRing O)) (e.trans (map_zero _).symm))

omit [IsDiscreteValuationRing O] in
theorem divisible (ht : t ≠ 0) (x : Hull O) : ∃ y : Hull O, t • y = x := by
  obtain ⟨z,rfl⟩ := (integers O).mkQ_surjective x
  refine ⟨reduceHull O (z / algebraMap O (FractionRing O) t), ?_⟩
  rw [← map_smul,Algebra.smul_def,mul_div_cancel₀ _ (denominator_ne_zero ht)]

theorem baer_hull : Baer O (Hull O) := by
  intro I f
  by_cases h : I = ⊥
  · refine ⟨0,fun x hx ↦ ?_⟩
    rw [show (⟨x,hx⟩ : I) = 0 from Subtype.ext (show x = 0 by rwa [h] at hx), map_zero]
    rfl
  let a := generator I
  let gi : I := ⟨a,generator_mem I⟩
  have ha : a ≠ 0 := (eq_bot_iff_generator_eq_zero I).not.mp h
  obtain ⟨y,hy⟩ := divisible ha (f gi)
  refine ⟨LinearMap.toSpanSingleton O (Hull O) y,fun x hx ↦ ?_⟩
  have hd : a ∣ x := Ideal.mem_span_singleton.mp (by
    rw [show Ideal.span ({a} : Set O) = I from span_singleton_generator I]
    exact hx)
  obtain ⟨z,hz⟩ := hd
  have he : (⟨x,hx⟩ : I) = z • gi := Subtype.ext (hz.trans (mul_comm _ _))
  rw [he,map_smul,←hy,LinearMap.toSpanSingleton_apply,←mul_smul,mul_comm z,←hz]

omit [IsDiscreteValuationRing O] [IsDomain O] in
theorem factor_range {X Y Z : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module O X] [Module O Y] [Module O Z] (b : Baer O Z)
    (i : X →ₗ[O] Y) (f : X →ₗ[O] Z) (h : LinearMap.ker i ≤ LinearMap.ker f) :
    ∃ g : Y →ₗ[O] Z, ∀ x, g (i x) = f x := by
  let j := (LinearMap.range i).subtype
  let l := ((LinearMap.ker i).liftQ f h).comp i.quotKerEquivRange.symm.toLinearMap
  obtain ⟨g,hg⟩ := b.extension_property j (fun _ _ e ↦ Subtype.ext e) l
  refine ⟨g,fun x ↦ ?_⟩
  let z := (LinearMap.ker i).mkQ x
  have he : g (i x) = l (i.quotKerEquivRange z) :=
    DFunLike.congr_fun hg (i.quotKerEquivRange z)
  rw [he]
  simp only [l,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,
    z,Submodule.mkQ_apply,Submodule.liftQ_apply]

end BUFM.TameGeometry.TensorCompletion.Direct
end

end


-- RedGContinuousDivision
section

/-! # Artin–Rees gives division in the continuous dual -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.TensorCompletion.Direct
open Module IsLocalRing Geometry
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 325000
variable {O K : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [CommRing K] [Algebra O K] {n m : ℕ} {t d : O}

variable [IsDomain K] [IsNoetherianRing K] [IsLocalRing K]

theorem divide_power {r : K} (hr : r ≠ 0) (n : ℕ) :
    ∃ m : ℕ, ∀ x : K, r*x ∈ maximalIdeal K ^ m → x ∈ maximalIdeal K ^ n := by
  let I := maximalIdeal K
  let J : Ideal K := Ideal.span {r}
  obtain ⟨k,hk⟩ := I.exists_pow_inf_eq_pow_smul J
  have he := hk (k+n) (Nat.le_add_right _ _)
  rw [Nat.add_sub_cancel_left,Ideal.smul_eq_mul,Ideal.mul_top,Ideal.smul_eq_mul,
    Ideal.smul_eq_mul,Ideal.mul_top] at he
  refine ⟨k+n,fun x hx ↦ ?_⟩
  have hs : r*x ∈ I^(k+n) ⊓ J :=
    ⟨hx,Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)⟩
  rw [he] at hs
  have ht : r*x ∈ I^n * J := (mul_le_mul_left' (show I^k ⊓ J ≤ J from inf_le_right) (I^n)) hs
  obtain ⟨z,hz,hzx⟩ := Ideal.mem_mul_span_singleton.mp ht
  exact mul_left_cancel₀ hr ((mul_comm _ _).trans hzx) ▸ hz

def ContinuousFunctional {Y : Type u} [AddCommGroup Y] [Module O Y]
    (f : K →ₗ[O] Y) : Prop := ∃ n : ℕ, ∀ x ∈ maximalIdeal K ^ n, f x = 0

theorem continuous_division (ht : t ≠ 0) (h : Module.Flat O K)
    {f : K →ₗ[O] Hull O} (hf : ContinuousFunctional f) :
    ∃ g : K →ₗ[O] Hull O, ContinuousFunctional g ∧ ∀ x, t • g x = f x := by
  obtain ⟨n,hn⟩ := hf
  have hr : algebraMap O K t ≠ 0 := fun e ↦ ht ((injective_of_flat h) (e.trans (map_zero _).symm))
  obtain ⟨m,hm⟩ := divide_power hr n
  let I := maximalIdeal K ^ m
  let q := (Ideal.Quotient.mkₐ O I).toLinearMap
  let j := t • q
  have hj : LinearMap.ker j ≤ LinearMap.ker f := by
    intro x hx
    apply hn x
    apply hm
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q (algebraMap O K t * x) = 0
    rw [← Algebra.smul_def,map_smul]
    exact hx
  obtain ⟨g,hg⟩ := factor_range baer_hull j f hj
  refine ⟨g.comp q,⟨m,fun x hx ↦ ?_⟩,fun x ↦ ?_⟩
  · rw [LinearMap.comp_apply,show q x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx,map_zero]
  rw [LinearMap.comp_apply,← map_smul]
  exact hg x

end BUFM.TameGeometry.TensorCompletion.Direct
end

end


-- RedGFiniteCharacters
section

/-! # The order filtration on the injective hull -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.TensorCompletion.Direct
open Module IsLocalRing Geometry
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 325000
variable {O K : Type u} [CommRing O] [IsDomain O]
    [CommRing K] [Algebra O K] {n m : ℕ} {t d : O}

open IsDiscreteValuationRing

def pairing (d : O) : O →ₗ[O] Hull O :=
  LinearMap.toSpanSingleton O _ (reduceHull O (1 / algebraMap O (FractionRing O) d))

theorem pairing_apply (d a : O) :
    pairing d a = reduceHull O
      (algebraMap O (FractionRing O) a / algebraMap O (FractionRing O) d) := by
  unfold pairing
  rw [LinearMap.toSpanSingleton_apply,←map_smul,Algebra.smul_def,←mul_div_assoc,mul_one]

theorem pairing_zero (hd : d ≠ 0) (a : O) : pairing d a = 0 ↔ d ∣ a := by
  rw [pairing_apply,reduceHull,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨b,(IsFractionRing.injective O (FractionRing O)) ?_⟩
    rw [map_mul,mul_comm]
    exact ((eq_div_iff (denominator_ne_zero hd)).mp hb).symm
  · rintro ⟨b,rfl⟩
    refine ⟨b,?_⟩
    rw [Algebra.linearMap_apply,map_mul,mul_div_cancel_left₀ _ (denominator_ne_zero hd)]

theorem pairing_range (hd : d ≠ 0) {x : Hull O} (hx : d • x = 0) :
    ∃ a : O, pairing d a = x := by
  obtain ⟨z,rfl⟩ := (integers O).mkQ_surjective x
  rw [←map_smul,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hx
  obtain ⟨a,ha⟩ := hx
  rw [Algebra.linearMap_apply,Algebra.smul_def] at ha
  refine ⟨a,?_⟩
  rw [pairing_apply,ha,mul_div_cancel_left₀ _ (denominator_ne_zero hd)]

theorem pairing_successor (ht : t ≠ 0) (d a : O) :
    t • pairing (t*d) a = pairing d a := by
  rw [pairing_apply,pairing_apply,← map_smul,Algebra.smul_def,map_mul (algebraMap O (FractionRing O)),←mul_div_assoc,
    mul_div_mul_left _ _ (denominator_ne_zero ht)]

variable [IsDiscreteValuationRing O]

theorem pairing_equal (ht : Irreducible t) {a b : O} :
    pairing (t^n) a = pairing (t^n) b ↔ a-b ∈ maximalIdeal O ^ n := by
  rw [←sub_eq_zero,←map_sub,pairing_zero (pow_ne_zero _ ht.ne_zero),
    (irreducible_iff_uniformizer t).mp ht,Ideal.span_singleton_pow,Ideal.mem_span_singleton]

def residualPairing (ht : Irreducible t) : ResidueField O →ₗ[O] Hull O :=
  (maximalIdeal O).liftQ (pairing t) (by
    intro x hx
    rw [LinearMap.mem_ker,pairing_zero ht.ne_zero]
    rwa [(irreducible_iff_uniformizer t).mp ht,Ideal.mem_span_singleton] at hx)

theorem residual_apply (ht : Irreducible t) (x : O) :
    residualPairing ht (residue O x) = pairing t x := rfl

end BUFM.TameGeometry.TensorCompletion.Direct
end

end


-- RedGPairingLimit
section


/-! # Recovering integral scalars from compatible torsion characters -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.TensorCompletion.Direct
open Module IsLocalRing Geometry
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 325000
variable {O K : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [CommRing K] [Algebra O K] {n m : ℕ} {t d : O}

variable [IsAdicComplete (maximalIdeal O) O]

theorem pairing_limit (ht : Irreducible t) (z : ℕ → Hull O)
    (h₀ : t • z 0 = 0) (h : ∀ n, t • z (n+1) = z n) :
    ∃ a : O, ∀ n : ℕ, pairing (t^(n+1)) a = z n := by
  have hz (n : ℕ) : t^(n+1) • z n = 0 := by
    induction n with
    | zero => rwa [pow_one]
    | succ n ih => rwa [pow_succ t (n+1),mul_smul,h]
  choose a ha using fun n ↦ pairing_range (pow_ne_zero _ ht.ne_zero) (hz n)
  have hp {n m : ℕ} (hn : n ≤ m) : pairing (t^(n+1)) (a m) = z n := by
    suffices ∀ (x : O), pairing (t^(m+1)) x = z m → pairing (t^(n+1)) x = z n from
      this _ (ha m)
    induction m,hn using Nat.le_induction with
    | base => exact fun _ e ↦ e
    | succ m _ ih =>
      intro x hx
      apply ih
      rw [← pairing_successor ht.ne_zero,← pow_succ',hx,h]
  have hc : ∀ {i j : ℕ}, i ≤ j → a i ≡ a j [SMOD (maximalIdeal O ^ i • ⊤ : Ideal O)] := by
    intro i j hij
    rw [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top]
    apply Ideal.pow_le_pow_right (Nat.le_succ _)
    exact (pairing_equal ht).mp ((ha i).trans (hp hij).symm)
  obtain ⟨x,hx⟩ := IsPrecomplete.prec' (I:=maximalIdeal O) a hc
  refine ⟨x,fun n ↦ ?_⟩
  have hn := hx (n+1)
  rw [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top] at hn
  exact ((pairing_equal ht).mpr hn).symm.trans (hp (Nat.le_succ n))

omit [IsAdicComplete (maximalIdeal O) O] in
theorem pairing_ext (ht : Irreducible t) {a b : O}
    (h : ∀ n : ℕ, pairing (t^(n+1)) a = pairing (t^(n+1)) b) : a = b := by
  apply Patch.eq_of_precisions (maximalIdeal O)
  intro n
  exact Ideal.Quotient.eq.mpr
    (Ideal.pow_le_pow_right (Nat.le_succ n) ((pairing_equal ht).mp (h n)))

end BUFM.TameGeometry.TensorCompletion.Direct
end

end


-- RedGCurvePIT
section



/-! # The principal ideal theorem for finding curves, without dimension-criteria hypotheses. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.TensorCompletion.Direct
open Module IsLocalRing Geometry
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 325000
variable {O R K A B D : Type u} [CommRing O] [CommRing R] [CommRing K]
    [CommRing A] [CommRing B] [CommRing D] {n m : ℕ}

open Geometry.Parameters
theorem height_one [IsNoetherianRing R]
    {Q P U : Ideal R} [Q.IsPrime] [P.IsPrime] [U.IsPrime]
    (h : P < U) (h' : U ≤ Q) {a : R} (hf : Q ∈ (Ideal.span {a}).minimalPrimes) :
    Q ≤ U := by
  by_contra hs
  have ht : U < Q := lt_of_le_of_ne h' fun eq ↦ hs eq.ge
  have hu := Ideal.primeHeight_add_one_le_of_lt ht
  have hv := Ideal.primeHeight_add_one_le_of_lt h
  have he : Ideal.span {a} = equations (fun _ : Fin 1 ↦ a) := by simp [equations]
  rw [he] at hf
  have hl := HeightBound.height 1 _ Q hf
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q,Ideal.height_eq_primeHeight] at hl
  have hh : 1 + 1 ≤ Q.primeHeight :=
    (add_le_add_right (show 1 ≤ U.primeHeight from (le_add_self).trans hv) 1).trans hu
  have hq : Q.primeHeight ≤ 1 := by exact_mod_cast hl
  exact (by norm_num : ¬ (1 : ℕ∞) + 1 ≤ 1) (hh.trans hq)

theorem principal [IsNoetherianRing R] : Curves.PIT R := by
  intro P hp y Q hQ U hu hpu huq
  let q := Ideal.Quotient.mk P
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  have hk : RingHom.ker q = P := Ideal.mk_ker
  have hf := TameGeometry.maps_minimal hq (hk.le.trans le_sup_left) hQ
  have hz : Ideal.map q P = ⊥ := Ideal.map_quotient_self P
  rw [Ideal.map_sup,hz,bot_sup_eq,Ideal.map_span,Set.image_singleton] at hf
  haveI := hf.1.1
  haveI : (Ideal.map q P).IsPrime := Ideal.map_isPrime_of_surjective hq hk.le
  haveI : (Ideal.map q U).IsPrime := Ideal.map_isPrime_of_surjective hq (hk.le.trans hpu.le)
  have hs := height_one (Parameters.maps_lt q hq hk.le hpu) (Ideal.map_mono huq) hf
  have he := Ideal.map_le_iff_le_comap.mp hs
  rwa [Ideal.comap_map_of_surjective' q hq,hk,sup_eq_left.mpr hpu.le] at he


end BUFM.TameGeometry.TensorCompletion.Direct
end

end


-- RedGResidualLift
section

/-! # Lifting every continuous residual character to integral coefficients -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.TensorCompletion.Direct
open Module IsLocalRing Geometry
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 325000
variable {O K : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [CommRing K] [Algebra O K] {n m : ℕ} {t d : O}

variable [IsAdicComplete (maximalIdeal O) O] [IsDomain K] [IsNoetherianRing K]
    [IsLocalRing K]

theorem lift_residual (h : Module.Flat O K) (w : K →ₗ[O] ResidueField O)
    (hw : ContinuousFunctional w) : ∃ f : Test O K, ∀ x, residue O (f.val x) = w x := by
  obtain ⟨t,ht⟩ := IsDiscreteValuationRing.exists_irreducible O
  let S := {g : K →ₗ[O] Hull O // ContinuousFunctional g}
  let u := (residualPairing ht).comp w
  have hu : ContinuousFunctional u := by
    obtain ⟨n,hn⟩ := hw
    exact ⟨n,fun x hx ↦ by rw [show u x = residualPairing ht (w x) from rfl,hn x hx,map_zero]⟩
  have hd (s : S) : ∃ g : S, ∀ x, t • g.val x = s.val x := by
    obtain ⟨g,c,e⟩ := continuous_division ht.ne_zero h s.property
    exact ⟨⟨g,c⟩,e⟩
  choose raise hr using hd
  let seq : ℕ → S := Nat.rec ⟨u,hu⟩ (fun _ s ↦ raise s)
  have h₀ (x : K) : t • (seq 0).val x = 0 := by
    change t • residualPairing ht (w x) = 0
    obtain ⟨a,ha⟩ := residue_surjective (w x)
    rw [←ha,residual_apply,← map_smul,smul_eq_mul,pairing_zero ht.ne_zero]
    exact dvd_mul_right _ _
  have hs (x : K) (n : ℕ) : t • (seq (n+1)).val x = (seq n).val x := hr (seq n) x
  choose φ hφ using fun x ↦ pairing_limit ht (fun n ↦ (seq n).val x) (h₀ x) (hs x)
  let g : K →ₗ[O] O := {
    toFun := φ
    map_add' := by
      intro x y
      apply pairing_ext ht
      intro n
      rw [map_add,hφ,hφ,hφ,map_add]
    map_smul' := by
      intro r x
      apply pairing_ext ht
      intro n
      rw [RingHom.id_apply,map_smul,hφ,hφ,map_smul] }
  have hc : Adic g := by
    intro n
    obtain ⟨m,hm⟩ := (seq n).property
    refine ⟨m,fun x hx ↦ ?_⟩
    have he : pairing (t^(n+1)) (φ x) = pairing (t^(n+1)) 0 := by
      rw [map_zero,hφ,hm x hx]
    have hh := (pairing_equal ht).mp he
    rw [sub_zero] at hh
    exact Ideal.pow_le_pow_right (Nat.le_succ _) hh
  refine ⟨⟨g,hc⟩,fun x ↦ ?_⟩
  have he := hφ x 0
  change pairing (t^(0+1)) (φ x) = residualPairing ht (w x) at he
  obtain ⟨a,ha⟩ := residue_surjective (w x)
  rw [←ha,residual_apply] at he
  have hh : φ x - a ∈ maximalIdeal O ^ 1 := (pairing_equal ht).mp (by simpa using he)
  rw [pow_one] at hh
  rw [←ha]
  exact Ideal.Quotient.eq.mpr hh

end BUFM.TameGeometry.TensorCompletion.Direct
end

end


-- RedGCurvePair
section

/-! # A single curve detects a simultaneous pair of nonzero coefficients -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.TensorCompletion.Direct
open Module IsLocalRing Geometry
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 325000
variable {O R K A B D : Type u} [CommRing O] [CommRing R] [CommRing K]
    [CommRing A] [CommRing B] [CommRing D] {n m : ℕ}

open Reduction FiniteDVR

theorem pair_curve [Algebra O A] [Algebra O R] [Module.Finite O A]
    [IsNoetherianRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [IsDomain (R ⊗[O] A)]
    {x y z : R ⊗[O] A} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    ∃ (p : ℕ) (V : Curves.Valuation.{u} p) (f : R ⊗[O] A →+* V.D),
      IsLocalHom (f.comp (firstMap O R A)) ∧ f x ≠ 0 ∧ f y ≠ 0 ∧ f z ≠ 0 := by
  let l := firstMap O R A
  have hf : l.Finite := finite_alg (F:=R) (L:=R ⊗[O] A)
  haveI : IsNoetherianRing (R ⊗[O] A) := IsNoetherianRing.of_finite R (R ⊗[O] A)
  obtain ⟨hl,hc⟩ := Patch.CompleteAlgebra.complete_finite l hf
  haveI : Finite (ResidueField (R ⊗[O] A)) := finite_residue hf
  haveI : IsLocalHom l := is_local hf.to_isIntegral
  obtain ⟨p,hp⟩ := CharP.exists (ResidueField (R ⊗[O] A))
  have hn : x*y*z ∉ (⊥ : Ideal (R ⊗[O] A)) := mul_ne_zero (mul_ne_zero hx hy) hz
  obtain ⟨V,f,_,hh,hm⟩ := Curves.through_prime principal
    (normalize FiniteResidueNormalization.normalizations p) (Ideal.bot_prime) hn
  haveI : IsLocalHom f := ((local_hom_TFAE f).out 0 2).mpr hm
  rw [map_mul,map_mul] at hh
  exact ⟨p,V,f,RingHom.isLocalHom_comp f l,
    left_ne_zero_of_mul (left_ne_zero_of_mul hh),
    right_ne_zero_of_mul (left_ne_zero_of_mul hh),right_ne_zero_of_mul hh⟩

end BUFM.TameGeometry.TensorCompletion.Direct
end

end


-- RedGSpecializeRead
section

/-! # Extending a finite specialization across a free auxiliary scalar factor -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.TensorCompletion.Direct
open Module IsLocalRing Geometry
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 325000
variable {O R K A B D : Type u} [CommRing O] [CommRing R] [CommRing K]
    [CommRing A] [CommRing B] [CommRing D] {n m : ℕ}
variable [Algebra O R] [Algebra O D] [Algebra O K]
variable [IsLocalRing O] [IsLocalRing D] [IsLocalRing K] [IsLocalRing R]
    [IsLocalHom (algebraMap O K)] [Module.Finite O D] [IsLocalHom (algebraMap O D)]
    [IsNoetherianRing D] [IsNoetherianRing K] [IsAdicComplete (maximalIdeal K) K]
    [IsLocalHom (algebraMap O R)] [IsAdicComplete (maximalIdeal R) R]
variable [Algebra O A]

theorem specialize_read (f : R ⊗[O] A →ₐ[O] D)
    (h : IsLocalHom (f.toRingHom.comp (firstMap O R A))) :
    ∃ g : Completed O R K ⊗[O] A →ₐ[O] D ⊗[O] K,
      ∀ (φ : Test O K) x, slice D φ.val (g x) = f (readTest R A φ x) := by
  let l : R →ₐ[O] D := f.comp Algebra.TensorProduct.includeLeft
  let i : A →ₐ[O] D := f.comp Algebra.TensorProduct.includeRight
  haveI : IsLocalHom l.toRingHom := h
  obtain ⟨g,hg⟩ := specialization (K:=K) l
  let j : A →ₐ[O] D ⊗[O] K := Algebra.TensorProduct.includeLeft.comp i
  refine ⟨Algebra.TensorProduct.lift g j (fun _ _ ↦ Commute.all _ _), ?_⟩
  intro φ x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | tmul y a =>
    rw [Algebra.TensorProduct.lift_tmul,readTest_tmul]
    change slice D φ.val (g y * firstMap O D K (i a)) = _
    rw [slice_mul,hg]
    change f (probe R φ y ⊗ₜ[O] (1 : A)) * f ((1 : R) ⊗ₜ[O] a) = _
    rw [← map_mul,Algebra.TensorProduct.tmul_mul_tmul,one_mul,mul_one]

end BUFM.TameGeometry.TensorCompletion.Direct
end

end


-- RedGFiniteCorrection
section

/-! # Finite rank continuous corrections and the composition law for their errors -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.TensorCompletion.Direct
open Module IsLocalRing Geometry
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 325000
variable {O R K A B D : Type u} [CommRing O] [CommRing R] [CommRing K]
    [CommRing A] [CommRing B] [CommRing D] {n m : ℕ}

structure Correction (O K : Type u) [CommRing O] [CommRing K] [Algebra O K]
    [IsLocalRing O] [IsLocalRing K] where
  ι : Type u
  [ft : Fintype ι]
  f : ι → Test O K
  v : ι → K

attribute [instance] Correction.ft

variable [Algebra O K] [IsLocalRing O] [IsLocalRing K]

def Correction.err (c : Correction O K) : K →ₗ[O] K where
  toFun x := x - ∑ i, (c.f i).val x • c.v i
  map_add' := by
    intro x y
    simp only [map_add,add_smul,Finset.sum_add_distrib]
    abel
  map_smul' := by
    intro r x
    simp only [RingHom.id_apply,map_smul,smul_sub,Finset.smul_sum,smul_assoc]

theorem Correction.apply (c : Correction O K) (x : K) :
    c.err x = x - ∑ i, (c.f i).val x • c.v i := rfl

def Correction.repair (c d : Correction O K) : Correction O K where
  ι := c.ι ⊕ d.ι
  f := Sum.elim c.f d.f
  v := Sum.elim c.v (c.err ∘ d.v)

theorem Correction.repair_apply (c d : Correction O K) (x : K) :
    (c.repair d).err x = c.err (d.err x) := by
  rw [apply,apply d,map_sub,map_sum,apply c]
  simp only [repair,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,map_smul]
  abel

theorem Correction.small [IsLocalHom (algebraMap O K)] (c : Correction O K) (n : ℕ) :
    ∃ m : ℕ, ∀ x ∈ maximalIdeal K ^ m, c.err x ∈ maximalIdeal K ^ n := by
  obtain ⟨m,hm⟩ := uniform_precision (fun i ↦ (c.f i).property n)
  refine ⟨m+n,fun x hx ↦ ?_⟩
  rw [apply]
  apply (maximalIdeal K ^ n).sub_mem (Ideal.pow_le_pow_right (by omega : n ≤ m+n) hx)
  apply Ideal.sum_mem
  intro i _
  obtain ⟨l,hl,he⟩ := hm i
  rw [Algebra.smul_def]
  apply (maximalIdeal K ^ n).mul_mem_right
  exact local_power (he x (Ideal.pow_le_pow_right (by omega : l ≤ m+n) hx))

end BUFM.TameGeometry.TensorCompletion.Direct
end

end
