import CoreBatch10377
import Mathlib.FieldTheory.Normal.Basic
import CoreBatch10310
import CoreBatch10280
import CoreBatch10183
import CoreBatch00303


-- Positive.ACompletedCoordinateMapOnTheRationalTensorProduct
section


/-! # Coordinates on the rational tensor product at one coefficient embedding -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent
open Matrix Module
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 2950000
set_option synthInstance.maxHeartbeats 300000
namespace HodgeProjection
variable {k : Type v} [Field k] {C : Type w} [Field C] [Algebra k C]
    {E ι J : Type u} [Field E] [Algebra k E] {n : ℕ}
    (a : E →ₐ[k] C)

variable (e : Fin n ≃ ι)

def read : (C ⊗[k] (ι → E)) →ₗ[C] (Fin n → C) :=
  (LinearMap.pi (fun i ↦ a.toLinearMap.comp (LinearMap.proj (e i)))).liftBaseChange C

theorem read_tensor (b : C) (x : ι → E) (i : Fin n) :
    read a e (b ⊗ₜ[k] x) i = b * a (x (e i)) := by
  rw [read,LinearMap.liftBaseChange_tmul]
  rfl

theorem read_onto : Function.Surjective (read a e) := by
  intro y
  let v (i : Fin n) (j : ι) : E := if e i = j then 1 else 0
  refine ⟨∑ i, y i ⊗ₜ[k] v i,?_⟩
  funext j
  rw [map_sum,Finset.sum_apply,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp [read_tensor,v]
  intro i _ hij
  simp [read_tensor,v,hij]

theorem read_coeff (b : E) (x : C ⊗[k] (ι → E)) :
    read a e ((scalarOp k ι b).baseChange C x) = a b • read a e x := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero,smul_zero]
  | tmul r x =>
    funext i
    rw [LinearMap.baseChange_tmul,read_tensor,Pi.smul_apply,read_tensor]
    change r * a (b * x (e i)) = a b * (r * a (x (e i)))
    rw [map_mul,mul_left_comm]
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,smul_add]

end HodgeProjection
end BUFM.Periods.Weil.RationalDescent

end
end


-- Positive.SeparatingTheCoefficientsOfARationalHodgePeriod
section


/-! # Separating the coefficient embeddings in the completed rational tensor product -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent
open Matrix Module
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 2950000
set_option synthInstance.maxHeartbeats 300000
namespace HodgeProjection
variable {k : Type v} [Field k] {C : Type w} [Field C] [Algebra k C]
    {E ι J : Type u} [Field E] [Algebra k E] {n : ℕ}
    (a : E →ₐ[k] C)

variable (e : Fin n ≃ ι)


variable {T : Type u} (g : T → E →ₐ[k] C)

theorem isolate_read (hg : Function.Injective g) (t : T) (y : Fin n → C) (s : Finset T)
    (ht : t ∉ s) : ∃ x, read (g t) e x = y ∧ ∀ a ∈ s, read (g a) e x = 0 := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨x,hx⟩ := read_onto (g t) e y
    exact ⟨x,hx,by simp⟩
  | @insert a s _ ih =>
    have h : g t ≠ g a := fun he ↦ ht (Finset.mem_insert.mpr (Or.inl (hg he)))
    obtain ⟨x,hx,hs⟩ := ih (fun he ↦ ht (Finset.mem_insert_of_mem he))
    obtain ⟨b,hb⟩ : ∃ b, g t b ≠ g a b := not_forall.mp (fun he ↦ h (AlgHom.ext he))
    let v := (scalarOp k ι b).baseChange C x - g a b • x
    have he (u : T) : read (g u) e v = (g u b - g a b) • read (g u) e x := by
      rw [sub_smul]
      simp only [v,map_sub,read_coeff,map_smul]
    refine ⟨(g t b - g a b)⁻¹ • v,?_,?_⟩
    · rw [map_smul,he,inv_smul_smul₀ (sub_ne_zero.mpr hb),hx]
    intro i hi
    rw [map_smul,he]
    rcases Finset.mem_insert.mp hi with rfl|hi
    · rw [sub_self,zero_smul,smul_zero]
    rw [hs i hi,smul_zero,smul_zero]

def allReads : (C ⊗[k] (ι → E)) →ₗ[C] (T → Fin n → C) :=
  LinearMap.pi fun t ↦ read (g t) e

theorem allReads_onto [Fintype T] (hg : Function.Injective g) :
    Function.Surjective (allReads e g) := by
  intro y
  choose x hx hh using fun t ↦ isolate_read e g hg t (y t)
    (Finset.univ.erase t) (by simp)
  refine ⟨∑ t, x t,?_⟩
  funext i
  change read (g i) e (∑ t, x t) = _
  rw [map_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _),hx]
  intro t ht hti
  exact hh t i (Finset.mem_erase.mpr ⟨hti.symm,Finset.mem_univ i⟩)

end HodgeProjection
end BUFM.Periods.Weil.RationalDescent

end
end


-- Positive.ACompletedPeriodIsDetectedAtOneCoefficientEmbedding
section


/-! # Detection in the coefficient algebra after extension of scalars -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent
open Matrix Module
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 2950000
set_option synthInstance.maxHeartbeats 300000
namespace HodgeProjection
variable {k : Type v} [Field k] {C : Type w} [Field C] [Algebra k C]
    {E ι J : Type u} [Field E] [Algebra k E] {n : ℕ}
    (a : E →ₐ[k] C)

variable (e : Fin n ≃ ι)


variable {T : Type u} (g : T → E →ₐ[k] C)

variable [Fintype ι] [FiniteDimensional k E] [Fintype T]

theorem allReads_injective (hg : Function.Injective g) (ht : Fintype.card T = finrank k E) :
    Function.Injective (allReads e g) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank _).mpr (allReads_onto e g hg)
  rw [Module.finrank_baseChange,Module.finrank_pi_fintype,Module.finrank_pi_fintype]
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,Module.finrank_pi,
    Fintype.card_fin,ht,← Fintype.card_congr e]
  simp [mul_comm]

theorem detect (hg : Function.Injective g) (ht : Fintype.card T = finrank k E)
    {x : C ⊗[k] (ι → E)} (hx : ∀ t, read (g t) e x = 0) : x = 0 :=
  allReads_injective e g hg ht ((funext hx).trans (map_zero (allReads e g)).symm)

end HodgeProjection
end BUFM.Periods.Weil.RationalDescent

end
end


-- Positive.CompatibilityOfTheCompletedCoordinatesWithGaloisAction
section


/-! # Coordinates and the semilinear action on the rational tensor product -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent
open Matrix Module
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 2950000
set_option synthInstance.maxHeartbeats 300000
namespace HodgeProjection
variable {k : Type v} [Field k] {C : Type w} [Field C] [Algebra k C]
    {E ι J : Type u} [Field E] [Algebra k E] {n : ℕ}
    (a : E →ₐ[k] C)

variable [Fintype ι] [DecidableEq ι] (e : Fin n ≃ ι)
    {G : Type u} [Group G] (r : G →* Matrix ι ι E)

theorem read_action (g : G) (T : C →ₐ[k] C) (A : Matrix (Fin n) (Fin n) C)
    (hA : ∀ i j, A i j = a (r g (e i) (e j))) (ha : ∀ x, T (a x) = a x)
    (x : C ⊗[k] (ι → E)) :
    read a e (TensorProduct.map T.toLinearMap (matrixOp k r g) x) =
      A *ᵥ (T ∘ read a e x) := by
  induction x using TensorProduct.induction_on with
  | zero =>
    simp [Function.comp_def]
    exact (mulVec_zero A).symm
  | tmul b x =>
    funext i
    rw [TensorProduct.map_tmul,read_tensor]
    change T b * a ((r g *ᵥ x) (e i)) = _
    unfold Matrix.mulVec dotProduct
    rw [map_sum,← Equiv.sum_comp e,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Matrix.map_apply,Function.comp_apply,read_tensor,hA,map_mul,ha]
    exact mul_left_comm _ _ _
  | add x y hx hy =>
    rw [map_add,map_add,hx,hy,map_add]
    have he (u v : Fin n → C) : T ∘ (u + v) = T ∘ u + T ∘ v := by
      ext i
      exact map_add T _ _
    rw [he,mulVec_add]

end HodgeProjection
end BUFM.Periods.Weil.RationalDescent

end
end


-- Positive.TheRationalSpanningAssertionAtEveryCoefficientEmbedding
section


/-! # Spanning at each coefficient embedding from a single rational spanning assertion -/
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent
open Matrix Module
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 2950000
set_option synthInstance.maxHeartbeats 300000
namespace HodgeProjection
variable {k : Type v} [Field k] {C : Type w} [Field C] [Algebra k C]
    {E ι J : Type u} [Field E] [Algebra k E] {n : ℕ}
    (a : E →ₐ[k] C)

theorem read_span (e : Fin n ≃ ι) {V : Type u} (U : ℕ → Set V)
    (f : ℕ → V → C ⊗[k] (ι → E))
    (h : Submodule.span C (⋃ j, f j '' U j) = ⊤) :
    Submodule.span C (⋃ j, (read a e ∘ f j) '' U j) = ⊤ := by
  have ht := congrArg (Submodule.map (read a e)) h
  rw [Submodule.map_top,LinearMap.range_eq_top.mpr (read_onto a e),
    Submodule.map_span,Set.image_iUnion] at ht
  simp only [Set.image_image] at ht
  exact ht

end HodgeProjection
end BUFM.Periods.Weil.RationalDescent

end
end


-- Positive.FiniteCoefficientSupportOfALabelledTensor
section



/-! # Finite coefficient support of a labelled tensor -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TensorLabel
open Matrix Module Primes Reduction
open BUFM.Periods.Weil.RationalDescent.HodgeProjection
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 450000

variable {k E C ι : Type u} [Field k] [Field E] [Field C]
  [Algebra k E] [Algebra k C] {n : ℕ}
  {L M : IntermediateField k E}


def push {A B : Type u} [Field A] [Field B] [Algebra k A] [Algebra k B]
    (f : A →ₐ[k] B) : C ⊗[k] (ι → A) →ₗ[k] C ⊗[k] (ι → B) :=
  TensorProduct.map LinearMap.id (f.toLinearMap.compLeft ι)

theorem push_tmul {A B : Type u} [Field A] [Field B] [Algebra k A] [Algebra k B]
    (f : A →ₐ[k] B) (x : C) (y : ι → A) :
    push f (x ⊗ₜ[k] y) = x ⊗ₜ[k] (f ∘ y) := by
  rw [push,TensorProduct.map_tmul]
  rfl

theorem enlarge (h : L ≤ M) (x : C ⊗[k] (ι → L)) :
    push M.val (push (IntermediateField.inclusion h) x) = push L.val x := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero,map_zero]
  | tmul a b => rw [push_tmul,push_tmul,push_tmul]; rfl
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]

theorem finite_support [Fintype ι] [Algebra.IsAlgebraic k E] (x : C ⊗[k] (ι → E)) :
    ∃ (L : IntermediateField k E) (_ : FiniteDimensional k L)
      (y : C ⊗[k] (ι → L)), push L.val y = x := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨⊥,inferInstance,0,map_zero _⟩
  | tmul a b =>
    let S := Set.range b
    haveI : Finite S := Set.finite_range b |>.to_subtype
    let L := IntermediateField.adjoin k S
    have hf : FiniteDimensional k L := IntermediateField.finiteDimensional_adjoin
      (fun t _ ↦ (Algebra.IsAlgebraic.isAlgebraic (R:=k) t).isIntegral)
    let y : ι → L := fun i ↦ ⟨b i,IntermediateField.subset_adjoin k S ⟨i,rfl⟩⟩
    exact ⟨L,hf,a ⊗ₜ[k] y,push_tmul _ _ _⟩
  | add x y hx hy =>
    obtain ⟨L,_,u,rfl⟩ := hx
    obtain ⟨M,_,v,rfl⟩ := hy
    exact ⟨L ⊔ M,inferInstance,
      push (IntermediateField.inclusion (show L ≤ L ⊔ M from le_sup_left)) u +
      push (IntermediateField.inclusion (show M ≤ L ⊔ M from le_sup_right)) v,
      by rw [map_add,enlarge,enlarge]⟩
end BUFM.PositiveBG.SinglePlace.Hodge.TensorLabel

end
end


-- Positive.DetectingAnAlgebraicHodgeTensorAtOneConjugateEmbedding
section


/-! # Detection of an algebraic Hodge tensor by all conjugate embeddings -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TensorLabel
open Matrix Module Primes Reduction
open BUFM.Periods.Weil.RationalDescent.HodgeProjection
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 450000

variable {k E C ι : Type u} [Field k] [Field E] [Field C]
  [Algebra k E] [Algebra k C] [Fintype ι] [DecidableEq ι] {n : ℕ}
  {L M : IntermediateField k E}


omit [Fintype ι] [DecidableEq ι] in
theorem read_push (a : E →ₐ[k] C) (e : Fin n ≃ ι) (x : C ⊗[k] (ι → L)) :
    read a e (push L.val x) = read (a.comp L.val) e x := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero,map_zero]
  | tmul b y =>
    rw [push_tmul]
    funext j
    rw [read_tensor,read_tensor]
    rfl
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]

omit [DecidableEq ι] in
theorem detect_conjugates [CharZero k] [IsAlgClosed E] [Algebra.IsAlgebraic k E]
    (a : E →ₐ[k] C) (e : Fin n ≃ ι) (x : C ⊗[k] (ι → E))
    (hx : ∀ f : E ≃ₐ[k] E, read (a.comp f.toAlgHom) e x = 0) : x = 0 := by
  haveI : IsAlgClosure k E := ⟨inferInstance,inferInstance⟩
  obtain ⟨L,hL,y,rfl⟩ := finite_support x
  let g := fun σ : L →ₐ[k] E ↦ a.comp σ
  have hg : Function.Injective g := by
    intro h t he
    exact AlgHom.ext fun x ↦ a.injective (congrArg (fun s ↦ s x) he)
  have hy : y = 0 := by
    apply detect e g hg (AlgHom.card k L E)
    intro σ
    let f := AlgEquiv.ofBijective (σ.liftNormal E) (Algebra.IsAlgebraic.algHom_bijective _)
    have h := hx f
    rw [read_push] at h
    have eq : (a.comp f.toAlgHom).comp L.val = g σ := by
      apply AlgHom.ext
      intro t
      exact congrArg a ((σ.liftNormal_commutes E t).trans (by rfl))
    rwa [eq] at h
  rw [hy,map_zero]
end BUFM.PositiveBG.SinglePlace.Hodge.TensorLabel

end
end


-- Positive.TheSemilinearActionOnAProjectedLabelledTensor
section


/-! # Equivariance of the scalar projection of a labelled tensor -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TensorLabel
open Matrix Module Primes Reduction
open BUFM.Periods.Weil.RationalDescent.HodgeProjection
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 450000

variable {k E C ι : Type u} [Field k] [Field E] [Field C]
  [Algebra k E] [Algebra k C] [Fintype ι] [DecidableEq ι] {n : ℕ}
  {L M : IntermediateField k E}


def project (a : E →ₐ[k] C) : C ⊗[k] (ι → E) →ₗ[C] (ι → C) :=
  let e := Fintype.equivFin ι
  (LinearMap.funLeft C C e).comp (read a e.symm)

omit [DecidableEq ι] in
theorem project_pure (a : E →ₐ[k] C) (x : C) (y : ι → E) (j : ι) :
    project a (x ⊗ₜ[k] y) j = x * a (y j) := by
  change read a _ (x ⊗ₜ[k] y) _ = _
  rw [read_tensor,Equiv.symm_apply_apply]

omit [DecidableEq ι] in
theorem detect [CharZero k] [IsAlgClosed E] [Algebra.IsAlgebraic k E]
    (a : E →ₐ[k] C) (x : C ⊗[k] (ι → E))
    (hx : ∀ f : E ≃ₐ[k] E, project (a.comp f.toAlgHom) x = 0) : x = 0 := by
  let e := Fintype.equivFin ι
  apply detect_conjugates a e.symm x
  intro f
  funext j
  have h := congrFun (hx f) (e.symm j)
  change read _ e.symm x (e (e.symm j)) = 0 at h
  rwa [Equiv.apply_symm_apply] at h

def onTensor (α : C ≃ₐ[k] C) (M : Matrix ι ι E) :=
  TensorProduct.map α.toLinearEquiv.toLinearMap ((toLin' M).restrictScalars k)

theorem project_action (a b : E →ₐ[k] C) (α : C ≃ₐ[k] C) (ha : ∀ x, α (b x) = a x)
    (M : Matrix ι ι E) (x : C ⊗[k] (ι → E)) :
    project a (onTensor α M x) = (a.toRingHom.mapMatrix M) *ᵥ (α ∘ project b x) := by
  induction x using TensorProduct.induction_on with
  | zero =>
    rw [map_zero,map_zero,map_zero,show (α ∘ (0 : ι → C)) = 0 from funext (fun _ ↦ map_zero α),
      mulVec_zero]
  | tmul c v =>
    rw [onTensor,TensorProduct.map_tmul]
    change project a ((α c) ⊗ₜ[k] (M *ᵥ v)) = _
    funext i
    rw [project_pure,mulVec,dotProduct,map_sum,Finset.mul_sum,mulVec,dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    change α c * a (M i j * v j) = a (M i j) * α (project b _ j)
    rw [project_pure,map_mul,map_mul,ha,mul_left_comm]
  | add x y hx hy =>
    have e : α ∘ project b (x+y) = (α ∘ project b x) + (α ∘ project b y) := by
      funext i
      rw [map_add,Function.comp_apply,Pi.add_apply,map_add]
      rfl
    rw [e,map_add,map_add,hx,hy,mulVec_add]
end BUFM.PositiveBG.SinglePlace.Hodge.TensorLabel

end
end


-- Positive.TheGroundFieldOfTheLabelledCompletedTensor
section



/-! # The local field generated by the embedded number field and the rational scalars -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TensorLabel
open Matrix Module Primes Reduction
open BUFM.Periods.Weil.RationalDescent.HodgeProjection
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 450000


variable {K E Ω ι : Type u} [Field K] [NumberField K] [Field E] [CharZero E] [IsAlgClosed E]
    [Field Ω] [Fintype ι] [LinearOrder ι] {p : ℕ} [Fact p.Prime]
    {κ : ℤ_[p] →+* E} {r : GK K →* GL ι E} {b : ι → ℤ}
    (D : CompletionData κ) (τ : AlgebraicClosure K →+* E)


def ground (κ : ℤ_[p] →+* E) (τ : AlgebraicClosure K →+* E) : Subfield E :=
  Subfield.closure (Set.range κ ∪ Set.range (τ.comp (algebraMap K (AlgebraicClosure K))))

omit [NumberField K] [CharZero E] [IsAlgClosed E]

theorem scalar_mem (z : ℤ_[p]) : κ z ∈ ground κ τ :=
  Subfield.subset_closure (Or.inl ⟨z,rfl⟩)

theorem global_mem (z : K) : τ (algebraMap K _ z) ∈ ground κ τ :=
  Subfield.subset_closure (Or.inr ⟨z,rfl⟩)

def completeScalars : Algebra (ground κ τ) D.C :=
  (D.i.comp (ground κ τ).subtype).toAlgebra

attribute [local instance] completeScalars

def coordinate : E →ₐ[ground κ τ] D.C where
  toRingHom := D.i
  commutes' _ := rfl

theorem fixes (α : D.C ≃+* D.C) (ha : ∀ z, α (D.i (κ z)) = D.i (κ z))
    (hg : ∀ z : K, α (D.i (τ (algebraMap K _ z))) = D.i (τ (algebraMap K _ z))) :
    ∀ z, α (algebraMap (ground κ τ) D.C z) = algebraMap (ground κ τ) D.C z := by
  have h : ground κ τ ≤ RingHom.eqLocusField (α.toRingHom.comp D.i) D.i := by
    apply Subfield.closure_le.mpr
    rintro _ (⟨z,rfl⟩|⟨z,rfl⟩)
    · exact ha z
    · exact hg z
  exact fun z ↦ h z.prop

theorem automorphism (f : E ≃ₐ[ground κ τ] E) :
    ∃ α : D.C ≃ₐ[ground κ τ] D.C, Continuous α ∧
      ∀ x, α (D.i (f x)) = D.i x := by
  have hf (x : ℤ_[p]) : f.toRingEquiv (κ x) = κ x := f.commutes ⟨κ x,scalar_mem τ x⟩
  obtain ⟨a,ha,_,he⟩ := TateFixed.comparison D D f.toRingEquiv hf
  have hx (z) : a (algebraMap (ground κ τ) D.C z) = algebraMap (ground κ τ) D.C z := by
    change a (D.i (algebraMap (ground κ τ) E z)) = D.i (algebraMap (ground κ τ) E z)
    have e := he (algebraMap (ground κ τ) E z)
    rw [show f.toRingEquiv (algebraMap (ground κ τ) E z) = _ from f.commutes z] at e
    exact e
  exact ⟨{ a with commutes' := hx },ha,he⟩
end BUFM.PositiveBG.SinglePlace.Hodge.TensorLabel

end
end


-- Positive.AWeightAtAnEmbeddingAsANonzeroInvariantTensor
section



/-! # One nonzero invariant at a specified label and weight -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TensorLabel
open Matrix Module Primes Reduction
open BUFM.Periods.Weil.RationalDescent.HodgeProjection
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 450000


variable {K E Ω ι : Type u} [Field K] [NumberField K] [Field E] [CharZero E] [IsAlgClosed E]
    [Field Ω] [Fintype ι] [LinearOrder ι] {p : ℕ} [Fact p.Prime]
    {κ : ℤ_[p] →+* E} {r : GK K →* GL ι E} {b : ι → ℤ}
    (D : CompletionData κ) (τ : AlgebraicClosure K →+* E)


attribute [local instance] completeScalars

omit [NumberField K]

/-- A nonzero invariant at weight m, with the twist moved to the right.
The second factor of the tensor product is the coefficient space. -/
def present (r : GK K →* GL ι E) (m : ℤ) : Prop :=
  ∃ x : D.C ⊗[ground κ τ] (ι → E), x ≠ 0 ∧
    ∀ α : D.C ≃ₐ[ground κ τ] D.C, Continuous α →
      ∀ g : GK K, (∀ z, α (D.i (τ z)) = D.i (τ (actOn g z))) →
        onTensor α (r g).val x = D.i (κ (((epsilon K p g)^(-m)).val)) • x

include D in
omit [CharZero E] [IsAlgClosed E] in
theorem algebraic : Algebra.IsAlgebraic (ground κ τ) E := by
  let i := κ.codRestrict (ground κ τ) (scalar_mem τ)
  letI := i.toAlgebra
  letI := κ.toAlgebra
  haveI : IsScalarTower ℤ_[p] (ground κ τ) E := IsScalarTower.of_algebraMap_eq' rfl
  have hi : Function.Injective (algebraMap ℤ_[p] (ground κ τ)) :=
    fun _ _ h ↦ D.scalar_injective (congrArg Subtype.val h)
  exact ⟨fun x ↦ (D.algebraic.isAlgebraic x).extendScalars hi⟩

theorem nonzero_projection {m : ℤ} (x : D.C ⊗[ground κ τ] (ι → E)) (hx : x ≠ 0)
    (ha : ∀ α : D.C ≃ₐ[ground κ τ] D.C, Continuous α →
      ∀ g : GK K, (∀ z, α (D.i (τ z)) = D.i (τ (actOn g z))) →
        onTensor α (r g).val x = D.i (κ (((epsilon K p g)^(-m)).val)) • x) :
    project (coordinate D τ) x ≠ 0 := by
  haveI := algebraic D τ
  intro he
  apply hx
  apply detect (coordinate D τ)
  intro f
  obtain ⟨α,hα,hf⟩ := automorphism D τ f
  obtain ⟨g,hg⟩ := D.restrict τ α.toRingEquiv (fun z ↦
    α.commutes ⟨_,global_mem (κ:=κ) τ z⟩)
  have hu := congrArg (project (coordinate D τ)) (ha α hα g hg)
  rw [map_smul,he,smul_zero,project_action (coordinate D τ) ((coordinate D τ).comp f.toAlgHom) α hf] at hu
  have hm : IsUnit ((coordinate D τ).toRingHom.mapMatrix (r g).val) :=
    (r g).isUnit.map _
  have eh := mulVec_injective_of_isUnit hm (hu.trans (mulVec_zero _).symm)
  exact funext fun i ↦ α.injective ((congrFun eh i).trans (map_zero α).symm)
end BUFM.PositiveBG.SinglePlace.Hodge.TensorLabel

end
end


-- Positive.OneNonzeroPeriodVectorForEveryLabelledWeight
section


/-! # The period equation of a single vector at a labelled weight -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TensorLabel
open Matrix Module Primes Reduction
open BUFM.Periods.Weil.RationalDescent.HodgeProjection
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 450000


variable {K E Ω ι : Type u} [Field K] [NumberField K] [Field E] [CharZero E] [IsAlgClosed E]
    [Field Ω] [Fintype ι] [LinearOrder ι] {p : ℕ} [Fact p.Prime]
    {κ : ℤ_[p] →+* E} {r : GK K →* GL ι E} {b : ι → ℤ}
    (D : CompletionData κ) (τ : AlgebraicClosure K →+* E)


variable {m : ℤ}

def weightScalar (g : GK K) (m : ℤ) : D.C :=
  D.i (κ (((epsilon K p g)^(-m)).val))

def line (r : GK K →* GL ι E) (m : ℤ) (S : Finset E) (v : ι → D.C) : Prop :=
  ∀ (α : D.C ≃+* D.C), Continuous α → (∀ z, α (D.i (κ z)) = D.i (κ z)) →
    (∀ z ∈ S, α (D.i z) = D.i z) →
    ∀ g : GK K, (∀ z, α (D.i (τ z)) = D.i (τ (actOn g z))) →
      D.i.mapMatrix (r g).val *ᵥ (α ∘ v) = weightScalar D g m • v

attribute [local instance] completeScalars

omit [NumberField K] [CharZero E] [IsAlgClosed E] [LinearOrder ι] in
theorem finite_projection (x : D.C ⊗[ground κ τ] (ι → E)) :
    ∃ S : Finset E, ∀ a b : E →ₐ[ground κ τ] D.C, (∀ z ∈ S, a z = b z) →
      project a x = project b x := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨∅,fun _ _ _ ↦ by rw [map_zero,map_zero]⟩
  | tmul c y =>
    refine ⟨Finset.univ.image y,fun a b h ↦ ?_⟩
    funext j
    rw [project_pure,project_pure,h _ (Finset.mem_image_of_mem y (Finset.mem_univ j))]
  | add x y hx hy =>
    obtain ⟨S,hs⟩ := hx
    obtain ⟨T,ht⟩ := hy
    refine ⟨S ∪ T,fun a b h ↦ ?_⟩
    rw [map_add,map_add,hs a b (fun z hz ↦ h z (Finset.mem_union_left _ hz)),
      ht a b (fun z hz ↦ h z (Finset.mem_union_right _ hz))]

omit [NumberField K] in
theorem vector (h : present D τ r m) : ∃ (S : Finset E) (v : ι → D.C), v ≠ 0 ∧ line D τ r m S v := by
  obtain ⟨x,hx,he⟩ := h
  obtain ⟨S,hs⟩ := finite_projection D τ x
  refine ⟨S,_,nonzero_projection D τ x hx he,?_⟩
  intro α hα ha hj g hg
  have hb (z : K) : α (D.i (τ (algebraMap K _ z))) = D.i (τ (algebraMap K _ z)) :=
    (hg _).trans (congrArg (fun y ↦ D.i (τ y)) (g.commutes z))
  let u : D.C ≃ₐ[ground κ τ] D.C := { α with commutes' := fixes D τ α ha hb }
  have hu := congrArg (project (coordinate D τ)) (he u hα g hg)
  let a := coordinate D τ
  let b := u.symm.toAlgHom.comp a
  have hb' : project b x = project a x := by
    apply hs
    intro z hz
    exact u.injective ((u.apply_symm_apply (a z)).trans (hj z hz).symm)
  rw [map_smul,project_action a b u (fun z ↦ u.apply_symm_apply (a z)),hb'] at hu
  exact hu
end BUFM.PositiveBG.SinglePlace.Hodge.TensorLabel

end
end


-- Positive.ProportionalityOfCoefficientsInAMinimalDependence
section


/-! # Ratios of coefficients in a minimal relation are determined -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TensorLabel
open Matrix Module Primes Reduction
open BUFM.Periods.Weil.RationalDescent.HodgeProjection
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 450000

variable {k E C ι : Type u} [Field k] [Field E] [Field C]
  [Algebra k E] [Algebra k C] [Fintype ι] [DecidableEq ι] {n : ℕ}
  {L M : IntermediateField k E}


omit [DecidableEq ι] in
theorem minimal {Y : Type v} [AddCommGroup Y] [Module C Y] (v : ι → Y)
    (hv : ∀ i, v i ≠ 0) (hn : ¬ LinearIndependent C v) :
    ∃ (c : ι → C) (i j : ι), c i ≠ 0 ∧ c j ≠ 0 ∧ i ≠ j ∧ ∑ l, c l • v l = 0 ∧
      ∀ d : ι → C, (∀ l, c l = 0 → d l = 0) → ∑ l, d l • v l = 0 →
        d i * c j = c i * d j := by
  let P := fun n : ℕ ↦ ∃ (c : ι → C) (j : ι), c j ≠ 0 ∧ ∑ l, c l • v l = 0 ∧
    (Finset.univ.filter fun l ↦ c l ≠ 0).card = n
  have hp : ∃ n, P n := by
    rw [Fintype.linearIndependent_iff] at hn
    push_neg at hn
    obtain ⟨c,hc,j,hj⟩ := hn
    exact ⟨_,c,j,hj,hc,rfl⟩
  obtain ⟨c,j,hj,hc,he⟩ := Nat.find_spec hp
  obtain ⟨i,hi,hnj⟩ : ∃ i, c i ≠ 0 ∧ i ≠ j := by
    by_contra! h
    rw [Fintype.sum_eq_single j (fun l hl ↦ by
      rw [show c l = 0 by by_contra hu; exact hl (h l hu),zero_smul])] at hc
    exact (smul_ne_zero hj (hv j)) hc
  refine ⟨c,i,j,hi,hj,hnj,hc,fun d hd hz ↦ ?_⟩
  by_contra heq
  let u (l : ι) := c j * d l - d j * c l
  have hu : u i ≠ 0 := sub_ne_zero.mpr (by rwa [mul_comm (c j),mul_comm (d j)])
  have hs : ∑ l, u l • v l = 0 := by
    simp only [u,sub_smul,MulAction.mul_smul,Finset.sum_sub_distrib,← Finset.smul_sum,hz,hc,
      smul_zero,sub_zero]
  have ht : (Finset.univ.filter fun l ↦ u l ≠ 0) ⊂ (Finset.univ.filter fun l ↦ c l ≠ 0) := by
    refine ⟨fun l hl ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun h ↦ ?_⟩,?_⟩
    · exact (Finset.mem_filter.mp hl).2 (by simp [u,h,hd l h])
    intro h
    exact (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩))).2
      (by simp [u,mul_comm])
  exact Nat.find_min hp ((Finset.card_lt_card ht).trans_eq he) ⟨u,i,hu,hs,rfl⟩
end BUFM.PositiveBG.SinglePlace.Hodge.TensorLabel

end
end


-- Positive.HowTheCoefficientRatioTransformsInALabelledRelation
section


/-! # The transformation law of the coefficient ratio -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TensorLabel
open Matrix Module Primes Reduction
open BUFM.Periods.Weil.RationalDescent.HodgeProjection
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 450000


variable {K E Ω ι : Type u} [Field K] [NumberField K] [Field E] [CharZero E] [IsAlgClosed E]
    [Field Ω] [Fintype ι] [LinearOrder ι] {p : ℕ} [Fact p.Prime]
    {κ : ℤ_[p] →+* E} {r : GK K →* GL ι E} {b : ι → ℤ}
    (D : CompletionData κ) (τ : AlgebraicClosure K →+* E)


omit [NumberField K] [CharZero E] [IsAlgClosed E]

theorem transform {v : ι → ι → D.C} {c : ι → D.C} (α : D.C ≃+* D.C)
    (g : GK K) (hc : ∑ l, c l • v l = 0)
    (hv : ∀ l, D.i.mapMatrix (r g).val *ᵥ (α ∘ v l) = weightScalar D g (b l) • v l) :
    ∑ l, (α (c l) * weightScalar D g (b l)) • v l = 0 := by
  have hh : ∑ l, α (c l) • (α ∘ v l) = 0 := by
    funext i
    have hi := congrArg α (congrFun hc i)
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_sum,map_mul,Pi.zero_apply,
      map_zero] at hi
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,Pi.zero_apply]
      using hi
  have ht := congrArg (toLin' (D.i.mapMatrix (r g).val)) hh
  simpa only [map_sum,map_zero,map_smul,Matrix.toLin'_apply,hv,smul_smul] using ht

theorem ratio (α : D.C ≃+* D.C) (g : GK K) {a b : ℤ} {c d : D.C} (hd : d ≠ 0)
    (he : α c * weightScalar D g a * d = c * (α d * weightScalar D g b)) :
    α (c / d) = D.i (κ (((epsilon K p g)^(a-b)).val)) * (c / d) := by
  let u : ℤ_[p]ˣ := epsilon K p g
  let f := Units.map (D.i.comp κ).toMonoidHom
  let w := f u
  have eq (i : ℤ) : D.i (κ ((epsilon K p g ^ i).val)) = (w^i).val := by
    rw [show w = f u from rfl,← map_zpow f]
    rfl
  rw [weightScalar,weightScalar,eq,eq] at he
  rw [map_div₀,eq,mul_div_assoc',div_eq_div_iff
    ((map_ne_zero α).mpr hd) hd]
  apply (w^(-a)).isUnit.mul_right_cancel
  have h : (w^(a-b)).val * (w^(-a)).val = (w^(-b)).val := by
    rw [← Units.val_mul,← zpow_add,show a - b + -a = -b by omega]
  rw [mul_right_comm (α c) d,he,← h]
  ac_rfl

end BUFM.PositiveBG.SinglePlace.Hodge.TensorLabel

end
end


-- Positive.LinearIndependenceOfThePeriodVectorsAtDistinctWeights
section


/-! # The nonzero period vectors at distinct weights are independent -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TensorLabel
open Matrix Module Primes Reduction
open BUFM.Periods.Weil.RationalDescent.HodgeProjection
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 450000


variable {K E Ω ι : Type u} [Field K] [NumberField K] [Field E] [CharZero E] [IsAlgClosed E]
    [Field Ω] [Fintype ι] [LinearOrder ι] {p : ℕ} [Fact p.Prime]
    {κ : ℤ_[p] →+* E} {r : GK K →* GL ι E} {b : ι → ℤ}
    (D : CompletionData κ) (τ : AlgebraicClosure K →+* E)


omit [CharZero E] [IsAlgClosed E] in
theorem independent (hD : D.NoPeriods) (hb : Function.Injective b)
    (v : ι → ι → D.C) (S : ι → Finset E) (hv : ∀ i, v i ≠ 0)
    (hs : ∀ i, line D τ r (b i) (S i) (v i)) :
    LinearIndependent D.C v := by
  by_contra hn
  obtain ⟨c,i,j,hi,hj,hne,hc,hmin⟩ := minimal v hv hn
  apply hne
  apply hb
  apply sub_eq_zero.mp
  apply D.local_vanishing τ hD (Finset.univ.biUnion S) _ _ (div_ne_zero hi hj)
  intro α hα hκ hS g hg
  apply ratio D α g hj
  let d := fun l ↦ α (c l) * weightScalar D g (b l)
  apply hmin d (fun l hl ↦ by simp only [d,hl,map_zero,zero_mul])
  apply transform D α g hc (r:=r)
  exact fun l ↦ hs l α hα hκ (fun z hz ↦ hS _ (Finset.mem_biUnion.mpr
    ⟨l,Finset.mem_univ _,hz⟩)) g hg

omit [IsAlgClosed E] [CharZero E] [NumberField K] in
theorem matrix_equation (v : ι → ι → D.C) (S : ι → Finset E)
    (hs : ∀ i, line D τ r (b i) (S i) (v i))
    (α : D.C ≃+* D.C) (hα : Continuous α) (hκ : ∀ z, α (D.i (κ z)) = D.i (κ z))
    (hS : ∀ z ∈ Finset.univ.biUnion S, α (D.i z) = D.i z)
    (g : GK K) (hg : ∀ z, α (D.i (τ z)) = D.i (τ (actOn g z))) :
    D.i.mapMatrix (r g).val * α.toRingHom.mapMatrix (Matrix.of fun i j ↦ v j i) =
      (Matrix.of fun i j ↦ v j i) * diagonal (fun j ↦ weightScalar D g (b j)) := by
  ext i j
  rw [Matrix.mul_diagonal,Matrix.of_apply,mul_comm (v j i)]
  exact congrFun (hs j α hα hκ (fun z hz ↦ hS _ (Finset.mem_biUnion.mpr
    ⟨j,Finset.mem_univ _,hz⟩)) g hg) i
end BUFM.PositiveBG.SinglePlace.Hodge.TensorLabel

end
end


-- Positive.AnInvertibleLabelledBasisFromNonzeroInvariants
section


/-! # Constructing the entire labelled basis from separate nonzero invariants -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TensorLabel
open Matrix Module Primes Reduction
open BUFM.Periods.Weil.RationalDescent.HodgeProjection
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 450000


variable {K E Ω ι : Type u} [Field K] [NumberField K] [Field E] [CharZero E] [IsAlgClosed E]
    [Field Ω] [CharZero Ω] [Fintype ι] [LinearOrder ι] {p : ℕ} [Fact p.Prime]
    {κ : ℤ_[p] →+* E} {r : GK K →* GL ι E} {b : ι → ℤ}
    (D : CompletionData κ) (τ : AlgebraicClosure K →+* E)


def fixed (r : GK K →* GL ι E) :=
  ∃ S : Finset E, ∀ α : D.C ≃+* D.C,
    (∀ z, α (D.i (κ z)) = D.i (κ z)) → (∀ z ∈ S, α (D.i z) = D.i z) →
      ∀ g i j, α (D.i ((r g).val i j)) = D.i ((r g).val i j)

theorem basis (hD : D.NoPeriods) (hb : Function.Injective b) (hf : fixed D r)
    (hp : ∀ i, present D τ r (b i)) : D.BasisAt r τ b := by
  choose S v hv hs using fun i ↦ vector D τ (hp i)
  obtain ⟨T,hT⟩ := hf
  let V := Matrix.of fun i j ↦ v j i
  have hu : IsUnit V := Matrix.linearIndependent_cols_iff_isUnit.mp
    (independent D τ hD hb v S hv hs)
  refine ⟨T ∪ Finset.univ.biUnion S,hu.unit,?_⟩
  intro α ha hκ h
  exact ⟨hT α hκ (fun _ hx ↦ h _ (Finset.mem_union_left _ hx)),
    matrix_equation D τ v S hs α ha hκ (fun _ hx ↦ h _ (Finset.mem_union_right _ hx))⟩

def weights (κ : ℤ_[p] →+* E) (j : E →+* Ω) (r : GK K →* GL ι E)
    (a : (K →ₐ[ℚ] Ω) → ι → ℤ) : Prop :=
  ∃ D : CompletionData κ, ∀ (τ : AlgebraicClosure K →+* E) (i : ι),
    present D τ r (a (label j τ) i)

theorem recover {j : E →+* Ω} {a : (K →ₐ[ℚ] Ω) → ι → ℤ} (ht : TateVanishing.{u})
    (hj : Function.Bijective j) (ha : ∀ φ, Function.Injective (a φ))
    (hf : ∀ D : CompletionData κ, fixed D r) (h : weights κ j r a) :
    Hodge.graded κ j r a := by
  obtain ⟨B,hB⟩ := h
  exact ⟨hj,B,fun φ ↦ basis B φ (ht B) (ha _) (hf B) (hB φ)⟩
end BUFM.PositiveBG.SinglePlace.Hodge.TensorLabel

end
end


-- Positive.FixingAllTheGlobalCoefficientsOverOneFiniteExtension
section




/-! # A finite set fixing all entries of a representation -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TensorLabel
open Matrix Module Primes Reduction
open BUFM.Periods.Weil.RationalDescent.HodgeProjection
open scoped Classical TensorProduct
universe u v w
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 450000


variable {K E Ω ι : Type u} [Field K] [NumberField K] [Field E] [CharZero E] [IsAlgClosed E]
    [Field Ω] [Fintype ι] [LinearOrder ι] {p : ℕ} [Fact p.Prime]
    {κ : ℤ_[p] →+* E} {r : GK K →* GL ι E} {b : ι → ℤ}
    (D : CompletionData κ) (τ : AlgebraicClosure K →+* E)


omit [CharZero E] [IsAlgClosed E] [NumberField K] in
theorem fix_basis [Algebra ℚ_[p] E]
    (hs : ∀ z, algebraMap ℚ_[p] E (algebraMap ℤ_[p] ℚ_[p] z) = κ z)
    (M : IntermediateField ℚ_[p] E) [FiniteDimensional ℚ_[p] M]
    (hr : ∀ g i j, (r g).val i j ∈ M) : fixed D r := by
  let b := Module.finBasis ℚ_[p] M
  let S := fun j ↦ (b j).val
  refine ⟨Finset.univ.image S,?_⟩
  intro α hκ hS g i j
  let u := D.i.comp (algebraMap ℚ_[p] E)
  have hu : α.toRingHom.comp u = u := by
    refine IsFractionRing.ringHom_ext (fun z : ℤ_[p] ↦ ?_)
    change α (D.i (algebraMap ℚ_[p] E (algebraMap ℤ_[p] ℚ_[p] z))) =
      D.i (algebraMap ℚ_[p] E (algebraMap ℤ_[p] ℚ_[p] z))
    rw [hs,hκ]
  letI := u.toAlgebra
  let f : M →ₐ[ℚ_[p]] D.C :=
    { D.i.comp M.val.toRingHom with commutes' := fun _ ↦ rfl }
  let h : M →ₐ[ℚ_[p]] D.C :=
    { α.toRingHom.comp f.toRingHom with commutes' := fun z ↦ DFunLike.congr_fun hu z }
  have he : h.toLinearMap = f.toLinearMap := b.ext fun l ↦
    hS _ (Finset.mem_image_of_mem S (Finset.mem_univ l))
  exact DFunLike.congr_fun he ⟨_,hr g i j⟩
end BUFM.PositiveBG.SinglePlace.Hodge.TensorLabel

end
end
