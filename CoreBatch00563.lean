import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Data.Matrix.Block
import CoreBatch00561
import CoreBatch00424
import CoreBatch00259
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Push
import Mathlib.LinearAlgebra.Dual.Lemmas
import BUFM.LocalHecke
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Noetherian.Basic
import CoreBatch00299


-- Extended755.E326
section



/-! # The polynomial of an operator via an equivariant fibre decomposition -/
noncomputable section
namespace BUFM.PositiveBG.SplitAssembly
open Matrix Module
open scoped Classical
universe u v w
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 640000
variable {k : Type*} [Field k] {ι : Type u} {A : Type v} {B : Type w}
    [Fintype ι] [Fintype A] [Fintype B] [DecidableEq A]

theorem charpolynomial [DecidableEq ι] (M : Matrix ι ι k) :
    (Matrix.toLin' M).charpoly = M.charpoly := by
  simpa only [LinearMap.toMatrix_eq_toMatrix',LinearMap.toMatrix'_toLin'] using
    ((Matrix.toLin' M).charpoly_toMatrix (Pi.basisFun k ι)).symm

theorem coordinate (M : A → Matrix B B k) (x : (Σ _ : A, B) → k) (a : A) (i : B) :
    (Matrix.blockDiagonal' M *ᵥ x) ⟨a,i⟩ =
      (M a *ᵥ fun j ↦ x ⟨a,j⟩) i := by
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_sigma]
  rw [Fintype.sum_eq_single a]
  · simp only [Matrix.blockDiagonal'_apply_eq]
  · intro j hj
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hj),zero_mul]

theorem along_blocks [DecidableEq ι] [DecidableEq B]
    (M : Matrix ι ι k) (N : A → Matrix B B k)
    (e : (ι → k) ≃ₗ[k] ((Σ _ : A, B) → k))
    (h : ∀ x a i, e (M *ᵥ x) ⟨a,i⟩ = (N a *ᵥ fun j ↦ e x ⟨a,j⟩) i) :
    M.charpoly = (Matrix.blockDiagonal' N).charpoly := by
  rw [← charpolynomial,← charpolynomial,← e.charpoly_conj]
  congr 1
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [LinearEquiv.conj_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,
    Matrix.toLin'_apply,Matrix.toLin'_apply]
  funext ⟨a,i⟩
  rw [coordinate,h]
end BUFM.PositiveBG.SplitAssembly

end

noncomputable section
namespace BUFM.PositiveBG.SplitAssembly
open Matrix Module
open scoped Classical
universe u v w
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 640000
variable {k : Type*} [Field k] {ι : Type u} {A : Type v} {B : Type w}
    [Fintype ι] [Fintype A] [Fintype B] [DecidableEq A]

variable {C : Type*}

omit [Fintype ι] [Fintype A] [Fintype B] [DecidableEq A] in
def assemble (f : A ≃ C) :
    (C → B → k) ≃ₗ[k] ((Σ _ : A, B) → k) where
  toFun x a := x (f a.1) a.2
  invFun y c b := y ⟨f.symm c,b⟩
  left_inv x := by funext c b; simp
  right_inv y := by funext ⟨a,b⟩; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem charpoly_fibre [DecidableEq ι] [DecidableEq B]
    (M : Matrix ι ι k) (N : C → Matrix B B k)
    (f : A ≃ C) (e : (ι → k) ≃ₗ[k] (C → B → k))
    (h : ∀ x c, e (M *ᵥ x) c = N c *ᵥ e x c) :
    M.charpoly = (Matrix.blockDiagonal' (fun a ↦ N (f a))).charpoly := by
  exact along_blocks _ _ (e.trans (assemble f)) (fun x a i ↦ congrFun (h x (f a)) i)
end BUFM.PositiveBG.SplitAssembly

end
end


-- Extended755.E379
section




/-! # The complete flag quotient and the half modulus of normalized induction -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Control.Panel
open Matrix Module Jacquet Jacquet.Series Jacquet.Rect Control.Steinberg Iwahori Iwahori.Alcove
universe u
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 480000
namespace OppositeFlags
variable {P : Place.{u}} {ι : Type u} [Fintype ι] [LinearOrder ι]

theorem flag_factor (F : Type u) [Field F] (P : Place.{u})
    [TopologicalSpace (GL ι P.F)] [IsTopologicalGroup (GL ι P.F)]
    (T : Set (GL ι P.F)) :
    Frame.SubquotientOf (twisted (lower ι P.F) T (1 : GL ι P.F →* F))
      (action (1 : P.standardB ι →* F)) := by
  obtain ⟨w,h,k⟩ := opposite P ι
  let a := changeBorel F h
  let b := (forget (lower ι P.F) T F).mkQ
  let U : Submodule F (flags (P.standardB ι) F) := ⊤
  refine ⟨U,fun _ _ _ ↦ Submodule.mem_top,(b.comp a).comp U.subtype,?_,?_⟩
  · intro x
    obtain ⟨t,rfl⟩ := (forget (lower ι P.F) T F).mkQ_surjective x
    obtain ⟨u,rfl⟩ := changeBorel_onto F h k t
    exact ⟨⟨u,Submodule.mem_top⟩,rfl⟩
  intro g v
  change b (a (action (1 : P.standardB ι →* F) g v.val)) =
    b (Rect.shift (lower ι P.F) (1 : GL ι P.F →* F) g (a v.val))
  rw [show a (action (1 : P.standardB ι →* F) g v.val) =
    action (1 : lower ι P.F →* F) g (a v.val) from changeBorel_acts h g v.val]
  simp only [Rect.shift,MonoidHom.coe_mk,OneHom.coe_mk,MonoidHom.one_apply,one_smul]

end OppositeFlags
end BUFM.Control.Panel
end

set_option autoImplicit false
noncomputable section
namespace BUFM.Control.Panel
open Matrix Module Jacquet Jacquet.Series Jacquet.Rect Control.Steinberg Iwahori Iwahori.Alcove
universe u
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 480000
namespace OppositeFlags
variable {P : Place.{u}} {ι : Type u} [Fintype ι] [LinearOrder ι]

def cancelAxis {F : Type u} [Field F] {n : ℕ} {w : F}
    (D : Frame P ι n) (d : P.Valuation) (hw : w ≠ 0) (i : ι) : P.Fˣ →* F where
  toFun x := w ^ (Torus.exponent (D.e i) * d.order x)
  map_one' := by rw [d.toDiscrete.one,mul_zero,zpow_zero]
  map_mul' x y := by rw [d.mul,mul_add,zpow_add₀ hw]

theorem remove_delta {F : Type u} [Field F] {n : ℕ} {w : F}
    (D : Frame P ι n) (d : P.Valuation) (hw : w ≠ 0) :
    D.borelCharacter d hw (cancelAxis D d hw) = 1 := by
  ext g
  change (∏ i, D.modAxis d hw i (P.diagonalMap ι g i)) *
    (∏ i, cancelAxis D d hw i (P.diagonalMap ι g i)) = 1
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  simp only [Frame.modAxis,cancelAxis,MonoidHom.coe_mk,OneHom.coe_mk,
    ← zpow_add₀ hw,neg_mul,neg_add_cancel,zpow_zero]

end OppositeFlags
end BUFM.Control.Panel
end

end


-- Extended755.E367
section









/-! # Cancelling one coordinate in a translated relation -/
noncomputable section
namespace BUFM.PositiveBG.ScalarDescent
open Module
open scoped Classical TensorProduct
universe u v w z r
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 330000
variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]
    {E : Type w} [Field E] [Algebra k E] {Y : Type z} [Field Y] [Algebra k Y]
    {Γ : Type r} (f : R →ₐ[k] Y) (g : E →ₐ[k] Y)
    (σ : Γ → Y →+* Y) (τ : Γ → R →+* R)
    {I : Type*}

/-- An invariant quotient in the image of the coefficient ring is a base scalar. -/
def fixedRatios : Prop :=
  ∀ a b, f b ≠ 0 → (∀ γ, σ γ (f a / f b) = f a / f b) →
    ∃ c : k, f a / f b = algebraMap k Y c

def cross (u : R →+* R) (a : I → R) (i j : I) := u (a j) * a i - a j * u (a i)

theorem cancel_index (hf : ∀ γ z, σ γ (f z) = f (τ γ z))
    (hg : ∀ γ y, σ γ (g y) = g y)
    {s : Finset I} {a : I → R} {x : I → E} (h : ∑ j ∈ s, f (a j) * g (x j) = 0)
    {i : I} (hi : i ∈ s) (γ : Γ) :
    ∑ j ∈ s.erase i, f (cross (τ γ) a i j) * g (x j) = 0 := by
  have hσ := congrArg (σ γ) h
  simp only [map_sum,map_mul,hf,hg,map_zero] at hσ
  have d : ∑ j ∈ s, f (cross (τ γ) a i j) * g (x j) = 0 := by
    simp only [cross,map_sub,map_mul,sub_mul,Finset.sum_sub_distrib]
    simp only [mul_right_comm _ (f (a i)) (g _),mul_right_comm _ (f (τ γ (a i))) (g _),
      ← Finset.sum_mul,h,hσ,zero_mul,sub_zero]
  rw [← Finset.add_sum_erase _ _ hi] at d
  simpa only [cross,mul_comm (τ γ (a i)) (a i),sub_self,map_zero,zero_mul,zero_add] using d
end BUFM.PositiveBG.ScalarDescent
end

noncomputable section
namespace BUFM.PositiveBG.ScalarDescent
open Module
open scoped Classical TensorProduct
universe u v w z r
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 330000
variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]
    {E : Type w} [Field E] [Algebra k E] {Y : Type z} [Field Y] [Algebra k Y]
    {Γ : Type r} (f : R →ₐ[k] Y) (g : E →ₐ[k] Y)
    (σ : Γ → Y →+* Y) (τ : Γ → R →+* R)
    {I : Type*}

theorem scalar_relation {x : I → E} (hx : LinearIndependent k x)
    {s : Finset I} {a : I → R} (h : ∑ j ∈ s, f (a j) * g (x j) = 0)
    {i : I} (hi : i ∈ s) (hne : f (a i) ≠ 0)
    (hc : ∀ j ∈ s, ∃ c : k, f (a j) / f (a i) = algebraMap k Y c) :
    False := by
  have hu (j : I) : ∃ c : k, j ∈ s → f (a j) / f (a i) = algebraMap k Y c := by
    by_cases hjs : j ∈ s
    · obtain ⟨c,e⟩ := hc j hjs
      exact ⟨c,fun _ ↦ e⟩
    · exact ⟨0,fun e ↦ (hjs e).elim⟩
  choose c he using hu
  have hz : ∑ j ∈ s, c j • x j = 0 := by
    apply g.injective
    rw [map_zero,map_sum,← zero_div (f (a i)),← h,div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    change g (c j • x j) = _
    rw [Algebra.smul_def,map_mul,AlgHom.commutes,← he j hj,div_mul_eq_mul_div,div_eq_mul_inv]
  have ho := he i hi
  rw [div_self hne,linearIndependent_iff'.mp hx s c hz i hi,map_zero] at ho
  exact one_ne_zero ho
end BUFM.PositiveBG.ScalarDescent
end
end


-- Extended755.E368
section


/-! # Injectivity of a tensor map from its fixed ratios -/
noncomputable section
namespace BUFM.PositiveBG.ScalarDescent
open Module
open scoped Classical TensorProduct
universe u v w z r
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 330000
variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]
    {E : Type w} [Field E] [Algebra k E] {Y : Type z} [Field Y] [Algebra k Y]
    {Γ : Type r} (f : R →ₐ[k] Y) (g : E →ₐ[k] Y)
    (σ : Γ → Y →+* Y) (τ : Γ → R →+* R)
    {I : Type*}

/-- Independence ascends to the stable ring by cancelling a coordinate
in every translate and then using the fixed quotient condition. -/
theorem independent (hf : ∀ γ z, σ γ (f z) = f (τ γ z))
    (hg : ∀ γ y, σ γ (g y) = g y)
    (hin : Function.Injective f) (hfix : fixedRatios f σ)
    {x : I → E} (hx : LinearIndependent k x) (s : Finset I) (a : I → R)
    (h : ∑ j ∈ s, f (a j) * g (x j) = 0) : ∀ i ∈ s, a i = 0 := by
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    intro i hi
    by_contra ha
    have hne : f (a i) ≠ 0 := fun e ↦ ha (hin (e.trans (map_zero f).symm))
    apply scalar_relation f g hx h hi hne
    intro j hj
    apply hfix _ _ hne
    intro γ
    have hσ : σ γ (f (a i)) ≠ 0 := (map_ne_zero (σ γ)).mpr hne
    rw [map_div₀,div_eq_div_iff hσ hne]
    by_cases hij : j = i
    · subst j
      exact mul_comm _ _
    have e := ih _ (Finset.erase_ssubset hi) _ (cancel_index f g σ τ hf hg h hi γ)
      j (Finset.mem_erase.mpr ⟨hij,hj⟩)
    have eh := congrArg f (sub_eq_zero.mp e)
    rw [hf,hf]
    simpa only [map_mul] using eh
end BUFM.PositiveBG.ScalarDescent
end

noncomputable section
namespace BUFM.PositiveBG.ScalarDescent
open Module
open scoped Classical TensorProduct
universe u v w z r
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 330000
variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]
    {E : Type w} [Field E] [Algebra k E] {Y : Type z} [Field Y] [Algebra k Y]
    {Γ : Type r} (f : R →ₐ[k] Y) (g : E →ₐ[k] Y)
    (σ : Γ → Y →+* Y) (τ : Γ → R →+* R)
    {I : Type*}

theorem expansion (b : Basis I k E) (x : R ⊗[k] E) :
    ∃ (s : Finset I) (a : I → R), x = ∑ i ∈ s, a i ⊗ₜ[k] b i := by
  let c := b.baseChange R
  refine ⟨(c.repr x).support,c.repr x,(c.linearCombination_repr x).symm.trans ?_⟩
  rw [Finsupp.linearCombination_apply,Finsupp.sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show c i = 1 ⊗ₜ[k] b i from b.baseChange_apply R i,
    TensorProduct.smul_tmul',smul_eq_mul,mul_one]

theorem tensor_injective (hf : ∀ γ z, σ γ (f z) = f (τ γ z))
    (hg : ∀ γ y, σ γ (g y) = g y)
    (hin : Function.Injective f) (hfix : fixedRatios f σ) :
    Function.Injective (Algebra.TensorProduct.lift f g fun _ _ ↦ Commute.all _ _) := by
  let b := Basis.ofVectorSpace k E
  apply (injective_iff_map_eq_zero _).mpr
  intro x h
  obtain ⟨s,a,rfl⟩ := expansion b x
  rw [map_sum] at h
  have hx : ∑ j ∈ s, f (a j) * g (b j) = 0 := by
    simpa only [Algebra.TensorProduct.lift_tmul] using h
  have e := independent f g σ τ hf hg hin hfix b.linearIndependent s a hx
  exact Finset.sum_eq_zero fun i hi ↦ by rw [e i hi,TensorProduct.zero_tmul]
end BUFM.PositiveBG.ScalarDescent
end
end


-- Extended755.E372
section



/-! # A linear form extracting the scalar from two simple tensors -/
noncomputable section
namespace BUFM.PositiveBG.ScalarDescent
open Module
open scoped Classical TensorProduct
universe u v w z r
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 330000
variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]
    {E : Type w} [Field E] [Algebra k E] {Y : Type z} [Field Y] [Algebra k Y]
    {Γ : Type r} (f : R →ₐ[k] Y) (g : E →ₐ[k] Y)
    (σ : Γ → Y →+* Y) (τ : Γ → R →+* R)
    {I : Type*}

theorem scalar_of_tensor
    (h : Function.Injective (Algebra.TensorProduct.lift f g fun _ _ ↦ Commute.all _ _))
    {x : E} {a b : R} (hb : f b ≠ 0) (e : g x * f b = f a) :
    ∃ y : k, algebraMap k E y = x := by
  have hn : b ≠ 0 := fun eq ↦ hb (by rw [eq,map_zero])
  obtain ⟨l,hl,-⟩ := Submodule.exists_dual_map_eq_bot_of_nmem
    (show b ∉ (⊥ : Submodule k R) from hn) inferInstance
  have he : b ⊗ₜ[k] x = a ⊗ₜ[k] (1:E) := by
    apply h
    rw [Algebra.TensorProduct.lift_tmul,Algebra.TensorProduct.lift_tmul,map_one,mul_one,
      mul_comm,e]
  have hz := congrArg (fun z ↦ TensorProduct.lid k E
    (TensorProduct.map l (LinearMap.id : E →ₗ[k] E) z)) he
  simp only [TensorProduct.map_tmul,TensorProduct.lid_tmul,LinearMap.id_apply] at hz
  refine ⟨(l b)⁻¹ * l a,?_⟩
  rw [← mul_one (algebraMap k E _),← Algebra.smul_def,mul_smul,← hz,inv_smul_smul₀ hl]
end BUFM.PositiveBG.ScalarDescent
end
end


-- Extended755.E369
section









/-! # Integral values of quotients of polynomials in a transcendental element -/
noncomputable section
namespace BUFM.PositiveBG.TranscendentalScalar
open Polynomial
universe u v w
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 270000
variable {R : Type v} [CommRing R] {Y : Type w} [Field Y] [Algebra R Y]

/-- An integral value of a rational function of a transcendental element
is already a ratio of two coefficients. -/
theorem coefficients {x z : Y} (hx : Transcendental R x) (hz : IsIntegral R z)
    {P Q : R[X]} (h : z * aeval x P = aeval x Q) (i : ℕ) :
    z * algebraMap R Y (P.coeff i) = algebraMap R Y (Q.coeff i) := by
  let S := integralClosure R Y
  let c : S := ⟨z,hz⟩
  have ht : Transcendental S x :=
    fun h ↦ hx (h.restrictScalars_of_isIntegral R)
  have e : C c * P.map (algebraMap R S) = Q.map (algebraMap R S) := by
    apply transcendental_iff_injective.mp ht
    rw [map_mul,aeval_C,aeval_map_algebraMap,aeval_map_algebraMap]
    exact h
  have hi := congrArg (fun r : S[X] ↦ r.coeff i) e
  simp only [coeff_C_mul,coeff_map] at hi
  exact congrArg Subtype.val hi
end BUFM.PositiveBG.TranscendentalScalar
end

noncomputable section
namespace BUFM.PositiveBG.TranscendentalScalar
open Polynomial
universe u v w
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 270000
variable {R : Type v} [CommRing R] {Y : Type w} [Field Y] [Algebra R Y]

theorem ratio {x z : Y} (hx : Transcendental R x) (hz : IsIntegral R z)
    {P Q : R[X]} (hP : aeval x P ≠ 0) (h : z * aeval x P = aeval x Q) :
    ∃ a b : R, algebraMap R Y b ≠ 0 ∧
      z * algebraMap R Y b = algebraMap R Y a := by
  have hn : ∃ i : ℕ, algebraMap R Y (P.coeff i) ≠ 0 := by
    by_contra! hn
    apply hP
    have he : P.map (algebraMap R Y) = 0 := by
      ext i
      rw [coeff_map,hn,coeff_zero]
    rw [← eval_map_algebraMap,he,eval_zero]
  obtain ⟨i,hi⟩ := hn
  exact ⟨Q.coeff i,P.coeff i,hi,coefficients hx hz h i⟩
end BUFM.PositiveBG.TranscendentalScalar
end
end


-- Positive.IntegerValuesByStabilizationInAnAlgebraOfSequences
section




/-! # A Noetherian translation argument for functions on the integers -/

noncomputable section
namespace BUFM.Patch
open Matrix Jacquet TameGeometry Polynomial
universe u v w
variable {K : Type u} [Field K]
set_option maxHeartbeats 1800000
/-- A function all of whose translates lie in one finitely generated
algebra of sequences is determined by its values on nonnegative
integers. No topology on the coefficient field is required. -/
theorem integer_test (S : Subalgebra K (ℤ → K)) (hS : S.FG)
    (f : ℤ → K) (hm : ∀ a : ℤ, (fun n ↦ f (n+a)) ∈ S)
    (h : ∀ n : ℕ, f n = 0) (z : ℤ) : f z = 0 := by
  haveI : Algebra.FiniteType K S := (S.fg_iff_finiteType).mp hS
  haveI := Algebra.FiniteType.isNoetherianRing K S
  let I : ℕ →o Ideal S :=
    { toFun := fun k ↦
        { carrier := {g : S | ∀ n : ℕ, k ≤ n → g.val n = 0}
          zero_mem' := fun _ _ ↦ rfl
          add_mem' := by
            intro a b ha hb n hn
            change a.val n + b.val n = 0
            rw [ha n hn,hb n hn,add_zero]
          smul_mem' := by
            intro a b hb n hn
            change a.val n * b.val n = 0
            rw [hb n hn,mul_zero] }
      monotone' := fun _ _ h _ hx n hn ↦ hx n (h.trans hn) }
  obtain ⟨k,hk⟩ := (monotone_stabilizes_iff_noetherian (R := S) (M := S)).mpr
    inferInstance I
  let g : S := ⟨_,hm (z-k)⟩
  have hg : g ∈ I k := by
    rw [hk (k+z.natAbs) (by omega)]
    intro i hi
    change f (i+(z-k)) = 0
    rw [← Int.toNat_of_nonneg (show 0 ≤ (i:ℤ)+(z-k) from by omega)]
    exact h _
  have h0 := hg k le_rfl
  change f (k+(z-k)) = 0 at h0
  rwa [show (k:ℤ)+(z-k) = z by omega] at h0

end BUFM.Patch

end
end


-- Positive.TheCharacteristicPolynomialAlongAllIntegralPowers
section


/-! # Extending a characteristic polynomial identity along integer powers -/

noncomputable section
namespace BUFM.Patch
open Matrix Jacquet TameGeometry Polynomial
universe u v w
variable {K : Type u} [Field K]
set_option maxHeartbeats 1800000

variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable {S : Subalgebra K (ℤ → K)}

def sequenceIn (S : Subalgebra K (ℤ → K)) (A : ℤ → Matrix ι ι K) : Prop :=
  ∀ i j, (fun a ↦ A a i j) ∈ S

omit [Fintype ι] [DecidableEq ι] in
theorem sequenceIn.fixed (A : Matrix ι ι K) : sequenceIn S (fun _ ↦ A) :=
  fun i j ↦ S.algebraMap_mem (A i j)

omit [DecidableEq ι] in
theorem sequenceIn.mul {A B : ℤ → Matrix ι ι K}
    (ha : sequenceIn S A) (hb : sequenceIn S B) :
    sequenceIn S (fun a ↦ A a * B a) := by
  intro i j
  have he : (fun a ↦ (A a * B a) i j) =
      ∑ k, (fun a ↦ A a i k) * (fun a ↦ B a k j) := by
    funext a
    simp only [Matrix.mul_apply,Finset.sum_apply,Pi.mul_apply]
  rw [he]
  exact S.sum_mem fun k _ ↦ S.mul_mem (ha i k) (hb k j)

theorem sequenceIn.charpoly {A : ℤ → Matrix ι ι K} (h : sequenceIn S A) (j : ℕ) :
    (fun n ↦ (A n).charpoly.coeff j) ∈ S := by
  let M : Matrix ι ι S := Matrix.of fun i k ↦ ⟨_,h i k⟩
  have he : (fun n ↦ (A n).charpoly.coeff j) = (M.charpoly.coeff j).val := by
    funext n
    let e := (Pi.evalRingHom (fun _ : ℤ ↦ K) n).comp S.val.toRingHom
    rw [show A n = M.map e from Matrix.ext (fun _ _ ↦ rfl),
      Matrix.charpoly_map,coeff_map]
    rfl
  rw [he]
  exact (M.charpoly.coeff j).property

end BUFM.Patch

end


noncomputable section
namespace BUFM.Patch
open Matrix Jacquet TameGeometry Polynomial
universe u v w
variable {K : Type u} [Field K]
set_option maxHeartbeats 1800000

variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable {S : Subalgebra K (ℤ → K)}

theorem extend_powers (F : ℤ → Matrix ι ι K)
    (hf : ∀ i j, F (i+j) = F i * F j)
    (A B : Matrix ι ι K) (x d : ι → K) (hx : ∀ i, x i ≠ 0)
    (h : ∀ n : ℕ, (A * F n * B).charpoly =
      (Matrix.diagonal (fun i ↦ d i * x i ^ n)).charpoly) (z : ℤ) :
    (A * F z * B).charpoly = (Matrix.diagonal (fun i ↦ d i * x i ^ z)).charpoly := by
  let entries : ι × ι → ℤ → K := fun p m ↦ F m p.1 p.2
  let powers : ι → ℤ → K := fun i m ↦ x i ^ m
  let T := Set.range entries ∪ Set.range powers
  let A₀ := Algebra.adjoin K T
  have hA : A₀.FG := Subalgebra.fg_def.mpr
    ⟨T,(Set.finite_range _).union (Set.finite_range _),rfl⟩
  have hf₀ : sequenceIn A₀ F := fun i j ↦
    Algebra.subset_adjoin (s := T) (Or.inl ⟨(i,j),rfl⟩)
  have hp₀ (i : ι) : powers i ∈ A₀ := Algebra.subset_adjoin (s := T) (Or.inr ⟨i,rfl⟩)
  ext j
  apply sub_eq_zero.mp
  refine integer_test A₀ hA (fun m ↦ (A * F m * B).charpoly.coeff j -
    (Matrix.diagonal (fun i ↦ d i * x i ^ m)).charpoly.coeff j) ?_ ?_ z
  · intro a
    apply A₀.sub_mem
    · have ha : sequenceIn A₀ (fun n ↦ A * F (n+a) * B) := by
        simp only [hf]
        exact ((sequenceIn.fixed A).mul (hf₀.mul (sequenceIn.fixed (F a)))).mul
          (sequenceIn.fixed B)
      exact ha.charpoly j
    · have hd : sequenceIn A₀ (fun n ↦ Matrix.diagonal (fun i ↦ d i * x i ^ (n+a))) := by
        intro i k
        by_cases h : i = k
        · subst k
          simp only [Matrix.diagonal_apply_eq,zpow_add₀ (hx i)]
          exact A₀.mul_mem (A₀.algebraMap_mem (d i))
            (A₀.mul_mem (hp₀ i) (A₀.algebraMap_mem (x i ^ a)))
        · simp only [Matrix.diagonal_apply_ne _ h]
          exact A₀.zero_mem
      exact hd.charpoly j
  · intro n
    simp only [h,zpow_natCast,sub_self]

end BUFM.Patch

end
end


-- Positive.SignedMixedPowersOfTheTwoWeilOperators
section


/-! # Mixed characteristic polynomials for both signs of the exponents -/

noncomputable section
namespace BUFM.Patch
open Matrix Jacquet TameGeometry Polynomial
universe u v w
variable {K : Type u} [Field K]
set_option maxHeartbeats 1800000

variable {ι G : Type u} [Fintype ι] [DecidableEq ι] [Group G]
    {f t : G} {M : G →* Matrix ι ι K} {x d : ι → K}
theorem nonzero_labels {y : ι → K} {g : G}
    (h : (M g).charpoly = (Matrix.diagonal y).charpoly) (i : ι) : y i ≠ 0 := by
  have hn : (M g).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (Group.isUnit g |>.map M)).ne_zero
  have he : (M g).det = (Matrix.diagonal y).det := by
    rw [Matrix.det_eq_sign_charpoly_coeff,Matrix.det_eq_sign_charpoly_coeff,h]
  rw [he,Matrix.det_diagonal] at hn
  exact Finset.prod_ne_zero_iff.mp hn i (Finset.mem_univ i)

theorem WeilValues.integers (h : WeilValues M f t x d) (a b : ℤ) :
    (M (f^a*t^b)).charpoly = typePolynomial (fun i ↦ d i ^ b * x i ^ a) := by
  have H (k l : ℕ) : (M (f^k*t^l)).charpoly =
      (Matrix.diagonal (fun i ↦ d i^l * x i^k)).charpoly := by
    rw [h,LocalBasis.diagonal_poly];rfl
  have hx : ∀ i, x i ≠ 0 := nonzero_labels (M := M) (g := f) (by simpa using H 1 0)
  have hd : ∀ i, d i ≠ 0 := nonzero_labels (M := M) (g := t) (by simpa using H 0 1)
  have ha (l : ℕ) : (M (f^a*t^l)).charpoly =
      (Matrix.diagonal (fun i ↦ d i^l * x i^a)).charpoly := by
    have h₁ := extend_powers (fun m ↦ M (f^m)) (by intro i j;simp only [zpow_add,map_mul])
      1 (M (t^l)) x (fun i ↦ d i ^ l) hx
      (by intro n;simpa only [one_mul,zpow_natCast,map_mul] using H n l) a
    simpa only [one_mul,map_mul] using h₁
  have h₂ := extend_powers (fun m ↦ M (t^m)) (by intro i j;simp only [zpow_add,map_mul])
    (M (f^a)) 1 d (fun i ↦ x i ^ a) hd
    (by intro n;simpa only [mul_one,zpow_natCast,map_mul,mul_comm (d _ ^ n)] using ha n) b
  rw [map_mul,← Matrix.mul_one (M (f^a) * M (t^b)),h₂,
    LocalBasis.diagonal_poly]
  simp only [typePolynomial,mul_comm (x _ ^ a)]

end BUFM.Patch

end
end


-- Positive.UnitsInTheLocalAndGlobalConstantTerms
section


/-! # Invertibility from the mixed characteristic polynomials at zero -/

noncomputable section
namespace BUFM.Patch
open Matrix Jacquet TameGeometry Polynomial
universe u v w
variable {ι G B K E : Type u} [Group G] [Fintype ι] [DecidableEq ι]
    [CommRing B] [Field K] {q : E → B →+* K} {r : E → G →* Matrix ι ι K} {c : G → ℕ → B}
    {O V : Type u} [CommRing O] [CommRing V] {m : O →+* B} {l : O →+* V}
    {g : G} {y : ι → O}

variable {Λ J : Type u} [CommRing Λ] [Fintype J] [DecidableEq J]
    {U D : ι → Matrix J J Λ} {j : B →+* Matrix J J Λ}
    {w : E → Λ →+* K} {Y : E → Type u} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
    {P : ∀ i, Matrix (Y i) J K} {f t : G}


set_option maxHeartbeats 2700000
theorem EigenValues.unit_constant (E₀ : EigenValues q r c) (g : G) :
    IsUnit (c g 0) := by
  let a (h : G) := (-1 : B) ^ Fintype.card ι * c h 0
  have he : a g * a g⁻¹ = 1 := by
    apply E₀.separates
    intro i
    simp only [a,_root_.map_mul,map_pow,map_neg,map_one,E₀.coeff,
      ← Matrix.det_eq_sign_charpoly_coeff]
    rw [← Matrix.det_mul,← _root_.map_mul,mul_inv_cancel,map_one,Matrix.det_one]
  exact isUnit_of_mul_isUnit_right (show IsUnit (a g) from isUnit_of_mul_eq_one _ _ he)

theorem all_unit_factors {I : Type*} {X : I → Matrix J J Λ} (l : List I)
    (h : IsUnit ((l.map (fun i ↦ -X i)).prod)) (i : I) (hi : i ∈ l) : IsUnit (X i) := by
  induction l with
  | nil => simp at hi
  | cons a l ih =>
    rw [List.map_cons,List.prod_cons,Matrix.isUnit_iff_isUnit_det,Matrix.det_mul] at h
    rcases List.mem_cons.mp hi with rfl|hl
    · have hb := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_left h)
      simpa using hb.neg
    · exact ih ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_right h)) hl

end BUFM.Patch

end


noncomputable section
namespace BUFM.Patch
open Matrix Jacquet TameGeometry Polynomial
universe u v w
variable {ι G B K E : Type u} [Group G] [Fintype ι] [DecidableEq ι]
    [CommRing B] [Field K] {q : E → B →+* K} {r : E → G →* Matrix ι ι K} {c : G → ℕ → B}
    {O V : Type u} [CommRing O] [CommRing V] {m : O →+* B} {l : O →+* V}
    {g : G} {y : ι → O}

variable {Λ J : Type u} [CommRing Λ] [Fintype J] [DecidableEq J]
    {U D : ι → Matrix J J Λ} {j : B →+* Matrix J J Λ}
    {w : E → Λ →+* K} {Y : E → Type u} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
    {P : ∀ i, Matrix (Y i) J K} {f t : G}


set_option maxHeartbeats 2700000
theorem local_product {M : G →* Matrix ι ι K} {Z : Type u} [Fintype Z] [DecidableEq Z]
    {X Y : ι → Matrix Z Z K} {x d : ι → K}
    (hm : Mixed X Y x d) (hw : WeilValues M f t x d) (a b : ℤ) (z : K) :
    (Finset.univ.toList.map fun i ↦ z • (1 : Matrix Z Z K) -
        ipow (Y i) b * ipow (X i) a).prod =
      eval z (M (f^a*t^b)).charpoly • (1 : Matrix Z Z K) := by
  rw [hm.product,hw.integers]
  simp only [typePolynomial,eval_prod,eval_sub,eval_X,eval_C]

theorem local_special_values {M : G →* Matrix ι ι K} {Z : Type u} [Fintype Z] [DecidableEq Z]
    {X Y : ι → Matrix Z Z K} {x d : ι → K}
    (hm : Mixed X Y x d) (hw : WeilValues M f t x d) :
    (Finset.univ.toList.map fun i ↦ -X i).prod =
        (M f).charpoly.coeff 0 • (1 : Matrix Z Z K) ∧
    (Finset.univ.toList.map fun i ↦ -Y i).prod =
        (M t).charpoly.coeff 0 • (1 : Matrix Z Z K) := by
  constructor
  · simpa [ipow,coeff_zero_eq_eval_zero] using local_product hm hw 1 0 0
  · simpa [ipow,coeff_zero_eq_eval_zero] using local_product hm hw 0 1 0

theorem local_units {M : G →* Matrix ι ι K} {Z : Type u} [Fintype Z] [DecidableEq Z]
    {X Y : ι → Matrix Z Z K} {x d : ι → K}
    (hm : Mixed X Y x d) (hw : WeilValues M f t x d) :
    (∀ i, IsUnit (X i)) ∧ (∀ i, IsUnit (Y i)) := by
  have hc (g : G) : IsUnit ((M g).charpoly.coeff 0 • (1 : Matrix Z Z K)) := by
    have hn := (Matrix.isUnit_iff_isUnit_det _).mp (Group.isUnit g |>.map M)
    rw [Matrix.det_eq_sign_charpoly_coeff] at hn
    rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_smul,Matrix.det_one,mul_one]
    exact (isUnit_of_mul_isUnit_right hn).pow _
  obtain ⟨ha,hb⟩ := local_special_values hm hw
  constructor
  · exact fun i ↦ all_unit_factors _ (ha.symm ▸ hc f) i (Finset.mem_toList.mpr (Finset.mem_univ i))
  · exact fun i ↦ all_unit_factors _ (hb.symm ▸ hc t) i (Finset.mem_toList.mpr (Finset.mem_univ i))

end BUFM.Patch

end
end


-- Positive.IntegralInvertibilityAndChangeOfIntegerPowers
section


/-! # All inverses already act on the integral lattice -/

noncomputable section
namespace BUFM.Patch
open Matrix Jacquet TameGeometry Polynomial
universe u v w
variable {ι G B K E : Type u} [Group G] [Fintype ι] [DecidableEq ι]
    [CommRing B] [Field K] {q : E → B →+* K} {r : E → G →* Matrix ι ι K} {c : G → ℕ → B}
    {O V : Type u} [CommRing O] [CommRing V] {m : O →+* B} {l : O →+* V}
    {g : G} {y : ι → O}

variable {Λ J : Type u} [CommRing Λ] [Fintype J] [DecidableEq J]
    {U D : ι → Matrix J J Λ} {j : B →+* Matrix J J Λ}
    {w : E → Λ →+* K} {Y : E → Type u} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
    {P : ∀ i, Matrix (Y i) J K} {f t : G}


set_option maxHeartbeats 2700000
theorem Lattice.integral_units (H : Lattice j q w P) (E₀ : EigenValues q r c)
    (hl : ∀ e, LocalPiece (w e) (P e) U D (r e) f t) :
    (∀ i, IsUnit (U i)) ∧ (∀ i, IsUnit (D i)) := by
  have h (g : G) (A : ι → Matrix J J Λ)
      (hA : ∀ e, ∃ T : ι → Matrix (Y e) (Y e) K,
        (∀ i, Link (P e) ((w e).mapMatrix (A i)) (T i)) ∧
        (Finset.univ.toList.map fun i ↦ -T i).prod = (r e g).charpoly.coeff 0 • 1) :
      ∀ i, IsUnit (A i) := by
    have hp : (Finset.univ.toList.map fun i ↦ -A i).prod = j (c g 0) := by
      apply H.faithful
      intro e
      obtain ⟨T,hT,he⟩ := hA e
      have hk := H.scalar e (c g 0)
      have hu : ∀ i, Link (P e) ((w e).mapMatrix (-A i)) (-T i) := by
        intro i
        rw [map_neg,Link,Matrix.mul_neg,Matrix.neg_mul,hT i]
      have hv := Link.prod hu Finset.univ.toList
      rw [he] at hv
      rw [E₀.coeff] at hk
      rw [map_list_prod,List.map_map]
      exact hv.trans hk.symm
    exact fun i ↦ all_unit_factors _ (hp.symm ▸ ((E₀.unit_constant g).map j))
      i (Finset.mem_toList.mpr (Finset.mem_univ i))
  constructor
  · refine h f U fun e ↦ ?_
    obtain ⟨X,Y,x,d,hX,hY,hm,hw⟩ := hl e
    exact ⟨X,hX,(local_special_values hm hw).1⟩
  · refine h t D fun e ↦ ?_
    obtain ⟨X,Y,x,d,hX,hY,hm,hw⟩ := hl e
    exact ⟨Y,hY,(local_special_values hm hw).2⟩

end BUFM.Patch

end


noncomputable section
namespace BUFM.Patch
open Matrix Jacquet TameGeometry Polynomial
universe u v w
variable {ι G B K E : Type u} [Group G] [Fintype ι] [DecidableEq ι]
    [CommRing B] [Field K] {q : E → B →+* K} {r : E → G →* Matrix ι ι K} {c : G → ℕ → B}
    {O V : Type u} [CommRing O] [CommRing V] {m : O →+* B} {l : O →+* V}
    {g : G} {y : ι → O}

variable {Λ J : Type u} [CommRing Λ] [Fintype J] [DecidableEq J]
    {U D : ι → Matrix J J Λ} {j : B →+* Matrix J J Λ}
    {w : E → Λ →+* K} {Y : E → Type u} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
    {P : ∀ i, Matrix (Y i) J K} {f t : G}


set_option maxHeartbeats 2700000
theorem integer_power_change (h : Λ →+* K) (a : Matrix J J Λ)
    (ha : IsUnit a) (m : ℤ) : h.mapMatrix (ipow a m) = ipow (h.mapMatrix a) m := by
  have ht : (h.mapMatrix a)⁻¹ = h.mapMatrix a⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [← _root_.map_mul,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp ha),
      map_one]
  cases m with
  | ofNat n => exact map_pow _ _ _
  | negSucc n => simp only [ipow,map_pow,ht]

theorem linear_factor_at (v : Λ →+* K) (A : Matrix J J Λ) (z : K) :
    (eval₂RingHom v z).mapMatrix ((X : Λ[X]) • (1 : Matrix J J Λ[X]) - C.mapMatrix A) =
      z • (1 : Matrix J J K) - v.mapMatrix A := by
  ext i k
  by_cases h : i = k
  · subst k
    simp [RingHom.mapMatrix_apply,eval₂RingHom]
  · simp [RingHom.mapMatrix_apply,eval₂RingHom,Matrix.one_apply_ne h]

end BUFM.Patch

end
end


-- Positive.MultiplicationOfPolynomialsOnAShortExactSequence
section



/-! # Characteristic polynomials on a short exact sequence of group representations -/

noncomputable section
namespace BUFM.Isobaric.WeilFactors
open Matrix Module
open scoped Classical
universe u
set_option maxHeartbeats 2400000
variable {F G : Type u} [Field F] [Group G]
    {X Y Z : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module F X] [Module F Y] [Module F Z]
    [FiniteDimensional F X] [FiniteDimensional F Y] [FiniteDimensional F Z]
theorem charpoly_triangular (a : Module.End F X) (b : Module.End F (X × Z))
    (c : Module.End F Z) (h : ∀ x, b (x,0) = (a x,0)) (hc : ∀ z, (b (0,z)).2 = c z) :
    b.charpoly = a.charpoly * c.charpoly := by
  let v := Module.finBasis F X
  let w := Module.finBasis F Z
  let D := LinearMap.toMatrix (v.prod w) (v.prod w) b
  have hd : D = Matrix.fromBlocks (LinearMap.toMatrix v v a)
      (D.submatrix Sum.inl Sum.inr) 0 (LinearMap.toMatrix w w c) := by
    ext (i|i) (j|j)
    · simp only [D,LinearMap.toMatrix_apply, Basis.prod_repr_inl,fromBlocks_apply₁₁]
      rw [show (v.prod w) (Sum.inl j) = (v j,0) from Prod.ext (by simp) (by simp),h]
    · rfl
    · simp only [D,LinearMap.toMatrix_apply, Basis.prod_repr_inr,fromBlocks_apply₂₁,Matrix.zero_apply]
      rw [show (v.prod w) (Sum.inl j) = (v j,0) from Prod.ext (by simp) (by simp),h]
      simp
    · simp only [D,LinearMap.toMatrix_apply, Basis.prod_repr_inr,fromBlocks_apply₂₂]
      rw [show (v.prod w) (Sum.inr j) = (0,w j) from Prod.ext (by simp) (by simp),hc]
  rw [← LinearMap.charpoly_toMatrix b (v.prod w)]
  change D.charpoly = _
  rw [hd,Matrix.charpoly_fromBlocks_zero₂₁,LinearMap.charpoly_toMatrix,LinearMap.charpoly_toMatrix]

end BUFM.Isobaric.WeilFactors

end


noncomputable section
namespace BUFM.Isobaric.WeilFactors
open Matrix Module
open scoped Classical
universe u
set_option maxHeartbeats 2400000
variable {F G : Type u} [Field F] [Group G]
    {X Y Z : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module F X] [Module F Y] [Module F Z]
    [FiniteDimensional F X] [FiniteDimensional F Y] [FiniteDimensional F Z]
theorem charpoly_exact (i : X →ₗ[F] Y) (p : Y →ₗ[F] Z)
    (hi : Function.Injective i) (hx : Function.Exact i p) (hp : Function.Surjective p)
    (a : Module.End F X) (b : Module.End F Y) (c : Module.End F Z)
    (ha : b ∘ₗ i = i ∘ₗ a) (hc : p ∘ₗ b = c ∘ₗ p) :
    b.charpoly = a.charpoly * c.charpoly := by
  obtain ⟨l,j,hl,hj,hr⟩ := resolve i p hi hx hp
  have hl' (x) : l (i x) = x := LinearMap.congr_fun hl x
  have hj' (z) : p (j z) = z := LinearMap.congr_fun hj z
  have hp' (x) : p (i x) = 0 := (hx _).mpr ⟨x,rfl⟩
  have hh (y) : i (l y) + j (p y) = y := LinearMap.congr_fun hr y
  have hz (z) : l (j z) = 0 := by
    have w := hh (j z)
    rw [hj',add_eq_right] at w
    exact hi (w.trans (map_zero i).symm)
  let e : Y ≃ₗ[F] X × Z := {
    toLinearMap := l.prod p
    invFun := i.coprod j
    left_inv y := hh y
    right_inv x := by
      change (l (i x.1 + j x.2),p (i x.1 + j x.2)) = x
      simp only [map_add,hl',hz,hp',hj',add_zero,zero_add,Prod.mk.eta] }
  rw [← e.charpoly_conj b]
  refine charpoly_triangular a _ c ?_ ?_
  · intro x
    have h : b (i x) = i (a x) := LinearMap.congr_fun ha x
    change (l (b (i x + j 0)),p (b (i x + j 0))) = (a x,0)
    rw [map_zero,add_zero,h,hl',hp']
  intro z
  have h : p (b (j z)) = c (p (j z)) := LinearMap.congr_fun hc (j z)
  change p (b (i 0 + j z)) = c z
  rw [map_zero,zero_add,h,hj']

end BUFM.Isobaric.WeilFactors

end
end
