import DifferentialOnStrings
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Matrix.ToLin
import CoreBatch00642
import CoreBatch00639
import CoreBatch00638
import DiskAtOne
import CoreBatch00621
import Mathlib.RingTheory.RootsOfUnity.Basic


-- StringCoefficients
section



/-! # Polynomiality and the upper unipotent derivative in every coordinate -/

noncomputable section
namespace BUFM.PositiveBG.DeligneSL.Strings
open Module
open scoped Classical
universe u v
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 270000
variable {d : ℕ}

open Chains
abbrev Polys := MvPolynomial (Fin 2 × Fin 2) ℂ
def val (t : Two) : Polys →+* ℂ := MvPolynomial.eval (fun i ↦ t.val i.1 i.2)

def regular (f : Two → ℂ) : Prop :=
  ∃ P : Polys, ∀ t, f t = val t P

theorem regular.sum {I : Type*} [Fintype I] (f : I → Two → ℂ) (h : ∀ i, regular (f i)) :
    regular (fun t ↦ ∑ i, f i t) := by
  choose P hP using h
  exact ⟨∑ i, P i,fun t ↦ by simp only [map_sum,hP]⟩

theorem regular.scale {f : Two → ℂ} (h : regular f) (c : ℂ) :
    regular (fun t ↦ c * f t) := by
  obtain ⟨P,hP⟩ := h
  refine ⟨MvPolynomial.C c * P,fun t ↦ ?_⟩
  change c * f t = _
  rw [hP,map_mul]
  simp [val]

theorem regular_curve (x y : ℂ) (i : Fin (d+1)) :
    regular (fun t ↦ symmPower d t (curve d x y) i) := by
  let p (j : Fin 2) : Polys := MvPolynomial.X (j,0) * MvPolynomial.C x +
    MvPolynomial.X (j,1) * MvPolynomial.C y
  refine ⟨p 0 ^ i.val * p 1 ^ (d-i.val) * MvPolynomial.C (fact i.val)⁻¹,fun t ↦ ?_⟩
  simp [on_curve,curve,X,Y,val,p,div_eq_mul_inv]

theorem regular_line (x : Line d) (i : Fin (d+1)) :
    regular (fun t ↦ symmPower d t x i) := by
  obtain ⟨a,rfl⟩ := expand x
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact regular.sum _ fun j ↦ (regular_curve _ _ _).scale _

def jet (f : Two → ℂ) (y : ℂ) : Prop :=
  regular f ∧ HasDerivAt (fun z : ℂ ↦ f (upper z)) y 0

theorem jet.sum {I : Type*} [Fintype I] {f : I → Two → ℂ} {y : I → ℂ}
    (h : ∀ i, jet (f i) (y i)) : jet (fun t ↦ ∑ i, f i t) (∑ i, y i) :=
  ⟨regular.sum _ fun i ↦ (h i).1, HasDerivAt.sum fun i _ ↦ (h i).2⟩

theorem jet.scale {f : Two → ℂ} {y : ℂ} (h : jet f y) (c : ℂ) :
    jet (fun t ↦ c * f t) (c * y) :=
  ⟨h.1.scale c,h.2.const_mul c⟩

theorem jet.line (v : Line d) (i : Fin (d+1)) :
    jet (fun t ↦ symmPower d t v i) (step v i) :=
  ⟨regular_line v i,diff_line v i⟩

variable {V : Type u} [AddCommGroup V] [Module ℂ V]
    {W : Type v} [AddCommGroup W] [Module ℂ W]

def coefficients (f : Two → V) (y : V) : Prop :=
  ∀ ℓ : V →ₗ[ℂ] ℂ, jet (fun t ↦ ℓ (f t)) (ℓ y)

theorem coefficients.map {f : Two → V} {y : V} (h : coefficients f y)
    (A : V →ₗ[ℂ] W) : coefficients (fun t ↦ A (f t)) (A y) :=
  fun ℓ ↦ h (ℓ.comp A)

theorem coefficients.sum {I : Type*} [Fintype I] {f : I → Two → V} {y : I → V}
    (h : ∀ i, coefficients (f i) (y i)) :
    coefficients (fun t ↦ ∑ i, f i t) (∑ i, y i) := by
  intro ℓ
  simp only [map_sum]
  exact jet.sum (f:=fun i t ↦ ℓ (f i t)) fun i ↦ h i ℓ

end BUFM.PositiveBG.DeligneSL.Strings
end

end


-- VectorSymmetricPower
section


/-! # Vector valued symmetric powers and their matrix coefficients -/

noncomputable section
namespace BUFM.PositiveBG.DeligneSL.Strings
open Module
open scoped Classical
universe u v
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 270000
variable {d : ℕ}
open Chains
variable {V : Type u} [AddCommGroup V] [Module ℂ V]

abbrev ListV (d : ℕ) (V : Type u) := Fin (d+1) → V

def unitLine (i : Fin (d+1)) : Line d := Pi.single i 1

def pureVec (a : Line d) (x : V) : ListV d V := fun i ↦ a i • x

theorem expandVec (x : ListV d V) : ∑ i : Fin (d+1), pureVec (unitLine i) (x i) = x := by
  funext k
  rw [Finset.sum_apply,Finset.sum_eq_single k]
  · simp [pureVec,unitLine]
  · intro j _ hj
    simp [pureVec,unitLine,Pi.single_eq_of_ne (Ne.symm hj)]
  · simp

def act (A : Module.End ℂ (Line d)) (B : Module.End ℂ V) : Module.End ℂ (ListV d V) where
  toFun x := ∑ i, pureVec (A (unitLine i)) (B (x i))
  map_add' x y := by
    funext i
    simp [pureVec,Finset.sum_apply,smul_add,Finset.sum_add_distrib]
  map_smul' a x := by
    funext i
    simp [pureVec,Finset.sum_apply,Finset.smul_sum,smul_comm _ a]

theorem act_pure (A : Module.End ℂ (Line d)) (B : Module.End ℂ V) (a : Line d) (v : V) :
    act A B (pureVec a v) = pureVec (A a) (B v) := by
  have he : ∑ i, a i • unitLine i = a := by
    funext k
    rw [Finset.sum_apply,Finset.sum_eq_single k]
    · simp [unitLine]
    · intro j _ hj
      simp [unitLine,Pi.single_eq_of_ne (Ne.symm hj)]
    · simp
  funext k
  change (∑ i, pureVec (A (unitLine i)) (B (a i • v))) k = A a k • B v
  conv_rhs => rw [← he,map_sum,Finset.sum_apply,Finset.sum_smul]
  apply Eq.trans (Finset.sum_apply _ _ _)
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [pureVec,map_smul,Pi.smul_apply,smul_eq_mul,smul_smul]
  rw [mul_comm]

theorem on_pure {W : Type*} [AddCommGroup W] [Module ℂ W]
    {P Q : ListV d V →ₗ[ℂ] W} (h : ∀ a x, P (pureVec a x) = Q (pureVec a x)) : P = Q := by
  apply LinearMap.ext
  intro x
  rw [← expandVec x,map_sum,map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ h _ _

theorem act_one : act (1 : Module.End ℂ (Line d)) (1 : Module.End ℂ V) = 1 := by
  apply on_pure
  intro a x
  rw [act_pure]
  rfl

theorem act_mul (A A' : Module.End ℂ (Line d)) (B B' : Module.End ℂ V) :
    act (A*A') (B*B') = act A B * act A' B' := by
  apply on_pure
  intro a x
  rw [Module.End.mul_apply,act_pure,act_pure,act_pure]
  rfl

theorem act_at (A : Module.End ℂ (Line d)) (B : Module.End ℂ V)
    (x : ListV d V) (ℓ : V →ₗ[ℂ] ℂ) (i : Fin (d+1)) :
    ℓ (act A B x i) = A (fun j ↦ ℓ (B (x j))) i := by
  rw [← expandVec x]
  have e : (fun j ↦ ℓ (B ((∑ b, pureVec (unitLine b) (x b)) j))) =
      ∑ b, ℓ (B (x b)) • unitLine b := by
    funext j
    simp only [Finset.sum_apply,pureVec,map_sum,map_smul,Pi.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [e,map_sum,Finset.sum_apply,map_sum,map_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [act_pure]
  simp only [pureVec,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]

end BUFM.PositiveBG.DeligneSL.Strings
end

end


-- SymmetricMultiplicity
section


/-! # Passage to the primitive spaces with multiplicities -/

noncomputable section
namespace BUFM.PositiveBG.DeligneSL.Strings
open Module
open scoped Classical
universe u v
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 270000
variable {d : ℕ}
open Chains
variable {V : Type u} [AddCommGroup V] [Module ℂ V]

section
variable {I : Type*} [Fintype I] {M : I → Type v} [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]

theorem on_slots (ℓ : (∀ i, M i) →ₗ[ℂ] ℂ) (x : (i : I) → M i) :
    ℓ x = ∑ i, (ℓ.comp (LinearMap.single ℂ M i)) (x i) := by
  have e : (∑ i, (LinearMap.single (R:=ℂ) (φ:=M) i) (x i)) = x := by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp
    · intro b _ h
      simp [Pi.single_eq_of_ne (Ne.symm h)]
    · simp
  simp only [LinearMap.comp_apply,← map_sum,e]

theorem coefficients.pi {f : Two → ((i : I) → M i)} {y : (i : I) → M i}
    (h : ∀ i, coefficients (fun t ↦ f t i) (y i)) : coefficients f y := by
  intro ℓ
  simp only [on_slots ℓ]
  exact jet.sum (f:=fun i t ↦ (ℓ.comp (LinearMap.single ℂ M i)) (f t i)) fun i ↦ h i _

end

theorem vec_coeff (x : ListV d V) :
    coefficients (fun t ↦ act (symmPower d t) 1 x) (step x) := by
  apply coefficients.pi
  intro i ℓ
  simp only [act_at,Module.End.one_apply]
  have h : ℓ (step x i) = step (fun j ↦ ℓ (x j)) i := by
    cases i using Fin.cases <;> simp
  rw [h]
  exact jet.line _ _

theorem vec_eigen (a : ℂˣ) (B : Module.End ℂ V) (x : ListV d V) (i : Fin (d+1)) :
    act (symmPower d (torus a)) B x i = eigen a d i.val • B (x i) := by
  rw [← expandVec x,map_sum,Finset.sum_apply,Finset.sum_apply,map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [act_pure]
  simp only [pureVec,torus_line,map_smul,smul_smul]

variable {G : Type*} [Group G]

def withMultiplicity (d : ℕ) (τ : G →* Module.End ℂ V) :
    G × Two →* Module.End ℂ (ListV d V) where
  toFun z := act (symmPower d z.2) (τ z.1)
  map_one' := by rw [Prod.snd_one,Prod.fst_one,map_one,map_one,act_one]
  map_mul' a b := by rw [Prod.snd_mul,Prod.fst_mul,map_mul,map_mul,act_mul]

theorem regular_mult (τ : G →* Module.End ℂ V) (x : ListV d V) :
    coefficients (fun t ↦ withMultiplicity d τ (1,t) x) (step x) := by
  change coefficients (fun t ↦ act (symmPower d t) (τ 1) x) _
  rw [map_one]
  exact vec_coeff x

end BUFM.PositiveBG.DeligneSL.Strings
end

end


-- WeilOnPrimitives
section


/-! # The Weil factor on a primitive space and the diagonal restriction -/

noncomputable section
namespace BUFM.PositiveBG.DeligneSL.Chains
open Module Strings
open scoped Classical
universe u v
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 350000
variable {V : Type v} [AddCommGroup V] [Module ℂ V]
    {G : Type u} [Group G] {ρ : G →* Module.End ℂ V} {N : Module.End ℂ V}
    {q : G →* ℂˣ} {m j : ℕ}

def twist (P : Primitive N ρ j) (q : G →* ℂˣ) : G →* Module.End ℂ P.U where
  toFun g := (q g).val ^ j • (ρ g).restrict (P.inv g)
  map_one' := by
    ext x
    change (q 1).val ^ j • ρ 1 x.val = x.val
    rw [map_one,map_one,Units.val_one,one_pow,one_smul,Module.End.one_apply]
  map_mul' g h := by
    ext x
    change (q (g*h)).val ^ j • ρ (g*h) x.val =
      (q g).val ^ j • ρ g ((q h).val ^ j • ρ h x.val)
    rw [map_mul,map_mul,Units.val_mul,mul_pow,Module.End.mul_apply,map_smul,smul_smul]

def liftRow (P : Primitive N ρ j) (q : G →* ℂˣ) :=
  withMultiplicity j (twist P q)

theorem weighted (P : Primitive N ρ j) (q : G →* ℂˣ) (g : G) (x : ListV j P.U)
    (i : Fin (j+1)) :
    (liftRow P q (g,torus (q g)) x i).val =
      (q g).val ^ (2*i.val) • ρ g (x i).val := by
  change (act (symmPower j (torus (q g))) (twist P q g) x i).val = _
  rw [vec_eigen]
  change eigen (q g) j i.val • ((q g).val ^ j • ρ g (x i).val) = _
  rw [eigen,smul_smul,mul_assoc,mul_comm _ ((q g).val ^ j),units_mul,mul_one]

theorem diag_row (hc : covariance ρ N q) (P : Primitive N ρ j) (g : G) (x : ListV j P.U) :
    row P (liftRow P q (g,torus (q g)) x) = ρ g (row P x) := by
  change (∑ i : Fin (j+1), (N ^ i.val) (liftRow P q (g,torus (q g)) x i).val) =
    ρ g (∑ i : Fin (j+1), (N ^ i.val) (x i).val)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [weighted,map_smul,hc.iterate]

variable (U : ∀ j, Primitive N ρ j)

def direct (q : G →* ℂˣ) (m : ℕ) : G × Two →* Module.End ℂ (Columns U m) where
  toFun z := LinearMap.pi fun i : Fin m ↦
    (liftRow (U i.val) q z).comp (LinearMap.proj i)
  map_one' := by
    apply LinearMap.ext
    intro x
    funext i
    change liftRow (U i.val) q 1 (x i) = x i
    rw [map_one,Module.End.one_apply]
  map_mul' a b := by
    apply LinearMap.ext
    intro x
    funext i
    change liftRow (U i.val) q (a*b) (x i) =
      liftRow (U i.val) q a (liftRow (U i.val) q b (x i))
    rw [map_mul,Module.End.mul_apply]

theorem direct_diag (h : covariance ρ N q) (g : G) (x : Columns U m) :
    total U m (direct U q m (g,torus (q g)) x) = ρ g (total U m x) := by
  change (∑ i : Fin m, row (U i.val) (liftRow (U i.val) q (g,torus (q g)) (x i))) =
    ρ g (∑ i : Fin m, row (U i.val) (x i))
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ diag_row h _ g _

theorem direct_regular (q : G →* ℂˣ) (x : Columns U m) :
    coefficients (fun t ↦ direct U q m (1,t) x) (fun j ↦ step (x j)) :=
  coefficients.pi fun i ↦ regular_mult (twist (U i.val) q) (x i)

end BUFM.PositiveBG.DeligneSL.Chains
end

end


-- EquivariantNilpotent
section


/-! # Construction of an algebraic SL₂ factor for an equivariant nilpotent -/

noncomputable section
namespace BUFM.PositiveBG.DeligneSL.Chains
open Module Strings
open scoped Classical
universe u v
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 350000
variable {V : Type v} [AddCommGroup V] [Module ℂ V]
    {G : Type u} [Group G] {ρ : G →* Module.End ℂ V} {N : Module.End ℂ V}
    {q : G →* ℂˣ} {m j : ℕ}

variable [FiniteDimensional ℂ V]
variable (U : ∀ j, Primitive N ρ j)

def representation (q : G →* ℂˣ) (hm : N ^ m = 0) :
    G × Two →* Module.End ℂ V where
  toFun z := (flatten U hm).toLinearMap.comp
    ((direct U q m z).comp (flatten U hm).symm.toLinearMap)
  map_one' := by
    apply LinearMap.ext
    intro x
    change flatten U hm (direct U q m 1 ((flatten U hm).symm x)) = x
    rw [map_one,Module.End.one_apply,LinearEquiv.apply_symm_apply]
  map_mul' a b := by
    apply LinearMap.ext
    intro x
    simp only [map_mul,Module.End.mul_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]

theorem recover (hc : covariance ρ N q) (hm : N ^ m = 0) (g : G) :
    representation U q hm (g,torus (q g)) = ρ g := by
  apply LinearMap.ext
  intro x
  have h (z : Columns U m) : flatten U hm (direct U q m (g,torus (q g)) z) =
      ρ g (flatten U hm z) := direct_diag U hc g z
  change flatten U hm (direct U q m (g,torus (q g)) ((flatten U hm).symm x)) = _
  rw [h,LinearEquiv.apply_symm_apply]

theorem polynomial_and_derivative (q : G →* ℂˣ) (hm : N ^ m = 0) (x : V) :
    coefficients (fun t ↦ representation U q hm (1,t) x) (N x) := by
  have h := (direct_regular U q ((flatten U hm).symm x)).map (flatten U hm).toLinearMap
  simp only [LinearEquiv.coe_coe,flatten_step,LinearEquiv.apply_symm_apply] at h
  exact h

theorem realize (hc : covariance ρ N q) (hs : split ρ) (hn : IsNilpotent N) :
    ∃ Φ : G × Two →* Module.End ℂ V,
      (∀ g, Φ (g,torus (q g)) = ρ g) ∧
      ∀ x, coefficients (fun t ↦ Φ (1,t) x) (N x) := by
  obtain ⟨m,hm⟩ := hn
  let P (j : ℕ) := (primitive_exists hc hs j).some
  exact ⟨representation P q hm, recover P hc hm, polynomial_and_derivative P q hm⟩

end BUFM.PositiveBG.DeligneSL.Chains
end

end


-- MatrixSLParameter
section



/-! # Algebraic SL₂ parameters in the original matrix coordinates -/

noncomputable section
namespace BUFM.PositiveBG.DeligneSL.Chains
open Module Strings
open scoped Classical
universe u v
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 350000
variable {V : Type v} [AddCommGroup V] [Module ℂ V]
    {G : Type u} [Group G] {ρ : G →* Module.End ℂ V} {N : Module.End ℂ V}
    {q : G →* ℂˣ} {m j : ℕ}

open Matrix
variable {n : ℕ}

abbrev Std (n : ℕ) := Fin n → ℂ

def linearize (n : ℕ) : GL (Fin n) ℂ →* Module.End ℂ (Std n) :=
  Matrix.toLinAlgEquiv'.toMonoidHom.comp (Units.coeHom _)

def asMatrices (f : G →* Module.End ℂ (Std n)) : G →* GL (Fin n) ℂ :=
  (LinearMap.toMatrixAlgEquiv'.toMonoidHom.comp f).toHomUnits

theorem entry (f : G →* Module.End ℂ (Std n)) (z : G) (i j : Fin n) :
    (asMatrices f z).val i j = f z (fun k ↦ if k = j then 1 else 0) i :=
  LinearMap.toMatrix'_apply _ i j

theorem entry_linear (M : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    Matrix.toLin' M (fun k ↦ if k = j then 1 else 0) i = M i j := by
  rw [← LinearMap.toMatrix'_apply,LinearMap.toMatrix'_toLin']

def polynomial (Φ : G × Two →* GL (Fin n) ℂ) : Prop :=
  ∀ i j, ∃ p : Polys, ∀ t : Two,
    (Φ (1,t)).val i j = MvPolynomial.eval (fun k ↦ t.val k.1 k.2) p

theorem in_matrices (r : G →* GL (Fin n) ℂ) (M : Matrix (Fin n) (Fin n) ℂ)
    (hc : covariance ((linearize n).comp r) (Matrix.toLin' M) q)
    (hs : split ((linearize n).comp r)) (hn : IsNilpotent M) :
    ∃ Φ : G × Two →* GL (Fin n) ℂ,
      polynomial Φ ∧ (∀ g, r g = Φ (g,torus (q g))) ∧ Differential Φ M := by
  have hp : IsNilpotent (Matrix.toLin' M) := by
    obtain ⟨m,hm⟩ := hn
    refine ⟨m,?_⟩
    change (Matrix.toLinAlgEquiv' M)^m = 0
    rw [← map_pow,hm,map_zero]
  obtain ⟨f,hg,hf⟩ := realize hc hs hp
  have h (i j : Fin n) : jet (fun t ↦ (asMatrices f (1,t)).val i j) (M i j) := by
    simp only [entry]
    rw [← entry_linear M i j]
    exact hf _ (LinearMap.proj i)
  refine ⟨asMatrices f,fun i j ↦ (h i j).1,?_,fun i j ↦ (h i j).2⟩
  intro g
  apply Units.ext
  change (r g).val = LinearMap.toMatrixAlgEquiv' (f (g,torus (q g)))
  rw [hg]
  exact (LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv' _).symm

end BUFM.PositiveBG.DeligneSL.Chains
end

end


-- ShortHorizontal
section




/-! # Short horizontal paths away from the critical locus -/

noncomputable section
namespace BUFM.Transport
open Set Filter Metric Topology Function
open scoped NNReal Classical ContDiff
universe u v w
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 430000
namespace Hypersurface
open scoped ComplexConjugate
variable {m : ℕ} {J : Type u} [Fintype J] {x : J → ℂ} {z a : ℂ}

variable {w : ℂ}

theorem smooth_point {p : State J}
    (hg : partials m p.2.1 p.2.2 ≠ 0) :
    ContDiffAt ℝ 1 (field m) p := by
  have h : ContDiff ℝ 1 (fun q : State J ↦ square (partials m q.2.1 q.2.2)) :=
    smooth_square.comp (smooth_partials m)
  have hn : square (partials m p.2.1 p.2.2) ≠ 0 := mt square_zero.mp hg
  have h₁ : ContDiff ℝ 1 (fun q : State J ↦ q.1 * ∏ j, q.2.2 j) :=
    contDiff_fst.mul (smooth_product _)
  have hd : ContDiffAt ℝ 1 (fun q : State J ↦ q.1 * (∏ j, q.2.2 j) /
      square (partials m q.2.1 q.2.2)) p := by
    simp only [div_eq_mul_inv]
    exact h₁.contDiffAt.mul (h.contDiffAt.inv hn)
  unfold field velocity
  refine contDiffAt_const.prodMk (contDiffAt_fst.prodMk ?_)
  apply contDiffAt_pi.mpr
  intro i
  exact hd.mul (smooth_conj.comp (contDiff_pi.mp (smooth_partials m) i)).contDiffAt


theorem projects_point (hg : partials m z x ≠ 0) (a : ℂ) :
    (∑ i, partials m z x i * velocity m a z x i) = a * ∏ j, x j := by
  let k := a * (∏ j, x j) / square (partials m z x)
  have he (i : J) : partials m z x i * velocity m a z x i =
      k * (partials m z x i * conj (partials m z x i)) := mul_left_comm _ _ _
  simp_rw [he]
  rw [← Finset.mul_sum]
  exact div_mul_cancel₀ _ (mt square_zero.mp hg)



def safeRegion (m : ℕ) (J : Type u) [Fintype J] : Set (State J) :=
  {p | p.2.2 ≠ 0 ∧ partials m p.2.1 p.2.2 ≠ 0}

theorem safe_open (m : ℕ) (J : Type u) [Fintype J] : IsOpen (safeRegion m J) :=
  (isOpen_ne_fun continuous_snd.snd continuous_const).inter
    (isOpen_ne_fun (smooth_partials m).continuous continuous_const)

def Short (m : ℕ) (z w : ℂ) (x : J → ℂ) :=
  Inside (field m) (safeRegion m J) (w-z,z,x)

theorem short_open (m : ℕ) (J : Type u) [Fintype J] :
    IsOpen {p : State J | Short m p.1 p.2.1 p.2.2} :=
  (Inside.isOpen (field m) (safe_open m J)).preimage
    ((continuous_snd.fst.sub continuous_fst).prodMk (continuous_fst.prodMk continuous_snd.snd))

theorem short_self (hg : partials m z x ≠ 0) (hx : x ≠ 0) :
    Short m z z x ∧ relay m z z x = x := by
  let q : State J := (0,z,x)
  have hv : field m q = 0 := by
    have e : velocity m 0 z x = 0 := by ext i; simp [velocity]
    exact Prod.ext rfl (Prod.ext rfl e)
  have h : Regular (field m) q (fun _ ↦ q) := by
    refine ⟨⟨rfl,fun t _ ↦ ?_⟩,fun _ _ ↦ smooth_point hg⟩
    rw [hv]
    exact (hasDerivAt_const t q).hasDerivWithinAt
  rw [Short,relay,sub_self]
  refine ⟨⟨_,h,fun _ _ ↦ ⟨hx,hg⟩⟩,?_⟩
  exact congrArg (fun p : State J ↦ p.2.2) h.endpoint


namespace Short

theorem continuous (h : Short m z w x) :
    ContinuousAt (fun p : State J ↦ relay m p.1 p.2.1 p.2.2) (z,w,x) := by
  let k : State J → State J := fun p ↦ (p.2.1-p.1,p.1,p.2.2)
  have hk : Continuous k :=
    (continuous_snd.fst.sub continuous_fst).prodMk (continuous_fst.prodMk continuous_snd.snd)
  have h' : ContinuousAt (endpoint (field m)) (k (z,w,x)) :=
    (Inside.admits h).continuous
  exact (h'.comp (hk.continuousAt (x:=(z,w,x)))).snd.snd

end Short

end Hypersurface

end BUFM.Transport
end

end


-- ShortValues
section


/-! # Regular endpoints on singular fibres and change of representative -/

noncomputable section
namespace BUFM.Transport
open Set Filter Metric Topology Function
open scoped NNReal Classical ContDiff
universe u v w
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 430000
namespace Hypersurface
open scoped ComplexConjugate
variable {m : ℕ} {J : Type u} [Fintype J] {x : J → ℂ} {z a : ℂ}

variable {w : ℂ}
namespace Short

theorem values (h : Short m z w x) (he : form m z x = 0) :
    form m w (relay m z w x) = 0 ∧ relay m z w x ≠ 0 := by
  let g := liftPath m (w-z) z x
  have hr : Regular (field m) (w-z,z,x) g := (Inside.admits h).runs
  have hs : MapsTo g times (safeRegion m J) := Inside.remains h
  have h₀ : (0:ℝ) ∈ times := ⟨le_rfl,zero_le_one⟩
  have h₁ : (1:ℝ) ∈ times := ⟨zero_le_one,le_rfl⟩
  have ha : (g 0).1 = w-z := by rw [hr.init]
  have ht : (g 0).2.1 = travel (w-z) z 0 := by rw [hr.init]; simp [travel]
  have hw : (g 1).2.1 = w := by
    simpa [travel] using (affine (convex_Icc _ _) hr.velocity h₀ ha ht 1 h₁).2
  have hd : ∀ s ∈ times, HasDerivWithinAt (fun t ↦ sectionValue m (g t)) 0 times s := by
    intro s ht
    obtain ⟨_,hu,hy⟩ := parts (hr.velocity s ht)
    have e := derive_form (u:=fun r ↦ (g r).2.1) (y:=fun r ↦ (g r).2.2) m hu hy
    rw [projects_point (hs ht).2,sub_self,mul_zero] at e
    exact e
  have e := unchanged (convex_Icc _ _) hd h₀ 1 h₁
  rw [hr.init,sectionValue,hw] at e
  exact ⟨e.trans he,(hs h₁).1⟩

theorem scaled [NeZero m] (hc : Fintype.card J = m) (h : Short m z w x)
    {c : ℂ} (hn : c ≠ 0) : Short m z w (c • x) ∧
    relay m z w (c • x) = c • relay m z w x := by
  let g := liftPath m (w-z) z x
  have hr : Regular (field m) (w-z,z,x) g := (Inside.admits h).runs
  have hs : MapsTo g times (safeRegion m J) := Inside.remains h
  have hf : MapsTo (fun s ↦ scale c (g s)) times (safeRegion m J) := by
    intro t ht
    refine ⟨smul_ne_zero hn (hs ht).1,?_⟩
    change partials m (g t).2.1 (c • (g t).2.2) ≠ 0
    rw [partials_homogeneous hc]
    exact smul_ne_zero (pow_ne_zero _ hn) (hs ht).2
  have e : Regular (field m) (w-z,z,c • x) (fun s ↦ scale c (g s)) :=
    ⟨⟨congrArg (scale c) hr.init,fun t ht ↦ scales_deriv hc hn (hr.velocity t ht)⟩,
      fun _ ht ↦ smooth_point (hf ht).2⟩
  exact ⟨⟨_,e,hf⟩,congrArg (fun q : State J ↦ q.2.2) e.endpoint⟩

end Short

end Hypersurface

end BUFM.Transport
end

end


-- LocalProjection
section



/-! # The full and local returns have the same radial projection -/

noncomputable section
namespace BUFM.Singular
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
universe u v w
open scoped RealInnerProductSpace
namespace Pair
open BUFM.Dwork.DualPair.Integral.NodalOrbit.Morse
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {I : Type v} {X : Type w} [TopologicalSpace X] {n : ℕ}
    {d : I → X ≃ₜ X} (T : SymmetricReturn d)
    (h : ∃ i, ∀ x, d i x = x) (P : NormalChart E T.U n)

theorem radial_local (hp : P.radial ⟨T.full,T.full.continuous⟩) :
    P.radial ⟨T.cut h,(T.cut h).continuous⟩ := by
  intro z
  obtain ⟨y,hy,he⟩ := hp z
  refine ⟨y,hy.trans ?_,he⟩
  exact (if_pos (P.chart z).prop).symm

end Pair

end BUFM.Singular

end
end


-- NearSlit
section


/-! # Small circles meeting only the designated slit -/

noncomputable section
namespace BUFM.Singular
open Filter Set Topology
open scoped Classical
set_option maxHeartbeats 3600000
universe u v w
open Pair.Rotation
open scoped unitInterval
variable {T : Type u} {ζ : T → ℂ} {i : T} {r : ℝ}

def Clearance (ζ : T → ℂ) (i : T) (r : ℝ) : Prop :=
  0 < r ∧ r < 1 ∧ ∀ j, i ≠ j → r < 1 - (1 / ζ j).re

theorem clearance_small [Finite T] (h : ∀ j, i ≠ j → (1 / ζ j).re < 1) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), Clearance ζ i r := by
  have a : ∀ᶠ r in 𝓝 (0:ℝ), ∀ j, i ≠ j → r < 1 - (1 / ζ j).re := by
    refine Filter.eventually_all.mpr (fun j ↦ ?_)
    by_cases e : i = j
    · exact Filter.Eventually.of_forall (fun _ he ↦ (he e).elim)
    exact (gt_mem_nhds (sub_pos.mpr (h j e)) : ∀ᶠ r in 𝓝 (0:ℝ), r < 1 - (1 / ζ j).re).mono
      fun _ ha _ ↦ ha
  exact (eventually_mem_nhdsWithin.and
    (((gt_mem_nhds (show (0:ℝ)<1 by norm_num) : ∀ᶠ r in 𝓝 (0:ℝ), r < 1).and a).filter_mono
      nhdsWithin_le_nhds))

structure NearSlit (ζ : T → ℂ) (i : T) where
  radius : ℝ
  small : Clearance ζ i radius
  axis : ζ i = 1
  norm : ∀ j, ‖ζ j‖ = 1

namespace NearSlit
variable (B : NearSlit ζ i)

def z (s : I) := diskAtOne B.radius (circlePoint s)

theorem continuous_z : Continuous B.z := (diskAtOne _).continuous.comp circle_continuous

theorem other (s : I) (j : T) (e : i ≠ j) : (B.z s / ζ j).re < 1 :=
  avoids_other B.small.1 (B.norm j) (B.small.2.2 _ e) _

theorem main (s : I) (h : s ≤ early ∨ late ≤ s) :
    ∀ j, (B.z s / ζ j).re < 1 ∨ (B.z s / ζ j).im ≠ 0 := by
  intro j
  by_cases e : i = j
  · subst j
    rw [B.axis,div_one]
    rcases h with g|g
    · rcases s.prop.1.eq_or_lt with w|w
      · have hs : s = 0 := Subtype.ext w.symm
        rw [hs]
        exact Or.inl (starting B.small.1)
      exact Or.inr (initial_arc B.small.1 g w).ne
    rcases s.prop.2.eq_or_lt with w|w
    · have hs : s = 1 := Subtype.ext w
      rw [hs,z,←circle_closed]
      exact Or.inl (starting B.small.1)
    exact Or.inr (final_arc B.small.1 g w).ne'
  exact Or.inl (B.other _ _ e)

theorem side (s : I) (h : early ≤ s) (g : s ≤ late) :
    1 < (B.z s / ζ i).re ∧ ∀ j : {j // i ≠ j}, (B.z s / ζ j.val).re < (B.z s / ζ i).re := by
  rw [B.axis,div_one]
  have w := middle_arc B.small.1 h g
  exact ⟨w,fun j ↦ (B.other _ _ j.prop).trans w⟩

theorem low : (B.z early / ζ i).im < 0 := by
  rw [B.axis,div_one]
  exact initial_arc B.small.1 le_rfl (show 0 < (1:ℝ)/2 by norm_num)

theorem high : 0 < (B.z late / ζ i).im := by
  rw [B.axis,div_one]
  exact final_arc B.small.1 le_rfl (show (4:ℝ)/5 < 1 by norm_num)

end NearSlit

end BUFM.Singular
end
end


-- TubeInvolution
section


/-! # The signed normal rotation and its boundary values -/

noncomputable section
namespace BUFM.Singular
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
universe u v w
open scoped RealInnerProductSpace
namespace Pair
open BUFM.Dwork.DualPair.Integral.NodalOrbit.Morse
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Tube
variable {r a : ℝ}
def edge (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (r : ℝ) :
    Set (Fibre E r) := {z | ‖z.val.2‖ = r}

def puncture (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (r : ℝ) :
    Set (Fibre E r) := {z | z.val.2 ≠ 0}


variable (hr : 0 < r) (ha : a^2 = 1)

include ha in
theorem length_sign (y : E) : ‖(-a) • y‖ = ‖y‖ := by
  have h : |a| = 1 := by rw [← Real.sqrt_sq_eq_abs,ha,Real.sqrt_one]
  rw [norm_smul,norm_neg,Real.norm_eq_abs,h,one_mul]

def reverse (ha : a^2 = 1) : C(Fibre E r,Fibre E r) where
  toFun z := ⟨(z.val.1,(-a) • z.val.2),by rw [length_sign ha,z.prop.1],
    by rw [real_inner_smul_right,z.prop.2.1,mul_zero],
    by rw [length_sign ha]; exact z.prop.2.2⟩
  continuous_toFun := (continuous_subtype_val.fst.prodMk
    (continuous_const.smul continuous_subtype_val.snd)).subtype_mk _

theorem twice (z : Fibre E r) : reverse ha (reverse ha z) = z := by
  apply Subtype.ext
  change (z.val.1,(-a) • (-a) • z.val.2) = z.val
  rw [smul_smul,neg_mul_neg,← sq,ha,one_smul]

def signed (hr : 0 < r) (ha : a^2 = 1) : C(Fibre E r,Fibre E r) :=
  (reverse ha).comp ((⟨Rotation.twist E hr,(Rotation.twist E hr).continuous⟩ : C(Fibre E r,Fibre E r)).comp (reverse ha))

theorem fixed_edge : Fixed (edge E r) (signed hr ha) := by
  intro z hz
  change reverse ha (Rotation.twist E hr (reverse ha z)) = z
  rw [Rotation.rim_fixed hr,twice]
  change ‖(-a) • z.val.2‖ = r
  rw [length_sign ha]
  exact hz

theorem projection (z : Fibre E r) :
    (axis (signed hr ha z)).val = Tangent.projected a z := by
  change (axis (Rotation.twist E hr (reverse ha z))).val = _
  rw [Rotation.projection]
  change (2 * (‖(-a) • z.val.2‖/r)^2 - 1) • (axis z).val +
      (-1 * 2 * Real.sqrt (1-(‖(-a) • z.val.2‖/r)^2) / r) • (-a) • z.val.2 = _
  rw [length_sign ha,smul_smul]
  unfold Tangent.projected
  congr 2 <;> ring

end Tube

end Pair

end BUFM.Singular

end
end


-- RadialStretch
section


/-! # Radial expansion on the punctured disk bundle -/

noncomputable section
namespace BUFM.Singular
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
universe u v w
open scoped RealInnerProductSpace
namespace Pair
open BUFM.Dwork.DualPair.Integral.NodalOrbit.Morse
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Tube
open unitInterval
variable {r : ℝ}
local notation "T" => (puncture E r)

def factor (t : I) (z : T) := 1 + t.val * (r - ‖z.val.val.2‖) / ‖z.val.val.2‖

theorem norm_pos (z : T) : 0 < ‖z.val.val.2‖ := norm_pos_iff.mpr z.prop

theorem factor_pos (t : I) (z : T) : 0 < factor t z :=
  add_pos_of_pos_of_nonneg zero_lt_one
    (div_nonneg (mul_nonneg t.prop.1 (sub_nonneg.mpr z.val.prop.2.2)) (norm_nonneg _))

def lateral (t : I) (z : T) := factor t z • z.val.val.2

theorem radius_at (t : I) (z : T) :
    ‖lateral t z‖ = ‖z.val.val.2‖ + t.val * (r - ‖z.val.val.2‖) := by
  rw [lateral,norm_smul,Real.norm_eq_abs,abs_of_pos (factor_pos t z),factor,
    add_mul,one_mul,div_mul_cancel₀ _ (norm_pos z).ne']

theorem lateral_bound (t : I) (z : T) : ‖lateral t z‖ ≤ r := by
  rw [radius_at,← le_sub_iff_add_le']
  exact mul_le_of_le_one_left (sub_nonneg.mpr z.val.prop.2.2) t.prop.2

theorem lateral_ne (t : I) (z : T) : lateral t z ≠ 0 :=
  smul_ne_zero (factor_pos t z).ne' z.prop

theorem continuous_lateral : Continuous fun p : I × T ↦ lateral p.1 p.2 := by
  have hy : Continuous fun p : I × T ↦ p.2.val.val.2 :=
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)).snd
  exact (continuous_const.add (((continuous_subtype_val.comp continuous_fst).mul
    (continuous_const.sub hy.norm)).div hy.norm (fun p ↦ (norm_pos p.2).ne'))).smul hy

def stretch (t : I) (z : T) : T :=
  ⟨⟨(length (lateral t z) • (axis z.val).val,lateral t z),norm_length _ _,
    by
      change ⟪length (lateral t z) • (‖z.val.val.1‖⁻¹ • z.val.val.1),factor t z • z.val.val.2⟫ = 0
      rw [inner_smul_left,inner_smul_left,inner_smul_right,z.val.prop.2.1,
        mul_zero,mul_zero,mul_zero],
    lateral_bound t z⟩,lateral_ne t z⟩

theorem continuous_stretch : Continuous fun p : I × T ↦ stretch p.1 p.2 := by
  have hy := continuous_lateral (E:=E) (r:=r)
  have hl : Continuous fun p : I × T ↦ length (lateral p.1 p.2) :=
    (continuous_const.add (hy.norm.pow 2)).sqrt
  exact (((hl.smul (continuous_subtype_val.comp (axis.continuous.comp
    (continuous_subtype_val.comp continuous_snd)))).prodMk hy).subtype_mk _).subtype_mk _

end Tube

end Pair

end BUFM.Singular

end
end


-- FiniteRootList
section



/-! # Finiteness of an injective list of diagonal coordinate actions -/

noncomputable section
namespace BUFM.Singular.Fermat
open scoped Classical
universe u v
variable {m : ℕ} [NeZero m] {J : Type u} [Fintype J] {I : Type v}

theorem Root.finite_index {d : I → Root m J} (hd : Function.Injective d) : Finite I := by
  let f : I → J → rootsOfUnity m ℂ := fun i j ↦
    ⟨Units.mk0 _ ((d i).nonzero j),(mem_rootsOfUnity' _ _).mpr ((d i).prop j)⟩
  refine Finite.of_injective f ?_
  intro i k h
  exact hd (Subtype.ext (funext fun j ↦ congrArg (fun a : rootsOfUnity m ℂ ↦ a.val.val)
    (congrFun h j)))

end BUFM.Singular.Fermat
end

end


-- AlexanderWhitneyFaces
section


/-! # The six face identities of the Alexander–Whitney diagonal -/
noncomputable section
namespace BUFM.Singular.Integral
open Finset Module
open scoped Classical
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 300000
universe u v w

variable {X : Type u} {Y : Type v} {U : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace U] {n : ℕ}
open FreeAbelianGroup
variable {p q r : ℕ}

def front (h : p+q=r) : C(Simplex p,Simplex r) :=
  affine (fun j ↦ ⟨j.val,by omega⟩)

def back (h : p+q=r) : C(Simplex q,Simplex r) :=
  affine (fun j ↦ ⟨p+j.val,by omega⟩)

def early (h : p+q=r) (i : Fin (p+1)) : Fin (r+2) := ⟨i.val,by omega⟩

def late (h : p+q=r) (i : Fin (q+1)) : Fin (r+2) := ⟨p+1+i.val,by omega⟩

theorem firstStep (h : p+q=r) : p+1+q=r+1 := by omega
theorem lastStep (h : p+q=r) : p+(q+1)=r+1 := by omega

theorem early_front (h : p+q=r) (i : Fin (p+1)) :
    (face (early h i)).comp (front h) =
      (front (firstStep h)).comp (face i.castSucc) := by
  simp only [front,back,face,affine_comp]
  congr 1

theorem early_back (h : p+q=r) (i : Fin (p+1)) :
    (face (early h i)).comp (back h) =
      back (firstStep h) := by
  simp only [front,back,face,affine_comp]
  congr 1
  funext k
  apply Fin.ext
  simp only [Function.comp_apply,skipIndex,early,late,Fin.coe_castSucc,Fin.val_succ,
    Fin.val_last,Fin.val_zero]
  split_ifs <;> omega

theorem late_front (h : p+q=r) (i : Fin (q+1)) :
    (face (late h i)).comp (front h) =
      front (lastStep h) := by
  simp only [front,back,face,affine_comp]
  congr 1
  funext k
  apply Fin.ext
  simp only [Function.comp_apply,skipIndex,early,late,Fin.coe_castSucc,Fin.val_succ,
    Fin.val_last,Fin.val_zero]
  split_ifs <;> omega

theorem late_back (h : p+q=r) (i : Fin (q+1)) :
    (face (late h i)).comp (back h) =
      (back (lastStep h)).comp (face i.succ) := by
  simp only [front,back,face,affine_comp]
  congr 1
  funext k
  apply Fin.ext
  simp only [Function.comp_apply,skipIndex,early,late,Fin.coe_castSucc,Fin.val_succ,
    Fin.val_last,Fin.val_zero]
  split_ifs <;> omega

theorem extra_front (h : p+q=r) :
    (front (firstStep h)).comp (face (Fin.last (p+1))) =
      front (lastStep h) := by
  simp only [front,back,face,affine_comp]
  congr 1
  funext k
  apply Fin.ext
  simp only [Function.comp_apply,skipIndex,early,late,Fin.coe_castSucc,Fin.val_succ,
    Fin.val_last,Fin.val_zero]
  split_ifs <;> omega

theorem extra_back (h : p+q=r) :
    (back (lastStep h)).comp (face 0) =
      back (firstStep h) := by
  simp only [front,back,face,affine_comp]
  congr 1
  funext k
  apply Fin.ext
  simp only [Function.comp_apply,skipIndex,early,late,Fin.coe_castSucc,Fin.val_succ,
    Fin.val_last,Fin.val_zero]
  split_ifs <;> omega


end BUFM.Singular.Integral
end

end


-- OrientedSum
section


/-! # Joining adjacent alternating face sums in arbitrary abelian groups -/
noncomputable section
namespace BUFM.Singular.Integral
open Finset Module
open scoped Classical
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 300000
universe u v w

variable {X : Type u} {Y : Type v} {U : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace U] {n : ℕ}
open FreeAbelianGroup
variable {p q r : ℕ}

variable {M : Type u} [AddCommGroup M]

theorem join_sum (h : p+q=r) (f : Fin r → M) :
    ∑ i, f i = (∑ i : Fin p, f ⟨i.val,by omega⟩) +
      ∑ i : Fin q, f ⟨p+i.val,by omega⟩ := by
  subst r
  exact Fin.sum_univ_add f

theorem oriented_sum (h : p+q=r) (f : Fin (r+2) → M)
    (a : Fin (p+2) → M) (b : Fin (q+2) → M)
    (ha : ∀ i, f (early h i) = a i.castSucc)
    (hb : ∀ i, f (late h i) = b i.succ)
    (hab : a (Fin.last (p+1)) = b 0) :
    ∑ i, sign i.val • f i =
      (∑ i, sign i.val • a i) + sign p • (∑ i, sign i.val • b i) := by
  have hj := join_sum (show p+1+(q+1)=r+2 by omega) (fun i ↦ sign i.val • f i)
  rw [hj,Fin.sum_univ_castSucc (fun i ↦ sign i.val • a i),
    Fin.sum_univ_succ (fun i ↦ sign i.val • b i)]
  have ht (i : Fin (q+1)) : sign (p+1+i.val) = sign p * sign i.succ.val := by
    rw [sign,sign,sign,← pow_add,Fin.val_succ,show p+1+i.val=p+(i.val+1) by omega]
  unfold early at ha
  unfold late at hb
  simp only [ha,hb,Fin.val_last,Fin.coe_castSucc,hab,Fin.val_zero,
      show sign 0 = 1 from rfl,one_smul,sign_succ p,neg_smul,smul_add,smul_sum,
      ht,mul_smul]
  abel


end BUFM.Singular.Integral
end

end


-- SignedReversal
section


/-! # Signed order reversal on integral singular chains -/
noncomputable section
namespace BUFM.Singular.Integral
open Finset Module
open scoped Classical
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 300000
universe u v w

variable {X : Type u} {Y : Type v} {U : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace U] {n : ℕ}
open FreeAbelianGroup

def parity : ℕ → ℤ
  | 0 => 1
  | n+1 => sign (n+1) * parity n

theorem parity_sq (n : ℕ) : parity n * parity n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [parity,mul_mul_mul_comm,ih,sign_sq,mul_one]

theorem parity_twice (n : ℕ) : parity (n+n) = sign n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show n.succ+n.succ = n+n+1+1 by omega,parity,parity,ih,sign_succ (n+n+1),← mul_assoc,
        neg_mul,sign_sq,neg_one_mul,sign_succ]

theorem parity_rev (i : Fin (n+2)) :
    parity (n+1) * sign i.val = sign i.rev.val * parity n := by
  have ha : sign (n+1) = sign i.rev.val * sign i.val := by
    rw [sign,sign,sign,← pow_add,show i.rev.val + i.val = n+1 by rw [Fin.val_rev]; omega]
  rw [parity,ha,mul_right_comm _ (parity n),mul_assoc (sign i.rev.val),sign_sq,mul_one]

theorem rev_skip (i : Fin (n+2)) :
    Fin.rev ∘ skipIndex i = skipIndex i.rev ∘ Fin.rev := by
  funext j
  apply Fin.ext
  simp only [Function.comp_apply,skipIndex,Fin.val_rev]
  split_ifs <;> omega

def flipOrder (n : ℕ) : C(Simplex n,Simplex n) := affine Fin.rev

theorem flip_face (i : Fin (n+2)) :
    (flipOrder (n+1)).comp (face i) = (face i.rev).comp (flipOrder n) := by
  rw [flipOrder,face,face,flipOrder,affine_comp,affine_comp,rev_skip]

def turn (n : ℕ) : Chain X n →+ Chain X n :=
  parity n • FreeAbelianGroup.map (fun s ↦ s.comp (flipOrder n))

theorem turn_of (s : C(Simplex n,X)) :
    turn n (of s) = parity n • of (s.comp (flipOrder n)) := rfl

theorem boundary_turn (c : Chain X (n+1)) :
    boundary n (turn (n+1) c) = turn n (boundary n c) := by
  have h : (boundary n).comp (turn (X:=X) (n+1)) = (turn n).comp (boundary n) := by
    apply FreeAbelianGroup.lift.ext
    intro s
    simp only [AddMonoidHom.comp_apply,turn_of,map_zsmul,boundary_simplex,smul_sum,map_sum]
    refine Fintype.sum_equiv Fin.revPerm _ _ ?_
    intro i
    change _ = sign i.rev.val • parity n • of ((s.comp (face i.rev)).comp (flipOrder n))
    rw [smul_smul,parity_rev,smul_smul,ContinuousMap.comp_assoc,flip_face,ContinuousMap.comp_assoc]
  exact DFunLike.congr_fun h c


end BUFM.Singular.Integral
end

end
