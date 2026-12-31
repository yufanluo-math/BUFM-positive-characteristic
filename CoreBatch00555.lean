import CoreBatch00544
import BUFM.JacobianPoints
import CoreBatch00306
import Mathlib.Algebra.Field.ULift
import BUFM.TateDual
import BUFM.OneCocycles
import Mathlib.FieldTheory.Finiteness
import BUFM.UniversalVariables


-- Extended755.E188
section


/-! # Integral representatives in a fixed coordinate box. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LatticeCount.IntegerBox
universe u
open NumberField Module
open scoped NumberField BigOperators Matrix Classical
variable {L ι : Type u} [Field L] [NumberField L] [Fintype ι] [Nonempty ι]
set_option maxHeartbeats 3500000

omit [Nonempty ι] in
theorem representative {n : ℕ} (hn : 0 < n) (x : ι → 𝓞 L) :
    ∃ a : Labels L ι → ℕ, (∀ i, a i < n) ∧
      ∃ t : ι → 𝓞 L, x = integral (fun i ↦ (a i : ℤ)) + (n:ℤ) • t := by
  let e := (basis L ι).equivFun
  let a := fun i ↦ (e x i % (n:ℤ)).toNat
  let t := fun i ↦ e x i / (n:ℤ)
  have hp : 0 < (n:ℤ) := by exact_mod_cast hn
  have he (i) : (a i : ℤ) = e x i % (n:ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne')
  refine ⟨a,fun i ↦ ?_, e.symm t, ?_⟩
  · exact_mod_cast ((he i).trans_lt (Int.emod_lt_of_pos _ hp))
  · apply e.injective
    rw [map_add, map_smul]
    change e x = e (e.symm _) + (n:ℤ) • e (e.symm t)
    rw [e.apply_symm_apply,e.apply_symm_apply]
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, he, t]
    exact (Int.emod_add_ediv _ _).symm

def asVector (a : Labels L ι → ℕ) : ι → 𝓞 L := integral (fun i ↦ (a i : ℤ))

omit [Nonempty ι] in
theorem read_diff (a b : Labels L ι → ℕ) (j : ι) :
    realize (vectors L ι) (diff a b) j = (asVector a j:L) - (asVector b j:L) := by
  rw [integral_coord]
  have h : integral (diff a b) = asVector a - asVector b :=
    map_sub (basis L ι).equivFun.symm (fun i ↦ (a i : ℤ)) (fun i ↦ (b i : ℤ))
  rw [h, Pi.sub_apply]
  exact map_sub (algebraMap (𝓞 L) L) _ _

end BUFM.PositiveBG.LatticeCount.IntegerBox

end
end


-- Extended755.E189
section


/-! # Integral columns over a product of rings. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LatticeCount
universe u
open NumberField Matrix IntegerBox
open scoped NumberField BigOperators Matrix Classical
variable {L R ι : Type u} [Field L] [NumberField L] [CommRing R]
  [Fintype ι] [DecidableEq ι]
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000

/-- The properties of the integral finite adeles used in the simultaneous
reduction of columns. -/
structure IntegralModel (L R : Type u) [Field L] [NumberField L] [CommRing R] where
  embed : L →+* R
  O : Subring R
  integer : ∀ x : 𝓞 L, embed x ∈ O
  descend : ∀ x : L, embed x ∈ O → IsIntegral ℤ x
  approximate : ∀ n : ℕ, 0 < n → ∀ y ∈ O, ∃ a : 𝓞 L, ∃ u ∈ O,
    y = embed a + (n:R) * u

end BUFM.PositiveBG.LatticeCount

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LatticeCount
universe u
open NumberField Matrix IntegerBox
open scoped NumberField BigOperators Matrix Classical
variable {L R ι : Type u} [Field L] [NumberField L] [CommRing R]
  [Fintype ι] [DecidableEq ι]
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000

namespace IntegralModel
variable (D : IntegralModel L R)

def ivec (v : ι → R) : Prop := ∀ i, v i ∈ D.O

def imat (M : Matrix ι ι R) : Prop := ∀ i j, M i j ∈ D.O

def scaled (d : ℕ) (M : Matrix ι ι R) : Prop := ∀ i j, (d:R)*M i j ∈ D.O

def lift (a : ι → 𝓞 L) : ι → R := fun j ↦ D.embed (a j)

def lattice (X : GL ι R) (x : ι → L) : Prop := D.ivec (X.val *ᵥ (D.embed ∘ x))

omit [DecidableEq ι] [Fintype ι] in
theorem lift_mem (a : ι → 𝓞 L) : D.ivec (D.lift a) := fun j ↦ D.integer (a j)

omit [DecidableEq ι] [Fintype ι] in
theorem sub_mem {v w : ι → R} (hv : D.ivec v) (hw : D.ivec w) :
    D.ivec (v-w) := fun j ↦ D.O.sub_mem (hv j) (hw j)

omit [DecidableEq ι] in
theorem scaled_mul {d : ℕ} {M : Matrix ι ι R} (hm : D.scaled d M)
    {a : ι → R} (ha : D.ivec a) : D.ivec ((d:R) • (M *ᵥ a)) := by
  intro i
  change (d:R) * ∑ j, M i j * a j ∈ D.O
  rw [Finset.mul_sum]
  apply D.O.sum_mem
  intro j _
  rw [← mul_assoc]
  exact D.O.mul_mem (hm i j) (ha j)

end IntegralModel
end BUFM.PositiveBG.LatticeCount

end
end


-- Extended755.E190
section


/-! # A residue vector in integral coordinates modulo the square of the denominator. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LatticeCount
universe u
open NumberField Matrix IntegerBox
open scoped NumberField BigOperators Matrix Classical
variable {L R ι : Type u} [Field L] [NumberField L] [CommRing R]
  [Fintype ι] [DecidableEq ι]
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000

namespace IntegralModel
variable (D : IntegralModel L R)

omit [DecidableEq ι] [Fintype ι] in
theorem approximate_vec {n : ℕ} (hn : 0 < n) {y : ι → R} (hy : D.ivec y) :
    ∃ a : ι → 𝓞 L, ∃ u, D.ivec u ∧ y = D.lift a + (n:R) • u := by
  choose a u hu e using fun i ↦ D.approximate n hn (y i) (hy i)
  exact ⟨a,u,hu,funext e⟩

omit [DecidableEq ι] in
theorem reduced_vec {n : ℕ} (hn : 0 < n) {y : ι → R} (hy : D.ivec y) :
    ∃ a : Labels L ι → ℕ, (∀ i, a i < n) ∧ ∃ u, D.ivec u ∧
      y = D.lift (asVector a) + (n:R) • u := by
  obtain ⟨x,w,hw,he⟩ := D.approximate_vec hn hy
  obtain ⟨a,ha,t,ht⟩ := representative hn x
  refine ⟨a,ha,D.lift t + w,fun j ↦ D.O.add_mem (D.integer (t j)) (hw j),?_⟩
  rw [he,ht,smul_add, ← add_assoc]
  congr 1
  funext j
  change D.embed (algebraMap (𝓞 L) L (asVector a j + (n:ℤ) • t j)) = _
  rw [map_add,map_zsmul,map_add,map_zsmul,natCast_zsmul,nsmul_eq_mul]
  rfl

end IntegralModel
end BUFM.PositiveBG.LatticeCount

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LatticeCount
universe u
open NumberField Matrix IntegerBox
open scoped NumberField BigOperators Matrix Classical
variable {L R ι : Type u} [Field L] [NumberField L] [CommRing R]
  [Fintype ι] [DecidableEq ι]
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000

namespace IntegralModel
variable (D : IntegralModel L R)

def fractionVec (d : ℕ) (a : Labels L ι → ℕ) : ι → R :=
  D.embed (d:L)⁻¹ • D.lift (asVector a)

theorem cancel_d {d : ℕ} (hd : 0 < d) : D.embed (d:L)⁻¹ * (d:R) = 1 := by
  have hn : (d:L) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [← map_natCast D.embed, ← map_mul,inv_mul_cancel₀ hn,map_one]

omit [DecidableEq ι] in
theorem frac_diff (d : ℕ) (a b : Labels L ι → ℕ) :
    D.embed ∘ short L (vectors L ι) d (diff a b) =
      D.fractionVec d a - D.fractionVec d b := by
  funext j
  simp only [Function.comp_apply, short, Pi.smul_apply,smul_eq_mul,read_diff, map_sub,
    map_mul, mul_sub, fractionVec, lift, Pi.sub_apply]

omit [DecidableEq ι] in
theorem reduce_at_square {d : ℕ} (hd : 0 < d) {v : ι → R} (hv : D.ivec ((d:R) • v)) :
    ∃ a : Labels L ι → ℕ, (∀ i, a i < d*d) ∧ ∃ u, D.ivec u ∧
      v = D.fractionVec d a + (d:R) • u := by
  have h : D.ivec ((d:R) • v) := hv
  obtain ⟨a,ha,u,hu,e⟩ := D.reduced_vec (Nat.mul_pos hd hd) h
  refine ⟨a,ha,u,hu,?_⟩
  have t := congrArg (fun z : ι → R ↦ D.embed (d:L)⁻¹ • z) e
  simp only [smul_smul, smul_add, Nat.cast_mul, ← mul_assoc, D.cancel_d hd, one_mul, one_smul] at t
  exact t

end IntegralModel
end BUFM.PositiveBG.LatticeCount

end
end


-- Extended755.E191
section


/-! # Reduction data for a matrix and its inverse. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LatticeCount
universe u
open NumberField Matrix IntegerBox
open scoped NumberField BigOperators Matrix Classical
variable {L R ι : Type u} [Field L] [NumberField L] [CommRing R]
  [Fintype ι] [DecidableEq ι]
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000

namespace IntegralModel
variable (D : IntegralModel L R)

theorem backward_mem {d : ℕ} {M : GL ι R} (hm : D.scaled d (M⁻¹).val)
    (a b : Labels L ι → ℕ) {u : ι → R} (hu : D.ivec u)
    (h : M.val *ᵥ D.lift (asVector a) = D.fractionVec d b + (d:R) • u) :
    D.ivec ((M⁻¹).val *ᵥ D.fractionVec d b) := by
  have e : D.fractionVec d b = M.val *ᵥ D.lift (asVector a) - (d:R) • u := by
    rw [h,add_sub_cancel_right]
  rw [e,mulVec_sub,mulVec_mulVec,Units.inv_mul,one_mulVec, mulVec_smul]
  exact D.sub_mem (D.lift_mem _) (D.scaled_mul hm hu)

theorem forward_mem {d : ℕ} (hd : 0 < d) (M : GL ι R) (a b r : Labels L ι → ℕ)
    {u v : ι → R} (hu : D.ivec u) (hv : D.ivec v)
    (ha : M.val *ᵥ D.lift (asVector a) = D.fractionVec d r + (d:R) • u)
    (hb : M.val *ᵥ D.lift (asVector b) = D.fractionVec d r + (d:R) • v) :
    D.lattice M (short L (vectors L ι) d (diff a b)) := by
  unfold lattice
  rw [D.frac_diff, mulVec_sub, fractionVec, fractionVec, mulVec_smul,
    mulVec_smul,ha,hb, ← smul_sub,add_sub_add_left_eq_sub, ← smul_sub,
    smul_smul, D.cancel_d hd,one_smul]
  exact D.sub_mem hu hv

end IntegralModel
end BUFM.PositiveBG.LatticeCount

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LatticeCount
universe u
open NumberField Matrix IntegerBox
open scoped NumberField BigOperators Matrix Classical
variable {L R ι : Type u} [Field L] [NumberField L] [CommRing R]
  [Fintype ι] [DecidableEq ι]
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000

namespace IntegralModel
variable (D : IntegralModel L R)

theorem reduction {d : ℕ} (hd : 0 < d) (M : GL ι R) (hM : D.scaled d M.val)
    (hm : D.scaled d (M⁻¹).val) :
    Nonempty (ReductionData (vectors L ι) (D.lattice M) (D.lattice M⁻¹)) := by
  choose r hr u hu he using fun a : Labels L ι → ℕ ↦
    D.reduce_at_square hd (D.scaled_mul hM (D.lift_mem (asVector a)))
  refine ⟨⟨d,hd,r,hr,?_,?_⟩⟩
  · intro a b
    unfold lattice
    rw [D.frac_diff,mulVec_sub]
    exact D.sub_mem (D.backward_mem hm a _ (hu a) (he a))
      (D.backward_mem hm b _ (hu b) (he b))
  · intro a b hab
    exact D.forward_mem hd M a b _ (hu a) (hu b) (he a) (hab.symm ▸ he b)

end IntegralModel
end BUFM.PositiveBG.LatticeCount

end
end


-- Extended755.E192
section


/-! # Adjoints, isometries and the ratio of two frames of equal Gram matrix. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LatticeCount
universe u
open NumberField Matrix IntegerBox
open scoped NumberField BigOperators Matrix Classical
variable {L R ι : Type u} [Field L] [NumberField L] [CommRing R]
  [Fintype ι] [DecidableEq ι]
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000

def adj (c : R →+* R) (Z : Matrix ι ι R) : Matrix ι ι R :=
  (Z.map c)ᵀ

def orthogonal (c : R →+* R) (X : GL ι R) : Prop :=
  adj c X.val = (X⁻¹).val

omit [DecidableEq ι] in
theorem adj_product (c : R →+* R) (X Y : Matrix ι ι R) :
    adj c (X*Y) = adj c Y * adj c X := by
  rw [adj, Matrix.map_mul, Matrix.transpose_mul]
  rfl

theorem orthogonal.inv {c : R →+* R} {X : GL ι R} (h : orthogonal c X) :
    orthogonal c X⁻¹ := by
  unfold orthogonal at *
  have e := adj_product c X.val (X⁻¹).val
  rw [h, Units.mul_inv] at e
  have he : adj c (1 : Matrix ι ι R) = 1 := by
    rw [adj,Matrix.map_one _ (map_zero c) (map_one c),transpose_one]
  rw [he] at e
  rw [inv_inv]
  calc
    _ = adj c (X⁻¹).val * ((X⁻¹).val * X.val) := by rw [Units.inv_mul,mul_one]
    _ = _ := by rw [← mul_assoc,← e,one_mul]

omit [NumberField L] in
theorem gram_eq (c : L →+* L) (Z : GL ι L) :
    gram c Z = adj c Z.val * Z.val := by
  ext i j
  change ∑ k, Z.val k j * c (Z.val k i) = _
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl (fun k _ ↦ mul_comm _ _)

end BUFM.PositiveBG.LatticeCount

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LatticeCount
universe u
open NumberField Matrix IntegerBox
open scoped NumberField BigOperators Matrix Classical
variable {L R ι : Type u} [Field L] [NumberField L] [CommRing R]
  [Fintype ι] [DecidableEq ι]
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000

omit [DecidableEq ι] in
theorem map_column (c : R →+* R) (M : Matrix ι ι R) (x : ι → R) :
    c ∘ (M *ᵥ x) = M.map c *ᵥ (c ∘ x) := by
  funext i
  change c (∑ j, M i j * x j) = ∑ j, c (M i j) * c (x j)
  simp only [map_sum,map_mul]

theorem preserves_form {c : R →+* R} {X : GL ι R} (h : orthogonal c X) (x y : ι → R) :
    (c ∘ (X.val *ᵥ y)) ⬝ᵥ (X.val *ᵥ x) = (c ∘ y) ⬝ᵥ x := by
  have e : (X.val.map c)ᵀ * X.val = 1 :=
    (congrArg (fun a ↦ a * X.val) h).trans X.inv_val
  rw [map_column, dotProduct_mulVec, vecMul_mulVec, e, vecMul_one]

theorem gram_ratio {c : R →+* R} {g h : GL ι R}
    (e : adj c g.val * g.val = adj c h.val * h.val) : orthogonal c (g * h⁻¹) := by
  have hl : adj c (h⁻¹).val * adj c h.val = 1 := by
    rw [← adj_product,Units.mul_inv,adj, Matrix.map_one _ (map_zero c) (map_one c),transpose_one]
  have he := congrArg (fun m ↦ adj c (h⁻¹).val * m * (g⁻¹).val) e
  simp only [mul_assoc, Units.mul_inv, mul_one] at he
  change adj c (g.val * (h⁻¹).val) = _
  rw [adj_product,he,← mul_assoc,hl,one_mul,_root_.mul_inv_rev, inv_inv]
  rfl

end BUFM.PositiveBG.LatticeCount

end
end


-- Extended755.E193
section


/-! # Integral pairings and a finite list of Gram matrices for the transported frames. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LatticeCount
universe u
open NumberField Matrix IntegerBox
open scoped NumberField BigOperators Matrix Classical
variable {L R ι : Type u} [Field L] [NumberField L] [CommRing R]
  [Fintype ι] [DecidableEq ι]
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000

namespace IntegralModel
variable (D : IntegralModel L R)

variable {c : L →+* L} {σ : R →+* R}

structure Compatible (c : L →+* L) (σ : R →+* R) : Prop where
  extends_scalar : ∀ x, σ (D.embed x) = D.embed (c x)
  integral : ∀ x ∈ D.O, σ x ∈ D.O

omit [DecidableEq ι] in
theorem scalar_inner (h : D.Compatible c σ) (x y : ι → L) :
    D.embed (inner c x y) = (σ ∘ (D.embed ∘ y)) ⬝ᵥ (D.embed ∘ x) := by
  unfold inner
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  change D.embed (x j * c (y j)) = σ (D.embed (y j)) * D.embed (x j)
  rw [map_mul,h.extends_scalar,mul_comm]

theorem integral_on_lattice (h : D.Compatible c σ) {X : GL ι R} (hu : orthogonal σ X)
    (x : ι → L) (hx : D.lattice X x) (y : ι → L) (hy : D.lattice X y) :
    IsIntegral ℤ (inner c x y) := by
  apply D.descend
  rw [D.scalar_inner h,← preserves_form hu]
  exact D.O.sum_mem (fun j _ ↦ D.O.mul_mem (h.integral _ (hy j)) (hx j))

theorem gram_identity (h : D.Compatible c σ) {X : GL ι R} (hu : orthogonal σ X)
    (Z : GL ι L) :
    let M := X * GeneralLinearGroup.map D.embed Z
    adj σ M.val * M.val = D.embed.mapMatrix (gram c Z) := by
  let A := GeneralLinearGroup.map D.embed Z
  have e : adj σ A.val = D.embed.mapMatrix (adj c Z.val) :=
    Matrix.ext (fun _ _ ↦ h.extends_scalar _)
  change adj σ (X.val * A.val) * (X.val * A.val) = _
  unfold orthogonal at hu
  rw [adj_product, hu, mul_assoc, ← mul_assoc (X⁻¹).val, Units.inv_mul, one_mul,
    gram_eq, map_mul, e]
  rfl

end IntegralModel
end BUFM.PositiveBG.LatticeCount

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LatticeCount
universe u
open NumberField Matrix IntegerBox
open scoped NumberField BigOperators Matrix Classical
variable {L R ι : Type u} [Field L] [NumberField L] [CommRing R]
  [Fintype ι] [DecidableEq ι]
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000

namespace IntegralModel
variable (D : IntegralModel L R)

variable {c : L →+* L} {σ : R →+* R}

theorem transported_frame {X : GL ι R} {Z : GL ι L} (hz : ∀ j, D.lattice X (column Z j)) :
    D.imat (X * GeneralLinearGroup.map D.embed Z).val :=
  fun i j ↦ hz j i

theorem frames [Nonempty ι] (h : D.Compatible c σ) (hc : complexConjugation c)
    (φ : L →+* ℂ) :
    ∃ T : Set (Matrix ι ι L), T.Finite ∧ ∀ X : GL ι R, orthogonal σ X →
      ∀ d : ℕ, 0 < d → D.scaled d X.val → D.scaled d (X⁻¹).val →
      ∃ Z : GL ι L, gram c Z ∈ T ∧ D.imat (X * GeneralLinearGroup.map D.embed Z).val := by
  obtain ⟨T,ht,hs⟩ := finite_frame_list (vectors L ι) independent spans hc φ
  refine ⟨T,ht,?_⟩
  intro X hu d hd hx hy
  obtain ⟨r⟩ := D.reduction hd X hx hy
  obtain ⟨Z,hz,he⟩ := hs _ _ (D.integral_on_lattice h hu)
    (fun x e ↦ D.integral_on_lattice h hu.inv x e x e) r
  exact ⟨Z,he,D.transported_frame hz⟩

end IntegralModel
end BUFM.PositiveBG.LatticeCount

end
end


-- Extended755.E194
section


/-! # Gram matrices as units and a common rational denominator. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LatticeCount
universe u
open NumberField Matrix IntegerBox
open scoped NumberField BigOperators Matrix Classical
variable {L R ι : Type u} [Field L] [NumberField L] [CommRing R]
  [Fintype ι] [DecidableEq ι]
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000

theorem common_denominator {J : Type u} [Finite J] (a : J → L) :
    ∃ n : ℕ, 0 < n ∧ ∀ j, IsIntegral ℤ ((n:L) * a j) := by
  letI : Algebra.IsAlgebraic ℤ L :=
    ⟨fun x ↦ (IsFractionRing.isAlgebraic_iff ℤ ℚ L).mpr (Algebra.IsAlgebraic.isAlgebraic x)⟩
  obtain ⟨m,hm,h⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ
    (Set.finite_range a).toFinset
  refine ⟨m.natAbs * m.natAbs, Nat.mul_pos (Int.natAbs_pos.mpr hm) (Int.natAbs_pos.mpr hm),?_⟩
  intro j
  have he := (h (a j) (Set.Finite.mem_toFinset _ |>.mpr (Set.mem_range_self j))).zsmul m
  rw [smul_smul, ← Int.natAbs_mul_self, natCast_zsmul, nsmul_eq_mul] at he
  exact he

def reflected (c : R →+* R) (X : GL ι R) : GL ι R where
  val := adj c X.val
  inv := adj c (X⁻¹).val
  val_inv := by
    rw [← adj_product,Units.inv_mul,adj,Matrix.map_one _ (map_zero c) (map_one c),transpose_one]
  inv_val := by
    rw [← adj_product,Units.mul_inv,adj,Matrix.map_one _ (map_zero c) (map_one c),transpose_one]

def unitGram (c : L →+* L) (Z : GL ι L) := reflected c Z * Z

omit [NumberField L] in
theorem unitGram_val (c : L →+* L) (Z : GL ι L) : (unitGram c Z).val = gram c Z :=
  (gram_eq c Z).symm

end BUFM.PositiveBG.LatticeCount

end
end


-- Extended755.E195
section


/-! # A single denominator for the inverses of all transported frames. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LatticeCount
universe u
open NumberField Matrix IntegerBox
open scoped NumberField BigOperators Matrix Classical
variable {L R ι : Type u} [Field L] [NumberField L] [CommRing R]
  [Fintype ι] [DecidableEq ι]
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000

namespace IntegralModel
variable (D : IntegralModel L R)

variable {c : L →+* L} {σ : R →+* R}

theorem gram_denominator {T : Set (Matrix ι ι L)} (ht : T.Finite) :
    ∃ b : ℕ, 0 < b ∧ ∀ Z : GL ι L, Z.val ∈ T →
      D.scaled b ((GeneralLinearGroup.map D.embed Z)⁻¹).val := by
  let S : Set (GL ι L) := {Z | Z.val ∈ T}
  have hs : S.Finite :=
    ht.preimage (show Function.Injective (fun Z : GL ι L ↦ Z.val) from
      fun _ _ e ↦ Units.ext e).injOn
  letI := hs.fintype
  obtain ⟨b,hb,he⟩ := common_denominator (fun t : S × ι × ι ↦
    (t.1.val⁻¹).val t.2.1 t.2.2)
  refine ⟨b,hb,?_⟩
  intro Z hz i j
  have hx := D.integer ⟨_, he (⟨Z,hz⟩,i,j)⟩
  change D.embed ((b:L)*(Z⁻¹).val i j) ∈ D.O at hx
  rw [map_mul,map_natCast] at hx
  exact hx

omit [DecidableEq ι] in
theorem scaled_product {d : ℕ} {A B : Matrix ι ι R} (ha : D.scaled d A) (hb : D.imat B) :
    D.scaled d (A * B) := by
  intro i j
  rw [Matrix.mul_apply,Finset.mul_sum]
  apply D.O.sum_mem
  intro l _
  rw [← mul_assoc]
  exact D.O.mul_mem (ha i l) (hb l j)

end IntegralModel
end BUFM.PositiveBG.LatticeCount

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LatticeCount
universe u
open NumberField Matrix IntegerBox
open scoped NumberField BigOperators Matrix Classical
variable {L R ι : Type u} [Field L] [NumberField L] [CommRing R]
  [Fintype ι] [DecidableEq ι]
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000

namespace IntegralModel
variable (D : IntegralModel L R)

variable {c : L →+* L} {σ : R →+* R}

omit [Fintype ι] [DecidableEq ι] in
theorem adj_integral (h : D.Compatible c σ) {M : Matrix ι ι R} (hm : D.imat M) :
    D.imat (adj σ M) := fun i j ↦ h.integral _ (hm j i)

theorem inverse_transport (h : D.Compatible c σ) {X : GL ι R} (hu : orthogonal σ X)
    {Z : GL ι L} {b : ℕ} (hb : D.scaled b ((GeneralLinearGroup.map D.embed (unitGram c Z))⁻¹).val)
    (hm : D.imat (X * GeneralLinearGroup.map D.embed Z).val) :
    D.scaled b ((X * GeneralLinearGroup.map D.embed Z)⁻¹).val := by
  let M := X * GeneralLinearGroup.map D.embed Z
  let A := GeneralLinearGroup.map D.embed (unitGram c Z)
  have e : adj σ M.val * M.val = A.val := by
    change _ = D.embed.mapMatrix (unitGram c Z).val
    rw [unitGram_val]
    exact D.gram_identity h hu Z
  have he : (M⁻¹).val = (A⁻¹).val * adj σ M.val := by
    calc
      _ = ((A⁻¹).val * (adj σ M.val * M.val)) * (M⁻¹).val := by
        rw [e,Units.inv_mul,one_mul]
      _ = _ := by rw [mul_assoc, mul_assoc, Units.mul_inv, mul_one]
  change D.scaled b (M⁻¹).val
  rw [he]
  exact D.scaled_product hb (D.adj_integral h hm)

end IntegralModel
end BUFM.PositiveBG.LatticeCount

end
end


-- Extended755.E196
section


/-! # Integral quotients of frames of the same residue. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LatticeCount
universe u
open NumberField Matrix IntegerBox
open scoped NumberField BigOperators Matrix Classical
variable {L R ι : Type u} [Field L] [NumberField L] [CommRing R]
  [Fintype ι] [DecidableEq ι]
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000

namespace IntegralModel
variable (D : IntegralModel L R)

variable {c : L →+* L} {σ : R →+* R}

abbrev Colours (L ι : Type u) [Field L] [NumberField L] [Fintype ι] (b : ℕ) :=
  ι → Labels L ι → Fin b

def hasColour {b : ℕ} (M : Matrix ι ι R) (t : Colours L ι b) : Prop :=
  ∀ i j, ∃ r ∈ D.O, M i j =
    D.lift (asVector (fun a ↦ (t j a).val)) i + (b:R) * r

omit [DecidableEq ι] in
theorem colour {b : ℕ} (hb : 0 < b) {M : Matrix ι ι R} (hm : D.imat M) :
    ∃ t : Colours L ι b, D.hasColour M t := by
  choose a ha r hr he using fun j ↦ D.reduced_vec hb
    (show D.ivec (fun i ↦ M i j) from fun i ↦ hm i j)
  refine ⟨fun j i ↦ ⟨a j i,ha j i⟩,?_⟩
  intro i j
  exact ⟨r j i,hr j i,congrFun (he j) i⟩

end IntegralModel
end BUFM.PositiveBG.LatticeCount

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LatticeCount
universe u
open NumberField Matrix IntegerBox
open scoped NumberField BigOperators Matrix Classical
variable {L R ι : Type u} [Field L] [NumberField L] [CommRing R]
  [Fintype ι] [DecidableEq ι]
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000

namespace IntegralModel
variable (D : IntegralModel L R)

variable {c : L →+* L} {σ : R →+* R}

omit [DecidableEq ι] in
theorem difference {M N : Matrix ι ι R} {b : ℕ} {t : Colours L ι b}
    (hm : D.hasColour M t) (hn : D.hasColour N t) (i j : ι) :
    ∃ r ∈ D.O, M i j - N i j = (b:R) * r := by
  obtain ⟨x,hx,ex⟩ := hm i j
  obtain ⟨y,hy,ey⟩ := hn i j
  refine ⟨x-y,D.O.sub_mem hx hy,?_⟩
  rw [ex,ey,add_sub_add_left_eq_sub, mul_sub]

theorem quotient_integral {M N : GL ι R} {b : ℕ} {t : Colours L ι b}
    (hm : D.hasColour M.val t) (hn : D.hasColour N.val t)
    (hb : D.scaled b (N⁻¹).val) : D.imat (M * N⁻¹).val := by
  have eq : (M * N⁻¹).val = (M.val - N.val) * (N⁻¹).val + 1 := by
    rw [sub_mul, Units.mul_inv, sub_add_cancel]
    rfl
  intro i j
  rw [eq,Matrix.add_apply,Matrix.mul_apply]
  apply D.O.add_mem
  · apply D.O.sum_mem
    intro k _
    obtain ⟨r,hr,he⟩ := D.difference hm hn i k
    rw [Matrix.sub_apply, he, mul_comm _ r, mul_assoc]
    exact D.O.mul_mem hr (hb k j)
  · rw [Matrix.one_apply]
    split
    · exact D.O.one_mem
    · exact D.O.zero_mem

end IntegralModel
end BUFM.PositiveBG.LatticeCount

end
end


-- Extended755.E197
section


/-! # Finitely many representatives from simultaneous control of Gram matrices and residues. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LatticeCount
universe u v
open NumberField Matrix IntegerBox
open scoped NumberField BigOperators Matrix Classical
variable {L R ι : Type u} [Field L] [NumberField L] [CommRing R]
  [Fintype ι] [DecidableEq ι]
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000

namespace IntegralModel
variable (D : IntegralModel L R)

variable {c : L →+* L} {σ : R →+* R}

variable {H : Type v}

def bounded (X : GL ι R) : Prop :=
  ∃ d : ℕ, 0 < d ∧ D.scaled d X.val ∧ D.scaled d (X⁻¹).val

theorem uniform_frames [Nonempty ι] (h : D.Compatible c σ) (hc : complexConjugation c)
    (φ : L →+* ℂ) (X : H → GL ι R)
    (hu : ∀ x, orthogonal σ (X x)) (hd : ∀ x, D.bounded (X x)) :
    ∃ (T : Set (Matrix ι ι L)) (b : ℕ) (Z : H → GL ι L) (t : H → Colours L ι b),
      T.Finite ∧ ∀ x, gram c (Z x) ∈ T ∧
        D.hasColour (X x * GeneralLinearGroup.map D.embed (Z x)).val (t x) ∧
        D.scaled b ((X x * GeneralLinearGroup.map D.embed (Z x))⁻¹).val := by
  obtain ⟨T,ht,hs⟩ := D.frames (ι:=ι) h hc φ
  obtain ⟨b,hb,hq⟩ := D.gram_denominator ht
  choose d hpos hm hn using hd
  choose Z hz he using fun x ↦ hs (X x) (hu x) (d x) (hpos x) (hm x) (hn x)
  choose t hh using fun x ↦ D.colour hb (he x)
  refine ⟨T,b,Z,t,ht,fun x ↦ ⟨hz x,hh x,?_⟩⟩
  apply D.inverse_transport h (hu x) _ (he x)
  apply hq
  rw [unitGram_val]
  exact hz x

end IntegralModel
end BUFM.PositiveBG.LatticeCount

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LatticeCount
universe u v
open NumberField Matrix IntegerBox
open scoped NumberField BigOperators Matrix Classical
variable {L R ι : Type u} [Field L] [NumberField L] [CommRing R]
  [Fintype ι] [DecidableEq ι]
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000

namespace IntegralModel
variable (D : IntegralModel L R)

variable {c : L →+* L} {σ : R →+* R}

variable {H : Type v}

theorem finite_representatives {α : Type u} (f : H → α) (hf : (Set.range f).Finite) :
    ∃ s : Set H, s.Finite ∧ ∀ x, ∃ y ∈ s, f x = f y := by
  letI := hf.fintype
  choose g hg using fun t : Set.range f ↦ t.property
  exact ⟨Set.range g,Set.finite_range _,fun x ↦
    ⟨g ⟨f x,Set.mem_range_self x⟩,Set.mem_range_self _,(hg ⟨f x,Set.mem_range_self x⟩).symm⟩⟩

theorem representatives [Nonempty ι] (h : D.Compatible c σ) (hc : complexConjugation c)
    (φ : L →+* ℂ) (X : H → GL ι R)
    (hu : ∀ x, orthogonal σ (X x)) (hd : ∀ x, D.bounded (X x)) :
    ∃ s : Set H, s.Finite ∧ ∀ x, ∃ y ∈ s, ∃ g : GL ι L, orthogonal c g ∧
      D.imat (X x * GeneralLinearGroup.map D.embed g * (X y)⁻¹).val ∧
      D.imat ((X x * GeneralLinearGroup.map D.embed g * (X y)⁻¹)⁻¹).val := by
  obtain ⟨T,b,Z,t,ht,hz⟩ := D.uniform_frames h hc φ X hu hd
  let f := fun x ↦ (gram c (Z x),t x)
  have hf : (Set.range f).Finite := by
    apply (ht.prod (Set.finite_univ (α := Colours L ι b))).subset
    rintro _ ⟨x,rfl⟩
    exact ⟨(hz x).1, Set.mem_univ _⟩
  obtain ⟨s,hs,he⟩ := finite_representatives f hf
  refine ⟨s,hs,?_⟩
  intro x
  obtain ⟨y,hy,eq⟩ := he x
  have e : gram c (Z x) = gram c (Z y) := congrArg Prod.fst eq
  have et : t x = t y := congrArg Prod.snd eq
  rw [gram_eq, gram_eq] at e
  refine ⟨y,hy,Z x * (Z y)⁻¹,gram_ratio e,?_⟩
  have ex := (hz x).2.1
  rw [et] at ex
  have ey := (hz y).2.1
  rw [map_mul, map_inv, ← mul_assoc, mul_assoc (_ * _), ← _root_.mul_inv_rev,
    _root_.mul_inv_rev _ (_ * _)⁻¹, inv_inv]
  exact ⟨D.quotient_integral ex ey (hz y).2.2,D.quotient_integral ey ex (hz x).2.2⟩

end IntegralModel
end BUFM.PositiveBG.LatticeCount

end
end


-- Extended755.E198
section


/-! # Finite double cosets for representations with an integral model. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LatticeCount
universe u v
open NumberField Matrix IntegerBox
open scoped NumberField BigOperators Matrix Classical
variable {L R ι : Type u} [Field L] [NumberField L] [CommRing R]
  [Fintype ι] [DecidableEq ι]
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000

namespace IntegralModel
variable (D : IntegralModel L R)

variable {c : L →+* L} {σ : R →+* R}

variable {H : Type v}

/-- A finite set of double cosets, obtained from the integral model and the
short-vector estimate. The representation need not be faithful. -/
theorem finite_classes [Nonempty ι] [Group H] (h : D.Compatible c σ)
    (hc : complexConjugation c) (φ : L →+* ℂ) (X : H →* GL ι R) (Γ U : Subgroup H)
    (hu : ∀ x, orthogonal σ (X x)) (hd : ∀ x, D.bounded (X x))
    (hΓ : ∀ g : GL ι L, orthogonal c g → ∃ a ∈ Γ, X a = GeneralLinearGroup.map D.embed g)
    (hU : ∀ x, D.imat (X x).val → D.imat ((X x)⁻¹).val → x ∈ U) :
    ∃ s : Set H, s.Finite ∧ ∀ x, ∃ y ∈ s, ∃ k ∈ U, ∃ a ∈ Γ, x = k * y * a := by
  obtain ⟨s,hs,he⟩ := D.representatives h hc φ X hu hd
  refine ⟨s,hs,?_⟩
  intro x
  obtain ⟨y,hy,g,hg,hm,hn⟩ := he x
  obtain ⟨a,ha,eq⟩ := hΓ g hg
  refine ⟨y,hy,x * a * y⁻¹,?_,a⁻¹,Γ.inv_mem ha,?_⟩
  · apply hU <;> rw [map_mul,map_mul,map_inv,eq]
    · exact hm
    · exact hn
  · rw [mul_assoc (x * a), inv_mul_cancel,mul_one,mul_assoc,mul_inv_cancel,mul_one]

end IntegralModel
end BUFM.PositiveBG.LatticeCount

end
end


-- Positive.TheTwoExponentsOfTheTangentAndObstructionCounts
section


/-! # Recovering the number of generators from the two point counts -/
noncomputable section
namespace BUFM.Series
open IsLocalRing MvPowerSeries Matrix Conormal 
universe u
variable {Λ σ τ : Type u} [CommRing Λ] [IsLocalRing Λ] [Fintype σ] [Fintype τ]
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
/-- Convert the two finite point counts to the exact two bounds,
without truncating the Euler characteristic at zero. -/
theorem exponents_of_counts {q v b width loss d e Y r : ℕ}
    (hq : 1 < q) (hd : r + d = v)
    (ht : q ^ d * q ^ e * q ^ loss = Y * q ^ width)
    (hc : q ^ b * q ^ d ≤ Y * q ^ v) :
    ∃ h : ℕ, Y = q ^ h ∧ d + loss + e = width + h ∧ b ≤ r + h := by
  have hq₀ : 0 < q := by omega
  rw [← pow_add,← pow_add] at ht
  have hY : 0 < Y := Nat.pos_of_ne_zero fun h ↦ by
    rw [h,zero_mul] at ht
    exact (pow_pos hq₀ _).ne' ht
  have hb : width ≤ d + e + loss := by
    apply (Nat.pow_le_pow_iff_right hq).mp
    rw [ht]
    exact Nat.le_mul_of_pos_left _ hY
  let h := d + e + loss - width
  have he : Y = q ^ h := by
    apply Nat.eq_of_mul_eq_mul_right (pow_pos hq₀ width)
    rw [← ht,← pow_add,Nat.sub_add_cancel hb]
  rw [he,← pow_add,← pow_add] at hc
  have hl := (Nat.pow_le_pow_iff_right hq).mp hc
  exact ⟨h,he,by omega,by omega⟩

end BUFM.Series

end
end


-- Extended755.E089
section



/-! # Lifting a spherical vector in an arbitrary subquotient -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Control.Adeles.SphericalHecke
open Module Jacquet.Parabolic
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 320000
variable {G : Type u} [Group G] {L : Subgroup G}


namespace UnramifiedDatum
variable [TopologicalSpace G] [ContinuousMul G] {A : UnramifiedDatum L}
    {W : Type u} [AddCommGroup W] [Module (ULift.{u} ℂ) W]
    {s : G →* End (ULift.{u} ℂ) W}

/-- A simple factor may be given by any subrepresentation of the
induction and a surjection from that subrepresentation. -/
def Constituent (A : UnramifiedDatum L) (s : G →* End (ULift.{u} ℂ) W) : Prop :=
  ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module (ULift.{u} ℂ) V)
    (r : G →* End (ULift.{u} ℂ) V), Nonempty (A.Evaluation r) ∧
      Jacquet.Smooth (F:=ULift.{u} ℂ) (W:=V) (r.comp L.subtype) ∧ ∃ q : V →ₗ[ULift.{u} ℂ] W,
        Function.Surjective q ∧ ∀ g x, q (r g x) = s g (q x)

theorem Constituent.test (H : A.Constituent s) (ho : IsOpen (L : Set G)) (h : Test L)
    (y : W) (hy : ∀ k : L, s k.val y = y) :
    h.act s y = A.transform ho h • y := by
  obtain ⟨V,_,_,r,⟨F⟩,hr,q,hq,he⟩ := H
  letI : CharZero (ULift.{u} ℂ) := ULift.ringEquiv.toRingHom.charZero
  obtain ⟨x,hx,hfix⟩ := lift_fixed (r:=r.comp L.subtype) (s:=s.comp L.subtype) hr q hq
    (fun g ↦ he g.val) y hy
  rw [← hx,← map_smul,← F.test ho h x hfix]
  rw [← h.act_eq s _ ho,← h.act_eq r _ ho,Finsupp.sum,Finsupp.sum,map_sum]
  refine Finset.sum_congr rfl ?_
  intro g _
  rw [map_smul,he]
end UnramifiedDatum

end BUFM.Control.Adeles.SphericalHecke

end
end


-- Positive.TheScalarActionOnTheFixedCharactersInTheTateDual
section




/-! # Counting invariant additive characters over the residue field -/
noncomputable section
namespace BUFM.CompactSupport
open Module
universe u
variable {K G M W : Type u} [Group G] [Field K] [AddCommGroup M]
    [Module K M] [AddCommGroup W] {A : Action G M} (D : Action G W)
set_option maxHeartbeats 2000000
/-- The scalar action on the invariant characters is induced from the
source. The target of the characters need only be an additive group. -/
theorem dual_fixed_card (ha : ∀ (g : G) (a : K) (x : M), A g (a • x) = a • A g x)
    [Finite (invariants (dual A D))] :
    ∃ e : ℕ, Nat.card (invariants (dual A D)) = Nat.card K ^ e := by
  let I := invariants (dual A D)
  let act (a : K) (v : I) : I :=
    ⟨{toFun := fun m ↦ v.val (a • m)
      map_zero' := by simp
      map_add' := by intro x y; simp [smul_add]},by
        apply (mem_invariants _).mpr
        intro g
        ext1 m
        have h := (mem_invariants _).mp v.property g
        change D g (v.val (a • A g⁻¹ m)) = v.val (a • m)
        rw [← ha]
        exact DFunLike.congr_fun h (a • m)⟩
  letI : Module K (↥I) := {
    smul := act
    one_smul := by
      intro v
      exact Subtype.ext (AddMonoidHom.ext fun x ↦ congrArg v.val (one_smul K x))
    mul_smul := by
      intro a b v
      apply Subtype.ext
      apply AddMonoidHom.ext
      intro x
      change v.val ((a*b) • x) = v.val (b • a • x)
      rw [mul_comm,mul_smul]
    smul_zero := fun _ ↦ Subtype.ext (AddMonoidHom.ext fun _ ↦ rfl)
    smul_add := fun _ _ _ ↦ Subtype.ext (AddMonoidHom.ext fun _ ↦ rfl)
    zero_smul := by
      intro v
      apply Subtype.ext
      apply AddMonoidHom.ext
      intro x
      change v.val ((0 : K) • x) = 0
      rw [zero_smul,map_zero]
    add_smul := by
      intro a b v
      apply Subtype.ext
      apply AddMonoidHom.ext
      intro x
      change v.val ((a+b) • x) = v.val (a • x) + v.val (b • x)
      rw [add_smul,map_add] }
  exact ⟨finrank K (↥I), Module.natCard_eq_pow_finrank⟩

end BUFM.CompactSupport

end
end


-- Positive.TheCompletedPushoutByExactlyTheTransportedEquations
section


/-! # The universal property of the quotient by the transported equations -/
noncomputable section
namespace BUFM.Series
open IsLocalRing MvPowerSeries
universe u
variable {Λ B R S σ τ : Type u} [CommRing Λ] [IsLocalRing Λ]
  [CommRing B] [IsLocalRing B] [CommRing R] [CommRing S] [Fintype σ]
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
variable [IsLocalRing S] [IsAdicComplete (maximalIdeal S) S] [Finite (ResidueField S)]

theorem free_base_change (a : Λ →+* B) (f : MvPowerSeries σ Λ →+* S) (b : B →+* S)
    (he : f.comp (C σ Λ) = b.comp a) :
    ∃! w : MvPowerSeries σ B →+* S,
      w.comp (MvPowerSeries.map σ a) = f ∧ w.comp (C σ B) = b := by
  haveI := toward_finite f
  obtain ⟨w,hw,hx⟩ := at_complete (maximalIdeal S) b
    (fun i : σ ↦ f (X i)) (fun i ↦ map_nonunit f _ (variable_mem i))
  have h₁ : w.comp (MvPowerSeries.map σ a) = f := by
    apply variables_ext
    · rw [he]
      ext1 c
      simp only [RingHom.comp_apply,map_C,hw]
    intro i
    rw [RingHom.comp_apply,map_X,hx]
  refine ⟨w,⟨h₁,RingHom.ext hw⟩,?_⟩
  rintro z ⟨hz,hb⟩
  apply variables_ext (hb.trans (RingHom.ext hw).symm)
  intro i
  have hh := DFunLike.congr_fun (hz.trans h₁.symm) (X i)
  simpa only [RingHom.comp_apply,map_X] using hh

end BUFM.Series

end

noncomputable section
namespace BUFM.Series
open IsLocalRing MvPowerSeries
universe u
variable {Λ B R S σ τ : Type u} [CommRing Λ] [IsLocalRing Λ]
  [CommRing B] [IsLocalRing B] [CommRing R] [CommRing S] [Fintype σ]
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
/-- Extension along an arbitrary map of complete local coefficient rings.
The quotient by exactly the transported equations has the completed
pushout property, even if the map on residue fields is not onto. -/
theorem change_equations (a : Λ →+* B)
    (f : MvPowerSeries σ Λ →+* R) (hf : Function.Surjective f)
    (y : τ → MvPowerSeries σ Λ) (hy : RingHom.ker f = Ideal.span (Set.range y)) :
    let u := MvPowerSeries.map σ a
    let I := Ideal.span (Set.range (u ∘ y))
    let q := Ideal.Quotient.mk I
    ∃ j : R →+* MvPowerSeries σ B ⧸ I,
      j.comp f = q.comp u ∧
      j.comp (f.comp (C σ Λ)) = (q.comp (C σ B)).comp a ∧
      ∀ (S : Type u) [CommRing S] [IsLocalRing S] [IsAdicComplete (maximalIdeal S) S]
        [Finite (ResidueField S)] (r : R →+* S) (b : B →+* S),
        r.comp (f.comp (C σ Λ)) = b.comp a →
        ∃! v : MvPowerSeries σ B ⧸ I →+* S,
          v.comp j = r ∧ v.comp (q.comp (C σ B)) = b := by
  intro u I q
  have hk : RingHom.ker f ≤ RingHom.ker (q.comp u) := by
    rw [hy]
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,rfl⟩)
  let j := f.liftOfSurjective hf ⟨q.comp u,hk⟩
  have hj (z) : j (f z) = q (u z) :=
    show j (f z) = (q.comp u) z from RingHom.liftOfRightInverse_comp_apply _ _ _ _ _
  refine ⟨j,RingHom.ext hj,?_,?_⟩
  · ext1 c
    simp only [RingHom.comp_apply,hj,u,map_C]
  intro S _ _ _ _ r b he
  obtain ⟨w,⟨hw,hb⟩,hu⟩ := free_base_change a (r.comp f) b he
  have hw₀ (z) (hz : z ∈ I) : w z = 0 := by
    suffices h : I ≤ RingHom.ker w from h hz
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have h : f (y i) = 0 := RingHom.mem_ker.mp
      ((show Ideal.span (Set.range y) ≤ RingHom.ker f from hy.symm.le)
        (Ideal.subset_span ⟨i,rfl⟩))
    exact (DFunLike.congr_fun hw (y i)).trans ((congrArg r h).trans (map_zero r))
  let v := Ideal.Quotient.lift I w hw₀
  have hv (x) : v (q x) = w x := Ideal.Quotient.lift_mk _ _ _
  refine ⟨v,⟨?_,?_⟩,?_⟩
  · ext1 x
    obtain ⟨z,rfl⟩ := hf x
    rw [RingHom.comp_apply,hj,hv]
    exact DFunLike.congr_fun hw z
  · ext1 c
    rw [RingHom.comp_apply,RingHom.comp_apply,hv]
    exact DFunLike.congr_fun hb c
  rintro l ⟨hl,hl'⟩
  have hh : l.comp q = w := by
    apply hu
    refine ⟨?_,hl'⟩
    ext1 z
    change l (q (u z)) = r (f z)
    rw [← hj]
    exact DFunLike.congr_fun hl (f z)
  apply RingHom.ext
  intro x
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact (DFunLike.congr_fun hh z).trans (hv z).symm

end BUFM.Series

end
end
