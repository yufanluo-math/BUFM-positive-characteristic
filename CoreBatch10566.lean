import CoreBatch10563
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Algebra.TrivSqZeroExt
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Data.Int.Interval


-- CFRatios
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000

variable {D : Type u} [Field D] {I : Type v} [Fintype I] {T : Type w}
    {K : Type x} [Field K] {R : Type y} [CommRing R]

theorem adjugate_value {J : Type v} [DecidableEq J] [Fintype J]
    (i : R →+* D) (B : Matrix J J R) (v : J → R) (w : J → D)
    (h : i.mapMatrix B *ᵥ w = i ∘ v) (j : J) :
    w j * i B.det = i ((B.adjugate *ᵥ v) j) := by
  rw [i.map_mulVec]
  change _ = (i.mapMatrix B.adjugate *ᵥ i ∘ v) j
  rw [i.map_adjugate,←h,mulVec_mulVec,adjugate_mul,smul_mulVec_assoc,one_mulVec,
    Pi.smul_apply,smul_eq_mul,i.map_det,mul_comm]

def RatioTest (j : K →+* R) (i : R →+* D) (G : Set (D →+* D)) : Prop :=
  ∀ (x : D) (a b : R), i b ≠ 0 → x * i b = i a →
    (∀ g ∈ G, g x = x) → ∃ c : K, i (j c)=x

def StableRows (i : R →+* D) (G : Set (D →+* D)) (z : T → I → R) : Prop :=
  ∀ g ∈ G, ∀ t : T, ∃ t' : T, ∀ a, g (i (z t' a)) = i (z t a)

structure Rows (j : K →+* R) (z : T → I → R) (n : ℕ) where
  col : Fin n → I
  sample : Fin n → T
  c : I → Fin n → K
  nonzero : (Matrix.of (fun a b ↦ z (sample a) (col b))).det ≠ 0
  expand : ∀ i t, ∑ a, j (c i a) * z t (col a) = z t i
  base : ∀ a b, c (col a) b = if a=b then 1 else 0

theorem split_rows {j : K →+* R} {i : R →+* D} {G : Set (D →+* D)} {z : T → I → R}
    (hi : Function.Injective i) (h : RatioTest j i G) (hg : StableRows i G z) :
    ∃ n : ℕ, Nonempty (Rows j z n) := by
  obtain ⟨n,r,a,c,hB,hc⟩ := select (fun t b ↦ i (z t b))
  let B : Matrix (Fin n) (Fin n) R := Matrix.of fun k l ↦ z (a k) (r l)
  have hn : (i.mapMatrix B).det ≠ 0 := hB
  have h₀ : i B.det ≠ 0 := by rwa [i.map_det]
  have h₁ := mulVec_injective_of_isUnit
    ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn))
  let v (b : I) (k : Fin n) := z (a k) b
  have he (b : I) : i.mapMatrix B *ᵥ c b = i ∘ v b := by
    funext k
    change ∑ l, i (z (a k) (r l)) * c b l = _
    simpa only [mul_comm] using hc b (a k)
  have ht (b : I) (g : D →+* D) (h' : g∈G) : g ∘ c b = c b := by
    apply h₁
    rw [he]
    funext k
    obtain ⟨t,ht⟩ := hg g h' (a k)
    have hw := congrArg g (hc b t)
    simp only [map_sum,map_mul,ht] at hw
    change ∑ l, i (z (a k) (r l)) * g (c b l) = _
    simpa only [mul_comm] using hw
  choose u hu using fun b l ↦ h (c b l) _ _ h₀ (adjugate_value i B (v b) (c b) (he b) l)
    (fun g h' ↦ congrFun (ht b g h') l)
  refine ⟨n,⟨⟨r,a,u,fun e ↦ h₀ (e ▸ map_zero i),?_,?_⟩⟩⟩
  · intro b t
    apply hi
    rw [map_sum]
    simp only [map_mul,hu]
    exact hc b t
  intro k l
  have hs : c (r k) = Pi.single k 1 := by
    apply h₁
    rw [he,mulVec_single_one]
    rfl
  apply (i.comp j).injective
  rw [RingHom.comp_apply,hu,hs]
  by_cases h' : k=l
  · subst l
    simp
  · simp [h',Ne.symm h']

#print axioms split_rows

end BUFM.Periods.FilteredDescent
end

end


-- CFSupport
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000

variable {K R V D : Type u} [Field K] [CommRing R] [Algebra K R]
    [AddCommGroup V] [Module K V] [Field D] {T : Type v}
    {I : Type w} [Fintype I] {n : ℕ}
open TensorProduct

def rows (b : Basis I K V) (z : T → R ⊗[K] V) (s : T) (i : I) : R :=
  (b.baseChange R).repr (z s) i

def evaluate (R : Type u) [CommRing R] [Algebra K R] (l : V →ₗ[K] K) :
    R ⊗[K] V →ₗ[K] R :=
  (TensorProduct.rid K R).toLinearMap.comp (TensorProduct.map LinearMap.id l)

theorem eval_tmul (l : V →ₗ[K] K) (x : R) (v : V) :
    evaluate R l (x ⊗ₜ[K] v) = x * algebraMap K R (l v) := by
  rw [evaluate,LinearMap.comp_apply,TensorProduct.map_tmul,LinearMap.id_apply,
    LinearEquiv.coe_coe,TensorProduct.rid_tmul,Algebra.smul_def,mul_comm]

theorem eval_coord (b : Basis I K V) (i : I) (x : R ⊗[K] V) :
    evaluate R (b.coord i) x = (b.baseChange R).repr x i := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy,Finsupp.add_apply]
  | tmul u v => rw [eval_tmul,Basis.coord_apply,Basis.baseChange_repr_tmul,Algebra.smul_def,mul_comm]

variable {z : T → R ⊗[K] V} {b : Basis I K V}
structure Coordinates (z : T → R ⊗[K] V) (U : Submodule K V) (b : Basis I K U)
    [DecidableEq I] where
  M : T → I → R
  a : I → T
  expand : ∀ t, ∑ j, (M t j) ⊗ₜ[K] (b j).val = z t
  nonzero : (Matrix.of fun j k ↦ M (a j) k).det ≠ 0

namespace Rows
variable (Z : Rows (algebraMap K R) (rows b z) n)
def vector (a : Fin n) := ∑ i, Z.c i a • b i

theorem repr_vector (a : Fin n) (i : I) : b.repr (Z.vector a) i = Z.c i a := by
  change b.coord i (Z.vector a) = _
  simp only [vector,map_sum,map_smul,Basis.coord_apply,Basis.repr_self_apply,
    smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem independent : LinearIndependent K Z.vector := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have he := congrArg (b.coord (Z.col i)) hc
  simp only [map_sum,map_smul,Basis.coord_apply,Z.repr_vector,Z.base,smul_eq_mul,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true,map_zero,Finsupp.coe_zero,
    Pi.zero_apply] at he
  exact he

def support := Submodule.span K (Set.range Z.vector)

def basis : Basis (Fin n) K Z.support := Basis.span Z.independent

theorem base_val (a : Fin n) : (Z.basis a).val = Z.vector a := Basis.span_apply _ _

def coords : Coordinates z Z.support Z.basis where
  M t a := rows b z t (Z.col a)
  a := Z.sample
  nonzero := Z.nonzero
  expand := by
    intro t
    apply (b.baseChange R).ext_elem_iff.mpr
    intro i
    rw [←eval_coord,←eval_coord,map_sum]
    simp only [eval_tmul,base_val,Basis.coord_apply,repr_vector]
    rw [eval_coord]
    simpa only [mul_comm] using Z.expand i t

end Rows

#print axioms Rows.coords

end BUFM.Periods.FilteredDescent
end

end


-- CFChart
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000

variable {K R V D : Type u} [Field K] [CommRing R] [Algebra K R]
    [AddCommGroup V] [Module K V] [Field D] {T : Type v}
    {I : Type w} [Fintype I] {n : ℕ}
open TensorProduct

variable {z : T → R ⊗[K] V} {U : Submodule K V} {b : Basis I K U} [DecidableEq I]

namespace Coordinates
variable (Z : Coordinates z U b)

def mat : Matrix I I R := Matrix.of fun i j ↦ Z.M (Z.a i) j

theorem mat_nz : Z.mat.det ≠ 0 := Z.nonzero

def reindex {J : Type x} [Fintype J] [DecidableEq J] (e : I ≃ J) :
    Coordinates z U (b.reindex e) where
  M t j := Z.M t (e.symm j)
  a j := Z.a (e.symm j)
  expand := by
    intro t
    simp only [Basis.reindex_apply]
    exact (e.symm.sum_comp (fun j ↦ Z.M t j ⊗ₜ[K] (b j).val)).trans (Z.expand t)
  nonzero := by
    change (Z.mat.submatrix e.symm e.symm).det ≠ 0
    rw [Matrix.det_submatrix_equiv_self]
    exact Z.mat_nz

def rebase [IsDomain R] (c : Basis I K U) : Coordinates z U c where
  M t j := ∑ i, Z.M t i * algebraMap K R (c.repr (b i) j)
  a := Z.a
  expand := by
    intro t
    simp only [sum_tmul]
    rw [Finset.sum_comm,←Z.expand]
    apply Finset.sum_congr rfl
    intro i _
    have h := congrArg U.subtype (c.sum_repr (b i))
    simp only [map_sum,map_smul,Submodule.subtype_apply] at h
    simpa only [tmul_sum,←smul_tmul,Algebra.smul_def,mul_comm] using congrArg
      (fun v : V ↦ Z.M t i ⊗ₜ[K] v) h
  nonzero := by
    let P := c.toMatrix b
    have hn : IsUnit P.det := (is_basis_iff_det c).mp ⟨b.linearIndependent,b.span_eq⟩
    have he : (Matrix.of fun i j ↦ ∑ k, Z.M (Z.a i) k * algebraMap K R (c.repr (b k) j)) =
        Z.mat * (algebraMap K R).mapMatrix Pᵀ := by ext i j; rfl
    rw [he,det_mul,←RingHom.map_det,det_transpose]
    exact mul_ne_zero Z.mat_nz (hn.map _).ne_zero

end Coordinates

theorem chart_exists [FiniteDimensional K V] [IsDomain R]
    (c : Basis I K V) {i : R →+* D} {G : Set (D →+* D)}
    (hi : Function.Injective i) (h : RatioTest (algebraMap K R) i G)
    (hg : StableRows i G (rows c z)) :
    ∃ U : Submodule K V, Nonempty (Coordinates z U (Module.finBasis K U)) := by
  obtain ⟨n,⟨Z⟩⟩ := split_rows hi h hg
  let b := Module.finBasis K Z.support
  exact ⟨Z.support,⟨(Z.coords.reindex (Z.basis.indexEquiv b)).rebase b⟩⟩

#print axioms chart_exists

end BUFM.Periods.FilteredDescent
end

end


-- CFProject
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000

variable {K R V D : Type u} [Field K] [CommRing R] [Algebra K R]
    [AddCommGroup V] [Module K V] [Field D] {T : Type v}
    {I : Type w} [Fintype I] {n : ℕ}
open TensorProduct

variable {z : T → R ⊗[K] V} {U : Submodule K V} {b : Basis I K U} [DecidableEq I]

def proj (b : Basis I K U) (j : I) :=
  Classical.choose (LinearMap.exists_extend (b.coord j))

theorem proj_val (u : U) (j : I) : proj b j u.val = b.repr u j :=
  LinearMap.congr_fun (Classical.choose_spec (LinearMap.exists_extend (b.coord j))) u

theorem proj_expansion (r : I → R) (j : I) :
    evaluate R (proj b j) (∑ k, r k ⊗ₜ[K] (b k).val) = r j := by
  simp only [map_sum,eval_tmul,proj_val,Basis.repr_self_apply,apply_ite (algebraMap K R),
    map_one,map_zero,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem recover [IsDomain R] {B : Matrix I I R} (hn : B.det ≠ 0) (x : I → R)
    (h : B *ᵥ x = 0) : ∀ j, x j = 0 := by
  have he := congrArg B.adjugate.mulVec h
  rw [mulVec_mulVec,adjugate_mul,smul_mulVec_assoc,one_mulVec,mulVec_zero] at he
  exact fun j ↦ (mul_eq_zero.mp (show B.det*x j=0 from congrFun he j)).resolve_left hn

def coeff (b : Basis I K U) (w : I → V) (R : Type u) [CommRing R] [Algebra K R] :
    Matrix I I R :=
  Matrix.of (fun j k ↦ algebraMap K R (proj b k (w j)))

theorem project (A B : Matrix I I R) (w : I → V)
    (h : ∀ i, ∑ j, A i j ⊗ₜ[K] w j = ∑ j, B i j ⊗ₜ[K] (b j).val) :
    A * coeff b w R = B := by
  ext i j
  have he := congrArg (evaluate R (proj b j)) (h i)
  rw [proj_expansion,map_sum] at he
  simp only [eval_tmul] at he
  exact he

theorem stable [IsDomain R] (A B : Matrix I I R) (w : I → V)
    (h : ∀ i, ∑ j, A i j ⊗ₜ[K] w j = ∑ j, B i j ⊗ₜ[K] (b j).val)
    (hn : A.det ≠ 0) : ∀ j, w j ∈ U := by
  intro j
  by_contra hj
  obtain ⟨l,hl,hv⟩ := Submodule.exists_dual_map_eq_bot_of_nmem hj inferInstance
  have ht (k : I) : l (b k).val = 0 := by
    have hm : l (b k).val ∈ U.map l := ⟨_,(b k).property,rfl⟩
    rw [hv] at hm
    exact hm
  have he : A *ᵥ (fun k ↦ algebraMap K R (l (w k))) = 0 := by
    funext i
    have hs := congrArg (evaluate R l) (h i)
    simp only [map_sum,eval_tmul,ht,map_zero,mul_zero,Finset.sum_const_zero] at hs
    exact hs
  exact hl ((map_eq_zero_iff _ (algebraMap K R).injective).mp (recover hn _ he j))

theorem coefficient_det (b : Basis I K U) (w : I → V)
    (hw : ∀ j, w j ∈ U) :
    (coeff b w R).det = algebraMap K R (b.det (fun i ↦ ⟨w i,hw i⟩)) := by
  let c : I → U := fun i ↦ ⟨w i,hw i⟩
  have he : (coeff b w R)ᵀ = (algebraMap K R).mapMatrix (b.toMatrix c) := by
    ext i j
    exact congrArg (algebraMap K R) (proj_val (b:=b) (c j) i)
  rw [←det_transpose,he,←RingHom.map_det,Basis.det_apply]
  
#print axioms stable
#print axioms coefficient_det

end BUFM.Periods.FilteredDescent
end

end


-- CFSteps
section




set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000

variable {L V : Type u} [Field L] [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    {I : Type v} [Fintype I]
    {W : Submodule L V} {F : ℤ → Submodule L V}

theorem layer_forms (W Q : Submodule L V) :
    ∃ (n : ℕ) (form : Fin n → V →ₗ[L] L),
      n + finrank L ↥(W ⊓ Q : Submodule L V) = finrank L W ∧
      (∀ i x, x∈Q → form i x=0) ∧
      ∀ x∈W, (∀ i, form i x=0) → x∈Q := by
  let m := Q.mkQ.comp W.subtype
  let b := Module.finBasis L (LinearMap.range m)
  have hk : LinearMap.ker m = (W ⊓ Q : Submodule L V).submoduleOf W := by
    ext x
    simp only [LinearMap.mem_ker,m,LinearMap.comp_apply,Submodule.subtype_apply,
      Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact ⟨fun h ↦ ⟨x.property,h⟩, fun h ↦ h.2⟩
  have hn := m.finrank_range_add_finrank_ker
  rw [hk,(Submodule.submoduleOfEquivOfLe (inf_le_left (a:=W) (b:=Q))).finrank_eq] at hn
  refine ⟨_,fun i ↦ (proj b i).comp Q.mkQ,hn,?_,?_⟩
  · intro i x hx
    rw [LinearMap.comp_apply,Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero Q).mpr hx,map_zero]
  intro x hx he
  let y : LinearMap.range m := ⟨m ⟨x,hx⟩,LinearMap.mem_range_self m _⟩
  have hz : y=0 := by
    apply b.ext_elem_iff.mpr
    intro i
    rw [map_zero,Finsupp.coe_zero,Pi.zero_apply,←proj_val]
    exact he i
  exact (Submodule.Quotient.mk_eq_zero Q).mp (congrArg Subtype.val hz)

def count (W : Submodule L V) (F : ℤ → Submodule L V) (j : ℤ) : ℕ :=
  finrank L ↥(W ⊓ F j : Submodule L V) - finrank L ↥(W ⊓ F (j+1) : Submodule L V)

structure Adapted (W : Submodule L V) (F : ℤ → Submodule L V) (I : Type v) [Fintype I] where
  form : I → V →ₗ[L] L
  wt : I → ℤ
  vanish : ∀ i x, x ∈ F (wt i+1) → form i x=0
  separate : ∀ x∈W, (∀ i, form i x=0) → x=0
  card : Fintype.card I = finrank L W
  weight : ∀ i, ∑ j, (if wt j=i then 1 else 0 : ℕ) = count W F i

theorem first_weight (h : Antitone F) {a : ℤ} (ha : W ≤ F a) {n : ℕ}
    (hn : n + finrank L ↥(W ⊓ F (a+1) : Submodule L V) = finrank L W) (i : ℤ) :
    (if a=i then n else 0) + count (W ⊓ F (a+1)) F i = count W F i := by
  rcases lt_trichotomy i a with hi|hi|hi
  · have h₁ : W ≤ F i := ha.trans (h hi.le)
    have h₂ : W ≤ F (i+1) := ha.trans (h (by omega))
    rw [if_neg hi.ne',count,count,inf_eq_left.mpr h₁,inf_eq_left.mpr h₂,
      inf_eq_left.mpr (inf_le_left.trans h₁),inf_eq_left.mpr (inf_le_left.trans h₂)]
    simp
  · subst i
    rw [if_pos rfl,count,count,inf_eq_left.mpr ha,inf_eq_left.mpr (inf_le_left.trans ha),
      inf_eq_left.mpr inf_le_right,Nat.sub_self,add_zero]
    omega
  have h₁ := h (show a+1 ≤ i by omega)
  have h₂ := h (show a+1 ≤ i+1 by omega)
  rw [if_neg hi.ne,zero_add,count,count,inf_assoc,inf_assoc,inf_eq_right.mpr h₁,inf_eq_right.mpr h₂]

theorem adapted_aux (h : Antitone F) (W : Submodule L V) (a : ℤ) (ha : W ≤ F a)
    (t : ℕ) (ht : F (a+t) = ⊥) :
    ∃ (J : Type) (_ : Fintype J), Nonempty (Adapted W F J) := by
  induction t generalizing a W with
  | zero =>
    rw [Nat.cast_zero,add_zero] at ht
    rw [ht] at ha
    have he := eq_bot_iff.mpr ha
    subst W
    exact ⟨Fin 0,inferInstance,⟨⟨Fin.elim0,Fin.elim0,fun i ↦ Fin.elim0 i,fun _ hx _ ↦ hx,
      by simp,fun _ ↦ by rw [count,bot_inf_eq,bot_inf_eq,Nat.sub_self]; simp⟩⟩⟩
  | succ t ih =>
    let Q := F (a+1)
    have ht' : F (a+1+t)=⊥ := by rw [show a+1+t=a+(t+1:ℕ) by omega,ht]
    obtain ⟨n,l,hn,h₀,h₁⟩ := layer_forms W Q
    obtain ⟨J,f,⟨Z⟩⟩ := ih (W ⊓ Q) (a+1) inf_le_right ht'
    letI := f
    refine ⟨Fin n ⊕ J,inferInstance,⟨⟨Sum.elim l Z.form,Sum.elim (fun _ ↦ a) Z.wt,?_,?_,?_,?_⟩⟩⟩
    · rintro (i|j)
      · exact h₀ i
      · exact Z.vanish j
    · intro x hx he
      exact Z.separate x ⟨hx,h₁ x hx (fun i ↦ he (.inl i))⟩ (fun j ↦ he (.inr j))
    · rw [Fintype.card_sum,Fintype.card_fin,Z.card,hn]
    intro i
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,Z.weight,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      smul_ite,smul_zero,smul_eq_mul,mul_one]
    have hh : (∑ _ : Fin n, if a=i then 1 else 0 : ℕ) = (if a=i then n else 0) := by
      by_cases h : a=i <;> simp [h]
    rw [hh]
    exact first_weight h ha hn i

#print axioms adapted_aux

end BUFM.Periods.FilteredDescent
end

end


-- CFWeight
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000

variable {L V : Type u} [Field L] [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    {I : Type v} [Fintype I]
    {W : Submodule L V} {F : ℤ → Submodule L V}

theorem adapted (W : Submodule L V) (h : Antitone F) {a b : ℤ} (ha : F a = ⊤) (hb : F b = ⊥)
    (hc : Fintype.card I = finrank L W) : Nonempty (Adapted W F I) := by
  have ha' : W ≤ F a := by rw [ha]; exact le_top
  have ht : F (a + (b-a).toNat) = ⊥ := by
    refine eq_bot_iff.mpr ?_
    rw [←hb]
    exact h (by omega)
  obtain ⟨J,f,⟨T⟩⟩ := adapted_aux h W a ha' _ ht
  letI := f
  let e := Fintype.equivOfCardEq (hc.trans T.card.symm)
  refine ⟨⟨T.form ∘ e,T.wt ∘ e,fun i ↦ T.vanish (e i),?_,hc,?_⟩⟩
  · intro x hx h₀
    apply T.separate x hx
    intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    exact h₀ i
  intro i
  exact (e.sum_comp (fun j ↦ (if T.wt j=i then 1 else 0 : ℕ))).trans (T.weight i)

namespace Adapted
variable (A : Adapted W F I)

theorem sum : (∑ᶠ j : ℤ, (j:ℚ) * (count W F j:ℚ)) = ∑ i, (A.wt i:ℚ) := by
  let z (j : ℤ) (i : I) : ℚ := if A.wt i=j then j else 0
  have hz : ∀ j : ℤ, (j:ℚ) * (count W F j:ℚ) = ∑ i, z j i := by
    intro j
    rw [←A.weight, Nat.cast_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : A.wt i = j <;> simp [h,z]
  have ht (i : I) (x : ℤ) (h : x≠A.wt i) : z x i=0 := if_neg (Ne.symm h)
  simp_rw [hz]
  rw [finsum_sum_comm Finset.univ z (fun i _ ↦ (Set.finite_singleton (A.wt i)).subset
    (fun x hx ↦ by by_contra h; exact hx (ht i x h)))]
  apply Finset.sum_congr rfl
  intro i _
  rw [finsum_eq_single _ (A.wt i) (ht i)]
  simp [z]

theorem det [DecidableEq I] (w : I → V) (hw : ∀ i, w i ∈ W) (hi : LinearIndependent L w) :
    (Matrix.of (fun i j ↦ A.form i (w j))).det ≠ 0 := by
  let M := Matrix.of (fun i j ↦ A.form i (w j))
  have hs (x : I → L) : M *ᵥ x = 0 → ∀ j, x j = 0 := by
    intro hx
    apply Fintype.linearIndependent_iff.mp hi
    apply A.separate
    · exact W.sum_mem fun j _ ↦ W.smul_mem _ (hw _)
    intro i
    rw [map_sum]
    have he : ∑ j, A.form i (w j) * x j = 0 := congrFun hx i
    simpa only [map_smul,smul_eq_mul,mul_comm] using he
  have hm : IsUnit M := by
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro x y h
    apply sub_eq_zero.mp
    exact funext (hs (x-y) (by rw [mulVec_sub,h,sub_self]))
  exact ((isUnit_iff_isUnit_det M).mp hm).ne_zero

end Adapted

#print axioms Adapted.sum
#print axioms Adapted.det

end BUFM.Periods.FilteredDescent
end

end


-- CFRead
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000

variable {K R V D L : Type u} [Field K] [CommRing R] [Algebra K R]
    [AddCommGroup V] [Module K V] [Field D] [Field L] [Algebra K L] [Algebra K D]
    {I : Type v} [Fintype I] {i : R →ₐ[K] D} {l : L →ₐ[K] D}
    {t : D} {H : Subring D} {f : ℤ → Submodule L (L ⊗[K] V)}
open TensorProduct

def push (i : R →ₐ[K] D) : R ⊗[K] V →ₗ[K] D ⊗[K] V :=
  TensorProduct.map i.toLinearMap LinearMap.id

theorem push_tmul (x : R) (v : V) :
    push i (x ⊗ₜ[K] v) = i x ⊗ₜ[K] v := by rw [push,TensorProduct.map_tmul];rfl

def contract (l : L →ₐ[K] D) (a : (L ⊗[K] V) →ₗ[L] L) :
    (D ⊗[K] V) →ₗ[D] D :=
  AlgebraTensorModule.lift ((LinearMap.id : D →ₗ[D] D).smulRight
    (l.toLinearMap.comp ((a.restrictScalars K).comp (TensorProduct.mk K L V 1))))

theorem contract_tmul (a : (L ⊗[K] V) →ₗ[L] L) (x : D) (v : V) :
    contract l a (x ⊗ₜ[K] v) = x*l (a (1 ⊗ₜ[K] v)) := by
  rw [contract,AlgebraTensorModule.lift_tmul]
  rfl

theorem contract_push (a : (L ⊗[K] V) →ₗ[L] L) (x : L ⊗[K] V) :
    contract l a (push l x) = l (a x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul c v =>
    rw [push_tmul,contract_tmul,←map_mul,←smul_eq_mul,←map_smul,smul_tmul',smul_eq_mul,mul_one]

def Filtered (l : L →ₐ[K] D) (t : D) (H : Subring D)
    (f : ℤ → Submodule L (L ⊗[K] V)) (x : D ⊗[K] V) : Prop :=
  x ∈ Submodule.span K {z | ∃ (n : ℤ) (b : D), t^n * b ∈ H ∧
    ∃ y ∈ f n, b • push l y = z}

theorem contract_filtered (hl : ∀ c, l c ∈ H) (hf : Antitone f)
    (ht : t ≠ 0) (ht' : t ∈ H)
    {x : D ⊗[K] V} (hx : Filtered l t H f x) {m : ℤ} {a : (L ⊗[K] V) →ₗ[L] L}
    (ha : ∀ y∈f (m+1), a y=0) :
    t^m * contract l a x ∈ H := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨n,b,hb,y,hy,rfl⟩ := h
    rw [map_smul,contract_push,smul_eq_mul]
    by_cases hn : n ≤ m
    · have he : t^m = t^((m-n).toNat)*t^n := by
        rw [←zpow_natCast,←zpow_add₀ ht,Int.toNat_of_nonneg (by omega),sub_add_cancel]
      rw [he,mul_assoc,←mul_assoc (t^n)]
      exact H.mul_mem (H.pow_mem ht' _) (H.mul_mem hb (hl _))
    rw [ha y (hf (by omega) hy),map_zero,mul_zero,mul_zero]
    exact H.zero_mem
  | zero => rw [map_zero,mul_zero]; exact H.zero_mem
  | add x y _ _ hx hy => rw [map_add,mul_add]; exact H.add_mem hx hy
  | smul c x _ hx =>
    rw [←IsScalarTower.algebraMap_smul D c x,map_smul,smul_eq_mul,mul_left_comm,←l.commutes]
    exact H.mul_mem (hl _) hx

#print axioms contract_filtered

end BUFM.Periods.FilteredDescent
end

end


-- CFCramer
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000

variable {K R V D : Type u} [Field K] [CommRing R] [Algebra K R]
    [AddCommGroup V] [Module K V] [Field D] {T : Type v}
    {I : Type w} [Fintype I] {n : ℕ}
open TensorProduct

variable {z : T → R ⊗[K] V} {U : Submodule K V} {b : Basis I K U} [DecidableEq I]

namespace Coordinates
variable (Z : Coordinates z U b)

def minor (e : I → T) : Matrix I I R := Matrix.of fun i j ↦ Z.M (e i) j

def resample (e : I → T) (h : (Z.minor e).det ≠ 0) : Coordinates z U b :=
  { Z with a := e, nonzero := h }

theorem replace_det (t : T) (j : I) :
    Z.matᵀ.cramer (Z.M t) j = (Z.minor (Function.update Z.a j t)).det := by
  rw [cramer_apply,updateCol_transpose,det_transpose]
  congr 1
  ext i h
  rw [Matrix.updateRow_apply]
  by_cases he : i=j
  · subst i
    simp [minor]
  · simp [minor,mat,he]

theorem combine (c : I → R) :
    ∑ j, c j • z (Z.a j) = ∑ j, (Z.matᵀ *ᵥ c) j ⊗ₜ[K] (b j).val := by
  simp_rw [←Z.expand,Finset.smul_sum,smul_tmul',smul_eq_mul]
  rw [Finset.sum_comm,mulVec_transpose]
  apply Finset.sum_congr rfl
  intro j _
  exact (sum_tmul _ _ _).symm

theorem span (h : IsUnit Z.mat.det) :
    Submodule.span R (Set.range z) = U.baseChange R := by
  apply le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨t,rfl⟩
    rw [←Z.expand]
    exact (U.baseChange R).sum_mem fun j _ ↦ Submodule.tmul_mem_baseChange_of_mem _ (b j).property
  rintro _ ⟨x,hx,rfl⟩
  let v : U := ⟨x,hx⟩
  let d : I → R := fun j ↦ algebraMap K R (b.repr v j)
  have hu := (Matrix.isUnit_transpose Z.mat).mpr ((isUnit_iff_isUnit_det _).mpr h)
  have h₀ : ∃ c : I → R, Z.matᵀ *ᵥ c = d := by
    refine ⟨(hu.unit⁻¹).val *ᵥ d,?_⟩
    rw [mulVec_mulVec,show Z.matᵀ * (hu.unit⁻¹).val = 1 from Units.mul_inv hu.unit,one_mulVec]
  obtain ⟨c,hc⟩ := h₀
  have he : ∑ j, d j ⊗ₜ[K] (b j).val = 1 ⊗ₜ[K] x := by
    have hh := congrArg U.subtype (b.sum_repr v)
    simp only [map_sum,map_smul,Submodule.subtype_apply] at hh
    simpa only [tmul_sum,←smul_tmul,Algebra.smul_def,mul_one] using
      congrArg (fun w : V ↦ (1:R) ⊗ₜ[K] w) hh
  change (1:R) ⊗ₜ[K] x ∈ _
  rw [←he,←hc,←Z.combine]
  exact Submodule.sum_mem _ (fun j _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self (Z.a j))))

variable {k : Type x} [Field k] [Algebra k R]

theorem cramer (h : ∀ e : I → T, ∃ c : k, (Z.minor e).det = Z.mat.det * algebraMap k R c)
    (hu : IsUnit Z.mat.det) (t : T) :
    ∃ c : I → k, ∑ j, algebraMap k R (c j) • z (Z.a j) = z t := by
  choose c hc using fun j ↦ h (Function.update Z.a j t)
  let d : I → R := fun j ↦ algebraMap k R (c j)
  have he : Z.matᵀ.cramer (Z.M t) = Z.mat.det • d := by
    funext j
    rw [Z.replace_det,hc]
    rfl
  have hz := mulVec_cramer Z.matᵀ (Z.M t)
  rw [he,Matrix.mulVec_smul,Matrix.det_transpose] at hz
  have ht : Z.matᵀ *ᵥ d = Z.M t := by
    funext j
    exact hu.mul_right_inj.mp (congrFun hz j)
  refine ⟨c,?_⟩
  rw [Z.combine,show (fun j ↦ algebraMap k R (c j)) = d from rfl,ht]
  exact Z.expand t

#print axioms span
#print axioms cramer
end Coordinates

end BUFM.Periods.FilteredDescent
end

end


-- CFHodgeBound
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000

variable {K R V D L : Type u} [Field K] [CommRing R] [Algebra K R]
    [AddCommGroup V] [Module K V] [Field D] [Field L] [Algebra K L] [Algebra K D]
    {I : Type v} [Fintype I] {i : R →ₐ[K] D} {l : L →ₐ[K] D}
    {t : D} {H : Subring D} {f : ℤ → Submodule L (L ⊗[K] V)}
open TensorProduct

variable [DecidableEq I]
theorem det_integral (B : Matrix I I D) (h : ∀ j k, B j k ∈ H) : B.det ∈ H := by
  let C : Matrix I I H := Matrix.of (fun j k ↦ ⟨B j k,h j k⟩)
  have he : H.subtype C.det = B.det := by rw [RingHom.map_det];rfl
  exact he ▸ C.det.property

theorem weighted_det (B : Matrix I I D) (m : I → ℤ) (ht : t≠0)
    (h : ∀ j k, t^(m k) * B j k ∈ H) :
    t^(∑ k, m k) * B.det ∈ H := by
  have hp (s : Finset I) : t^(∑ k∈s, m k) = ∏ k∈s, t^(m k) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.sum_insert ha,Finset.prod_insert ha,zpow_add₀ ht,ih]
  rw [hp,← Matrix.det_mul_row]
  exact det_integral _ h

variable {U : Submodule K V} {b : Basis I K U} [FiniteDimensional K V]
    {Z : Adapted (U.baseChange L) f I}

def transition (Z : Adapted (U.baseChange L) f I) (b : Basis I K U) : Matrix I I L :=
  Matrix.of (fun j k ↦ Z.form k (1 ⊗ₜ[K] (b j).val))

theorem transition_det (Z : Adapted (U.baseChange L) f I) (b : Basis I K U) :
    (transition Z b).det ≠ 0 := by
  rw [←det_transpose]
  exact Z.det (fun j ↦ 1 ⊗ₜ[K] (b j).val)
    (fun j ↦ Submodule.tmul_mem_baseChange_of_mem _ (b j).property)
    (Module.Flat.linearIndependent_one_tmul
      (b.linearIndependent.map' U.subtype (LinearMap.ker_eq_bot.mpr U.subtype_injective)))

theorem hodge_bound (hl : ∀ c, l c ∈ H) (hf : Antitone f) (ht : t ≠ 0) (ht' : t ∈ H)
    (Z : Adapted (U.baseChange L) f I) (b : Basis I K U) (B : Matrix I I R)
    (h : ∀ j, Filtered l t H f (push i (∑ k, B j k ⊗ₜ[K] (b k).val))) :
    t^(∑ k, Z.wt k) * i B.det ∈ H := by
  let C := transition Z b
  let Y := i.toRingHom.mapMatrix B * l.toRingHom.mapMatrix C
  have h₀ (r s : I) : t^(Z.wt s) * Y r s ∈ H := by
    have hh := contract_filtered hl hf ht ht' (h r) (Z.vanish s)
    simp only [map_sum,push_tmul,contract_tmul] at hh
    exact hh
  have hw := weighted_det Y Z.wt ht h₀
  unfold Y at hw
  rw [det_mul,←RingHom.map_det,←RingHom.map_det] at hw
  have hm := H.mul_mem hw (hl C.det⁻¹)
  change t^(∑ k, Z.wt k) * (i B.det*l C.det) * l C.det⁻¹ ∈ H at hm
  rwa [mul_assoc,mul_assoc,←map_mul,mul_inv_cancel₀ (transition_det Z b),map_one,mul_one] at hm

#print axioms hodge_bound

end BUFM.Periods.FilteredDescent
end

end


-- CFJacobi
section



set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000

open Polynomial
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    {I : Type w} [Fintype I] [DecidableEq I]

theorem unipotent_eval (N : Matrix I I R) (u : R →+* S) (s : S) :
    (eval₂RingHom u s) (1 - (X : R[X]) • (C.mapMatrix N)).det =
      (1 - s • u.mapMatrix N).det := by
  rw [RingHom.map_det,map_sub,map_one]
  congr 2
  ext i j
  change eval₂ u s (X * C (N i j)) = s * u (N i j)
  rw [eval₂_mul,eval₂_X,eval₂_C]

theorem unipotent [IsDomain R] {N : Matrix I I R} (hn : IsNilpotent N)
    (u : R →+* S) (s : S) : (1 - s • u.mapMatrix N).det = 1 := by
  have hu := ((hn.map (C : R →+* R[X]).mapMatrix).smul (X : R[X])).isUnit_one_sub
  obtain ⟨r,_,hr⟩ := Polynomial.isUnit_iff.mp ((isUnit_iff_isUnit_det _).mp hu)
  have h₀ := unipotent_eval N (RingHom.id R) 0
  rw [←hr,zero_smul,sub_zero,det_one] at h₀
  change eval₂ (RingHom.id R) 0 (C r) = 1 at h₀
  rw [eval₂_C,RingHom.id_apply] at h₀
  rw [←unipotent_eval,←hr,h₀,map_one,map_one]

open TrivSqZeroExt
local notation "E" => TrivSqZeroExt R R

def dualMap (δ : R →+ R) (h : ∀ x y, δ (x*y) = x*δ y + δ x*y) : R →+* E where
  toFun x := ⟨x,δ x⟩
  map_add' x y := TrivSqZeroExt.ext rfl (map_add δ x y)
  map_zero' := TrivSqZeroExt.ext rfl (map_zero δ)
  map_mul' x y := TrivSqZeroExt.ext rfl (h x y)
  map_one' := by
    have hz := h 1 1
    rw [one_mul,one_mul,mul_one] at hz
    exact TrivSqZeroExt.ext rfl (add_left_cancel ((add_zero _).trans hz).symm)

theorem deriv_det [IsDomain R] (δ : R →+ R) (h : ∀ x y, δ (x*y) = x*δ y + δ x*y)
    {B N : Matrix I I R} (hn : IsNilpotent N) (he : ∀ i j, δ (B i j) = -(B*N) i j) :
    δ B.det = 0 := by
  let u := inlHom R R
  let e : E := inr 1
  have hc : (dualMap δ h).mapMatrix B = u.mapMatrix B * (1 - e • u.mapMatrix N) := by
    rw [mul_sub,mul_one,Matrix.mul_smul,←map_mul]
    ext i j
    · simp only [sub_apply,Matrix.smul_apply,smul_eq_mul,fst_sub,fst_mul]
      change B i j = B i j - 0 * _
      rw [zero_mul,sub_zero]
    · simp only [sub_apply,Matrix.smul_apply,smul_eq_mul,snd_sub,snd_mul]
      change δ (B i j) = 0 - (0 * 0 + 1 * (B*N) i j)
      rw [he,zero_mul,zero_add,one_mul,zero_sub]
  have ht : dualMap δ h B.det = u B.det := by
    rw [RingHom.map_det,hc,det_mul,unipotent hn,mul_one,←RingHom.map_det]
  exact congrArg TrivSqZeroExt.snd ht

#print axioms deriv_det

end BUFM.Periods.FilteredDescent
end

end


-- CFMatOp
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000

variable {K R V D : Type u} [Field K] [CommRing R] [Algebra K R]
    [AddCommGroup V] [Module K V] [Field D] {T : Type v}
    {I : Type w} [Fintype I] {n : ℕ}
open TensorProduct

variable {z : T → R ⊗[K] V} {U : Submodule K V} {b : Basis I K U} [DecidableEq I]

theorem stable_basis {σ : K →+* K} (f : V →ₛₗ[σ] V) (h : ∀ i, f (b i).val∈U) :
    ∀ x∈U, f x ∈ U := by
  intro x hx
  have he : ∑ i, (b.repr ⟨x,hx⟩ i) • (b i).val = x := by
    simpa only [map_sum,map_smul,Submodule.subtype_apply] using
      congrArg U.subtype (b.sum_repr ⟨x,hx⟩)
  rw [←he]
  rw [map_sum]
  exact U.sum_mem (fun i _ ↦ by rw [map_smulₛₗ]; exact U.smul_mem _ (h i))

theorem nil_coeff (A : V →ₗ[K] V) (hn : IsNilpotent A)
    (h : ∀ x∈U, A x ∈ U) :
    IsNilpotent (coeff b (fun j ↦ A (b j).val) R) := by
  let N : Module.End K U := A.restrict h
  have he (x : U) (n : ℕ) : ((N^n) x).val = (A^n) x.val := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply]
      exact congrArg A ih
  have hn' : IsNilpotent N := by
    obtain ⟨n,h₀⟩ := hn
    exact ⟨n,LinearMap.ext (fun x ↦ Subtype.ext ((he x n).trans (by rw [h₀];rfl)))⟩
  let P := LinearMap.toMatrixAlgEquiv b N
  have hP : IsNilpotent P := hn'.map (LinearMap.toMatrixAlgEquiv b)
  have hQ : IsNilpotent Pᵀ := by
    obtain ⟨n,h₀⟩ := hP
    exact ⟨n,by rw [←transpose_pow,h₀,transpose_zero]⟩
  have hc : coeff b (fun j ↦ A (b j).val) R = (algebraMap K R).mapMatrix Pᵀ := by
    ext i j
    change algebraMap K R (proj b j (A (b i).val)) = algebraMap K R (P j i)
    rw [show P j i = b.repr (N (b i)) j from LinearMap.toMatrixAlgEquiv_apply b N j i]
    exact congrArg (algebraMap K R) (proj_val (b:=b) (N (b i)) j)
  rw [hc]
  exact hQ.map _

namespace Coordinates
variable [IsDomain R] (Z : Coordinates z U b)

theorem frob_det {σ : K →+* K} (ψ : V →ₛₗ[σ] V) (φ : R →+* R)
    (F : R ⊗[K] V →+ R ⊗[K] V) (h : ∀ x v, F (x ⊗ₜ[K] v) = φ x ⊗ₜ[K] ψ v)
    (hs : ∀ t, F (z t) = z t) :
    ∃ hp : ∀ x ∈ U, ψ x ∈ U, φ Z.mat.det *
      algebraMap K R (b.det (fun i ↦ ⟨ψ (b i).val,hp _ (b i).property⟩)) = Z.mat.det := by
  let w := fun j ↦ ψ (b j).val
  have ht (i) : ∑ j, φ.mapMatrix Z.mat i j ⊗ₜ[K] w j =
      ∑ j, Z.mat i j ⊗ₜ[K] (b j).val := by
    have he := congrArg F (Z.expand (Z.a i))
    rw [map_sum,hs,←Z.expand (Z.a i)] at he
    simp only [h] at he
    exact he
  have he := congrArg Matrix.det (project _ _ _ ht)
  rw [det_mul,←RingHom.map_det] at he
  have hn : (φ.mapMatrix Z.mat).det ≠ 0 := by
    rw [←RingHom.map_det]
    exact left_ne_zero_of_mul (he.symm ▸ Z.mat_nz)
  have hv := stable _ _ _ ht hn
  rw [coefficient_det b w hv] at he
  exact ⟨stable_basis ψ hv,he⟩

theorem mono_det (A : V →ₗ[K] V) (hn : IsNilpotent A) (δ : R →+ R)
    (hδ : ∀ x y, δ (x*y) = x*δ y + δ x*y)
    (N : R ⊗[K] V →+ R ⊗[K] V)
    (h : ∀ x v, N (x ⊗ₜ[K] v) = δ x ⊗ₜ[K] v + x ⊗ₜ[K] A v)
    (hs : ∀ t, N (z t) = 0) :
    (∀ x ∈ U, A x ∈ U) ∧ δ Z.mat.det = 0 := by
  let w := fun j ↦ A (b j).val
  let B := Matrix.of fun i j ↦ -δ (Z.mat i j)
  have ht (i) : ∑ j, Z.mat i j ⊗ₜ[K] w j =
      ∑ j, B i j ⊗ₜ[K] (b j).val := by
    have he := congrArg N (Z.expand (Z.a i))
    simp only [map_sum,h,hs,Finset.sum_add_distrib] at he
    simp only [B,of_apply,neg_tmul,Finset.sum_neg_distrib]
    exact eq_neg_of_add_eq_zero_right he
  have hv := stable_basis A (stable _ _ _ ht Z.mat_nz)
  have he := project _ _ _ ht
  refine ⟨hv,deriv_det δ hδ (nil_coeff (b:=b) A hn hv) ?_⟩
  intro i j
  rw [he]
  exact (neg_neg _).symm

end Coordinates

#print axioms Coordinates.mono_det
#print axioms Coordinates.frob_det

end BUFM.Periods.FilteredDescent
end

end


-- CFSpans
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000

variable {K R V D : Type u} [Field K] [CommRing R] [Algebra K R]
    [AddCommGroup V] [Module K V] [Field D] {T : Type v}
    {I : Type w} [Fintype I] {n : ℕ}
open TensorProduct

variable {U : Submodule K V} {b : Basis I K U} [DecidableEq I]
    {k : Type x} [Field k] [Algebra k R] [Module k (R ⊗[K] V)] [IsDomain R]
    {S : Submodule k (R ⊗[K] V)}
namespace Coordinates

theorem independent {z : T → R ⊗[K] V} (Z : Coordinates z U b)
    (hu : IsUnit Z.mat.det) (c : I → R) (hc : ∑ j, c j • z (Z.a j) = 0) :
    ∀ j, c j = 0 := by
  rw [Z.combine] at hc
  have he : Z.matᵀ *ᵥ c = 0 := by
    funext j
    rw [←proj_expansion (b:=b) (Z.matᵀ *ᵥ c) j,hc,map_zero,Pi.zero_apply]
  have h := (Matrix.isUnit_transpose Z.mat).mpr ((isUnit_iff_isUnit_det _).mpr hu)
  rw [←Matrix.mulVec_zero Z.matᵀ, (mulVec_injective_of_isUnit h).eq_iff] at he
  exact fun j ↦ congrFun he j

theorem basis_of_ratios (Z : Coordinates (fun s : S ↦ s.val) U b)
    (hsc : ∀ (a : k) (v : R ⊗[K] V), a • v = algebraMap k R a • v)
    (h : ∀ e : I → S, ∃ c : k, (Z.minor e).det = Z.mat.det * algebraMap k R c)
    (hu : IsUnit Z.mat.det) :
    Nonempty (Basis I k S) := by
  have hi : LinearIndependent k Z.a := by
    apply (Fintype.linearIndependent_iff (R:=k) (v:=Z.a)).mpr
    intro c hc j
    have hz := congrArg S.subtype hc
    simp only [map_sum,map_smul,map_zero,Submodule.subtype_apply,hsc] at hz
    exact (map_eq_zero_iff _ (algebraMap k R).injective).mp
      (Z.independent hu (fun j ↦ algebraMap k R (c j)) hz j)
  refine ⟨Basis.mk hi ?_⟩
  intro s _
  obtain ⟨c,hc⟩ := Z.cramer h hu s
  apply (Submodule.mem_span_range_iff_exists_fun k).mpr
  refine ⟨c,S.subtype_injective ?_⟩
  simp only [map_sum,map_smul,Submodule.subtype_apply,hsc]
  exact hc

theorem ranks (Z : Coordinates (fun s : S ↦ s.val) U b)
    (hsc : ∀ (a : k) (v : R ⊗[K] V), a • v = algebraMap k R a • v)
    (h : ∀ e : I → S, ∃ c : k, (Z.minor e).det = Z.mat.det * algebraMap k R c)
    (hu : IsUnit Z.mat.det) :
    FiniteDimensional k S ∧ finrank k S = finrank K U ∧
    Submodule.span R (S : Set (R ⊗[K] V)) = U.baseChange R := by
  obtain ⟨d⟩ := Z.basis_of_ratios hsc h hu
  have he := Z.span hu
  rw [Subtype.range_coe_subtype] at he
  exact ⟨Module.Finite.of_basis d, (finrank_eq_card_basis d).trans (finrank_eq_card_basis b).symm,he⟩

#print axioms ranks
end Coordinates

end BUFM.Periods.FilteredDescent
end

end


-- CFGap
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000
variable {L V : Type u} [Field L] [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    {W : Submodule L V} {F G : ℤ → Submodule L V} {a : ℤ}


def degree (W : Submodule L V) (F : ℤ → Submodule L V) :=
  ∑ᶠ j : ℤ, (j:ℚ) * (count W F j:ℚ)

theorem total_int (W : Submodule L V) (hf : Antitone F)
    (ha : ∃ a, F a = ⊤) (hb : ∃ b, F b = ⊥) :
    ∃ d : ℤ, degree W F = (d:ℚ) := by
  obtain ⟨A⟩ := adapted W hf ha.choose_spec hb.choose_spec (Fintype.card_fin (finrank L W))
  exact ⟨∑ j, A.wt j,by rw [degree,A.sum,Int.cast_sum]⟩

theorem finite_weights (W : Submodule L V) (hf : Antitone F)
    (ha : ∃ a, F a = ⊤) (hb : ∃ b, F b = ⊥) :
    (Function.support (fun j : ℤ ↦ (j:ℚ) * (count W F j:ℚ))).Finite := by
  obtain ⟨A⟩ := adapted W hf ha.choose_spec hb.choose_spec (Fintype.card_fin (finrank L W))
  apply (Set.finite_range A.wt).subset
  intro j hj
  apply Classical.byContradiction
  intro h
  have hn (i) : A.wt i ≠ j := fun e ↦ h ⟨i,e⟩
  apply hj
  simp [←A.weight,hn]

/-- Difference of two Hodge numbers when only one step changes. -/
theorem one_gap (W : Submodule L V) (hf : Antitone F) (hg : Antitone G)
    (ha : ∃ a, F a = ⊤) (hb : ∃ b, F b = ⊥)
    (ha' : ∃ a, G a = ⊤) (hb' : ∃ b, G b = ⊥)
    (he : ∀ n, n≠a → F n=G n) :
    degree W F - degree W G =
      (finrank L (W ⊓ F a : Submodule L V):ℚ) - finrank L (W ⊓ G a : Submodule L V) := by
  let gap := fun n : ℤ ↦ (finrank L (W ⊓ F n : Submodule L V):ℚ) -
    finrank L (W ⊓ G n : Submodule L V)
  have h0 (n) (hn : n≠a) : gap n=0 := by unfold gap;rw [he n hn,sub_self]
  have h (n : ℤ) : (n:ℚ) * (count W F n:ℚ) - (n:ℚ) * (count W G n:ℚ) =
      (n:ℚ)*gap n - (n:ℚ)*gap (n+1) := by
    unfold gap count
    rw [Nat.cast_sub (Submodule.finrank_mono (inf_le_inf_left W (hf (show n≤n+1 by omega)))),
      Nat.cast_sub (Submodule.finrank_mono (inf_le_inf_left W (hg (show n≤n+1 by omega))))]
    ring
  have hs {j : ℤ} {f : ℤ → ℚ} (h : ∀ n, n ≠ j → f n = 0) : (Function.support f).Finite :=
    (Set.finite_singleton j).subset fun n hn ↦ Classical.byContradiction fun h' ↦ hn (h n h')
  have hz (n : ℤ) (hn : n≠a) : (n:ℚ)*gap n=0 := by rw [h0 n hn,mul_zero]
  have hz' (n : ℤ) (hn : n≠a-1) : (n:ℚ)*gap (n+1)=0 := by rw [h0 _ (by omega),mul_zero]
  rw [degree,degree,←finsum_sub_distrib (finite_weights W hf ha hb) (finite_weights W hg ha' hb'),
    finsum_congr h,finsum_sub_distrib (hs hz) (hs hz'),finsum_eq_single _ a hz,
    finsum_eq_single _ (a-1) hz',sub_add_cancel,Int.cast_sub,Int.cast_one]
  change _ = gap a
  ring

#print axioms one_gap
end BUFM.Periods.FilteredDescent
end

end


-- CFHyperplane
section


set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000
variable {L V : Type u} [Field L] [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    {W : Submodule L V} {F G : ℤ → Submodule L V} {a : ℤ}


theorem dual_unit {x : V} (hx : x ≠ 0) : ∃ f : V →ₗ[L] L, f x = 1 := by
  let b := Module.finBasis L V
  obtain ⟨i,hi⟩ : ∃ i, b.repr x i ≠ 0 := by
    apply Classical.byContradiction
    intro h
    apply hx
    apply b.ext_elem_iff.mpr
    intro i
    rw [map_zero,Finsupp.coe_zero,Pi.zero_apply]
    exact Classical.byContradiction fun h' ↦ h ⟨i,h'⟩
  exact ⟨(b.repr x i)⁻¹ • b.coord i,inv_mul_cancel₀ hi⟩

theorem separator {x : V} (hx : x∉W) :
    ∃ f : V →ₗ[L] L, f x = 1 ∧ ∀ y∈W, f y = 0 := by
  obtain ⟨f,hf⟩ := dual_unit (L:=L) (x:=W.mkQ x) fun e ↦ hx ((Submodule.Quotient.mk_eq_zero W).mp e)
  refine ⟨f.comp W.mkQ,hf,?_⟩
  intro y hy
  rw [LinearMap.comp_apply,Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero W).mpr hy,map_zero]

theorem hyperplane {x : V} {f : V →ₗ[L] L} (hx : x∈W) (hf : f x=1) :
    1 + finrank L (W ⊓ LinearMap.ker f : Submodule L V) = finrank L W := by
  let φ := f.comp W.subtype
  have hs : Function.Surjective φ := by
    intro c
    exact ⟨c • (⟨x,hx⟩ : W),by
      rw [map_smul,smul_eq_mul,show φ ⟨x,hx⟩ = 1 from hf,mul_one]⟩
  have h := φ.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,finrank_self] at h
  unfold φ at h
  rw [LinearMap.ker_comp,(Submodule.equivMapOfInjective W.subtype W.subtype_injective _).finrank_eq,
    Submodule.map_comap_subtype] at h
  exact h

theorem some_step (h : Antitone F) (ha : ∃ a, F a = ⊤) (hb : ∃ b, F b = ⊥)
    (x : V) (hx : x ≠ 0) : ∃ j, x ∈ F j ∧ x∉F (j+1) := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  have h₀ (i) (hi : x∈F i) : i<b := by
    apply lt_of_not_ge
    intro he
    exact hx (show x∈(⊥ : Submodule L V) by rw [←hb];exact h he hi)
  let S : Set ℤ := {n | a≤n ∧ x∈F n}
  have hs : S.Finite := (Set.finite_Icc a b).subset fun n hn ↦ ⟨hn.1,(h₀ n hn.2).le⟩
  obtain ⟨i,hi,hmax⟩ := hs.exists_maximal_wrt id S ⟨a,le_rfl,by rw [ha];exact Submodule.mem_top⟩
  refine ⟨i,hi.2,fun he ↦ ?_⟩
  have h' : i = i+1 := hmax (i+1) ⟨hi.1.trans (by omega),he⟩ (show i ≤ i+1 by omega)
  omega

#print axioms hyperplane
end BUFM.Periods.FilteredDescent
end

end


-- CFLower
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000
variable {L V : Type u} [Field L] [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    {W : Submodule L V} {F G : ℤ → Submodule L V} {a : ℤ}


structure Good (F : ℤ → Submodule L V) : Prop where
  decreasing : Antitone F
  first : ∃ a, F a=⊤
  last : ∃ b, F b=⊥

def drop (F : ℤ → Submodule L V) (a : ℤ) (B : Submodule L V) :=
  fun n ↦ if n=a then F n ⊓ B else F n

theorem drop_le (F : ℤ → Submodule L V) (a : ℤ) (B : Submodule L V) :
    drop F a B ≤ F := by
  intro n
  dsimp [drop]
  split
  · exact inf_le_left
  exact le_rfl

theorem good_drop {B : Submodule L V} (hf : Good F) (hb : F (a+1) ≤ B) :
    Good (drop F a B) := by
  refine ⟨?_,?_,?_⟩
  · intro i j hij
    rcases hij.eq_or_lt with e|h
    · rw [e]
    refine (drop_le F a B j).trans ?_
    unfold drop
    split
    next he =>
      subst i
      exact le_inf (hf.decreasing hij) ((hf.decreasing (by omega)).trans hb)
    exact hf.decreasing hij
  · obtain ⟨i,hi⟩ := hf.first
    refine ⟨min i (a-1),top_unique ?_⟩
    rw [drop,if_neg (by omega),←hi]
    exact hf.decreasing (min_le_left _ _)
  obtain ⟨j,hj⟩ := hf.last
  exact ⟨j,eq_bot_iff.mpr ((drop_le F a B j).trans hj.le)⟩

theorem gap_drop {x : V} {f : V →ₗ[L] L} (hf : Good F)
    (hb : F (a+1) ≤ LinearMap.ker f) (hx : x∈W) (ha : x∈F a) (hh : f x=1) :
    let G := drop F a (LinearMap.ker f)
    degree W F - degree W G = 1 ∧ ∀ U : Submodule L V, degree U G ≤ degree U F := by
  let G := drop F a (LinearMap.ker f)
  have hg := good_drop hf hb
  have he (U : Submodule L V) : degree U F - degree U G =
      (finrank L (U ⊓ F a : Submodule L V):ℚ) - finrank L (U ⊓ G a : Submodule L V) :=
    one_gap U hf.decreasing hg.decreasing hf.first hf.last hg.first hg.last
      (fun n hn ↦ (if_neg hn).symm)
  constructor
  · rw [he,sub_eq_iff_eq_add]
    have hc := hyperplane (W:=W ⊓ F a) (x:=x) ⟨hx,ha⟩ hh
    have h₀ : 1 + finrank L (W ⊓ G a : Submodule L V) = finrank L (W ⊓ F a : Submodule L V) := by
      rw [show G a = F a ⊓ LinearMap.ker f from if_pos rfl,←inf_assoc]
      exact hc
    exact_mod_cast h₀.symm
  intro U
  apply sub_nonneg.mp
  rw [he]
  exact sub_nonneg.mpr (Nat.cast_le.mpr
    (Submodule.finrank_mono (inf_le_inf_left U (drop_le F a (LinearMap.ker f) a))))

theorem lower (hf : Good F) {x : V} (hx : x∈W) (hne : x ≠ 0) (d : ℕ) :
    ∃ G : ℤ → Submodule L V, Good G ∧ G ≤ F ∧ degree W F - degree W G = (d:ℚ) ∧
      (∀ U : Submodule L V, degree U G ≤ degree U F) ∧
      (d > 0 → ∃ a, x∈F a ∧ x∉G a) := by
  induction d generalizing F with
  | zero => exact ⟨F,hf,le_rfl,by simp,fun _ ↦ le_rfl,fun h ↦ by omega⟩
  | succ n ih =>
    obtain ⟨a,ha,hb⟩ := some_step hf.decreasing hf.first hf.last x hne
    obtain ⟨f,hh,hk⟩ := separator hb
    let H := drop F a (LinearMap.ker f)
    have hk' : F (a+1) ≤ LinearMap.ker f := fun y hy ↦ hk y hy
    obtain ⟨G,hg,hle,hgap,hmono,_⟩ := ih (F:=H) (good_drop hf hk')
    obtain ⟨he,hm⟩ := gap_drop hf hk' hx ha hh
    refine ⟨G,hg,hle.trans (drop_le F _ _),?_,fun U ↦ (hmono U).trans (hm U),
      fun _ ↦ ⟨a,ha,?_⟩⟩
    · rw [←sub_add_sub_cancel (degree W F) (degree W H),he,hgap,Nat.cast_succ,add_comm]
    intro hz
    have he' : x ∈ H a := hle a hz
    rw [show H a = F a ⊓ LinearMap.ker f from if_pos rfl] at he'
    exact one_ne_zero (hh.symm.trans he'.2)
#print axioms lower
end BUFM.Periods.FilteredDescent
end

end


-- CFNewton
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000
variable {K V U W : Type u} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]
    {σ : K ≃+* K} {v : K → ℚ}
    {I : Type v} [Fintype I] [DecidableEq I] {J : Type w} [Fintype J] [DecidableEq J]

structure InvariantOrder (v : K → ℚ) (σ : K ≃+* K) : Prop where
  mul : ∀ a b, a ≠ 0 → b ≠ 0 → v (a*b) = v a + v b
  fixed : ∀ a, v (σ a) = v a

theorem semilin_matrix (b : Basis I K V) (ψ : V →ₛₗ[σ.toRingHom] V) (w : I → V) :
    b.toMatrix (ψ ∘ b) * σ.toRingHom.mapMatrix (b.toMatrix w) =
      b.toMatrix (ψ ∘ w) := by
  ext i j
  have he := congrArg (fun x ↦ b.coord i (ψ x)) (b.sum_repr (w j))
  simp only [map_sum,map_smulₛₗ,map_smul,smul_eq_mul,Basis.coord_apply] at he
  rw [Matrix.mul_apply,Basis.toMatrix_apply,Function.comp_apply,←he]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

theorem semilin_ne (b : Basis I K V) {ψ : V →ₛₗ[σ.toRingHom] V}
    (hψ : Function.Injective ψ) : b.det (ψ ∘ b) ≠ 0 := by
  rcases isEmpty_or_nonempty I with h|h
  · rw [show ψ ∘ b = b by ext i;exact isEmptyElim i,b.det_self]
    exact one_ne_zero
  have hi : LinearIndependent K (ψ ∘ b) := by
    refine Fintype.linearIndependent_iff.mpr ?_
    intro g e i
    have hh : ∑ j, σ.symm (g j) • b j = 0 := by
      apply hψ
      rw [map_sum,map_zero]
      simp only [map_smulₛₗ,RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom,
        RingEquiv.apply_symm_apply]
      exact e
    exact (map_eq_zero_iff _ σ.symm.injective).mp
      (Fintype.linearIndependent_iff.mp b.linearIndependent _ hh i)
  exact ((is_basis_iff_det b).mp ⟨hi,hi.span_eq_top_of_card_eq_finrank
    (finrank_eq_card_basis b).symm⟩).ne_zero

theorem order_matrix (h : InvariantOrder v σ) (b c : Basis I K V)
    {ψ : V →ₛₗ[σ.toRingHom] V} (hψ : Function.Injective ψ) :
    v (b.det (ψ ∘ b)) = v (c.det (ψ ∘ c)) := by
  have he : b.det (ψ ∘ b) * σ (b.det c) = b.det c * c.det (ψ ∘ c) := by
    simp only [Basis.det_apply]
    change _ * σ.toRingHom _ = _
    rw [RingHom.map_det,←Matrix.det_mul,←Matrix.det_mul,semilin_matrix,
      b.toMatrix_mul_toMatrix]
  have h₀ := (b.isUnit_det c).ne_zero
  have hh := congrArg v he
  rw [h.mul _ _ (semilin_ne b hψ) ((map_ne_zero_iff _ σ.injective).mpr h₀),
    h.mul _ _ h₀ (semilin_ne c hψ),h.fixed,add_comm _ (v (b.det c))] at hh
  exact add_left_cancel hh

theorem order_basis (h : InvariantOrder v σ) (b : Basis I K V) (c : Basis J K V)
    {ψ : V →ₛₗ[σ.toRingHom] V} (hψ : Function.Injective ψ) :
    v (b.det (ψ ∘ b)) = v (c.det (ψ ∘ c)) := by
  let e := Fintype.equivOfCardEq ((finrank_eq_card_basis b).symm.trans
    (finrank_eq_card_basis c))
  rw [order_matrix h b (c.reindex e.symm) hψ,Basis.det_reindex]
  simp only [Function.comp_def,Basis.reindex_apply,Equiv.symm_symm,Equiv.apply_symm_apply]

#print axioms order_basis
end BUFM.Periods.FilteredDescent
end

end
