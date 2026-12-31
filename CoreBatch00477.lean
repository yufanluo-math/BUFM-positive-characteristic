import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Positive.ChooseTests
import BUFM.HenselBasis
import BUFM.DiscriminantChange
import CoreBatch00391
import CoreBatch00259
import CoreBatch00236
import Mathlib.CategoryTheory.Galois.EssSurj
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.ContinuousOn


-- Positive.EigenbasesOverAnAlgebraicallyClosedField
section




/-! # An eigenbasis without any restriction on the multiplicities -/
noncomputable section
namespace BUFM.SatakePolynomial
open Matrix Module Polynomial
open scoped Classical
universe u v w
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 280000
variable {F : Type u} [Field F] {n : ℕ} {ι : Type v} [Fintype ι]
    {A : Matrix (Fin n) (Fin n) F}

variable [IsAlgClosed F]

theorem eigenbasis (h : Module.End.IsSemisimple (toLin' A)) :
    ∃ (b : Basis (Fin n) F (Fin n → F)) (a : Fin n → F), ∀ i, A *ᵥ b i = a i • b i := by
  let S := {x : Fin n → F | ∃ y : F, A *ᵥ x = y • x}
  have hs : Submodule.span F (Set.range (Subtype.val : S → Fin n → F)) = ⊤ := by
    apply top_unique
    rw [← Module.End.iSup_maxGenEigenspace_eq_top (toLin' A)]
    apply iSup_le
    intro y
    rw [h.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace]
    exact fun x hx ↦ Submodule.subset_span ⟨⟨x,y,Module.End.mem_eigenspace_iff.mp hx⟩,rfl⟩
  have h₀ := Lattice.select hs
  rw [finrank_top,finrank_pi,Fintype.card_fin] at h₀
  obtain ⟨u,hu⟩ := h₀
  let b := basisOfTopLeSpanOfCardEqFinrank (Subtype.val ∘ u) hu.ge (by simp)
  have hb : ⇑b = Subtype.val ∘ u := coe_basisOfTopLeSpanOfCardEqFinrank _ _ _
  choose a ha using fun i ↦ (u i).prop
  exact ⟨b,a,fun i ↦ by rw [hb]; exact ha i⟩

end BUFM.SatakePolynomial

end
end


-- Positive.MatrixOfASemisimpleOperator
section




/-! # Semisimplicity and the conjugacy class of a diagonal matrix -/
noncomputable section
namespace BUFM.SatakePolynomial
open Matrix Module Polynomial
open scoped Classical
universe u v w
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 280000
variable {F : Type u} [Field F] {n : ℕ} {ι : Type v} [Fintype ι]
    {A : Matrix (Fin n) (Fin n) F}

theorem diagonalization [IsAlgClosed F] (h : Module.End.IsSemisimple (toLin' A)) :
    ∃ (U : GL (Fin n) F) (d : Fin n → F), A = U.val * diagonal d * U.inv := by
  obtain ⟨b,d,hb⟩ := eigenbasis h
  obtain ⟨U,hU⟩ := Matrix.GeneralLinearGroup.toLin.surjective
    (LinearMap.GeneralLinearGroup.ofLinearEquiv b.equivFun.symm)
  have hcol (x) : U.val *ᵥ x = ∑ i, x i • b i := by
    change (Matrix.GeneralLinearGroup.toLin U).val x = _
    rw [hU]
    exact b.equivFun_symm_apply x
  have he : A * U.val = U.val * diagonal d := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro x
    change (A * U.val) *ᵥ x = (U.val * diagonal d) *ᵥ x
    rw [← mulVec_mulVec,← mulVec_mulVec,hcol,hcol]
    change toLin' A (∑ i, x i • b i) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul,Matrix.toLin'_apply,hb,Matrix.mulVec_diagonal,smul_smul,mul_comm]
  exact ⟨U,d,by rw [← he,Matrix.mul_assoc,U.val_inv,mul_one]⟩

end BUFM.SatakePolynomial

end
end


-- Positive.IntertwinersOfTheSemisimpleParts
section



/-! # Intertwining two endomorphisms also intertwines their semisimple parts -/
noncomputable section
namespace BUFM.Isobaric.FrobeniusPart
open Matrix Module
open scoped Classical
universe u v
set_option maxHeartbeats 3700000
variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {F S D H Z : Module.End ℂ V} {c : ℂ} {x : V} {n : ℕ}


theorem Part.scale (h : Part F S) (a : ℂ) : Part (a • F) (a • S) where
  commutes := (h.commutes.smul_left a).smul_right a
  nil := by rw [← smul_sub]; exact h.nil.smul a
  semisimple := Module.End.IsSemisimple_smul a h.semisimple

theorem Part.powers_on_vector (h : Part F S) (hx : S x = c • x) (k : ℕ) :
    ((F - c • 1)^k) x = ((F-S)^k) x := by
  induction k with
  | zero => rw [pow_zero,pow_zero]
  | succ k ih =>
    rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,ih]
    have hc : Commute S (F-S) := h.commutes.symm.sub_right (Commute.refl _)
    have he := LinearMap.congr_fun (hc.pow_right k).eq x
    rw [Module.End.mul_apply,Module.End.mul_apply,hx,map_smul] at he
    rw [LinearMap.sub_apply,LinearMap.sub_apply,he,LinearMap.smul_apply,Module.End.one_apply]

end BUFM.Isobaric.FrobeniusPart

end
end


-- Positive.IntertwiningTheGeneralizedEigenspaces
section


/-! # The image of an eigenvector of the semisimple part under an intertwiner -/
noncomputable section
namespace BUFM.Isobaric.FrobeniusPart
open Matrix Module
open scoped Classical
universe u v
set_option maxHeartbeats 3700000
variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {F S D H Z : Module.End ℂ V} {c : ℂ} {x : V} {n : ℕ}


theorem move_power (he : H * D = D * F) (c : ℂ) (k : ℕ) :
    (H - c • 1)^k * D = D * (F - c • 1)^k := by
  have hs : (H - c • 1) * D = D * (F - c • 1) := by
    rw [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,he]
  induction k with
  | zero => rw [pow_zero,pow_zero,mul_one,one_mul]
  | succ k ih => rw [pow_succ,pow_succ,mul_assoc,hs,← mul_assoc,ih,mul_assoc]

theorem Part.mapped_vector (h : Part F S) (l : Part H Z)
    (he : H * D = D * F) (hx : S x = c • x) : Z (D x) = c • D x := by
  obtain ⟨k,hk⟩ := h.nil
  have hm : D x ∈ H.genEigenspace c (k : ℕ∞) := by
    rw [Module.End.mem_genEigenspace_nat,LinearMap.mem_ker,← Module.End.mul_apply,
      move_power he,Module.End.mul_apply,h.powers_on_vector hx,hk,LinearMap.zero_apply,map_zero]
  exact Module.End.apply_eq_of_mem_of_comm_of_isFinitelySemisimple_of_isNil hm
    l.commutes l.semisimple.isFinitelySemisimple l.nil

end BUFM.Isobaric.FrobeniusPart

end
end


-- Extended755.E385
section


/-! # The operator on a maximal homogeneous Jordan string -/
set_option autoImplicit false
noncomputable section
namespace BUFM.SatakePolynomial
open Matrix Module Finset
open scoped Classical
universe u v
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 420000
namespace StringProjection
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
  {N F : Module.End k V} {q a b : k} {d : ℕ} {x : V} {f : V →ₗ[k] k}

def projector (N : Module.End k V) (d : ℕ) (x : V) (f : V →ₗ[k] k) :
    Module.End k V :=
  ∑ i ∈ range (d+1), (f.comp (N^i)).smulRight ((N^(d-i)) x)

theorem eval (N : Module.End k V) (d : ℕ) (x : V) (f : V →ₗ[k] k) (v : V) :
    projector N d x f v = ∑ i ∈ range (d+1), f ((N^i) v) • (N^(d-i)) x := by
  rw [projector,LinearMap.sum_apply]
  rfl

theorem with_monodromy (hn : N^(d+1) = 0) (x : V) (f : V →ₗ[k] k) :
    Commute (projector N d x f) N := by
  apply LinearMap.ext
  intro v
  rw [Module.End.mul_apply,Module.End.mul_apply,eval,eval,map_sum,
    Finset.sum_range_succ,Finset.sum_range_succ' _ d]
  rw [← Module.End.mul_apply,← pow_succ,hn,LinearMap.zero_apply,map_zero,zero_smul,
    add_zero,map_smul,Nat.sub_zero,← Module.End.mul_apply,← pow_succ',hn,
    LinearMap.zero_apply,smul_zero,add_zero]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [map_smul,← Module.End.mul_apply,← pow_succ,← Module.End.mul_apply,← pow_succ',
    show d-(i+1)+1 = d-i by have := Finset.mem_range.mp hi; omega]

end StringProjection
end BUFM.SatakePolynomial
end

set_option autoImplicit false
noncomputable section
namespace BUFM.SatakePolynomial
open Matrix Module Finset
open scoped Classical
universe u v
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 420000
namespace StringProjection
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
  {N F : Module.End k V} {q a b : k} {d : ℕ} {x : V} {f : V →ₗ[k] k}

theorem iterated (h : ∀ v, N (F v) = q • F (N v)) (i : ℕ) (v : V) :
    (N^i) (F v) = q^i • F ((N^i) v) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ' N,Module.End.mul_apply,ih,map_smul,h,smul_smul,pow_succ,
      Module.End.mul_apply]

theorem scaling (h : ∀ v, N (F v) = q • F (N v)) (hf : ∀ v, f (F v) = b * f v)
    (hx : F x = a • x) (i : ℕ) :
    a * f ((N^i) x) = q^i * b * f ((N^i) x) := by
  have e := congrArg f (iterated h i x)
  rw [hx,map_smul,map_smul,map_smul,hf,smul_eq_mul,smul_eq_mul,← mul_assoc] at e
  exact e

theorem fixes (h : ∀ v, N (F v) = q • F (N v)) (hf : ∀ v, f (F v) = b * f v)
    (hx : F x = a • x) (ht : f ((N^d) x) = 1)
    (hb : b ≠ 0) (hq : Function.Injective (fun i : ℕ ↦ q^i)) :
    projector N d x f x = x := by
  have ha := scaling h hf hx d
  rw [ht,mul_one,mul_one] at ha
  rw [eval,Finset.sum_eq_single d]
  · rw [ht,one_smul,Nat.sub_self,pow_zero,Module.End.one_apply]
  · intro i _ hi
    have hu : f ((N^i) x) = 0 := by
      by_contra hn
      have e := mul_right_cancel₀ hn (scaling h hf hx i)
      exact hi (hq (mul_right_cancel₀ hb (e.symm.trans ha)))
    rw [hu,zero_smul]
  · simp

end StringProjection
end BUFM.SatakePolynomial
end

end


-- Extended755.E386
section


/-! # A simultaneous idempotent for Frobenius and monodromy -/
set_option autoImplicit false
noncomputable section
namespace BUFM.SatakePolynomial
open Matrix Module Finset
open scoped Classical
universe u v
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 420000
namespace StringProjection
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
  {N F : Module.End k V} {q a b : k} {d : ℕ} {x : V} {f : V →ₗ[k] k}

theorem with_frobenius (h : ∀ v, N (F v) = q • F (N v)) (hf : ∀ v, f (F v) = b * f v)
    (hx : F x = a • x) (ht : f ((N^d) x) = 1) (hq : q ≠ 0) :
    Commute (projector N d x f) F := by
  have ha := scaling h hf hx d
  rw [ht,mul_one,mul_one] at ha
  apply LinearMap.ext
  intro v
  rw [Module.End.mul_apply,Module.End.mul_apply,eval,eval,map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have e : (q^i * b) • (N^(d-i)) x = F ((N^(d-i)) x) := by
    suffices hh : (q^(d-i)) • ((q^i * b) • (N^(d-i)) x) =
        (q^(d-i)) • F ((N^(d-i)) x) by
      apply_fun ((q^(d-i))⁻¹ • ·) at hh
      simpa only [inv_smul_smul₀ (pow_ne_zero (d-i) hq)] using hh
    rw [smul_smul,← mul_assoc,← pow_add,Nat.sub_add_cancel (Nat.le_of_lt_succ
      (Finset.mem_range.mp hi)),← ha,← iterated h,hx,map_smul]
  rw [map_smul,← e,iterated h i v,map_smul,hf,smul_eq_mul,smul_smul]
  congr 1
  ring

theorem idempotent (hn : N^(d+1) = 0) (h : projector N d x f x = x) :
    IsIdempotentElem (projector N d x f) := by
  apply LinearMap.ext
  intro v
  rw [Module.End.mul_apply,eval N d x f v,map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul,← Module.End.mul_apply,((with_monodromy hn x f).pow_right _).eq,
    Module.End.mul_apply,h]

end StringProjection
end BUFM.SatakePolynomial
end

set_option autoImplicit false
noncomputable section
namespace BUFM.SatakePolynomial
open Matrix Module Finset
open scoped Classical
universe u v
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 420000
namespace StringProjection
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
  {N F : Module.End k V} {q a b : k} {d : ℕ} {x : V} {f : V →ₗ[k] k}

theorem bound (h : projector N d x f = 1) : finrank k V ≤ d + 1 := by
  let T : V →ₗ[k] (Fin (d+1) → k) := LinearMap.pi fun i ↦ f.comp (N^i.val)
  have hT : Function.Injective T := by
    intro u v huv
    suffices h' : projector N d x f u = projector N d x f v by
      simpa only [h,Module.End.one_apply] using h'
    rw [eval,eval]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have e : f ((N^i) u) = f ((N^i) v) := congrFun huv ⟨i,mem_range.mp hi⟩
    rw [e]
  simpa only [finrank_pi,Fintype.card_fin] using LinearMap.finrank_le_finrank_of_injective hT

def indecomposable (F N : Module.End k V) : Prop :=
  ∀ P : Module.End k V, Commute P F → Commute P N → IsIdempotentElem P → P = 0 ∨ P = 1

theorem length_bound (hi : indecomposable F N) (hn : N^(d+1) = 0)
    (h : ∀ v, N (F v) = q • F (N v)) (hf : ∀ v, f (F v) = b * f v)
    (hx : F x = a • x) (ht : f ((N^d) x) = 1)
    (hb : b ≠ 0) (hq : Function.Injective (fun i : ℕ ↦ q^i)) (hc : q ≠ 0) :
    finrank k V ≤ d + 1 := by
  have he := fixes h hf hx ht hb hq
  rcases hi _ (with_frobenius h hf hx ht hc) (with_monodromy hn x f)
    (idempotent hn he) with hz | hu
  · rw [hz,LinearMap.zero_apply] at he
    rw [← he,map_zero,map_zero] at ht
    exact (zero_ne_one ht).elim
  · exact bound hu

end StringProjection
end BUFM.SatakePolynomial
end

end


-- Extended755.E387
section


/-! # A normalized pair of eigenvectors on the two ends of a nonzero power -/
set_option autoImplicit false
noncomputable section
namespace BUFM.SatakePolynomial
open Matrix Module Finset
open scoped Classical
universe u v
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 420000
namespace StringProjection
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
  {N F : Module.End k V} {q a b : k} {d : ℕ} {x : V} {f : V →ₗ[k] k}
variable {ι : Type u} {B : Basis ι k V} {a₀ : ι → k}

theorem dual_eigen (hB : ∀ i, F (B i) = a₀ i • B i) (j : ι) (v : V) :
    B.coord j (F v) = a₀ j * B.coord j v := by
  have e : (B.coord j).comp F = a₀ j • B.coord j := by
    apply B.ext
    intro i
    rw [LinearMap.comp_apply,hB,map_smul,LinearMap.smul_apply,
      Basis.coord_apply,Basis.repr_self_apply]
    split
    · rename_i hi; rw [hi]
    · rw [smul_zero,smul_zero]
  exact LinearMap.congr_fun e v

theorem normalized_eigen_pair (B : Basis ι k V) (hB : ∀ i, F (B i) = a₀ i • B i)
    (hF : Function.Injective F) (hn : N^d ≠ 0) :
    ∃ (x : V) (f : V →ₗ[k] k) (a b : k), b ≠ 0 ∧ F x = a • x ∧
      (∀ v, f (F v) = b * f v) ∧ f ((N^d) x) = 1 := by
  obtain ⟨i,hi⟩ : ∃ i, (N^d) (B i) ≠ 0 := by
    by_contra! h
    exact hn (B.ext h)
  let y := (N^d) (B i)
  obtain ⟨j,hj⟩ : ∃ j, B.coord j y ≠ 0 := by
    by_contra! h
    apply hi
    apply B.repr.injective
    rw [map_zero]
    exact Finsupp.ext h
  refine ⟨B i,(B.coord j y)⁻¹ • B.coord j,a₀ i,a₀ j,?_,hB i,?_,?_⟩
  · intro e
    exact B.ne_zero j (hF (by rw [hB,e,zero_smul,map_zero]))
  · intro v
    rw [LinearMap.smul_apply,LinearMap.smul_apply,dual_eigen hB,smul_eq_mul,smul_eq_mul,
      mul_left_comm]
  · exact inv_mul_cancel₀ hj

end StringProjection
end BUFM.SatakePolynomial
end

set_option autoImplicit false
noncomputable section
namespace BUFM.SatakePolynomial
open Matrix Module Finset
open scoped Classical
universe u v
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 420000
namespace StringProjection
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
  {N F : Module.End k V} {q a b : k} {d : ℕ} {x : V} {f : V →ₗ[k] k}
variable {ι : Type u} {B : Basis ι k V} {a₀ : ι → k}

theorem top_power (B : Basis ι k V) (hB : ∀ i, F (B i) = a₀ i • B i)
    (hF : Function.Injective F) (hi : indecomposable F N)
    (h : ∀ v, N (F v) = q • F (N v))
    (hq : Function.Injective (fun i : ℕ ↦ q^i)) (hc : q ≠ 0)
    (hp : 0 < finrank k V) : N ^ (finrank k V - 1) ≠ 0 := by
  intro h0
  haveI : Nontrivial V := Module.nontrivial_of_finrank_pos hp
  have hs : ∃ i : ℕ, N^i = 0 := ⟨_,h0⟩
  have hm := Nat.find_min' hs h0
  have he := Nat.find_spec hs
  have hk : Nat.find hs ≠ 0 := by
    intro ez
    rw [ez,pow_zero] at he
    exact one_ne_zero he
  obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [hd] at he hm
  have hd' : N^d ≠ 0 := Nat.find_min hs (by omega : d < Nat.find hs)
  obtain ⟨x,f,a,b,hb,hx,hf,ht⟩ := normalized_eigen_pair B hB hF hd'
  have hr := length_bound hi he h hf hx ht hb hq hc
  omega

end StringProjection
end BUFM.SatakePolynomial
end

end


-- Positive.IsomorphismOfTheTwoLocalFields
section


/-! # Order preserving isomorphisms on units and on general linear groups -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Module Topology Filter Jacquet Jacquet.Series
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 360000
variable {P Q : Place.{u}} {ι F : Type u} [Field F] [LinearOrder ι] [Fintype ι]
    {n : ℕ} {w : F} {χ : ι → Q.Fˣ →* F}
    {D : Frame P ι n} {D' : Frame Q ι n} {d : P.Valuation} {d' : Q.Valuation}

variable [TopologicalSpace P.F] [TopologicalSpace Q.F]

structure FieldChange (d : P.Valuation) (d' : Q.Valuation) where
  e : P.F ≃+* Q.F
  cont : Continuous e
  back : Continuous e.symm
  order : ∀ t, d'.order (Units.map e.toMonoidHom t) = d.order t

namespace FieldChange
variable (a : FieldChange d d')

def units : P.Fˣ →* Q.Fˣ := Units.map a.e.toMonoidHom

def matrices : GL ι P.F →* GL ι Q.F := GeneralLinearGroup.map a.e.toRingHom

def reverse : FieldChange d' d where
  e := a.e.symm
  cont := a.back
  back := a.cont
  order t := by
    rw [← a.order]
    congr 1
    exact Units.ext (a.e.apply_symm_apply t.val)

theorem inverse_units (t : P.Fˣ) : a.reverse.units (a.units t) = t :=
  Units.ext (a.e.symm_apply_apply t.val)

theorem right_inverse (g : GL ι Q.F) : a.matrices (a.reverse.matrices g) = g := by
  apply Units.ext
  ext i j
  exact a.e.apply_symm_apply _

theorem onto : Function.Surjective (a.matrices (ι:=ι)) :=
  fun g ↦ ⟨_,a.right_inverse g⟩

variable [IsTopologicalRing P.F]

theorem cont_units : Continuous a.units := by
  have h : Continuous (Units.val ∘ a.units) := a.cont.comp Units.continuous_val
  refine Units.continuous_iff.mpr ⟨h,?_⟩
  simp only [← map_inv]
  exact h.comp continuous_inv

theorem cont_matrices : Continuous (a.matrices (ι:=ι)) := by
  have h : Continuous (Units.val ∘ a.matrices (ι:=ι)) := by
    apply continuous_matrix
    intro i j
    exact a.cont.comp (Units.continuous_val.matrix_elem i j)
  refine Units.continuous_iff.mpr ⟨h,?_⟩
  simp only [← map_inv]
  exact h.comp continuous_inv

end FieldChange

end BUFM.Control.Panel

end
end


-- Positive.BorelCharactersUnderFieldIsomorphism
section



/-! # The diagonal entries and the square root of the Borel modulus -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Module Topology Filter Jacquet Jacquet.Series
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 360000
variable {P Q : Place.{u}} {ι F : Type u} [Field F] [LinearOrder ι] [Fintype ι]
    {n : ℕ} {w : F} {χ : ι → Q.Fˣ →* F}
    {D : Frame P ι n} {D' : Frame Q ι n} {d : P.Valuation} {d' : Q.Valuation}

variable [TopologicalSpace P.F] [TopologicalSpace Q.F]

namespace FieldChange
variable (a : FieldChange d d')

theorem on_borel (b : P.standardB ι) : a.matrices b.val ∈ Q.standardB ι := by
  intro i j hij
  change j < i at hij
  change a.e (b.val.val i j) = 0
  rw [Place.upper_entry b hij,map_zero]

theorem on_torus (b : P.standardB ι) (i : ι) :
    Q.diagonalMap ι ⟨a.matrices b.val,a.on_borel b⟩ i = a.units (P.diagonalMap ι b i) :=
  Units.ext rfl

theorem modulus (hw : w ≠ 0) (he : D'.e = D.e) (b : P.standardB ι) :
    D'.halfModulus d' hw (Q.diagonalMap ι ⟨a.matrices b.val,a.on_borel b⟩) =
      D.halfModulus d hw (P.diagonalMap ι b) := by
  simp only [Frame.halfModulus,diagonalCharacter,MonoidHom.coe_mk,OneHom.coe_mk,
    Frame.modAxis,a.on_torus,units,a.order,he]

theorem factor (hw : w ≠ 0) (he : D'.e = D.e) (b : P.standardB ι) (χ : ι → Q.Fˣ →* F) :
    D'.borelCharacter d' hw χ ⟨a.matrices b.val,a.on_borel b⟩ =
      D.borelCharacter d hw (fun i ↦ (χ i).comp a.units) b := by
  simp only [Frame.borelCharacter,MonoidHom.comp_apply,MonoidHom.mul_apply,a.modulus hw he,
    diagonalCharacter,MonoidHom.coe_mk,OneHom.coe_mk,a.on_torus]

theorem pullback [IsTopologicalRing P.F] (hw : w ≠ 0) (he : D'.e = D.e)
    (χ : ι → Q.Fˣ →* F) :
    Series.Pullback a.matrices (D.borelCharacter d hw (fun i ↦ (χ i).comp a.units))
      (D'.borelCharacter d' hw χ) :=
  ⟨a.cont_matrices,a.onto,a.on_borel,fun b ↦ a.factor hw he b χ⟩

end FieldChange

end BUFM.Control.Panel

end
end


-- Positive.TransportOfPrincipalEmbeddings
section


/-! # Transport of smooth irreducibility and embeddings into normalized induction -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Module Topology Filter Jacquet Jacquet.Series
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 360000
variable {P Q : Place.{u}} {ι F : Type u} [Field F] [LinearOrder ι] [Fintype ι]
    {n : ℕ} {w : F} {χ : ι → Q.Fˣ →* F}
    {D : Frame P ι n} {D' : Frame Q ι n} {d : P.Valuation} {d' : Q.Valuation}

variable [TopologicalSpace P.F] [TopologicalSpace Q.F] [IsTopologicalRing P.F] [IsTopologicalRing Q.F]
    {V : Type u} [AddCommGroup V] [Module F V]
    {r : GL ι P.F →* Module.End F V} {s : GL ι Q.F →* Module.End F V}

namespace FieldChange
variable (a : FieldChange d d') (hr : ∀ g, r g = s (a.matrices g))

omit [IsTopologicalRing Q.F] in
include hr in
theorem simple (hs : Frame.IrreducibleSmooth (P:=Q) s) :
    Frame.IrreducibleSmooth (P:=P) r := by
  refine ⟨hs.nonzero,?_,?_⟩
  · intro v
    obtain ⟨U,hU⟩ := hs.smooth v
    exact ⟨U.comap a.matrices a.cont_matrices,fun g hg ↦ by rw [hr];exact hU _ hg⟩
  · intro X h
    apply hs.simple X
    intro g
    obtain ⟨g,rfl⟩ := a.onto g
    rw [← hr]
    exact h g

def pull (hr : ∀ g, r g = s (a.matrices g)) (hw : w ≠ 0) (he : D'.e = D.e)
    (M : D'.PrincipalEmbedding d' hw s χ) :
    D.PrincipalEmbedding d hw r (fun i ↦ (χ i).comp a.units) where
  smooth i := (M.smooth i).preimage a.cont_units
  map := (a.pullback hw he χ).onFunctions.comp M.map
  inj := (a.pullback hw he χ).injective.comp M.inj
  equiv := by
    intro g v
    rw [LinearMap.comp_apply,hr,M.equiv,LinearMap.comp_apply]
    exact (a.pullback hw he χ).intertwines _ _

omit [IsTopologicalRing P.F] [IsTopologicalRing Q.F] in
include hr in
theorem reverse_equivariant (g : GL ι Q.F) : s g = r (a.reverse.matrices g) := by
  rw [hr,a.right_inverse]

end FieldChange

end BUFM.Control.Panel

end
end


-- Positive.ChangeOfHalfNormScalar
section


/-! # Identifying the normalizations on the two fields -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Module Topology Filter Jacquet Jacquet.Series
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 360000
variable {P Q : Place.{u}} {ι F : Type u} [Field F] [LinearOrder ι] [Fintype ι]
    {n : ℕ} {w : F} {χ : ι → Q.Fˣ →* F}
    {D : Frame P ι n} {D' : Frame Q ι n} {d : P.Valuation} {d' : Q.Valuation}

variable [TopologicalSpace P.F] [TopologicalSpace Q.F] [IsTopologicalRing P.F] [IsTopologicalRing Q.F]
    {V : Type u} [AddCommGroup V] [Module F V]
    {r : GL ι P.F →* Module.End F V} {s : GL ι Q.F →* Module.End F V}

namespace FieldChange
variable (a : FieldChange d d') (hr : ∀ g, r g = s (a.matrices g))

def change_root {w' : F} (hw' : w' ≠ 0) (hw : w ≠ 0) (he : w' = w)
    (M : D'.PrincipalEmbedding d' hw' s χ) : D'.PrincipalEmbedding d' hw s χ := by
  subst w'
  exact M

def to_source (a : FieldChange d d') (hr : ∀ g, r g = s (a.matrices g))
    {w' : F} (hw' : w' ≠ 0) (hw : w ≠ 0) (hroot : w' = w) (he : D'.e = D.e)
    (M : D'.PrincipalEmbedding d' hw' s χ) :
    D.PrincipalEmbedding d hw r (fun i ↦ (χ i).comp a.units) :=
  a.pull hr hw he (change_root hw' hw hroot M)

include hr in
theorem no_embedding {w' : F} (hw' : w' ≠ 0) (hw : w ≠ 0) (hroot : w' = w)
    (he : D'.e = D.e) (hn : ∀ ξ, ¬ Nonempty (D'.PrincipalEmbedding d' hw' s ξ)) :
    ∀ ξ, ¬ Nonempty (D.PrincipalEmbedding d hw r ξ) := by
  rintro ξ ⟨M⟩
  exact hn _ ⟨a.reverse.to_source (a.reverse_equivariant hr) hw hw' hroot.symm he.symm M⟩

end FieldChange

end BUFM.Control.Panel

end
end


-- Positive.MapsOfTheGeometricFibreWithItsNaturalAutomorphisms
section


/-! # Fullness on finite sets acted on by automorphisms of the fibre functor -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open CategoryTheory CategoryTheory.PreGaloisCategory
universe v w u
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 430000
variable {D : Type v} [Category.{w} D] (F : D ⥤ FintypeCat.{v})
    [GaloisCategory D] [FiberFunctor F] {C B : D}

theorem graph (f : F.obj C → F.obj B) :
    (∀ (g : Aut F) (x : F.obj C), f (g • x) = g • f x) ↔
    ∃ j : C ⟶ B, ∀ x, f x = F.map j x := by
  constructor
  · intro h
    let G := functorToAction F
    let q : G.obj C ⟶ G.obj B := {
      hom := f
      comm := fun g ↦ FintypeCat.hom_ext _ _ (h g) }
    refine ⟨G.preimage q,fun x ↦ ?_⟩
    exact (congrArg (fun t : G.obj C ⟶ G.obj B ↦ t.hom x) (G.map_preimage q)).symm
  · rintro ⟨j,hj⟩ g x
    rw [hj,hj]
    exact (FunctorToFintypeCat.naturality F F g.hom j x).symm

end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Positive.ContinuousFiniteSetsLiftToTheFibreFunctor
section


/-! # Realizing a continuous action by a single object of the Galois category -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open CategoryTheory CategoryTheory.PreGaloisCategory
universe v w u
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 430000
variable {D : Type v} [Category.{w} D] (F : D ⥤ FintypeCat.{v})
    [GaloisCategory D] [FiberFunctor F] {C B : D}

theorem image (Y : Type v) [Fintype Y] [MulAction (Aut F) Y] [TopologicalSpace Y]
    [DiscreteTopology Y] [ContinuousSMul (Aut F) Y] :
    ∃ C : D, ∃ e : Y ≃ F.obj C, ∀ (g : Aut F) y, e (g • y) = g • e y := by
  let X := Action.FintypeCat.ofMulAction (Aut F) (FintypeCat.of Y)
  letI : TopologicalSpace X.V := inferInstanceAs (TopologicalSpace Y)
  letI : DiscreteTopology X.V := inferInstanceAs (DiscreteTopology Y)
  letI : ContinuousSMul (Aut F) X.V := inferInstanceAs (ContinuousSMul (Aut F) Y)
  obtain ⟨C,⟨i⟩⟩ := exists_lift_of_continuous (F:=F) X
  let j := (Action.forget FintypeCat (Aut F)).mapIso i.symm
  refine ⟨C,FintypeCat.equivEquivIso.symm j,fun g y ↦ ?_⟩
  exact congr_fun (i.inv.comm g) y

end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Positive.SmallContinuousPermutationSetsOnTheGeometricPoint
section





/-! # Lifting the action after changing universes and identifying the profinite group -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open CategoryTheory CategoryTheory.PreGaloisCategory
universe v w u
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 430000
variable {D : Type (u+1)} [Category.{w} D] (F : D ⥤ FintypeCat.{u+1})
    [GaloisCategory D] [FiberFunctor F] {C B : D}

variable {Γ Y : Type u} [Group Γ] [TopologicalSpace Γ] (a : Γ ≃ₜ* Aut F)

theorem liftSet [Finite Y] (ρ : Γ →* Equiv.Perm Y) (h : IsLocallyConstant ρ) :
    ∃ C : D, ∃ e : Y ≃ F.obj C, ∀ g y, e (ρ g y) = a g • e y := by
  letI := Fintype.ofFinite Y
  letI : MulAction (Aut F) (ULift.{u+1} Y) := {
    smul := fun g y ↦ ULift.up (ρ (a.symm g) y.down)
    one_smul := fun y ↦ by
      change ULift.up (ρ (a.symm 1) y.down) = y
      rw [map_one,map_one,Equiv.Perm.one_apply]
    mul_smul := fun g k y ↦ by
      change ULift.up (ρ (a.symm (g * k)) y.down) = _
      rw [map_mul,map_mul,Equiv.Perm.mul_apply]
      rfl }
  letI : TopologicalSpace (ULift.{u+1} Y) := ⊥
  letI : DiscreteTopology (ULift.{u+1} Y) := ⟨rfl⟩
  letI : ContinuousSMul (Aut F) (ULift.{u+1} Y) := by
    constructor
    rw [continuous_prod_of_discrete_right]
    exact fun y ↦ ((h.comp_continuous a.symm.continuous).comp
      (fun b ↦ (ULift.up (b y.down) : ULift.{u+1} Y))).continuous
  obtain ⟨C,e,he⟩ := image F (ULift.{u+1} Y)
  refine ⟨C,Equiv.ulift.symm.trans e,fun g y ↦ ?_⟩
  rw [Equiv.trans_apply,Equiv.trans_apply,← he]
  change e (ULift.up (ρ g y)) = e (ULift.up (ρ (a.symm (a g)) y))
  rw [a.symm_apply_apply]

end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Positive.TransportOfTheContinuousActionAwayFromTheGenericPoint
section


/-! # Pulling the action back along a path -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open CategoryTheory CategoryTheory.PreGaloisCategory
universe v w u
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 430000
variable {D : Type (u+1)} [Category.{w} D] (F : D ⥤ FintypeCat.{u+1})
    {C B : D}

variable {Γ Y : Type u} [Group Γ] [TopologicalSpace Γ] (a : Γ ≃ₜ* Aut F)

variable (e : Y ≃ F.obj C)

def pullback : Γ →* Equiv.Perm Y where
  toFun g := e.trans ((MulAction.toPermHom (Aut F) (F.obj C) (a g)).trans e.symm)
  map_one' := by
    ext y
    change e.symm (a 1 • e y) = y
    rw [map_one,one_smul,e.symm_apply_apply]
  map_mul' g h := by
    ext y
    change e.symm (a (g*h) • e y) = e.symm (a g • e (e.symm (a h • e y)))
    rw [map_mul,mul_smul,e.apply_symm_apply]

theorem transform (g : Γ) (x : Y) : e (pullback F a e g x) = a g • e x :=
  e.apply_symm_apply _

theorem locallyConstant (x : Y) : IsLocallyConstant (fun g ↦ pullback F a e g x) := by
  have h : Continuous (fun g ↦ a g • e x) := a.continuous.smul continuous_const
  exact ((IsLocallyConstant.iff_continuous _).mpr h).comp e.symm

end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end


-- Positive.EquivariantMapsAndLiftedObjectsAtTheSecondGeometricPoint
section


/-! # Reconstructing the two parts of the equivalence after transport -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open CategoryTheory CategoryTheory.PreGaloisCategory
universe v w u
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 430000
variable {D : Type (u+1)} [Category.{w} D] (F : D ⥤ FintypeCat.{u+1})
    [GaloisCategory D] [FiberFunctor F] {C B : D}

variable {Γ Y : Type u} [Group Γ] [TopologicalSpace Γ] (a : Γ ≃ₜ* Aut F)

variable {Z : Type u} (e : Y ≃ F.obj C) (d : Z ≃ F.obj B)

theorem path_graph (f : Y → Z) :
    (∀ g x, f (pullback F a e g x) = pullback F a d g (f x)) ↔
    ∃ j : C ⟶ B, ∀ x, d (f x) = F.map j (e x) := by
  let u : F.obj C → F.obj B := fun x ↦ d (f (e.symm x))
  constructor
  · intro h
    have hq : ∀ (g : Aut F) (x : F.obj C), u (g • x) = g • u x := by
      intro g x
      obtain ⟨g,rfl⟩ := a.surjective g
      obtain ⟨y,rfl⟩ := e.surjective x
      simp only [u,← transform F a e,e.symm_apply_apply,h,transform F a d]
    obtain ⟨j,hj⟩ := (graph F u).mp hq
    exact ⟨j,fun x ↦ by simpa only [u,e.symm_apply_apply] using hj (e x)⟩
  · rintro ⟨j,hj⟩ g x
    apply d.injective
    rw [hj,transform,transform,hj]
    exact (FunctorToFintypeCat.naturality F F (a g).hom j (e x)).symm

theorem path_image {X : D → Type u} (t : ∀ C, X C ≃ F.obj C) [Finite Y]
    (ρ : Γ →* Equiv.Perm Y) (h : IsLocallyConstant ρ) :
    ∃ C : D, ∃ q : Y ≃ X C, ∀ g y, q (ρ g y) = pullback F a (t C) g (q y) := by
  obtain ⟨C,s,hs⟩ := liftSet F a ρ h
  refine ⟨C,s.trans (t C).symm,fun g y ↦ ?_⟩
  apply (t C).injective
  rw [transform]
  simp only [Equiv.trans_apply,Equiv.apply_symm_apply,hs]

end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint

end
end
