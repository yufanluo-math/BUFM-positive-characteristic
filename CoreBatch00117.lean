import CoreBatch00107
import BUFM.AdicLocus
import BUFM.TowerRoute
import BUFM.CoefficientAction
import CoreBatch00110
import Mathlib.RingTheory.Henselian
import Mathlib.Tactic.LinearCombination
import BUFM.OperatorSpaces
import Mathlib.RingTheory.Artinian.Module


-- BUFM.MarkedDirectRoute
section




/-! # Moving points in marked charts without a dimension hypothesis -/
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J W I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {F : FixedBase d p} {f : GK K →* F.Γ}
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {z : J → Frobenius K} {H₀ : Subgroup F.Γ}
variable {R : Type u} [Field R] {ν : Z →* Rˣ}

open Pattern IsLocalRing

variable [Fintype ι] [DecidableEq ι] {L : Catalogue S T}
    {ρ : GK K →* Point d ν}
variable [NumberField K] [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {s : ι → ℤ}
variable {Q : ι → ι → Prop} {e : Symmetry Q Z} {Λ : Type u} [CommRing Λ]
    [IsLocalRing Λ] [IsNoetherianRing Λ] {μ : Z →* Λˣ}
    {Y : OldPoints L.oldGroup e μ}
open Matrix

open Flags Series Curves Conormal Geometry
namespace Marking.Compatible
variable {N : Marking L p ρ C hS A} (U : Primes.Ground L p ρ) (D : N.Compatible Y)

variable [Fintype (Cells Q)]

variable [Finite (ResidueField Λ)] [IsAdicComplete (maximalIdeal Λ) Λ]
    [CharP (ResidueField Λ) p] [Finite Z]

variable [IsNoetherianRing (MvPowerSeries N.coords Λ)] {r : ℕ} {i : T}
    {B : Presentation N.words.B.w e μ N.run.seq.kernels N.words.m i}


open Incidence Path
variable {X : Type u} [TopologicalSpace X] {x : X}
    {W' : Type u} [CommRing W'] [IsDomain W'] [IsDiscreteValuationRing W']
    [Finite (ResidueField W')] [CharP (ResidueField W') p] {π : W'}
    [IsAdicComplete (Path.ideal π) W']
    {f : MvPowerSeries N.coords Λ →+* W'}
    {ys : Cells Q → N.words.B.U} {a₀ l : ℕ}
local notation "b₁" => MvPowerSeries.C N.coords Λ

include U in
set_option maxHeartbeats 1300000 in
theorem direct_route (CA : CommutativeAlgebra.{u}) (norm : Normalize.{u} p)
    (plan : BlockPlan D.base Y.values N.G.dual.root N.involution)
    (hloc : NormalLocal Λ) (hr : ringKrullDim Λ = r)
    (hB : B.AtResidual Y.values (D.bar.comp N.run.v)) (V : Neighborhood x B.ideal)
    (hy : ∀ k, N.base.q (N.run.v (ys k)) = 1)
    (hp : Irreducible π) (hl : a₀*4 < l)
    (ht : B.ideal ≤ RingHom.ker f) {w₀ : W'ˣ}
    (hv : f (B.raw.basisElement ys) = w₀.val * π^a₀)
    {t : Λ →+* W'} (b : Two π (l+a₀*4) (f.comp b₁) t) :
    ∃ g : MvPowerSeries N.coords Λ →+* W', ∃ hg : B.ideal ≤ RingHom.ker g,
      g.comp b₁ = t ∧
      Move (Formal.image V f ht) (Formal.image V g hg) ∧ UniqueAt (Formal.image V g hg) := by
  letI : Fintype N.letters := Fintype.ofFinite _
  haveI := toward_finite f
  obtain ⟨g,hg,_,he,hm,hu⟩ := D.tower.direct_route D.uniform CA norm (D.residual U) (D.pairing U)
    plan hB V hloc hr hy hp hl (map_local f) ht hv b
  exact ⟨g,hg,RingHom.ext he,hm,hu⟩

end Marking.Compatible
end BUFM.Primes

end
end


-- BUFM.SphericalColumn
section


/-! # On an integral eigenform the coefficient operators have the original Galois values -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Control
open LinearMap Module Matrix Spherical
universe u
variable {O M K ι : Type u} [CommRing O] [AddCommGroup M] [Module O M] [Field K] [Algebra O K]
    [Fintype ι] [DecidableEq ι] {q n : ℕ} {u : Oˣ} {A : ℕ → Module.End O M}
    {c : Module.End O M} {s : ℕ → K} {F : Matrix ι ι K} {V : LinearMap.range c →ₗ[O] K}

variable {f : O →+* K} {R : Matrix ι ι O} {β : ℕ → O} {x : M}

omit [Algebra O K] in
theorem coefficient_column (hf : Function.Injective f)
    (h : Parameter q (f.mapMatrix R) (f ∘ β) (f u.val))
    (he : ∀ j, A j x = β j • x) (i : ℕ) :
    fullCoefficient (Fintype.card ι) q u A i x = R.charpoly.coeff i • x := by
  have hv := h.coeff ((u.isUnit.map f).ne_zero) i
  rw [RingHom.mapMatrix_apply,Matrix.charpoly_map,Polynomial.coeff_map] at hv
  rw [← hf hv,fullCoefficient,coefficient]
  split_ifs <;> simp [labelScalar,elementary,he,smul_smul,mul_assoc]

omit [Algebra O K] in
theorem first_column [Nonempty ι] (hf : Function.Injective f)
    (h : Parameter q (f.mapMatrix R) (f ∘ β) (f u.val))
    (he : A 1 x = β 1 • x) :
    u.val • A 1 x = R.trace • x := by
  have hv := h.trace ((u.isUnit.map f).ne_zero)
  rw [he,smul_smul,hf (hv.trans (AddMonoidHom.map_trace f R).symm)]

end BUFM.Control

end
end


-- Positive.FormKernels
section


/-! # Complements to nonisotropic vectors in any characteristic -/
noncomputable section
namespace BUFM.Dwork.Forms
open Module LinearMap
universe u v w
set_option maxHeartbeats 1200000

variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {B : LinearMap.BilinForm k V} {x y : V}

omit [FiniteDimensional k V] in
theorem onto {f : V →ₗ[k] k} (h : f x ≠ 0) : Function.Surjective f := by
  intro y
  exact ⟨(y/f x) • x,by rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ h]⟩

theorem nullity {f : V →ₗ[k] k} (h : f x ≠ 0) :
    1 + finrank k (ker f) = finrank k V := by
  have hh := f.finrank_range_add_finrank_ker
  rwa [LinearMap.range_eq_top.mpr (onto h),finrank_top,finrank_self] at hh

omit [FiniteDimensional k V] in
theorem split_line (hb : B.Nondegenerate) (hs : B.IsSymm) (hx : B x x ≠ 0) :
    (B.restrict (ker (B x))).Nondegenerate := by
  intro v hv
  apply Subtype.ext
  apply hb
  intro a
  have h : a - ((B x a)/(B x x)) • x ∈ ker (B x) := by
    rw [mem_ker,map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hx,sub_self]
  have he : B v.val (a - ((B x a)/(B x x)) • x) = 0 := hv ⟨_,h⟩
  rw [map_sub,map_smul,hs.eq v.val x,mem_ker.mp v.prop,smul_zero,sub_zero] at he
  exact he

omit [FiniteDimensional k V] in
theorem pair_unit (hb : B.Nondegenerate) (hx : x ≠ 0) (t : k) :
    ∃ y, B x y = t := by
  have hp : ∃ z, B x z ≠ 0 := by
    by_contra! hh
    exact hx (hb x hh)
  obtain ⟨z,hz⟩ := hp
  exact onto hz t

end BUFM.Dwork.Forms

end
end


-- Positive.AlternatingParity
section


/-! # Parity of a nonsingular symmetric alternating space -/
noncomputable section
namespace BUFM.Dwork.Forms
open Module LinearMap
universe u v w
set_option maxHeartbeats 1200000

variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {B : LinearMap.BilinForm k V} {x y : V}

theorem remove_plane (hb : B.Nondegenerate) (hs : B.IsSymm) (ha : ∀ x, B x x = 0)
    (hx : B x y = 1) :
    ∃ U : Submodule k V, ∃ W : Submodule k U,
      2 + finrank k W = finrank k V ∧ ((B.restrict U).restrict W).Nondegenerate := by
  let U := ker (B x)
  let f := (B y).domRestrict U
  let W := ker f
  have hu : 1 + finrank k U = finrank k V := nullity (ne_zero_of_eq_one hx)
  have hy : B y x = 1 := (hs.eq y x).trans hx
  have xx : x ∈ U := mem_ker.mpr (ha x)
  have hf : f ⟨x,xx⟩ ≠ 0 := ne_zero_of_eq_one hy
  have hw : 1 + finrank k W = finrank k U := nullity hf
  refine ⟨U,W,by omega,?_⟩
  intro z hz
  apply Subtype.ext
  apply Subtype.ext
  apply hb
  intro v
  let t := v - (B x v) • y - (B y v) • x
  have h1 : t ∈ U := by
    rw [show U = ker (B x) from rfl,mem_ker]
    simp [t,hx,ha]
  have h2 : (⟨t,h1⟩ : U) ∈ W := by
    apply mem_ker.mpr
    change B y t = 0
    simp [t,hy,ha]
  have hz' : B z.val.val t = 0 := hz ⟨_,h2⟩
  have hxz : B x z.val.val = 0 := z.val.prop
  have hyz : B y z.val.val = 0 := z.prop
  simpa only [t,map_sub,map_smul,hs.eq z.val.val x,hs.eq z.val.val y,hxz,hyz,
    smul_zero,sub_zero] using hz'

theorem alternating_even (hb : B.Nondegenerate) (hs : B.IsSymm) (ha : ∀ x, B x x = 0) :
    Even (finrank k V) := by
  generalize hd : finrank k V = n
  induction n using Nat.strong_induction_on generalizing V with
  | h n ih =>
    by_cases hn : n = 0
    · rw [hn]; exact Even.zero
    obtain ⟨x,hx⟩ := (finrank_pos_iff_exists_ne_zero (R := k) (M := V)).mp (by omega)
    obtain ⟨y,hy⟩ := pair_unit hb hx 1
    obtain ⟨U,W,hw,ht⟩ := remove_plane hb hs ha hy
    have he := ih (finrank k W) (by omega) ht ((hs.restrict U).restrict W)
      (fun z ↦ ha z.val.val) rfl
    rw [← hd,← hw]
    exact Even.add (by decide : Even 2) he

theorem has_norm (hb : B.Nondegenerate) (hs : B.IsSymm) (hn : Odd (finrank k V)) :
    ∃ x, B x x ≠ 0 := by
  by_contra! ha
  exact (Nat.not_even_iff_odd.mpr hn) (alternating_even hb hs ha)

end BUFM.Dwork.Forms

end
end


-- Positive.TwoCoefficients
section


/-! # Every nonzero binary diagonal form over a finite field represents one -/
noncomputable section
namespace BUFM.Dwork.Forms
open Module LinearMap
universe u v w
set_option maxHeartbeats 1200000

variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {B : LinearMap.BilinForm k V} {x y : V}

open Finset
open scoped Classical

theorem many_squares [Fintype k] (f : k → k) (h : Function.Injective f) :
    Fintype.card k < ((univ.image fun x ↦ f (x^2)).card * 2) := by
  let g (x : k) := f (x^2)
  let t := univ.image g
  have he : ∑ z ∈ t, (univ.filter (fun y ↦ g y = z)).card = Fintype.card k := by
    have ht := sum_card_fiberwise_eq_card_filter univ t g
    have hv (y) (hy : y ∈ univ) : g y ∈ t := mem_image_of_mem g hy
    rw [filter_true_of_mem hv,card_univ] at ht
    exact ht
  have hle (z : k) (hz : z ∈ t) : (univ.filter fun y ↦ g y = z).card ≤ 2 := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    refine le_trans (card_le_card ?_) (card_le_two (a := x) (b := -x))
    intro y hy
    simpa using (eq_or_eq_neg_of_sq_eq_sq y x (h (mem_filter.mp hy).2))
  have hn : (univ.filter fun y ↦ g y = g 0).card < 2 := by
    apply Nat.lt_succ_of_le
    refine (card_le_card (t := ({0} : Finset k)) ?_).trans (card_singleton _).le
    intro y hy
    exact mem_singleton.mpr (pow_eq_zero (by simpa using (h (mem_filter.mp hy).2 :
      y^2 = (0:k)^2) : y^2 = 0))
  have hh := sum_lt_sum (g := fun _ ↦ (2:ℕ)) hle ⟨g 0,mem_image_of_mem _ (mem_univ _),hn⟩
  rwa [he,sum_const,smul_eq_mul] at hh

theorem binary [Finite k] {a b : k} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ x y : k, a*x^2 + b*y^2 = 1 := by
  letI := Fintype.ofFinite k
  let X := univ.image fun x ↦ a*x^2
  let Y := univ.image fun y ↦ 1-b*y^2
  have hx : Fintype.card k < X.card * 2 := many_squares (a * ·) fun _ _ ↦ mul_left_cancel₀ ha
  have hy : Fintype.card k < Y.card * 2 :=
    many_squares (fun y ↦ 1-b*y) fun _ _ h ↦ mul_left_cancel₀ hb (sub_right_inj.mp h)
  have hi : 0 < (X ∩ Y).card := by
    have h := card_union_add_card_inter X Y
    have := card_le_univ (X ∪ Y)
    omega
  obtain ⟨z,hz⟩ := card_pos.mp hi
  obtain ⟨u,v⟩ := mem_inter.mp hz
  obtain ⟨x,_,rfl⟩ := mem_image.mp u
  obtain ⟨y,_,he⟩ := mem_image.mp v
  exact ⟨x,y,eq_sub_iff_add_eq.mp he.symm⟩

end BUFM.Dwork.Forms

end
end


-- Positive.TwoNorms
section



/-! # Changing the pivot when its entire complement is alternating -/
noncomputable section
namespace BUFM.Dwork.Forms
open Module LinearMap
universe u v w
set_option maxHeartbeats 1200000

variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {B : LinearMap.BilinForm k V} {x y : V}

theorem two_norms (hb : B.Nondegenerate) (hs : B.IsSymm) (hx : B x x ≠ 0)
    (hn : 2 ≤ finrank k V) :
    ∃ v w, B v v ≠ 0 ∧ B w w ≠ 0 ∧ B v w = 0 := by
  let U := ker (B x)
  let D := B.restrict U
  have hu : 1 + finrank k U = finrank k V := nullity hx
  have hd : D.Nondegenerate := split_line hb hs hx
  by_cases hh : ∃ z, D z z ≠ 0
  · obtain ⟨z,hz⟩ := hh
    exact ⟨x,z.val,hx,hz,z.prop⟩
  push_neg at hh
  obtain ⟨z,hz⟩ := (finrank_pos_iff_exists_ne_zero (R := k) (M := U)).mp (by omega)
  obtain ⟨w,hw⟩ := pair_unit hd hz (-B x x)
  have ht (a : U) : B x a.val = 0 := a.prop
  have he (a : U) : B (x+a.val) (x+a.val) = B x x := by
    have ha : B a.val a.val = 0 := hh a
    simp only [map_add,LinearMap.add_apply,hs.eq a.val x,ht,ha,add_zero]
  refine ⟨x+z.val,x+w.val,by rwa [he],by rwa [he],?_⟩
  change B z.val w.val = -B x x at hw
  simp only [map_add,LinearMap.add_apply,hs.eq z.val x,ht,hw,zero_add,add_zero,add_neg_cancel]

theorem unit_pivot [Finite k] (hb : B.Nondegenerate) (hs : B.IsSymm) (hx : B x x ≠ 0)
    (hn : 2 ≤ finrank k V) :
    ∃ v w, B v v = 1 ∧ B w w ≠ 0 ∧ B v w = 0 := by
  obtain ⟨z,w,hz,hw,hzw⟩ := two_norms hb hs hx hn
  obtain ⟨a,b,ha⟩ := binary hz hw
  have hwz := (hs.eq w z).trans hzw
  refine ⟨a • z + b • w,(B w w * b) • z - (B z z * a) • w,?_,?_,?_⟩
  · simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      smul_eq_mul,hzw,hwz]
    linear_combination ha
  · suffices B ((B w w * b) • z - (B z z * a) • w) ((B w w * b) • z - (B z z * a) • w) =
        B z z * B w w by rw [this]; exact mul_ne_zero hz hw
    simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
      smul_eq_mul,hzw,hwz]
    linear_combination B z z * B w w * ha
  simp only [map_add,map_sub,map_smul,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,smul_eq_mul,hzw,hwz]
  ring

end BUFM.Dwork.Forms

end
end


-- Positive.OrthogonalFamily
section


/-! # All diagonal entries except one may be prescribed as one -/
noncomputable section
namespace BUFM.Dwork.Forms
open Module LinearMap
universe u v w
set_option maxHeartbeats 1200000

variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {B : LinearMap.BilinForm k V} {x y : V}

theorem orthogonal_family [Finite k] (hb : B.Nondegenerate) (hs : B.IsSymm)
    (hx : ∃ x, B x x ≠ 0) {n : ℕ} (hn : finrank k V = n+1) :
    ∃ (e : Fin (n+1) → V) (t : k), t ≠ 0 ∧ ∀ i j,
      B (e i) (e j) = if i = j then (if i = Fin.last n then t else 1) else 0 := by
  induction n generalizing V with
  | zero =>
    obtain ⟨x,hx⟩ := hx
    exact ⟨fun _ ↦ x,B x x,hx,fun i j ↦ by rw [if_pos (by omega),
      if_pos (by omega)]⟩
  | succ n ih =>
    obtain ⟨x,hx⟩ := hx
    obtain ⟨v,w,hv,hw,hvw⟩ := unit_pivot hb hs hx (by omega)
    have hv' := ne_zero_of_eq_one hv
    have hd := split_line hb hs hv'
    have ht := nullity hv'
    let U := ker (B v)
    obtain ⟨e,t,ht',he⟩ := ih hd (hs.restrict U) ⟨⟨w,hvw⟩,hw⟩ (by omega)
    have h' (i j) : B (e i).val (e j).val =
        if i = j then (if i = Fin.last n then t else 1) else 0 := he i j
    have hh (i) : B v (e i).val = 0 := (e i).prop
    refine ⟨Fin.cases v (fun i ↦ (e i).val),t,ht',?_⟩
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · simp [hv,Fin.last]
    · simp [hh,Ne.symm (Fin.succ_ne_zero _)]
    · simp [hs.eq _ v,hh]
    · simp [h',← Fin.succ_last]

end BUFM.Dwork.Forms

end
end


-- Positive.GramNormal
section


/-! # Diagonal normal form with one free entry -/
noncomputable section
namespace BUFM.Dwork.Forms
open Matrix Module
universe u v w
set_option maxHeartbeats 1200000

variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι k} {z : ι} {r s : k}

def normal (z : ι) (t : k) := diagonal (fun i ↦ if i = z then t else 1)

theorem normal_det : (normal z r).det = r := by
  simp [normal,det_diagonal]

theorem normal_product : normal z r * normal z s = normal z (r*s) := by
  unfold normal
  rw [diagonal_mul_diagonal]
  apply congrArg diagonal
  funext i
  by_cases hi : i = z <;> simp [hi]

theorem gram_rows (P : Matrix ι ι k) (i j : ι) :
    (P*A*Pᵀ) i j = Matrix.toBilin' A (P i) (P j) := by
  rw [Matrix.mul_assoc,Matrix.mul_apply,Matrix.toBilin'_apply]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.mul_sum,mul_assoc]

theorem symmetric (hs : Aᵀ = A) : (Matrix.toBilin' A).IsSymm := by
  intro x y
  change Matrix.toBilin' A x y = _
  rw [toBilin'_apply,toBilin'_apply,Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have ht : A j i = A i j := congrArg (fun M ↦ M i j) hs
  rw [ht]
  ring

theorem gram_normal [Finite k] (ha : A.det ≠ 0) (hs : Aᵀ = A)
    {n : ℕ} (e : ι ≃ Fin (n+1)) (hn : Odd (Fintype.card ι)) :
    ∃ (P : GL ι k) (t : k), t ≠ 0 ∧ P.val*A*P.valᵀ = normal (e.symm (Fin.last n)) t := by
  have hb := nondegenerate_toBilin'_iff.mpr (nondegenerate_of_det_ne_zero ha)
  have hd : finrank k (ι → k) = n+1 := by rw [finrank_pi,Fintype.card_congr e,Fintype.card_fin]
  have hx := has_norm hb (symmetric hs) (by rwa [finrank_pi])
  obtain ⟨f,t,ht,hf⟩ := orthogonal_family hb (symmetric hs) hx hd
  let P := Matrix.of fun i ↦ f (e i)
  have hh : P*A*Pᵀ = normal (e.symm (Fin.last n)) t := by
    ext i j
    rw [gram_rows,normal,diagonal_apply]
    change Matrix.toBilin' A (f (e i)) (f (e j)) = _
    rw [hf]
    simp only [e.injective.eq_iff,Equiv.eq_symm_apply]
  have hp : P.det ≠ 0 := by
    have h := congrArg Matrix.det hh
    rw [det_mul,det_mul,det_transpose,normal_det] at h
    exact right_ne_zero_of_mul (h.symm ▸ ht)
  exact ⟨GeneralLinearGroup.mkOfDetNeZero _ hp,t,ht,hh⟩

end BUFM.Dwork.Forms

end
end


-- Positive.GramCongruence
section


/-! # An explicit congruence for equal determinant square classes -/
noncomputable section
namespace BUFM.Dwork.Forms
open Matrix Module
universe u v w
set_option maxHeartbeats 1200000

variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι k} {z : ι} {r s : k}

theorem gram_square (P : GL ι k) (h : P.val * A * P.valᵀ = normal z r) :
    r = P.val.det ^ 2 * A.det := by
  have he := congrArg Matrix.det h
  rw [det_mul,det_mul,det_transpose,normal_det] at he
  rw [← he]
  ring

theorem scale_entry (b : k) :
    normal z b * normal z r * (normal z b)ᵀ = normal z (b^2*r) := by
  have h : (normal z b)ᵀ = normal z b := diagonal_transpose _
  rw [h,normal_product,normal_product,mul_right_comm,← sq]

theorem congruent [Finite k] (ha : A.det ≠ 0) (hb : B.det ≠ 0) (hs : Aᵀ = A) (ht : Bᵀ = B)
    (hn : Odd (Fintype.card ι)) (h : ∃ b : k, b ≠ 0 ∧ B.det = b^2*A.det) :
    ∃ g : GL ι k, g.val * B * g.valᵀ = A := by
  obtain ⟨m,hm⟩ := hn
  let e := Fintype.equivFinOfCardEq hm
  obtain ⟨P,r,hr,hp⟩ := gram_normal ha hs e ⟨m,hm⟩
  obtain ⟨Q,s,hs',hq⟩ := gram_normal hb ht e ⟨m,hm⟩
  obtain ⟨b,hb',hd⟩ := h
  let d := P.val.det / (Q.val.det * b)
  have hP : P.val.det ≠ 0 := (GeneralLinearGroup.det P).ne_zero
  have hQ : Q.val.det ≠ 0 := (GeneralLinearGroup.det Q).ne_zero
  have hd' : d ≠ 0 := div_ne_zero hP (mul_ne_zero hQ hb')
  have he : d^2 * s = r := by
    rw [gram_square _ hp,gram_square _ hq,hd]
    dsimp [d]
    field_simp
    ring
  let Z := GeneralLinearGroup.mkOfDetNeZero (normal (e.symm (Fin.last (2*m))) d)
    (by rwa [normal_det])
  have hZ : Z.val * (Q.val * B * Q.valᵀ) * Z.valᵀ = P.val * A * P.valᵀ := by
    rw [hp,hq]
    change normal _ d * normal _ s * (normal _ d)ᵀ = _
    rw [scale_entry,he]
  refine ⟨P⁻¹ * Z * Q,?_⟩
  have hh := congrArg (fun M ↦ P.inv * M * P.invᵀ) hZ
  have hp' : P.valᵀ * P.invᵀ = 1 := by rw [← transpose_mul,P.inv_val,transpose_one]
  simp only [Units.val_mul,Units.val_inv,transpose_mul,Matrix.mul_assoc] at hh ⊢
  rw [hp',mul_one,← Matrix.mul_assoc P.inv P.val,P.inv_val,one_mul] at hh
  exact hh

end BUFM.Dwork.Forms

end
end


-- Positive.RealIsomorphism
section


/-! # Projective congruence of symmetric forms in odd dimension -/
noncomputable section
namespace BUFM.Dwork.Forms
open Matrix Module
universe u v w
set_option maxHeartbeats 1200000

variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι k} {z : ι} {r s : k}

theorem projective_congruence [Finite k] (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (hs : Aᵀ = A) (ht : Bᵀ = B) (hn : Odd (Fintype.card ι)) :
    ∃ (g : GL ι k) (t : kˣ), t.val • (g.val * B * g.valᵀ) = A := by
  let t := Units.mk0 (A.det / B.det) (div_ne_zero ha hb)
  have hd : t.val * B.det = A.det := div_mul_cancel₀ _ hb
  have hd' : (t.val • B).det ≠ 0 := by
    rw [det_smul]
    exact mul_ne_zero (pow_ne_zero _ t.ne_zero) hb
  have hs' : (t.val • B)ᵀ = t.val • B := by rw [transpose_smul,ht]
  obtain ⟨m,hm⟩ := hn
  have he : (t.val • B).det = (t.val^m)^2*A.det := by
    rw [det_smul,hm,pow_succ,mul_comm 2 m,pow_mul,mul_assoc,hd]
  obtain ⟨g,hg⟩ := congruent ha hd' hs hs' ⟨m,hm⟩ ⟨_,pow_ne_zero _ t.ne_zero,he⟩
  rw [Matrix.mul_smul,Matrix.smul_mul] at hg
  exact ⟨g,t,hg⟩

open Matching

theorem real_equation [Finite k] {D S : GL ι k} (hs : D.valᵀ = D.val)
    (ht : S.valᵀ = S.val) (hn : Odd (Fintype.card ι)) :
    ∃ x : Project ι k, bar D * flip x * (bar S)⁻¹ = x := by
  obtain ⟨g,t,hg⟩ := projective_congruence (GeneralLinearGroup.det D).ne_zero
    (GeneralLinearGroup.det S).ne_zero hs ht hn
  have hh : dilate ι t * (g * S * reverse g⁻¹) = D := by
    apply Units.ext
    rw [Units.val_mul,dilation,Matrix.smul_mul,one_mul,Units.val_mul,Units.val_mul,reverse_val]
    exact hg
  refine ⟨bar g,?_⟩
  rw [← hh,map_mul,scalar_bar,one_mul,map_mul,map_mul,flip_bar,map_inv,map_inv,
    inv_mul_cancel_right,mul_inv_cancel_right]

end BUFM.Dwork.Forms

end
end


-- Positive.RealDescent
section


/-! # A geometrically transitive subcover with all required real fibres -/
noncomputable section
namespace BUFM.Dwork.Matching
open Matrix GeneralLinearGroup
universe u v w
set_option maxHeartbeats 1200000

variable {ι k L : Type u} [Fintype ι] [DecidableEq ι] [Field k] [Field L]
    {Γ : Type v} [Group Γ] {δ : Γ →* ℤ}

namespace Comparison
variable {A : Comparison δ ι k L} {U : Subgroup Γ} {x y : Both ι k L} {c : Γ}

def SymmetricAt (A : Comparison δ ι k L) (c : Γ) : Prop :=
  δ c = -1 ∧ (A.D.mat c).valᵀ = (A.D.mat c).val ∧ (A.S.mat c).valᵀ = (A.S.mat c).val ∧
    (A.E.mat c).valᵀ = (A.E.mat c).val ∧ (A.T.mat c).valᵀ = (A.T.mat c).val

variable [Finite k] [Finite L]

theorem SymmetricAt.fixed (h : A.SymmetricAt c) (hn : Odd (Fintype.card ι)) :
    ∃ x : Both ι k L, A.move c x = x := by
  obtain ⟨hd,he,hs,ha,hb⟩ := h
  obtain ⟨x,hx⟩ := Forms.real_equation he hs hn
  obtain ⟨y,hy⟩ := Forms.real_equation ha hb hn
  exact ⟨(x,y),by simp only [move,System.move,System.proj,mode_neg hd,hx,hy]⟩

theorem choose_real (F : A.Full U) (hd : A.D.compatible A.S) (he : A.E.compatible A.T)
    (hn : Odd (Fintype.card ι)) (hc : A.SymmetricAt c) :
    ∃ (x : Both ι k L) (H : Defined A x),
      (∀ y z : fibre x, ∃ g ∈ U, H.action g y = z) ∧
        ∀ g, A.SymmetricAt g → ∃ y : fibre x, H.action g y = y := by
  obtain ⟨x,hx⟩ := hc.fixed hn
  have H := descent hd he hn hc.1 hx
  refine ⟨x,H,transitive H F,?_⟩
  intro g hg
  obtain ⟨y,hy⟩ := hg.fixed hn
  exact ⟨⟨y,H.real g hg.1 y hy⟩,Subtype.ext hy⟩

end Comparison

end BUFM.Dwork.Matching

end
end


-- Positive.DenseDeterminant
section


/-! # The determinant obstruction vanishes on the entire even part -/
noncomputable section
namespace BUFM.Dwork.Matching
open Matrix GeneralLinearGroup
universe u v w
set_option maxHeartbeats 1200000

variable {ι k L : Type u} [Fintype ι] [DecidableEq ι] [Field k] [Field L]
    {Γ : Type v} [Group Γ] {δ : Γ →* ℤ}

namespace System
variable (D S : System δ ι k)

def Powered (A : GL ι k) : Prop := ∃ z : kˣ, z.val ^ Fintype.card ι = A.val.det

theorem root_iff (A : GL ι k) : Powered A ↔ component (bar A) = 1 := by
  rw [component_bar,class_one]
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z,Units.ext ((Units.val_pow_eq_pow_val _ _).trans hz)⟩
  rintro ⟨z,hz⟩
  exact ⟨z,by rw [← Units.val_pow_eq_pow_val,hz,val_det_apply]⟩

theorem special_root {A : GL ι k} (h : A ∈ special ι k) : Powered A :=
  (root_iff A).mpr ((component_trivial _).mpr ⟨A,h,rfl⟩)

theorem similitude_root {A J : GL ι k} {a : kˣ} (hn : Odd (Fintype.card ι))
    (h : A.val * J.val * A.valᵀ = a.val • J.val) : Powered A := by
  have hh := congrArg Matrix.det h
  rw [det_mul,det_mul,det_transpose,det_smul,mul_right_comm] at hh
  have he : GeneralLinearGroup.det A * GeneralLinearGroup.det A = a ^ Fintype.card ι := by
    apply Units.ext
    rw [Units.val_mul,val_det_apply,Units.val_pow_eq_pow_val]
    exact mul_right_cancel₀ (GeneralLinearGroup.det J).ne_zero hh
  rw [root_iff,component_bar]
  apply square_unique hn
  rw [← map_mul,he,map_pow,class_pow]
  exact (mul_one (1 : PowerClass (Fintype.card ι) k)).symm

variable {D S} {G : Type w} [TopologicalSpace G] {f : G → Γ} {C : Set G}

theorem from_dense (hc : Dense C) (hD : IsLocallyConstant (D.mat ∘ f))
    (h : ∀ g ∈ C, Powered (D.mat (f g))) (g : G) : component (D.proj (f g)) = 1 := by
  have ht := (hD.comp (component ∘ bar)).isClosed_fiber 1
  exact closure_minimal (fun x hx ↦ (root_iff _).mp (h x hx)) ht (hc g)

theorem factor_compatible {U : Subgroup Γ}
    (hu : ∀ g ∈ U, δ g = 1 ∧ D.mat g ∈ special ι k ∧ S.mat g = 1)
    (hf : ∀ g, δ g = 1 → ∃ a ∈ U, ∃ t, a * f t = g)
    (hc : Dense C) (hD : IsLocallyConstant (D.mat ∘ f)) (hS : IsLocallyConstant (S.mat ∘ f))
    (h : ∀ g ∈ C, Powered (D.mat (f g))) (ht : ∀ g ∈ C, Powered (S.mat (f g))) :
    D.compatible S := by
  intro g hg
  obtain ⟨a,ha,t,rfl⟩ := hf g hg
  obtain ⟨hp,he,hs⟩ := hu a ha
  have hd : component (D.proj a) = 1 := (root_iff _).mp (special_root he)
  have hs' : S.proj a = 1 := by rw [proj,hs,map_one]
  rw [proj_mul,proj_mul,mode_pos hp,mode_pos hp,hs',one_mul,map_mul,hd,
    from_dense hc hD h,from_dense hc hS ht]
  exact mul_one (1 : PowerClass (Fintype.card ι) k)

end System

end BUFM.Dwork.Matching

end
end


-- Positive.ProjectiveCharacter
section


/-! # Recovering a locally constant scalar character -/
noncomputable section
namespace BUFM.Dwork.Matching
open Matrix GeneralLinearGroup
universe u v w
set_option maxHeartbeats 1200000

variable {ι k L : Type u} [Fintype ι] [DecidableEq ι] [Field k] [Field L]
    {Γ : Type v} [Group Γ] {δ : Γ →* ℤ}

theorem differ_by_scalar {A B : GL ι k} (h : bar A = bar B) :
    ∃ a, A = dilate ι a * B := by
  have he : A * B⁻¹ ∈ Scalars ι k := by
    apply (QuotientGroup.eq_one_iff _).mp
    change bar _ = _
    rw [map_mul,map_inv,h,mul_inv_cancel]
  obtain ⟨a,ha⟩ := he
  exact ⟨a,mul_inv_eq_iff_eq_mul.mp ha.symm⟩

theorem scalar_comparison [Nonempty ι] [TopologicalSpace Γ] {r s : Γ → GL ι k}
    (hr : ∀ x y, r (x*y) = r x * r y) (hs : ∀ x y, s (x*y) = s x * s y)
    (cr : IsLocallyConstant r) (cs : IsLocallyConstant s)
    (h : ∀ x, bar (r x) = bar (s x)) :
    ∃ τ : Γ →* kˣ, IsLocallyConstant τ ∧ ∀ x, r x = dilate ι (τ x) * s x := by
  choose t ht using fun x ↦ differ_by_scalar (h x)
  have hm (x y : Γ) : t (x*y) = t x * t y := by
    apply faithful (ι := ι)
    apply mul_right_cancel (b := s (x*y))
    rw [← ht,hr,ht x,ht y,map_mul,hs]
    rw [mul_assoc,← mul_assoc (s x),← central (t y),mul_assoc (dilate ι (t y)),mul_assoc]
  refine ⟨MonoidHom.mk' t hm,?_,ht⟩
  obtain ⟨f,hf⟩ := Function.Injective.hasLeftInverse (faithful (ι := ι) (k := k))
  have he : t = fun x ↦ f (r x * (s x)⁻¹) :=
    funext fun x ↦ by rw [ht,mul_inv_cancel_right,hf _]
  change IsLocallyConstant t
  rw [he]
  exact cr.comp₂ cs fun a b ↦ f (a*b⁻¹)

end BUFM.Dwork.Matching

end
end


-- Positive.PointMatching
section


/-! # What a point of the cover identifies -/
noncomputable section
namespace BUFM.Dwork.Matching
open Matrix GeneralLinearGroup
universe u v w
set_option maxHeartbeats 1200000

variable {ι k L : Type u} [Fintype ι] [DecidableEq ι] [Field k] [Field L]
    {Γ : Type v} [Group Γ] {δ : Γ →* ℤ}

namespace System
variable (D S : System δ ι k)

variable {D S} {G : Type w} [Group G] {j : G →* Γ} {P : GL ι k} {c : Γ}

theorem mat_even {g : Γ} (hg : δ g = 1) (D : System δ ι k) (h : Γ) :
    D.mat (g*h) = D.mat g * D.mat h := by
  rw [D.mul,Polar.act,if_pos hg]

theorem fixed_comparison {g : Γ} (h : D.move S g (bar P) = bar P) :
    (bar P)⁻¹ * bar (D.mat g) * mode δ g (bar P) = bar (S.mat g) := by
  rw [move,proj,proj,mul_inv_eq_iff_eq_mul] at h
  rw [mul_assoc,h,inv_mul_cancel_left]

theorem pairing {c : Γ} (hc : δ c = -1) (h : D.move S c (bar P) = bar P) :
    ∃ b, P⁻¹ * D.mat c * reverse P = dilate ι b * S.mat c := by
  apply differ_by_scalar
  rw [map_mul,map_mul,map_inv,← flip_bar,← mode_neg hc]
  exact fixed_comparison h

theorem points [Nonempty ι] [TopologicalSpace G]
    (hd : IsLocallyConstant (D.mat ∘ j)) (hs : IsLocallyConstant (S.mat ∘ j))
    (hj : ∀ x, δ (j x) = 1) {y : Project ι k} (h : ∀ x, D.move S (j x) y = y)
    (hc : δ c = -1) (hy : D.move S c y = y) :
    ∃ (P : GL ι k) (τ : G →* kˣ) (b : kˣ), IsLocallyConstant τ ∧
      (∀ g, P⁻¹ * D.mat (j g) * P = dilate ι (τ g) * S.mat (j g)) ∧
        P⁻¹ * D.mat c * reverse P = dilate ι b * S.mat c := by
  obtain ⟨P,rfl⟩ := representatives y
  obtain ⟨b,hb⟩ := pairing hc hy
  let r (x) := P⁻¹ * D.mat (j x) * P
  have he (x) : bar (r x) = bar (S.mat (j x)) := by
    unfold r
    rw [map_mul,map_mul,map_inv]
    have hh := fixed_comparison (h x)
    rwa [mode_pos (hj x)] at hh
  have hr (x y) : r (x*y) = r x * r y := by
    simp only [r,map_mul,mat_even (hj x),mul_assoc,mul_inv_cancel_left]
  have ht (x y) : S.mat (j (x*y)) = S.mat (j x) * S.mat (j y) := by
    rw [map_mul,mat_even (hj x)]
  obtain ⟨τ,hτ,hm⟩ := scalar_comparison hr ht (hd.comp fun t ↦ P⁻¹ * t * P) hs he
  exact ⟨P,τ,b,hτ,hm,hb⟩

end System

end BUFM.Dwork.Matching

end
end


-- Positive.LiftIdempotent
section




/-! # Lifting idempotents from a complete quotient in arbitrary characteristic -/
noncomputable section
namespace BUFM.Patch.CompleteAlgebra
open IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

variable {R S : Type u} [CommRing R] [CommRing S] {I : Ideal R}
    {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

open Polynomial

theorem idempotents [IsDomain R] [IsAdicComplete I R] (x : R ⧸ I)
    (h : x*x = x) : x = 0 ∨ x = 1 := by
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
  let f : R[X] := X^2 - X
  have hm : f.Monic := monic_X_pow_sub (by rw [degree_X]; norm_num)
  have h0 : f.eval y ∈ I := by
    rw [show f = _ from rfl,eval_sub,eval_pow,eval_X,pow_two,← Ideal.Quotient.eq,map_mul,h]
  have hd : IsUnit ((Ideal.Quotient.mk I) (eval y (derivative f))) := by
    rw [show f = _ from rfl,derivative_sub,derivative_X_pow,derivative_X]
    simp only [Nat.cast_ofNat, eval_sub,eval_mul,eval_C,eval_pow,eval_X,
      eval_one,map_sub,map_mul,map_pow,map_one,map_ofNat]
    norm_num
    refine isUnit_iff_exists_inv.mpr ⟨2 * Ideal.Quotient.mk I y - 1,?_⟩
    rw [show (Ideal.Quotient.mk I) (2:R) = 2 by rw [one_add_one_eq_two.symm,map_add,map_one,one_add_one_eq_two]]
    linear_combination 4 * h
  obtain ⟨z,hz,hy⟩ := HenselianRing.is_henselian (I:=I) f hm y h0 hd
  change f.eval z = 0 at hz
  rw [show f = _ from rfl,eval_sub,eval_pow,eval_X,pow_two,sub_eq_zero] at hz
  rw [← Ideal.Quotient.eq] at hy
  rw [← hy]
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp hz with rfl | rfl
  · exact Or.inl (map_zero _)
  · exact Or.inr (map_one _)

end BUFM.Patch.CompleteAlgebra

end
end


-- Positive.ArtinianConnected
section



/-! # An Artinian ring with trivial idempotents and the corresponding complete domain -/
noncomputable section
namespace BUFM.Patch.CompleteAlgebra
open IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

variable {R S : Type u} [CommRing R] [CommRing S] {I : Ideal R}
    {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]


theorem unit_or_nilpotent [IsArtinianRing R] (x : R)
    (h : ∀ e : R, e*e = e → e = 0 ∨ e = 1) : IsUnit x ∨ IsNilpotent x := by
  let J : Ideal R := Ideal.span {x}
  obtain ⟨n,hn⟩ := IsArtinian.monotone_stabilizes (R:=R) (M:=R)
    ⟨(fun i ↦ J^i),fun _ _ e ↦ Ideal.pow_le_pow_right e⟩
  let k := n + 1
  have he : J^k = J^(k+k) :=
    (show J^n = J^k from hn k (Nat.le_succ n)).symm.trans
      (hn (k+k) ((Nat.le_succ n).trans (Nat.le_add_right k k)))
  dsimp [J] at he
  rw [Ideal.span_singleton_pow,Ideal.span_singleton_pow,pow_add x k k] at he
  have ha := Ideal.mem_span_singleton.mp (he ▸
    (show x^k ∈ Ideal.span {x^k} from Ideal.subset_span (Set.mem_singleton _)) :
      x^k ∈ Ideal.span {x^k*x^k})
  obtain ⟨t,ht⟩ := ha
  rw [mul_assoc] at ht
  have hd : x^k*t * (x^k*t) = x^k*t := by
    rw [mul_right_comm,← ht]
  rcases h _ hd with hz | ho
  · right
    exact ⟨k,ht.trans (by rw [hz,mul_zero])⟩
  left
  exact (isUnit_pow_iff (Nat.succ_ne_zero n)).mp (isUnit_of_mul_eq_one _ _ ho)

theorem local_of_complete [IsDomain R] [IsAdicComplete I R] [IsArtinianRing (R ⧸ I)] :
    IsLocalRing R := by
  haveI := isLocalHom_of_le_jacobson_bot I (IsAdicComplete.le_jacobson_bot I)
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro x
  rcases unit_or_nilpotent (Ideal.Quotient.mk I x) (idempotents (I:=I)) with hu | hn
  · exact Or.inl (IsLocalHom.map_nonunit (f:=Ideal.Quotient.mk I) _ hu)
  right
  have ht : IsUnit (Ideal.Quotient.mk I (1 - x)) := by
    rw [map_sub,map_one]
    exact hn.isUnit_one_sub
  exact IsLocalHom.map_nonunit (f:=Ideal.Quotient.mk I) _ ht

end BUFM.Patch.CompleteAlgebra

end
end
