import CoreBatch10675
import CoreBatch10683
import CoreBatch10684
import CoreBatch10622
import CoreBatch10623
import CoreBatch10034
import CoreBatch00755
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Ring.Units
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import CoreBatch10019
import Mathlib.RingTheory.Ideal.BigOperators
import Mathlib.RingTheory.Ideal.Quotient.Basic


-- PointSolution
section



noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset Function Module
open scoped Classical Polynomial
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
namespace RR
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    {V W E : Submodule k A} {I J : Ideal A}
namespace Series
variable (D : Series k A) {s n m q b r : ℕ}

open IntermediateField Plane
variable [CharZero k] [IsDomain A]
    {I : Type u} [Fintype I] [Nonempty I]
    {F : I → Type u} [∀ i, NontriviallyNormedField (F i)]
    [∀ i, CompleteSpace (F i)] [∀ i, LocallyCompactSpace (F i)] [∀ i, Algebra k (F i)]

theorem field_of_section (D : Series k A) (M : ∀ i, D.Atlas (F i)) {a : A}
    (ha : ∀ i, (M i).R.fully ((M i).j a)) :
    ∃ (E : Type u) (_ : Field E) (_ : Algebra k E) (_ : FiniteDimensional k E)
      (q : A →ₐ[k] E), Surjective q ∧ q a = 0 := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨P,max,le⟩ := Ideal.exists_le_maximal _ ((M i).proper (ha i))
  have ne : a ≠ 0 := by
    obtain ⟨S,_,_,h⟩ := ha i
    intro z
    exact (M i).E.points_ne S (by rw [← h,z,map_zero]; simp [principal])
  have np : P ≠ ⊥ := ne_bot_of_le_ne_bot (principal_ne ne) le
  letI := Ideal.Quotient.field P
  exact ⟨A ⧸ P,inferInstance,inferInstance,D.quotient_finite np,Ideal.Quotient.mkₐ k P,
    Ideal.Quotient.mkₐ_surjective k P,Ideal.Quotient.eq_zero_iff_mem.mpr
      ((Ideal.span_singleton_le_iff_mem _).mp le)⟩

theorem solution (D : Series k A) (M : ∀ i, D.Atlas (F i))
    (h : Approximation.Independent (fun i ↦ algebraMap k (F i)))
    (d : ∀ i, DenseRange (algebraMap k (F i)))
    (f : k[X][X]) (V : ∀ i, Arc f (algebraMap k (F i)))
    (t y : A) (rel : atPt (algebraMap k A) t y f = 0)
    (im : ∀ i, ∀ P ∈ (M i).R.image, (P ((M i).j t),P ((M i).j y)) ∈ (V i).W) :
    Plane.Solution f V := by
  obtain ⟨a,ha⟩ := D.global_section (fun i ↦ (M i).j) (fun i ↦ (M i).E)
    (fun i ↦ (M i).R) (fun i ↦ (M i).span) (fun i ↦ (M i).pole) h d
  obtain ⟨E,_,_,_,q,sur,zero⟩ := D.field_of_section M ha
  let N := normalClosure k E (AlgebraicClosure k)
  haveI : Nonempty (E →ₐ[k] AlgebraicClosure k) := ⟨IsAlgClosed.lift⟩
  haveI : Normal k N := IsNormalClosure.normal (K:=E)
  obtain ⟨j⟩ := closure_point (k:=k) (E:=E)
  let v : A →ₐ[k] N := j.comp q
  refine ⟨N,inferInstance,IsGalois.mk,v t,v y,?_,fun i ↦ ?_⟩
  · have g := hom_at (algebraMap k A) v.toRingHom t y f
    rw [rel,map_zero,show v.toRingHom.comp (algebraMap k A) = algebraMap k N
      from RingHom.ext v.commutes] at g
    exact g.symm
  · obtain ⟨m⟩ := (M i).split (ha i) q sur zero
    refine ⟨m,fun τ ↦ ?_⟩
    let u := m.comp (τ.toAlgHom.comp v)
    have uz : u a = 0 := by
      change m (τ (j (q a))) = 0
      rw [zero,map_zero,map_zero,map_zero]
    obtain ⟨P,hp,g⟩ := (M i).eval (ha i) u uz
    change (u t,u y) ∈ _
    rw [g t,g y]
    exact im i P hp

#print axioms solution

end Series
end RR
end BUFM.PositiveBG.Specialization.Approx
end



end


-- PointChart
section




noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset Function Module
open scoped Classical Polynomial
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
namespace RR

open scoped TensorProduct nonZeroDivisors
namespace Geometric
open Polynomial
variable {k K E A B : Type u} [Field k] [Field K] [Field E] [Algebra k K] [Algebra k E]
    [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

variable [CharZero k] [Algebra K E] [IsScalarTower k K E]
    [CharZero K] [FiniteDimensional K E] {t u : K}
    (M : Model k K E A t) (N : Model k K E B u)
namespace Model

include M in
theorem ded_ext (F : Type u) [Field F] [Algebra k F] [IsDomain (F ⊗[k] E)]
    (S : Series k A) (hs : S.t = M.T) :
    IsDedekindDomain (F ⊗[k] A) := by
  haveI := M.ded
  haveI := M.finite
  haveI : IsDomain (F ⊗[k] A) := Injective.isDomain (ex F M.i) (ex_inj F M.inj)
  letI := (aeval (R:=k) t).toRingHom.toAlgebra
  haveI := M.fracBase
  letI := M.i.toRingHom.toAlgebra
  haveI := M.frac
  apply base_dedekind k F S K E
  apply Polynomial.ringHom_ext
  · intro r
    change algebraMap K E (aeval t (Polynomial.C r)) = M.i (aeval S.t (Polynomial.C r))
    rw [aeval_C,aeval_C,M.i.commutes,← IsScalarTower.algebraMap_apply k K E]
  · change algebraMap K E (aeval (R:=k) t X) = M.i (aeval (R:=k) S.t X)
    rw [aeval_X,aeval_X,hs,M.coord]

open Plane

theorem local_atlas {f : k[X][X]} (tu : t*u = 1)
    {F : Type u} [NontriviallyNormedField F] [CompleteSpace F]
    [LocallyCompactSpace F] [Algebra k F] [IsDomain (F ⊗[k] E)]
    (V : Arc f (algebraMap k F)) (y : A)
    (path : ∀ [IsDedekindDomain (F ⊗[k] A)] (D : Series F (F ⊗[k] A)),
      D.t = up F M.T →
      ∃ R : D.Path, ∀ P ∈ R.image, (P (up F M.T), P (up F y)) ∈ V.W) :
    ∃ L : (M.pair N tu).series.Atlas F,
      ∀ P ∈ L.R.image, (P (L.j M.T), P (L.j y)) ∈ V.W := by
  haveI := M.ded_ext F (M.pair N tu).series rfl
  haveI := N.ded_ext F (N.pair M ((mul_comm _ _).trans tu)).series rfl
  let P := M.pair N tu
  obtain ⟨R,hR⟩ := path (P.base F).series rfl
  exact ⟨{
    B := F ⊗[k] A
    j := up F
    E := (P.base F).series
    R := R
    pole := P.base_pole F M.inj N.inj
    span := P.base_span F
    extend := tensor_extend F
  },hR⟩

end Model

theorem opposite_model (k K E : Type u) [Field k] [Field K] [Field E]
    [Algebra k K] [Algebra k E] [Algebra K E] [IsScalarTower k K E]
    [CharZero K] [FiniteDimensional K E] [Algebra k[X] K]
    [IsScalarTower k k[X] K] [IsFractionRing k[X] K] :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra k A),
      Nonempty (Model k K E A (algebraMap k[X] K X)⁻¹) := by
  have h := reciprocal_fraction k K
  let u := (algebraMap k[X] K X)⁻¹
  letI := (aeval (R:=k) u).toRingHom.toAlgebra
  haveI : IsFractionRing k[X] K := h
  haveI : IsScalarTower k k[X] K :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (aeval_C u x).symm
  change ∃ (A : Type u) (_ : CommRing A) (_ : Algebra k A),
    Nonempty (Model k K E A u)
  have e : u = algebraMap k[X] K X := (aeval_X _).symm
  rw [e]
  exact exists_model k K E

#print axioms Model.local_atlas

end Geometric
end RR
end BUFM.PositiveBG.Specialization.Approx
end



end


-- PointNumerator
section


noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset Function Module
open scoped Classical Polynomial
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
namespace RR

open scoped TensorProduct nonZeroDivisors
namespace Geometric
open Polynomial
variable {k K E A B : Type u} [Field k] [Field K] [Field E] [Algebra k K] [Algebra k E]
    [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

open Plane

structure Branch (k A : Type u) [Field k] [CommRing A] [Algebra k A]
    (f : k[X][X]) (t y : A) where
  δ : k[X]
  nonzero : δ ≠ 0
  eqn : atPt (algebraMap k A) t y f = 0
  inj : Injective (Plane.lift eqn)
  denom : ∀ a : A, ∃ p : k[X][X], atPt (algebraMap k A) t y p = aeval t δ * a

variable {f : k[X][X]} {t y : A}

namespace Branch
variable (w : Branch k A f t y)

def num (a : A) := (w.denom a).choose

theorem formula {F : Type u} [Field F] [Algebra k F] (q : A →ₐ[k] F)
    (h : aeval (q t) w.δ ≠ 0) (a : A) :
    q a = atPt (algebraMap k F) (q t) (q y) (w.num a) / aeval (q t) w.δ := by
  have e := hom_at (algebraMap k A) q.toRingHom t y (w.num a)
  rw [RingHom.ext q.commutes (f:=q.toRingHom.comp (algebraMap k A)) (g:=algebraMap k F)] at e
  change q (atPt _ _ _ _) = atPt _ (q t) (q y) _ at e
  rw [← e,num,(w.denom a).choose_spec,map_mul,← aeval_algHom_apply,mul_div_cancel_left₀ _ h]

theorem eval {F : Type u} [Field F] [Algebra k F] {x z : F}
    (h : atPt (algebraMap k F) x z f = 0) (d : aeval x w.δ ≠ 0) :
    ∃ q : A →ₐ[k] F, q t = x ∧ q y = z := by
  let r := AdjoinRoot.of f w.δ
  let j := Plane.lift w.eqn
  have e : j r = aeval t w.δ := AdjoinRoot.lift_of w.eqn
  have g (a : A) : ∃ b, j b = j r * a := by
    obtain ⟨q,hq⟩ := w.denom a
    exact ⟨AdjoinRoot.mk f q,(AdjoinRoot.lift_mk w.eqn _).trans (e.symm ▸ hq)⟩
  have ne : Plane.lift h r ≠ 0 := (AdjoinRoot.lift_of h).symm ▸ d
  obtain ⟨p,hp⟩ := Chart.extend j w.inj r g (Plane.lift h) ne
  have hc (a : k) : p (algebraMap k A a) = algebraMap k F a := by
    rw [← lift_c w.eqn a]
    exact (DFunLike.congr_fun hp _).trans (lift_c h a)
  refine ⟨⟨p,hc⟩,?_,?_⟩
  · change p t = x
    rw [← lift_cx w.eqn]
    exact (DFunLike.congr_fun hp _).trans (lift_cx h)
  · change p y = z
    rw [← lift_cy w.eqn]
    exact (DFunLike.congr_fun hp _).trans (lift_cy h)

end Branch

variable [CharZero K] [Algebra K E] [FiniteDimensional K E] [IsScalarTower k K E]
    [Algebra k[X] K] [IsFractionRing k[X] K] [IsScalarTower k k[X] K]
    [Algebra k[X] E] [IsScalarTower k k[X] E] [IsScalarTower k[X] K E]
    [IsDomain (AdjoinRoot f)] [Algebra (AdjoinRoot f) E] [IsFractionRing (AdjoinRoot f) E]
    [IsScalarTower k (AdjoinRoot f) E] [IsScalarTower k[X] (AdjoinRoot f) E]

theorem Model.branch (M : Model k K E A (algebraMap k[X] K X)) (hf : f.Monic) :
    ∃ y : A, Nonempty (Branch k A f M.T y) := by
  haveI := M.ded
  haveI := charZero_of_injective_algebraMap (algebraMap K E).injective
  letI := (aeval (R:=k) M.T).toRingHom.toAlgebra
  letI := M.i.toRingHom.toAlgebra
  have hi (p : k[X]) : M.i (aeval M.T p) = algebraMap k[X] E p := by
    rw [← aeval_algHom_apply,M.coord,← IsScalarTower.algebraMap_apply k[X] K E]
    exact DFunLike.congr_fun eval_alg p
  haveI : IsScalarTower k[X] A E := IsScalarTower.of_algebraMap_eq fun p ↦ (hi p).symm
  haveI : IsIntegralClosure A k[X] E := by
    refine ⟨M.inj,fun {x} ↦ ?_⟩
    rw [← integralAt_iff,IsScalarTower.algebraMap_apply k[X] K E]
    exact (M.mem x).symm
  haveI := IsIntegralClosure.finite k[X] K E A
  haveI := (AdjoinRoot.powerBasis' hf).finite
  let j := algebraMap (AdjoinRoot f) E
  have g : IsIntegral k[X] (j (cy f)) :=
    (IsIntegral.of_finite k[X] (cy f)).map (IsScalarTower.toAlgHom k[X] (AdjoinRoot f) E)
  obtain ⟨y,hy⟩ := (IsIntegralClosure.isIntegral_iff (A:=A)).mp g
  change M.i y = j (cy f) at hy
  have ht : M.i M.T = j (cx f) := by
    rw [M.coord,← IsScalarTower.algebraMap_apply k[X] K E,
      IsScalarTower.algebraMap_apply k[X] (AdjoinRoot f) E]
    rfl
  have rel : atPt (algebraMap k A) M.T y f = 0 := by
    apply M.inj
    rw [map_zero]
    change M.i.toRingHom _ = _
    rw [hom_at]
    change atPt _ (M.i M.T) (M.i y) _ = _
    rw [ht,hy,show M.i.toRingHom.comp (algebraMap k A) = j.comp
      (algebraMap k (AdjoinRoot f)) from RingHom.ext fun r ↦
      (M.i.commutes r).trans (IsScalarTower.algebraMap_apply k (AdjoinRoot f) E r)]
    exact rel_hom j
  have hin : Injective (aeval (R:=k) M.T) := by
    intro p q hp
    apply (algebraMap K E).injective.comp (IsFractionRing.injective k[X] K)
    rw [Function.comp_apply,Function.comp_apply,← IsScalarTower.algebraMap_apply k[X] K E,
      ← IsScalarTower.algebraMap_apply k[X] K E,← hi,← hi,hp]
  have he : ∀ a : A, ∃ r : k[X], r ≠ 0 ∧ ∃ p : k[X][X],
      aeval y p = algebraMap k[X] A r * a := by
    intro a
    obtain ⟨b,r,hr,hb⟩ := Chart.multiple (R:=k[X]) (A:=AdjoinRoot f) (M.i a)
    obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective b
    refine ⟨r,hr,p,M.inj ?_⟩
    change algebraMap A E (aeval y p) = _
    rw [← aeval_algebraMap_apply]
    change aeval (M.i y) p = M.i (aeval M.T r * a)
    rw [hy,map_mul,hi,hb]
    exact (aeval_algebraMap_apply E (cy f) p).trans (congrArg j (AdjoinRoot.aeval_eq _))
  obtain ⟨d,hd,h⟩ := Chart.common y he
  exact ⟨y,⟨⟨d,hd,rel,Chart.injection hf hin rel,h⟩⟩⟩

end Geometric
end RR
end BUFM.PositiveBG.Specialization.Approx
end



end


-- PointArc
section



noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset Function Module
open scoped Classical Polynomial
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
namespace RR

open scoped TensorProduct nonZeroDivisors
namespace Geometric
open Polynomial Plane Filter Topology
variable {k F A : Type u} [Field k] [NontriviallyNormedField F] [CompleteSpace F] [Algebra k F]
    [CommRing A] [Algebra k A] {f : k[X][X]}

variable {t y : A} [LocallyCompactSpace F] [IsDedekindDomain (F ⊗[k] A)]

theorem Branch.path (w : Branch k A f t y) (V : Arc f (algebraMap k F))
    (D : Series F (F ⊗[k] A)) (ht : D.t = up F t) :
    ∃ R : D.Path, ∀ P ∈ R.image, (P (up F t),P (up F y)) ∈ V.W := by
  obtain ⟨U,v,ou,hu,d,h⟩ := regular_interval V w.nonzero
  have localPoint (x : F) (hx : x ∈ U) :
      ∃ q : A →ₐ[k] F, q t = x ∧ q y = v x := w.eval (h x hx).1 (h x hx).2.2
  obtain ⟨x₀,h₀⟩ := hu
  haveI : Nonempty (A →ₐ[k] F) :=
    ⟨(localPoint x₀ h₀).choose⟩
  choose! q hq using localPoint
  choose P hp using fun x ↦ tensor_extend F F (q x)
  have reg (a : F ⊗[k] A) : Divided U (fun x ↦ P x a) := by
    induction a using TensorProduct.induction_on with
    | zero =>
      simp only [map_zero]
      exact ⟨fun _ _ ↦ continuousAt_const,fun _ ↦ 0,fun _ _ ↦ continuousAt_const,
        fun x _ y _ ↦ by simp⟩
    | add a b ha hb =>
      simp only [map_add]
      exact ha.add hb
    | tmul r a =>
      rw [pure]
      simp only [map_smul,hp,smul_eq_mul]
      apply Divided.smul
      apply ((d.plane (w.num a)).div (Divided.polynomial w.δ) (fun x hx ↦ (h x hx).2.2)).congr ou
      intro x hx
      have ne : aeval (q x t) w.δ ≠ 0 := by rw [(hq x hx).1]; exact (h x hx).2.2
      rw [w.formula (q x) ne a,(hq x hx).1,(hq x hx).2]
  choose slope hs using fun a ↦ (reg a).2
  let R : D.Path := {
    U := U
    isOpen := ou
    rich := ⟨x₀,h₀⟩
    P := P
    coord := fun x hx ↦ by rw [ht,hp,(hq x hx).1]
    slope := slope
    reg := fun a ↦ (hs a).1
    sec := fun a x y hx hy ↦ (hs a).2 x hx y hy
  }
  refine ⟨R,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  change (P x (up F t),P x (up F y)) ∈ V.W
  rw [hp,hp,(hq x hx).1,(hq x hx).2]
  exact (h x hx).2.1

#print axioms Branch.path

end Geometric
end RR
end BUFM.PositiveBG.Specialization.Approx
end



end


-- PointSplitting
section


noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset Function Module
open scoped Classical Polynomial
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option linter.unusedSectionVars false
namespace RR

open scoped TensorProduct nonZeroDivisors
namespace Geometric
open Polynomial
variable {k K E A B : Type u} [Field k] [Field K] [Field E] [Algebra k K] [Algebra k E]
    [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

open Plane

theorem result (k : Type u) [Field k] [CharZero k]
    (I : Type u) [Fintype I] [Nonempty I]
    (F : I → Type u) [∀ i, NontriviallyNormedField (F i)]
    [∀ i, CompleteSpace (F i)] [∀ i, LocallyCompactSpace (F i)] [∀ i, Algebra k (F i)]
    (h : Approximation.Independent (fun i ↦ algebraMap k (F i)))
    (d : ∀ i, DenseRange (algebraMap k (F i)))
    (f : k[X][X]) (hf : f.Monic) (ha : Absolute f)
    (V : ∀ i, Arc f (algebraMap k (F i)))
    (K E : Type u) [Field K] [CharZero K] [Field E]
    [Algebra k K] [Algebra k E] [Algebra K E] [IsScalarTower k K E]
    [FiniteDimensional K E] [Algebra k[X] K] [IsFractionRing k[X] K]
    [IsScalarTower k k[X] K] [Algebra k[X] E] [IsScalarTower k k[X] E]
    [IsScalarTower k[X] K E] [IsDomain (AdjoinRoot f)] [Algebra (AdjoinRoot f) E]
    [IsFractionRing (AdjoinRoot f) E] [IsScalarTower k (AdjoinRoot f) E]
    [IsScalarTower k[X] (AdjoinRoot f) E] :
    Solution f V := by
  obtain ⟨A,_,_,⟨M⟩⟩ := exists_model k K E
  obtain ⟨B,_,_,⟨N⟩⟩ := opposite_model k K E
  haveI := M.ded
  have tu := mul_inv_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective k[X] K)).mpr X_ne_zero)
  obtain ⟨y,⟨w⟩⟩ := M.branch hf
  haveI (i : I) : IsDomain (F i ⊗[k] E) := plane_frac_tensor ha (F i)
  choose L hl using fun i ↦ M.local_atlas N tu (V i) y (w.path (V i))
  exact (M.pair N tu).series.solution L h d f V M.T y w.eqn hl

theorem splitting : Plane.Splitting.{u} := by
  intro k _ _ I _ _ F _ _ _ _ h d f hf hd ha V
  let K := FractionRing k[X]
  let A := AdjoinRoot f
  have hf' : Irreducible f := Monic.irreducible_of_irreducible_map
    (mapRingHom (algebraMap k k)) f hf (ha k _ (algebraMap k k).injective)
  haveI : IsDomain A := AdjoinRoot.isDomain_of_prime hf'.prime
  haveI : Module.Finite k[X] A := (AdjoinRoot.powerBasis' hf).finite
  let E := FractionRing A
  have hi : Injective (algebraMap k[X] E) := by
    rw [IsScalarTower.algebraMap_eq k[X] A E]
    exact (IsFractionRing.injective A E).comp
      (AdjoinRoot.of.injective_of_degree_ne_zero (natDegree_pos_iff_degree_pos.mp hd).ne')
  let j : K →+* E := IsFractionRing.lift hi
  letI := j.toAlgebra
  haveI : IsScalarTower k[X] K E := IsScalarTower.of_algebraMap_eq
    fun x ↦ (IsFractionRing.lift_algebraMap (K:=K) hi x).symm
  haveI : IsScalarTower k K E := IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply k k[X] E,IsScalarTower.algebraMap_apply k k[X] K,
      IsScalarTower.algebraMap_apply k[X] K E]
  haveI := Chart.field_finite (A:=A) (K:=K) hi
  exact result k I F h d f hf ha V K E

#print axioms splitting

end Geometric
end RR
end BUFM.PositiveBG.Specialization.Approx
end



end


-- TAdjust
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

open BUFM.Periods.Specializations
variable {k C : Type v} [Field k] [Field C] [Algebra k C]
    {K D E : Type u} [Field K] [Field D] [AddCommGroup E] [Module K E] [Module D E]
    {H : Subring D} {F G : Submodule K E} {t : D}
    {I : Type w} [Fintype I] {s : I → E}

namespace Direction
variable (A : Direction F G H t) (B : Direction G F H t)
    {R : Specializations.Ray k C H} {w : I → H}
    {z b : C}
    (ht : R.t.val=t)
    (hv : Function.Surjective R.θ)
    (hk : ∀ x : H, R.θ x=0 → R.t∣x)
    (hs : ∀ i, s i ∈ G)
    (hw : ∑ i, (w i).val • s i=t • A.x)

theorem observe {u : I → H} {y : H}
    (h : ∑ i, B.data hs i*u i=R.t*y) (ht : R.t.val=t) :
    B.q (adjust t s u) = y.val := by
  have hn : t≠0 := by rw [←ht];exact fun e ↦ R.nz (Subtype.ext e)
  rw [adjust,map_smul,map_sum,inv_smul_eq_iff₀ hn,smul_eq_mul]
  conv_rhs => rw [←ht]
  have e := congrArg H.subtype h
  rw [map_sum,map_mul] at e
  refine Eq.trans (Finset.sum_congr rfl ?_) e
  intro i _
  rw [map_smul,smul_eq_mul,mul_comm]
  rfl

include ht hv hk hw in
theorem decompose (h : R.Graph (fun i ↦ R.θ (w i)) (B.data hs) z b) :
    ∃ (u : I → H) (r : H) (g : E) (y : H), (∀ i, R.E (u i)) ∧ R.θ r=z ∧
      g∈G ∧ B.q g=y.val ∧ R.θ y=b ∧ adjust t s u=r.val • A.x+g := by
  obtain ⟨u,y,hu,hw',he,hy⟩ := h
  obtain ⟨r,hr⟩ := hv z
  have hz (i) : R.θ (u i - w i*r)=0 := by rw [map_sub,map_mul,hw',hr,sub_self]
  choose e hh using fun i ↦ hk _ (hz i)
  have hsplit := A.split_sum ht hw e hh
  let g := ∑ i, (e i).val • s i
  change adjust t s u = r.val • A.x+g at hsplit
  obtain ⟨d,hd⟩ := B.vanishes A.inside
  refine ⟨u,r,g,y-r*(R.t*d),hu,hr,?_,?_,?_,hsplit⟩
  · exact G.sum_mem fun i _ ↦ B.stable (e i).property (hs i)
  · have h₀ := B.observe hs he ht
    rw [hsplit,map_add,map_smul,hd,smul_eq_mul] at h₀
    symm
    change y.val-r.val*(R.t.val*d.val)=_
    rw [ht,sub_eq_iff_eq_add',h₀]
  rw [map_sub,map_mul,map_mul,R.kill,zero_mul,mul_zero,sub_zero,hy]

include ht hv hk hw in
theorem horizontal (h : R.Graph (fun i ↦ R.θ (w i)) (B.data hs) z 0) :
    ∃ (u : I → H) (r : H), (∀ i, R.E (u i)) ∧ adjust t s u ∈ F ∧
      A.q (adjust t s u)=r.val ∧ R.θ r=z := by
  obtain ⟨u,r,g,y,hu,hr,hg,hv',hy,hu'⟩ := A.decompose B ht hv hk hs hw h
  obtain ⟨d,hd⟩ := hk _ hy
  obtain ⟨c,hc⟩ := A.vanishes hg
  have h₀ := B.reduce hg d (by rw [hv',hd,Subring.coe_mul,ht])
  refine ⟨u,r+R.t*c,hu,?_,?_,?_⟩
  · rw [hu'];exact F.add_mem (A.stable r.property A.inside) h₀
  · rw [hu',map_add,map_smul,A.value,smul_eq_mul,mul_one,hc,Subring.coe_add,
      Subring.coe_mul,ht]
  rw [map_add,map_mul,R.kill,zero_mul,add_zero,hr]

include ht hv hk hw in
theorem vertical {y : E} (hy : y ∈ G)
    (h : ∀ b, ∃ z, R.Graph (fun i ↦ R.θ (w i)) (B.data hs) z b) :
    ∃ u : I → H, (∀ i, R.E (u i)) ∧ adjust t s u - y ∈ F := by
  let c : H := ⟨B.q y,B.internal hy⟩
  obtain ⟨z,hz⟩ := h (R.θ c)
  obtain ⟨u,r,g,d,hu,hr,hg,hv',hd,hu'⟩ := A.decompose B ht hv hk hs hw hz
  obtain ⟨a,ha⟩ := hk (d-c) (by rw [map_sub,hd,sub_self])
  refine ⟨u,hu,?_⟩
  rw [hu',add_sub_assoc]
  refine F.add_mem (A.stable r.property A.inside) (B.reduce (G.sub_mem hg hy) a ?_)
  rw [map_sub,hv']
  conv_rhs => rw [←ht]
  exact congrArg Subtype.val ha

#print axioms horizontal
#print axioms vertical

include B ht hv hk hs hw in
theorem corrections
    (ha : Specializations.Ray.Alternative.{v,v,u,w} R)
    (V : Submodule k C) (hV : FiniteDimensional k V)
    (he : ∀ (u : I → H), (∀ i, R.E (u i)) → adjust t s u ∈ F →
      ∀ r : H, A.q (adjust t s u)=r.val → R.θ r ∈ V)
    {y : E} (hy : y ∈ G) :
    ∃ u : I → H, (∀ i, R.E (u i)) ∧ adjust t s u - y ∈ F := by
  have h := @ha I _ (fun i ↦ R.θ (w i)) (B.data hs) (A.relation B ht hs hw)
  rcases h with h|h
  · obtain ⟨z,hz,hz'⟩ := h V hV
    obtain ⟨u,r,hu,ha,he',hr⟩ := A.horizontal B ht hv hk hs hw hz
    exact False.elim (hz' (hr ▸ he _ hu ha _ he'))
  exact A.vertical B ht hv hk hs hw hy h

#print axioms corrections
end Direction
end BUFM.Periods.FilteredDescent
end

end


-- IBounded
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.DivisionTower
open scoped Classical TensorProduct
open Module IsLocalRing IsDiscreteValuationRing
universe u v w
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

theorem clear_pole {D : Type u} [Field D] (H : Subring D) [IsDiscreteValuationRing H]
    [IsFractionRing H D] (t : H) (ht : ¬IsUnit t) (y : D) : ∃ n : ℕ, t.val^n*y∈H := by
  obtain ⟨a,b,hb,h⟩ := IsFractionRing.div_surjective (A:=H) y
  have hn := mem_nonZeroDivisors_iff_ne_zero.mp hb
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible H
  obtain ⟨n,he⟩ := associated_pow_irreducible hn hπ
  have hd : π ∣ t := by
    rw [←Ideal.mem_span_singleton,←hπ.maximalIdeal_eq]
    exact ht
  obtain ⟨c,hc⟩ := he.dvd.trans (pow_dvd_pow_of_dvd hd n)
  have hn' := (map_ne_zero_iff _ (IsFractionRing.injective H D)).mpr hn
  have hf : algebraMap H D (t^n) * y = algebraMap H D (c*a) := by
    rw [hc,←h,map_mul,map_mul,mul_comm (algebraMap H D b),mul_assoc,mul_div_cancel₀ _ hn']
  rw [map_pow] at hf
  refine ⟨n,?_⟩
  change algebraMap H D t ^ n * y ∈ H
  rw [hf]
  exact (c*a).property

#print axioms clear_pole
end BUFM.Periods.DivisionTower
end

end


-- IRayDense
section

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.Specializations
open scoped Classical
open Polynomial IsLocalRing
universe u v w x y
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

namespace Ray
variable {k : Type u} {C : Type v} [Field k] [Field C] [Algebra k C]
    {H : Type w} [CommRing H] [IsDomain H] {J : Ray k C H}

theorem onto (ha : Alternative.{u,v,w,0} J) (b : C) : ∃ x : H, J.E x ∧ J.θ x=b := by
  have hg (z c : C) (h : J.Graph (fun _ : Unit ↦ 1) (fun _ ↦ J.t) z c) :
      z=c ∧ ∃ x : H, J.E x ∧ J.θ x=c := by
    obtain ⟨x,y,hx,hz,he,hc⟩ := h
    have he' : x ()=y := mul_left_cancel₀ J.nz (by simpa using he)
    have h' := hz ()
    rw [he',hc,one_mul] at h'
    exact ⟨h'.symm,x (),hx (),by rw [he',hc]⟩
  rcases ha (fun _ : Unit ↦ 1) (fun _ ↦ J.t) (by simp [J.kill]) with h|h
  · obtain ⟨z,hz,hn⟩ := h ⊥ inferInstance
    exact (hn (hg _ _ hz).1).elim
  obtain ⟨z,hz⟩ := h b
  exact (hg z b hz).2

variable {D : Type w} [Field D] {B : Subring D} {T : Ray k C B} {t : D}
    {P : D → Prop}

theorem controlled (ha : Alternative.{u,v,w,0} T)
    (hker : ∀ x : B, T.θ x=0 → T.t ∣ x) (ht : T.t.val=t)
    (hp : ∀ x : B, T.E x → P (t⁻¹*x.val)) (h0 : P 0) (h1 : P 1)
    (hm : ∀ {x y}, P x → P y → P (x*y)) (hs : ∀ {x y}, P x → P y → P (x+y))
    (n : ℕ) (b : B) :
    ∃ r : D, P r ∧ r - t⁻¹^n * b.val ∈ B := by
  induction n generalizing b with
  | zero => exact ⟨0,h0,by rw [pow_zero,one_mul,zero_sub];exact B.neg_mem b.property⟩
  | succ n ih =>
    obtain ⟨x,hx,hx'⟩ := onto ha (T.θ b)
    obtain ⟨y,hy,hy'⟩ := onto ha 1
    obtain ⟨c,hc⟩ := hker (b - x*y^n) (by rw [map_sub,map_mul,map_pow,hy',one_pow,mul_one,hx',sub_self])
    have he : b.val=x.val*y.val^n+t*c.val := by
      rw [←ht]
      exact congrArg Subtype.val (sub_eq_iff_eq_add'.mp hc)
    obtain ⟨r,hr,hr'⟩ := ih c
    have hh (j : ℕ) : P ((t⁻¹*y.val)^j) := by
      induction j with
      | zero => rw [pow_zero];exact h1
      | succ j h => rw [pow_succ];exact hm h (hp y hy)
    have hn : t ≠ 0 := by rw [←ht];exact fun h ↦ T.nz (Subtype.ext h)
    refine ⟨r+(t⁻¹*x.val)*(t⁻¹*y.val)^n,hs hr (hm (hp x hx) (hh n)),?_⟩
    have eq : t⁻¹^(n+1)*(x.val*y.val^n+t*c.val) =
        (t⁻¹*x.val)*(t⁻¹*y.val)^n+t⁻¹^n*c.val := by
      rw [mul_add,pow_succ,mul_assoc _ t⁻¹ (t*c.val),←mul_assoc t⁻¹ t _,inv_mul_cancel₀ hn,
        one_mul,mul_pow]
      ring
    rw [he,eq,add_comm _ (t⁻¹^n*c.val),add_sub_add_right_eq_sub]
    exact hr'

#print axioms controlled
end Ray
end BUFM.Periods.Specializations
end

end


-- PencilPoleDeck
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
open BUFM.PositiveBG BUFM.Reduction BUFM.Primes NumberField
open RootAction RootAction.Radical Specialization Specialization.RadicalCover
open Specialization.RadicalCover.Generic
namespace Pole
variable {K : Type u} [Field K] [NumberField K]
  {w : RootIdeal K} {v : Place K} {t : K}

theorem deck_surjective (hw : Above w v) (i : Level w)
    (b : rootsOfUnity i.degree (AInt K)) :
    ∃ z : Deck w, z.val i = b := by
  haveI : IsDedekindDomain (OK K) := inferInstanceAs (IsDedekindDomain (𝓞 K))
  obtain ⟨π,hπ,hu⟩ := Ideal.exists_mem_pow_not_mem_pow_succ v.val
    v.property.2 v.property.1.ne_top 1
  rw [pow_one] at hπ
  have hp : π ≠ 0 := fun e ↦ hu (e.symm ▸ Ideal.zero_mem _)
  obtain ⟨x,hx⟩ := RootAction.Radical.onto (m:=i.degree) hw.1 i.property hp hw hπ hu
    (root_int (m:=i.degree) π).choose_spec b
  exact ⟨tame hw.1 hp x,hx⟩

theorem simultaneous_winding (hw : Above w v) (ht : Small v 1 t) :
    ∃ d : ℕ, 0 < d ∧ ∀ {D : Type u} [Group D] {s : inertia w →* D} {a : D},
      FiniteTest w t s a → ∃ (g : inertia w) (u : D), s g * u = u * a ^ d := by
  obtain ⟨τ,d,hτ,hd,h⟩ := description hw ht
  refine ⟨d,hd,?_⟩
  rintro D _ s a ⟨i,ρ,he,⟨r,hr⟩,u,b,hb⟩
  obtain ⟨z,hz⟩ := deck_surjective hw i b
  obtain ⟨g,rfl⟩ := hτ z
  refine ⟨g,u,?_⟩
  have ho : ρ (b^d) 1 = s g := by
    apply hr
    have h' := h g i r.val r.property
    change actOn g.val r.val = r.val * (((τ g).val i ^ d).val.val.val) at h'
    rw [hz] at h'
    exact h'
  rw [← ho,← he, one_mul]
  have hp : ∀ n : ℕ, ρ (b^n) u = u * a^n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,map_mul,Equiv.Perm.mul_apply,hb,he,ih,mul_assoc,pow_succ]
  exact hp d

end Pole
end BUFM.PoleProof
end


end


-- PencilPoleLimit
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
open BUFM.PositiveBG BUFM.Reduction BUFM.Primes NumberField
open RootAction RootAction.Radical Specialization Specialization.RadicalCover
open Specialization.RadicalCover.Generic
namespace Pole
variable {K : Type u} [Field K] [NumberField K]
  {w : RootIdeal K} {v : Place K} {t : K}

open PadicInt CharacterPair CharacterPair.Monodromy

variable {G W : Type u} [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
    [Fintype W] [DecidableEq W] {p : ℕ} [Fact p.Prime]
    (r : G →* Matrix W W ℤ_[p])

theorem winding_inertia (hw : Above w v) (ht : Small v 1 t)
    (hc : ∀ i j, Continuous (fun g ↦ r g i j))
    (s : GK K →* G) (hs : Continuous s) (a : G)
    (h : ∀ n : ℕ, 0 < n →
      FiniteTest w t (((project r n).comp s).comp (inertia w).subtype) (project r n a)) :
    ∃ d : ℕ, 0 < d ∧ ∃ (g : inertia w) (u : G), r (s g.val) * r u = r u * (r a)^d := by
  obtain ⟨d,hd,hwind⟩ := simultaneous_winding hw ht
  letI := compact_inertia w
  let f : (inertia w × G) → G := fun x ↦ (s x.1.val * x.2)⁻¹ * (x.2 * a ^ d)
  have hf : Continuous f :=
    (((hs.comp (continuous_subtype_val.comp continuous_fst)).mul continuous_snd).inv).mul
      (continuous_snd.mul continuous_const)
  have hall (n : ℕ) : ∃ x, f x ∈ (reduced r n).ker := by
    obtain ⟨g,u,hu⟩ := hwind (h (n+1) (Nat.succ_pos _))
    obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective _ u
    refine ⟨(g,y),Monodromy.antitone r (Nat.le_succ n) ?_⟩
    apply (QuotientGroup.eq_one_iff _).mp
    change project r (n+1) ((s g.val * y)⁻¹ * (y * a ^ d)) = 1
    rw [map_mul, map_inv, map_mul, map_mul, map_pow, inv_mul_eq_one]
    exact hu
  have ht' : ∃ x, f x ∈ r.ker := by
    by_contra hn
    let H : ℕ → Set (inertia w × G) := fun n ↦ (f ⁻¹' ((reduced r n).ker : Set G))ᶜ
    have hm : Monotone H := fun _ _ e ↦
      Set.compl_subset_compl.mpr (Set.preimage_mono (Monodromy.antitone r e))
    have he : Set.univ ⊆ ⋃ i, H i := by
      intro x _
      by_contra hi
      exact hn ⟨x,detects r _ (fun n ↦ by_contra fun hn' ↦ hi (Set.mem_iUnion.mpr ⟨n,hn'⟩))⟩
    obtain ⟨n,hn⟩ := isCompact_univ.elim_directed_cover H
      (fun n ↦ ((closed_kernel r hc n).preimage hf).isOpen_compl) he hm.directed_le
    obtain ⟨x,hx⟩ := hall n
    exact hn (Set.mem_univ x) hx
  obtain ⟨⟨g,u⟩,he⟩ := ht'
  refine ⟨d,hd,g,u,?_⟩
  have hr : s g.val * u * f (g,u) = u * a^d :=
    mul_inv_cancel_left _ _
  have hh := congrArg r hr
  rw [map_mul, MonoidHom.mem_ker.mp he, mul_one,map_mul,map_mul,map_pow] at hh
  exact hh
end Pole
end BUFM.PoleProof
end


end


-- PencilFiring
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

/-- Multiplication by a Dwork Jacobian binomial subtracts a row of
the Laplacian of the complete graph on the m coordinates. -/
def fire (m : ℕ) (i : J) (x : J → ℕ) : J → ℕ :=
  fun l ↦ if l = i then x l + 1 - m else x l + 1

def ready (m : ℕ) (x : J → ℕ) (i : J) := m ≤ x i + 1

def stable (m : ℕ) (x : J → ℕ) := ∀ i, x i + 1 < m

@[simp] theorem fire_here (m : ℕ) (x : J → ℕ) (i : J) :
    fire m i x i = x i + 1 - m := if_pos rfl

theorem fire_else (h : l ≠ i) : fire m i x l = x l + 1 := if_neg h

theorem ready.other (hi : ready m x i) (h : i ≠ l) : ready m (fire m l x) i := by
  unfold ready at *
  rw [fire_else h]
  omega

theorem fire_commute (hi : ready m x i) (hl : ready m x l) :
    fire m i (fire m l x) = fire m l (fire m i x) := by
  unfold ready at *
  funext j
  by_cases e : i = l
  · rw [e]
  by_cases h : j = i
  · subst j
    rw [fire_here,fire_else e,fire_else e,fire_here]
    omega
  by_cases h' : j = l
  · subst j
    rw [fire_else (Ne.symm e),fire_here,fire_here,fire_else (Ne.symm e)]
    omega
  rw [fire_else h,fire_else h',fire_else h',fire_else h]

inductive Finishes (m : ℕ) : (J → ℕ) → (J → ℕ) → ℕ → Prop
  | normal {y} : stable m y → Finishes m y y 0
  | step {x y k i} : ready m x i → Finishes m (fire m i x) y k → Finishes m x y (k+1)

theorem Finishes.stable (p : Finishes m x y k) : Sand.stable m y := by
  induction p with
  | normal h => exact h
  | step _ _ ih => exact ih

theorem Finishes.start (p : Finishes m x y k) (hi : ready m x i) :
    ∃ r, k = r+1 ∧ Finishes m (fire m i x) y r := by
  induction p with
  | normal h => exact (not_lt_of_ge hi (h i)).elim
  | @step x y k j hj _ ih =>
    by_cases h : i = j
    · subst j
      exact ⟨k,rfl,by assumption⟩
    obtain ⟨r,rfl,hr⟩ := ih (hi.other h)
    rw [fire_commute hi hj] at hr
    exact ⟨r+1,rfl,.step (hj.other (Ne.symm h)) hr⟩

theorem Finishes.unique {r : ℕ} (p : Finishes m x y k) (q : Finishes m x z r) :
    y = z ∧ k = r := by
  induction p generalizing r with
  | normal h =>
    cases q with
    | normal => exact ⟨rfl,rfl⟩
    | @step _ _ _ i hi _ => exact (not_lt_of_ge hi (h i)).elim
  | step hi _ ih =>
    obtain ⟨_,rfl,hq⟩ := q.start hi
    obtain ⟨rfl,rfl⟩ := ih hq
    exact ⟨rfl,rfl⟩

def terminates (m : ℕ) (x : J → ℕ) := ∃ y k, Finishes m x y k

theorem terminates_iff (hi : ready m x i) :
    terminates m x ↔ terminates m (fire m i x) := by
  constructor
  · rintro ⟨y,k,h⟩
    obtain ⟨r,_,hr⟩ := h.start hi
    exact ⟨y,r,hr⟩
  rintro ⟨y,k,h⟩
  exact ⟨y,k+1,.step hi h⟩

theorem always_ready (h : ¬terminates m x) : ∃ i, ready m x i := by
  by_contra! e
  exact h ⟨x,0,.normal (fun i ↦ lt_of_not_ge (e i))⟩


end Sand
end BUFM.PoleProof
end


end


-- PencilBurning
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

/-- Every nonempty subset contains a coordinate able to fire after all
coordinates outside that subset have fired once. -/
def Alive (S : Finset J) (x : J → ℕ) : Prop :=
  ∀ T : Finset J, T ⊆ S → T.Nonempty → ∃ i ∈ T, T.card ≤ x i + 1

variable {S T : Finset J}

theorem Alive.fired (h : Alive S x) (m : ℕ) (i : J) : Alive (insert i S) (fire m i x) := by
  intro T ht hn
  have hsub : T.erase i ⊆ S := by
    intro j hj
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    exact (mem_insert.mp (ht hj)).resolve_left hne
  by_cases hh : (T.erase i).Nonempty
  · obtain ⟨j,hj,hc⟩ := h _ hsub hh
    obtain ⟨hji,hj⟩ := mem_erase.mp hj
    refine ⟨j,hj,?_⟩
    rw [fire_else hji]
    by_cases hi : i ∈ T
    · rw [card_erase_of_mem hi] at hc
      omega
    rw [erase_eq_of_not_mem hi] at hc
    omega
  have he : T.erase i = ∅ := not_nonempty_iff_eq_empty.mp hh
  obtain ⟨j,hj⟩ := hn
  have hji : j = i := by
    by_contra hne
    exact hh ⟨j,mem_erase.mpr ⟨hne,hj⟩⟩
  subst j
  refine ⟨i,hj,?_⟩
  have hc := card_erase_of_mem hj
  rw [he,card_empty] at hc
  omega

theorem Alive.mono (h : Alive S x) (e : T ⊆ S) : Alive T x :=
  fun U hu ↦ h U (hu.trans e)

theorem Alive.maintain (h : Alive S x) (m : ℕ) (i : J) : Alive S (fire m i x) :=
  (h.fired m i).mono (subset_insert _ _)

variable {P : (J → ℕ) → Prop}
    (hP : ∀ {x}, P x → ∃ i, ready m x i)
    (hf : ∀ {x i}, P x → ready m x i → P (fire m i x))

include hP hf

theorem add_vertex (hx : P x) (h : Alive S x) (i : J) :
    ∃ y, P y ∧ Alive (insert i S) y := by
  suffices ∀ k, ∀ z, P z → Alive S z → m ≤ z i + 1 + k → ∃ y, P y ∧ Alive (insert i S) y
    from this m x hx h (by omega)
  intro k
  induction k with
  | zero =>
    intro z hz hs hi
    exact ⟨_,hf hz (show ready m z i by simpa [ready] using hi),hs.fired m i⟩
  | succ k ih =>
    intro z hz hs hi
    obtain ⟨l,hl⟩ := hP hz
    by_cases e : i = l
    · subst l
      exact ⟨_,hf hz hl,hs.fired m i⟩
    apply ih _ (hf hz hl) (hs.maintain m l)
    rw [fire_else e]
    omega

theorem recurrent (hx : P x) (S : Finset J) :
    ∃ y, P y ∧ Alive S y := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨x,hx,?_⟩
    rintro T ht ⟨i,hi⟩
    exact (not_mem_empty i (ht hi)).elim
  | @insert i S _ ih =>
    obtain ⟨y,hy,hs⟩ := ih
    exact add_vertex hP hf hy hs i

end Sand
end BUFM.PoleProof
end


end


-- PencilCycle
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

variable {S : Finset J}

def round (m : ℕ) (x : J → ℕ) (S : Finset J) : J → ℕ :=
  fun i ↦ if i ∈ S then x i + (m-S.card) else x i - S.card

theorem round_fire (hs : S.card ≤ m) (hi : i ∈ S) (hc : S.card ≤ x i + 1)
    (ha : ∀ j ∉ S, S.card ≤ x j) :
    ready m (round m x S) i ∧ fire m i (round m x S) = round m x (S.erase i) ∧
      ∀ j ∉ S.erase i, (S.erase i).card ≤ x j := by
  have hp := card_pos.mpr (show S.Nonempty from ⟨i,hi⟩)
  have he := card_erase_of_mem hi
  refine ⟨?_,?_,?_⟩
  · unfold ready round
    rw [if_pos hi]
    omega
  · funext j
    by_cases e : j = i
    · subst j
      rw [fire_here,round,round,if_pos hi,if_neg (not_mem_erase _ _)]
      omega
    rw [fire_else e,round,round]
    by_cases hj : j ∈ S
    · rw [if_pos hj,if_pos (mem_erase.mpr ⟨e,hj⟩)]
      omega
    rw [if_neg hj,if_neg (fun h ↦ hj (mem_of_mem_erase h))]
    have := ha j hj
    omega
  intro j hj
  by_cases e : j = i
  · subst j
    omega
  have := ha j fun h ↦ hj (mem_erase.mpr ⟨e,h⟩)
  omega

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (t : R) (f : (J → ℕ) → M)
    (hf : ∀ x i, ready m x i → f x = t • f (fire m i x))
include hf

theorem full_round (h : Alive S x) (hs : S.card ≤ m) (ha : ∀ j ∉ S, S.card ≤ x j) :
    f (round m x S) = t ^ S.card • f x := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases he : S.Nonempty
    · obtain ⟨i,hi,hc⟩ := h S (Subset.refl _) he
      obtain ⟨hr,hz,hl⟩ := round_fire hs hi hc ha
      have hk := ih _ (erase_ssubset hi) (h.mono (erase_subset i S))
        ((card_le_card (erase_subset i S)).trans hs) hl
      rw [hf _ _ hr,hz,hk,smul_smul,← pow_succ',card_erase_of_mem hi,
        Nat.sub_add_cancel (card_pos.mpr he)]
    have he' := not_nonempty_iff_eq_empty.mp he
    subst S
    have hround : round m x ∅ = x := by funext i; simp [round]
    rw [hround,card_empty,pow_zero,one_smul]

theorem vanishes [Fintype J] (hm : Fintype.card J = m) (hu : IsUnit (1 - t^m))
    (hn : ¬terminates m x) : f x = 0 := by
  classical
  by_contra hne
  let P := fun y ↦ ¬terminates m y ∧ f y ≠ 0
  have hp : ∀ {y}, P y → ∃ i, ready m y i := fun hy ↦ always_ready hy.1
  have ht : ∀ {y i}, P y → ready m y i → P (fire m i y) := by
    intro y i hy hi
    exact ⟨(terminates_iff hi).not.mp hy.1,fun h ↦ hy.2 ((hf _ _ hi).trans (by rw [h,smul_zero]))⟩
  obtain ⟨y,hy,h⟩ := recurrent hp ht (show P x from ⟨hn,hne⟩) univ
  have hround : round m y univ = y := by funext i; simp [round,hm]
  have he := full_round t f hf h (by rw [card_univ,hm]) (by simp)
  rw [hround,card_univ,hm] at he
  apply hy.2
  have hz : (1-t^m) • f y = 0 := by rw [sub_smul,one_smul,← he,sub_self]
  have h' := congrArg (fun v : M ↦ (↑hu.unit⁻¹:R) • v) hz
  dsimp only at h'
  rwa [smul_smul,hu.val_inv_mul,one_smul,smul_zero] at h'

end Sand
end BUFM.PoleProof
end


end


-- PencilResolution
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

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (t : R) (f : (J → ℕ) → M)

def resolve (m : ℕ) (t : R) (f : (J → ℕ) → M) (x : J → ℕ) : M :=
  if h : terminates m x then t ^ h.choose_spec.choose • f h.choose else 0

theorem resolve_finishes (h : Finishes m x y k) : resolve m t f x = t^k • f y := by
  have hh : terminates m x := ⟨y,k,h⟩
  rw [resolve,dif_pos hh]
  obtain ⟨e,e'⟩ := h.unique hh.choose_spec.choose_spec
  rw [e,e']

theorem resolve_stable (h : stable m x) : resolve m t f x = f x := by
  rw [resolve_finishes t f (Finishes.normal h),pow_zero,one_smul]

theorem resolve_fired (hi : ready m x i) :
    resolve m t f x = t • resolve m t f (fire m i x) := by
  by_cases ht : terminates m (fire m i x)
  · obtain ⟨y,k,h⟩ := ht
    rw [resolve_finishes t f (.step hi h),resolve_finishes t f h,pow_succ',mul_smul]
  rw [resolve,dif_neg ((terminates_iff hi).not.mpr ht),resolve,dif_neg ht,smul_zero]

theorem resolve_unique [Fintype J] (hm : Fintype.card J = m) (hu : IsUnit (1-t^m))
    (hf : ∀ x i, ready m x i → f x = t • f (fire m i x)) (x : J → ℕ) :
    resolve m t f x = f x := by
  by_cases ht : terminates m x
  · obtain ⟨y,k,h⟩ := ht
    induction h with
    | normal h => exact resolve_stable _ _ h
    | step hi _ ih => rw [resolve_fired _ _ hi,ih,← hf _ _ hi]
  rw [resolve,dif_neg ht,vanishes t f hf hm hu ht]

theorem fire_equation (hi : ready m x i) (j : J) :
    fire m i x j + (if j = i then m else 0) = x j + 1 := by
  by_cases e : j = i
  · subst j
    rw [if_pos rfl,fire_here,Nat.sub_add_cancel hi]
  rw [if_neg e,fire_else e,add_zero]

variable [Fintype J] (hm : Fintype.card J = m)
include hm

theorem fire_sum (hi : ready m x i) : ∑ j, fire m i x j = ∑ j, x j := by
  have he := Finset.sum_congr (rfl : (univ : Finset J) = _) (fun j _ ↦ fire_equation hi j)
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,if_true,sum_const,card_univ,hm,
    smul_eq_mul,mul_one] at he
  exact Nat.add_right_cancel he

theorem Finishes.sum (h : Finishes m x y k) : ∑ j, x j = ∑ j, y j := by
  induction h with
  | normal => rfl
  | step hi _ ih => exact (fire_sum hm hi).symm.trans ih

end Sand
end BUFM.PoleProof
end


end


-- PencilJacobian
section



/-! Coefficients in the reduced Fermat Jacobian basis. -/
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

open MvPolynomial Finset
open BUFM.Singular.Central.Fourier.Residue

variable {J : Type u} {E : Type v} [Fintype J] [Field E] {m : ℕ}

theorem killed [CharZero E] [NeZero m] (b : J →₀ ℕ) (c : E) {i : J}
    (h : m ≤ b i + 1) : monomial b c ∈ jac J E m := by
  have hn : (m:E) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hp : pderiv i (poly J E m) ∈ jac J E m := Ideal.subset_span (Set.mem_range_self i)
  have e := (jac J E m).mul_mem_left (C (m:E)⁻¹) hp
  rw [partial_at,← mul_assoc,← map_natCast (C : E →+* MvPolynomial J E),
    ← map_mul,inv_mul_cancel₀ hn,map_one,one_mul,X_pow_eq_monomial] at e
  have hb : Finsupp.single i (m-1) ≤ b := Finsupp.single_le_iff.mpr (by omega)
  have k := (jac J E m).mul_mem_left (monomial (b - Finsupp.single i (m-1)) c) e
  rwa [monomial_mul,tsub_add_cancel_of_le hb,mul_one] at k

theorem jac_of_vanish [CharZero E] [NeZero m] (P : MvPolynomial J E)
    (h : ∀ b : J →₀ ℕ, (∀ i, b i + 1 < m) → coeff b P = 0) : P ∈ jac J E m := by
  rw [P.as_sum]
  apply Ideal.sum_mem
  intro b hb
  have hn : ¬(∀ i, b i + 1 < m) := fun e ↦ mem_support_iff.mp hb (h b e)
  push_neg at hn
  obtain ⟨i,hi⟩ := hn
  exact killed b _ hi

theorem degree_of_coeff {n : ℕ} (P : homogeneousSubmodule J E n) (b : J →₀ ℕ)
    (h : coeff b P.val ≠ 0) : (∑ i, b i) = n := by
  have hP := (mem_homogeneousSubmodule _ _).mp P.property
  have e : b.degree = n := of_not_not (fun hn ↦ h (hP.coeff_eq_zero hn))
  exact (Finsupp.sum_fintype b (fun _ k ↦ k) (fun _ ↦ rfl)).symm.trans e

theorem scaled (a : J → E) (b : J →₀ ℕ) (P : MvPolynomial J E) :
    coeff b (substitute a P) = (∏ i, a i ^ b i) * coeff b P := by
  suffices ∀ d : J →₀ ℕ, ∀ c : E,
      coeff b (substitute a (monomial d c)) = (∏ i, a i ^ b i) * coeff b (monomial d c) by
    rw [P.as_sum,map_sum,coeff_sum,coeff_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun d _ ↦ this d _)
  intro d c
  have ht : substitute a (monomial d 1) = C (∏ i, a i ^ d i) * monomial d 1 := by
    have hd : indices (fun i ↦ d i) = d := by ext; rfl
    simpa only [hd] using monomial_pull a (fun i ↦ d i)
  rw [show monomial d c = c • monomial d (1:E) by rw [← map_smul, smul_eq_mul,mul_one],
    map_smul,ht,coeff_smul,coeff_C_mul,coeff_smul,coeff_monomial]
  by_cases hd : d = b
  · subst d
    simp [mul_comm]
  simp [hd]

theorem scaled_forms [Nonempty J] (a : J → E) (b : J →₀ ℕ) (P Q : MvPolynomial J E)
    (h : ∀ i, coefficient a P i = Q * X i) :
    coeff b Q = (∏ i, a i ^ (b i+1)) * coeff b P := by
  obtain ⟨i⟩ := ‹Nonempty J›
  have he := h i
  rw [volume,Matrix.det_diagonal] at he
  rw [←isRegular_X.right he,coeff_C_mul,scaled]
  simp only [pow_succ',prod_mul_distrib,mul_assoc]

end BUFM.PoleProof
end


end


-- PencilDworkMonomials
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

def expVec (x : J → ℕ) : J →₀ ℕ := Finsupp.equivFunOnFinite.symm x
@[simp] theorem expVec_apply (x : J → ℕ) (j : J) : expVec x j = x j := rfl

def purePower (R : Type*) [CommRing R] (x : J → ℕ) : MvPolynomial J R :=
  monomial (expVec x) 1

def others (i : J) : J →₀ ℕ := expVec (fun j ↦ if j = i then 0 else 1)

def binomial (m : ℕ) (t : R) (i : J) : MvPolynomial J R :=
  monomial (Finsupp.single i (m-1)) 1 - t • monomial (others i) 1

def relations (J : Type u) [Fintype J] (m : ℕ) (t : R) : Ideal (MvPolynomial J R) :=
  Ideal.span (Set.range (binomial m t))

theorem monomial_unit (b : J →₀ ℕ) (c : R) :
    monomial b c = c • purePower R b := by
  have hb : expVec (fun i ↦ b i) = b := by ext; rfl
  rw [purePower,hb,← map_smul,smul_eq_mul,mul_one]

theorem legal_index (b : J →₀ ℕ) (m : ℕ) (i : J) :
    ready m ⇑(b + Finsupp.single i (m-1)) i := by
  rw [ready,Finsupp.add_apply,Finsupp.single_eq_same]
  omega

theorem fire_index [NeZero m] (b : J →₀ ℕ) (i : J) :
    fire m i ⇑(b + Finsupp.single i (m-1)) = ⇑(b + others i) := by
  funext j
  unfold others
  by_cases h : j = i
  · subst j
    simp only [fire_here,Finsupp.add_apply,Finsupp.single_eq_same,expVec_apply,
      if_true,add_zero]
    have := NeZero.pos m
    omega
  rw [fire_else h]
  simp [h,Ne.symm h]

theorem binomial_mul [NeZero m] (b : J →₀ ℕ) (c : R) (i : J) :
    monomial b c * binomial m t i =
      c • (purePower R ⇑(b + Finsupp.single i (m-1)) -
        t • purePower R (fire m i ⇑(b + Finsupp.single i (m-1)))) := by
  rw [binomial,mul_sub,mul_smul_comm,monomial_mul,monomial_mul,mul_one,
    monomial_unit (b + Finsupp.single _ _),monomial_unit (b + others _),fire_index,
    smul_sub,smul_comm c t]

theorem firing_relation [NeZero m] (h : ready m x i) :
    purePower R x - t • purePower R (fire m i x) ∈ relations J m t := by
  let b := expVec x - Finsupp.single i (m-1)
  have he : b + Finsupp.single i (m-1) = expVec x :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (show m-1 ≤ x i by unfold ready at h; omega))
  have hp : monomial b 1 * binomial m t i ∈ relations J m t :=
    (relations J m t).mul_mem_left _ (Ideal.subset_span (Set.mem_range_self i))
  rw [binomial_mul,one_smul,he] at hp
  exact hp

def normal (m : ℕ) (t : R) : MvPolynomial J R →ₗ[R] MvPolynomial J R :=
  Finsupp.lift _ R _ (fun b : J →₀ ℕ ↦ resolve m t (purePower R) b)

theorem normal_monomial (b : J →₀ ℕ) (c : R) :
    normal m t (monomial b c) = c • resolve m t (purePower R) b := by
  change Finsupp.lift _ R _ _ (Finsupp.single b c) = _
  rw [Finsupp.lift_apply,Finsupp.sum_single_index (by simp)]


end Sand
end BUFM.PoleProof
end


end
