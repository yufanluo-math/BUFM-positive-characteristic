import CoreBatch10613
import CoreBatch10626
import RedQBertini
import RedTChange
import CoreBatch10649
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import BUFM.RootsUnchanged
import CoreBatch10571


-- RedQData
section




/-! # A geometric monic chart and the formula for its inverse -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function Module Polynomial
open scoped Polynomial nonZeroDivisors TensorProduct
namespace Chart
variable {k A : Type u} {E : Type v} [Field k] [CommRing A] [Algebra k A] [Field E]
    {σ : Type u}

structure Data (k A σ : Type u) [Field k] [CommRing A] [Algebra k A] where
  x : MvPolynomial σ k →ₐ[k] A
  y : A
  f : (MvPolynomial σ k)[X]
  δ : MvPolynomial σ k
  monic : f.Monic
  degree : 0 < f.natDegree
  nonzero : δ ≠ 0
  eqn : f.eval₂ x.toRingHom y = 0
  inj : Injective (AdjoinRoot.lift x.toRingHom y eqn)
  denom : ∀ a : A, ∃ p : (MvPolynomial σ k)[X], p.eval₂ x.toRingHom y = x δ * a

namespace Data
variable (w : Data k A σ)

def generic : AdjoinRoot w.f →ₐ[k] A where
  toRingHom := AdjoinRoot.lift w.x.toRingHom w.y w.eqn
  commutes' r := (AdjoinRoot.lift_of w.eqn).trans (w.x.commutes r)

theorem regular [IsDomain (A ⊗[k] AlgebraicClosure k)] : Lines.Regular w.f := by
  haveI : IsDomain (AlgebraicClosure k ⊗[k] A) := Geom.flip
  haveI := Geom.sub (AlgebraicClosure k) w.generic w.inj
  exact Geom.flip

theorem lift (s : MvPolynomial σ k →+* E) {z : E}
    (h : w.f.eval₂ s z = 0) (d : s w.δ ≠ 0) :
    ∃ p : A →+* E, p.comp w.x.toRingHom = s ∧ p w.y = z := by
  let j := AdjoinRoot.lift w.x.toRingHom w.y w.eqn
  let t := AdjoinRoot.lift s z h
  let r := AdjoinRoot.of w.f w.δ
  have e : j r = w.x w.δ := AdjoinRoot.lift_of w.eqn
  have g (a : A) : ∃ b, j b = j r * a := by
    obtain ⟨q,hq⟩ := w.denom a
    exact ⟨AdjoinRoot.mk w.f q,(AdjoinRoot.lift_mk w.eqn _).trans (e.symm ▸ hq)⟩
  have ne : t r ≠ 0 := (AdjoinRoot.lift_of h).symm ▸ d
  obtain ⟨p,hp⟩ := extend j w.inj r g t ne
  refine ⟨p,?_,?_⟩
  · rw [← AdjoinRoot.lift_comp_of w.eqn,← RingHom.comp_assoc]
    exact (congrArg (fun u : AdjoinRoot w.f →+* E ↦ u.comp (AdjoinRoot.of w.f)) hp).trans
      (AdjoinRoot.lift_comp_of h)
  · rw [← AdjoinRoot.lift_root w.eqn]
    exact (DFunLike.congr_fun hp _).trans (AdjoinRoot.lift_root h)

noncomputable def numerator (a : A) : (MvPolynomial σ k)[X] := (w.denom a).choose

theorem formula (p : A →+* E) (d : p (w.x w.δ) ≠ 0) (a : A) :
    p a = (w.numerator a).eval₂ (p.comp w.x.toRingHom) (p w.y) / p (w.x w.δ) := by
  rw [← hom_eval₂,numerator,(w.denom a).choose_spec,map_mul,mul_div_cancel_left₀ _ d]

end Data
end Chart

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedQPull
section


/-! # Pulling a plane line back to the original affine variety -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function Module Polynomial
open scoped Polynomial nonZeroDivisors TensorProduct
namespace Chart
variable {k A : Type u} {E : Type v} [Field k] [CommRing A] [Algebra k A] [Field E]
    {σ : Type u}

open Lines
namespace Data
variable (w : Data k A σ)

def locus (z : σ ⊕ σ → k) (s : k →+* E) (t : E) : MvPolynomial σ k →+* E :=
  (eval₂RingHom s t).comp (along z)

theorem locus_scalar (z : σ ⊕ σ → k) (s : k →+* E) (t : E) (r : k) :
    locus z s t (MvPolynomial.C r) = s r := by
  simp [locus,along,line]

theorem locus_var (z : σ ⊕ σ → k) (s : k →+* E) (t : E) (i : σ) :
    locus z s t (MvPolynomial.X i) = s (z (Sum.inr i)) + s (z (Sum.inl i)) * t := by
  simp [locus,along,line,sl,st]

theorem pull (z : σ ⊕ σ → k) (s : k →+* E) {t y : E}
    (h : (w.f.map (along z)).eval₂ (eval₂RingHom s t) y = 0)
    (d : (along z w.δ).eval₂ s t ≠ 0) :
    ∃ p : A →+* E, p.comp (algebraMap k A) = s ∧ p.comp w.x.toRingHom = locus z s t ∧
      p w.y = y := by
  rw [eval₂_map] at h
  obtain ⟨p,hp,e⟩ := w.lift (locus z s t) h d
  refine ⟨p,RingHom.ext fun r ↦ ?_,hp,e⟩
  rw [RingHom.comp_apply,← w.x.commutes]
  exact (DFunLike.congr_fun hp _).trans (locus_scalar _ _ _ _)

theorem pull_value (z : σ ⊕ σ → k) (s : k →+* E) {t y : E}
    (h : (w.f.map (along z)).eval₂ (eval₂RingHom s t) y = 0)
    (d : (along z w.δ).eval₂ s t ≠ 0) :
    ∃ p : A →+* E, p.comp (algebraMap k A) = s ∧
      ∀ a : A, p a = ((w.numerator a).map (along z)).eval₂ (eval₂RingHom s t) y /
        (along z w.δ).eval₂ s t := by
  obtain ⟨p,hp,e,rfl⟩ := w.pull z s h d
  have hd : p (w.x w.δ) = (along z w.δ).eval₂ s t := DFunLike.congr_fun e _
  refine ⟨p,hp,fun a ↦ ?_⟩
  rw [w.formula p (hd.symm ▸ d),e,hd,eval₂_map]
  rfl

end Data
end Chart

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedTRegular
section



/-! # Local points meeting the regular part of the finite chart -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function Module Polynomial Filter Topology
open scoped Polynomial nonZeroDivisors TensorProduct
namespace Chart
variable {k A σ F : Type u} [Field k] [CommRing A] [Algebra k A]
    [NontriviallyNormedField F] [CompleteSpace F] [Algebra k F]
    {ι : Type v}

namespace Data
variable (w : Data k A σ)

def guard : A := w.x w.δ * w.f.derivative.eval₂ w.x.toRingHom w.y

theorem guard_ne [CharZero k] [IsDomain A] : w.guard ≠ 0 := by
  have hd : w.f.derivative ≠ 0 := fun e ↦
    w.degree.ne' (natDegree_eq_zero_of_derivative_eq_zero e)
  have hδ : AdjoinRoot.of w.f w.δ ≠ 0 :=
    (map_ne_zero_iff _ (AdjoinRoot.of.injective_of_degree_ne_zero
      (natDegree_pos_iff_degree_pos.mp w.degree).ne')).mpr w.nonzero
  have hf : AdjoinRoot.mk w.f w.f.derivative ≠ 0 :=
    AdjoinRoot.mk_ne_zero_of_degree_lt w.monic hd (degree_derivative_lt w.monic.ne_zero)
  unfold guard
  apply mul_ne_zero
  · change w.x.toRingHom w.δ ≠ 0
    rw [← AdjoinRoot.lift_of w.eqn]
    exact (map_ne_zero_iff _ w.inj).mpr hδ
  · rw [← AdjoinRoot.lift_mk w.eqn]
    exact (map_ne_zero_iff _ w.inj).mpr hf

theorem meet [CharZero k] [Algebra.Smooth k A] [IsDomain (A ⊗[k] AlgebraicClosure k)]
    (x : ι → A) (P : A →ₐ[k] F) {U : Set (ι → F)} (h : U ∈ 𝓝 (P ∘ x)) :
    ∃ Q : A →ₐ[k] F, Q ∘ x ∈ U ∧ Q (w.x w.δ) ≠ 0 ∧
      w.f.derivative.eval₂ (Q.toRingHom.comp w.x.toRingHom) (Q w.y) ≠ 0 := by
  haveI : IsDomain A := Injective.isDomain
    (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] AlgebraicClosure k)
    (Algebra.TensorProduct.includeLeft_injective (algebraMap k (AlgebraicClosure k)).injective)
  obtain ⟨Q,hQ,d⟩ := move x P h w.guard_ne
  unfold guard at d
  rw [map_mul] at d
  refine ⟨Q,hQ,left_ne_zero_of_mul d,?_⟩
  change w.f.derivative.eval₂ (Q.toRingHom.comp w.x.toRingHom) (Q.toRingHom w.y) ≠ 0
  rw [← hom_eval₂]
  exact right_ne_zero_of_mul d

end Data
end Chart

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedTFamily
section



/-! # The simple-root neighbourhood preserves all rational output coordinates -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function Module Polynomial Filter Topology
open scoped Polynomial nonZeroDivisors TensorProduct
namespace Chart
variable {k A σ F : Type u} [Field k] [CommRing A] [Algebra k A]
    [NontriviallyNormedField F] [CompleteSpace F] [Algebra k F]
    {ι : Type v}

variable {P : Type w} [TopologicalSpace P] {R : Type z} [CommRing R]

theorem neighbourhood (f : R[X]) (d : R) (p : ι → R[X]) (U : Set (ι → F))
    {s : P → (R →+* F)} (hs : ∀ r, Continuous fun a ↦ s a r) {a : P} {b : F}
    (h : U ∈ 𝓝 (fun i ↦ (p i).eval₂ (s a) b / s a d)) (hd : s a d ≠ 0)
    (hg : f.derivative.eval₂ (s a) b ≠ 0) :
    ∀ᶠ z : P × F in 𝓝 (a,b), f.derivative.eval₂ (s z.1) z.2 ≠ 0 ∧ s z.1 d ≠ 0 ∧
      (fun i ↦ (p i).eval₂ (s z.1) z.2 / s z.1 d) ∈ U := by
  have c (r : R) : Continuous (fun z : P × F ↦ s z.1 r) := (hs r).comp continuous_fst
  have e (g : R[X]) : Continuous (fun z : P × F ↦ g.eval₂ (s z.1) z.2) :=
    Newton.eval_cont g (s:=fun z : P × F ↦ s z.1) c continuous_snd
  have y : ContinuousAt (fun z : P × F ↦ fun i ↦ (p i).eval₂ (s z.1) z.2 / s z.1 d) (a,b) :=
    continuousAt_pi.mpr fun i ↦ (e (p i)).continuousAt.div (c d).continuousAt hd
  exact ((e f.derivative).continuousAt.eventually_ne hg).and
    ((c d).continuousAt.eventually_ne hd |>.and (y.preimage_mem_nhds h))

theorem perturb (f : R[X]) (d : R) (p : ι → R[X]) (U : Set (ι → F))
    {s : P → (R →+* F)} (hs : ∀ r, Continuous fun a ↦ s a r) {a : P} {b : F}
    (h : U ∈ 𝓝 (fun i ↦ (p i).eval₂ (s a) b / s a d)) (hd : s a d ≠ 0)
    (hg : f.derivative.eval₂ (s a) b ≠ 0) (hz : f.eval₂ (s a) b = 0) :
    ∀ᶠ z in 𝓝 a, ∃ y : F, f.eval₂ (s z) y = 0 ∧ f.derivative.eval₂ (s z) y ≠ 0 ∧
      s z d ≠ 0 ∧ (fun i ↦ (p i).eval₂ (s z) y / s z d) ∈ U :=
  Newton.simple f hs hz hg (U:=fun z ↦ f.derivative.eval₂ (s z.1) z.2 ≠ 0 ∧ s z.1 d ≠ 0 ∧
    (fun i ↦ (p i).eval₂ (s z.1) z.2 / s z.1 d) ∈ U) (neighbourhood f d p U hs h hd hg)

end Chart

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedTNear
section


/-! # Local conditions for lines with a moving intercept -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function Module Polynomial Filter Topology
open scoped Polynomial nonZeroDivisors TensorProduct
namespace Chart
variable {k A σ F : Type u} [Field k] [CommRing A] [Algebra k A]
    [NontriviallyNormedField F] [CompleteSpace F] [Algebra k F]
    {ι : Type v}

open Lines Plane
namespace Data
variable (w : Data k A σ)

def intercept (z : σ ⊕ σ → F) : MvPolynomial σ k →+* F :=
  MvPolynomial.eval₂Hom (algebraMap k F) (fun i ↦ z (Sum.inr i))

theorem intercept_cont (r : MvPolynomial σ k) :
    Continuous (fun z : σ ⊕ σ → F ↦ intercept z r) := by
  induction r using MvPolynomial.induction_on with
  | C c => simp only [intercept,MvPolynomial.eval₂Hom_C]; exact continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i h =>
    simp only [map_mul,intercept,MvPolynomial.eval₂Hom_X']
    exact h.mul (continuous_apply _)

def centre (P : A →ₐ[k] F) : σ ⊕ σ → F :=
  Sum.elim (fun _ ↦ 0) (fun i ↦ P (w.x (MvPolynomial.X i)))

theorem intercept_centre (P : A →ₐ[k] F) :
    intercept (w.centre P) = P.toRingHom.comp w.x.toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro c
    rw [intercept,MvPolynomial.eval₂Hom_C]
    change _ = P (w.x (algebraMap k _ c))
    rw [w.x.commutes,P.commutes]
  · intro i
    rw [intercept,MvPolynomial.eval₂Hom_X']
    rfl

theorem intercept_base (z : σ ⊕ σ → k) :
    intercept (algebraMap k F ∘ z) = locus z (algebraMap k F) 0 := by
  apply MvPolynomial.ringHom_ext
  · intro c
    rw [intercept,MvPolynomial.eval₂Hom_C,locus_scalar]
  · intro i
    rw [intercept,MvPolynomial.eval₂Hom_X',locus_var,mul_zero,add_zero]
    rfl

def hits (x : ι → A) (U : Set (ι → F)) (z : σ ⊕ σ → F) : Prop :=
  ∃ y : F, w.f.eval₂ (intercept z) y = 0 ∧ w.f.derivative.eval₂ (intercept z) y ≠ 0 ∧
    intercept z w.δ ≠ 0 ∧
    (fun i ↦ (w.numerator (x i)).eval₂ (intercept z) y / intercept z w.δ) ∈ U

theorem near [CharZero k] [Algebra.Smooth k A] [IsDomain (A ⊗[k] AlgebraicClosure k)]
    (x : ι → A) (U : Set (ι → F)) (hU : IsOpen U) (P : A →ₐ[k] F) (hP : P ∘ x ∈ U) :
    ∃ z, ∀ᶠ a in 𝓝 z, w.hits x U a := by
  obtain ⟨Q,hQ,hd,hg⟩ := w.meet x P (hU.mem_nhds hP)
  refine ⟨w.centre Q,perturb w.f w.δ (fun i ↦ w.numerator (x i)) U
    (s:=intercept) (intercept_cont (k:=k) (F:=F)) (b:=Q w.y) ?_ ?_ ?_ ?_⟩
  · apply hU.mem_nhds
    convert hQ using 1
    ext i
    rw [intercept_centre,Function.comp_apply]
    exact (w.formula Q.toRingHom hd (x i)).symm
  · rw [intercept_centre]
    exact hd
  · rw [intercept_centre]
    exact hg
  · rw [intercept_centre]
    exact (hom_eval₂ w.f w.x.toRingHom Q.toRingHom w.y).symm.trans
      ((congrArg Q.toRingHom w.eqn).trans (map_zero _))

end Data
end Chart

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedTArc
section


/-! # A regular arc of the plane section meeting all original local inequalities -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function Module Polynomial Filter Topology
open scoped Polynomial nonZeroDivisors TensorProduct
variable {k A σ F : Type u} [Field k] [CommRing A] [Algebra k A]
    [NontriviallyNormedField F] [CompleteSpace F] [Algebra k F]
    {ι : Type v}

open Lines

namespace Plane

structure Arc (f : k[X][X]) (s : k →+* F) where
  W : Set (F × F)
  b : F
  near : W ∈ 𝓝 (0,b)
  root : atPt s 0 b f = 0
  simple : atPt s 0 b f.derivative ≠ 0

end Plane

open Plane
namespace Chart.Data
variable (w : Data k A σ)

def plane (z : σ ⊕ σ → k) := w.f.map (along z)

def allows (z : σ ⊕ σ → k) (x : ι → A) (U : Set (ι → F)) (r : F × F) : Prop :=
  let s := algebraMap k F
  (along z w.δ).eval₂ s r.1 ≠ 0 ∧
    (fun i ↦ atPt s r.1 r.2 ((w.numerator (x i)).map (along z)) /
      (along z w.δ).eval₂ s r.1) ∈ U

theorem arc (z : σ ⊕ σ → k) (x : ι → A) (U : Set (ι → F)) (hU : IsOpen U)
    (h : w.hits x U (algebraMap k F ∘ z)) :
    ∃ V : Arc (w.plane z) (algebraMap k F), ∀ r ∈ V.W, w.allows z x U r := by
  unfold hits at h
  rw [intercept_base] at h
  obtain ⟨b,hb,hg,hd,hx⟩ := h
  let s := algebraMap k F
  let p : ι → k[X][X] := fun i ↦ (w.numerator (x i)).map (along z)
  have e : atPt s 0 b (w.plane z) = 0 := by
    rw [atPt,plane,eval₂_map]
    exact hb
  have g : atPt s 0 b (w.plane z).derivative ≠ 0 := by
    rw [atPt,plane,derivative_map,eval₂_map]
    exact hg
  have c (r : k[X]) : Continuous fun t : F ↦ eval₂RingHom s t r :=
    Newton.eval_cont r (s:=fun _ : F ↦ s) (fun _ ↦ continuous_const) continuous_id
  have hp : U ∈ 𝓝 (fun i ↦ atPt s 0 b (p i) / (along z w.δ).eval₂ s 0) := by
    apply hU.mem_nhds
    simp only [atPt,p,eval₂_map]
    exact hx
  have a := neighbourhood (w.plane z) (along z w.δ) p U (s:=fun t ↦ eval₂RingHom s t)
    c (a:=0) (b:=b) hp hd g
  have near : {r | w.allows z x U r} ∈ 𝓝 (0,b) := a.mono fun _ h' ↦ h'.2
  exact ⟨⟨_,b,near,e,g⟩,fun _ h' ↦ h'⟩

end Chart.Data

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedTSelect
section



/-! # Simultaneous Bertini section with regular arcs at every prescribed place -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function Module Polynomial Filter Topology
open scoped Polynomial TensorProduct
open Plane Lines

variable {I k A σ ι : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A]
    [Fintype I] [Nonempty I] {F : I → Type u} [∀ i, NontriviallyNormedField (F i)]
    [∀ i, CompleteSpace (F i)] [∀ i, Algebra k (F i)]

namespace Chart.Data
variable (w : Data k A σ)

theorem select [Fintype σ] [Algebra.Smooth k A] [IsDomain (A ⊗[k] AlgebraicClosure k)]
    (h : Approximation.Independent (fun i ↦ algebraMap k (F i)))
    (d : ∀ i, DenseRange (algebraMap k (F i)))
    (x : ι → A) (U : ∀ i, Set (ι → F i)) (ho : ∀ i, IsOpen (U i))
    (p : ∀ i, ∃ P : A →ₐ[k] F i, P ∘ x ∈ U i) :
    ∃ z, Plane.Absolute (w.plane z) ∧ along z w.δ ≠ 0 ∧
      ∀ i, ∃ V : Arc (w.plane z) (algebraMap k (F i)), ∀ r ∈ V.W, w.allows z x (U i) r := by
  obtain ⟨a,ha,e⟩ := bertini_open w.monic w.degree w.regular w.nonzero
  have near (i : I) : ∃ z, ∀ᶠ u in 𝓝 z, w.hits x (U i) u := by
    obtain ⟨P,hP⟩ := p i
    exact w.near x _ (ho i) P hP
  obtain ⟨z,hz,v⟩ := h.avoid d (fun i ↦ w.hits x (U i)) near ha
  exact ⟨z,(e z hz).1,(e z hz).2,fun i ↦ w.arc z x (U i) (ho i) (v i)⟩

#print axioms select

end Chart.Data

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedTTransfer
section



/-! # Conjugates of an affine point from the conjugates of its plane coordinates -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function Module Polynomial Filter Topology
open scoped Polynomial TensorProduct
open Plane Lines

variable {I k A σ ι : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A]
    [Fintype I] [Nonempty I] {F : I → Type u} [∀ i, NontriviallyNormedField (F i)]
    [∀ i, CompleteSpace (F i)] [∀ i, Algebra k (F i)]

namespace Plane

def Solution (f : k[X][X]) (V : ∀ i, Arc f (algebraMap k (F i))) : Prop :=
  ∃ (N : IntermediateField k (AlgebraicClosure k)) (_ : FiniteDimensional k N)
    (_ : IsGalois k N) (t y : N), atPt (algebraMap k N) t y f = 0 ∧
      ∀ i, ∃ j : N →ₐ[k] F i, ∀ τ : N ≃ₐ[k] N, (j (τ t),j (τ y)) ∈ (V i).W

theorem conjugate {N L : Type u} [Field N] [Algebra k N] [Field L] [Algebra k L]
    (j : N →ₐ[k] L) (τ : N ≃ₐ[k] N) (t y : N) (f : k[X][X]) (d : k[X]) :
    j (τ (atPt (algebraMap k N) t y f / d.eval₂ (algebraMap k N) t)) =
      atPt (algebraMap k L) (j (τ t)) (j (τ y)) f / d.eval₂ (algebraMap k L) (j (τ t)) := by
  let b := j.comp τ.toAlgHom
  change b.toRingHom (_ / _) = _
  have e : b.toRingHom.comp (algebraMap k N) = algebraMap k L := RingHom.ext b.commutes
  rw [map_div₀,hom_at,hom_eval₂,e]
  rfl

theorem eval_embed {N L : Type u} [Field N] [Algebra k N] [Field L] [Algebra k L]
    (j : N →ₐ[k] L) (t : N) (d : k[X]) :
    j (d.eval₂ (algebraMap k N) t) = d.eval₂ (algebraMap k L) (j t) := by
  have e : j.toRingHom.comp (algebraMap k N) = algebraMap k L := RingHom.ext j.commutes
  exact (hom_eval₂ _ _ j.toRingHom _).trans (by rw [e]; rfl)

end Plane

namespace Chart.Data
variable (w : Data k A σ)

theorem transfer (z : σ ⊕ σ → k) (x : ι → A) (U : ∀ i, Set (ι → F i))
    (V : ∀ i, Arc (w.plane z) (algebraMap k (F i)))
    (h : ∀ i, ∀ r ∈ (V i).W, w.allows z x (U i) r)
    (c : Solution (w.plane z) V) :
    ∃ (N : IntermediateField k (AlgebraicClosure k)) (_ : FiniteDimensional k N)
      (_ : IsGalois k N) (P : A →ₐ[k] N),
      ∀ i, ∃ j : N →ₐ[k] F i, ∀ τ : N ≃ₐ[k] N, (fun r ↦ j (τ (P (x r)))) ∈ U i := by
  obtain ⟨N,fin,gal,t,y,e,d⟩ := c
  have ne : (along z w.δ).eval₂ (algebraMap k N) t ≠ 0 := by
    obtain ⟨i⟩ := ‹Nonempty I›
    obtain ⟨j,hj⟩ := d i
    have a : (along z w.δ).eval₂ (algebraMap k (F i)) (j t) ≠ 0 :=
      (h i _ (hj (AlgEquiv.refl : N ≃ₐ[k] N))).1
    rw [← eval_embed] at a
    exact fun eq ↦ a (by rw [eq,map_zero])
  obtain ⟨p,hp,g⟩ := w.pull_value z (algebraMap k N) (t:=t) (y:=y) e ne
  refine ⟨N,fin,gal,⟨p,DFunLike.congr_fun hp⟩,fun i ↦ ?_⟩
  obtain ⟨j,hj⟩ := d i
  refine ⟨j,fun τ ↦ ?_⟩
  change (fun r ↦ j (τ (p (x r)))) ∈ U i
  have eq (r : ι) : j (τ (p (x r))) =
      atPt (algebraMap k (F i)) (j (τ t)) (j (τ y)) ((w.numerator (x r)).map (along z)) /
        (along z w.δ).eval₂ (algebraMap k (F i)) (j (τ t)) :=
    (congrArg (fun a ↦ j (τ a)) (g _)).trans (Plane.conjugate _ _ _ _ _ _)
  simp only [eq]
  exact (h i _ (hj τ)).2

end Chart.Data

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedPSimple
section


/-! # Lifting a root detected by a surjective quotient of the local ring -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function Module Polynomial IsLocalRing
open scoped Polynomial
variable {R T K F : Type u} [CommRing R] [CommRing T] [Field K] [Field F]

namespace Constants
variable [IsLocalRing T] [IsAdicComplete (maximalIdeal T) T]

theorem simple (a : R →+* T) (q : T →+* F) (hq : Surjective q) {f : R[X]} (hm : f.Monic)
    {y : F} (h : f.eval₂ (q.comp a) y = 0) (d : (derivative f).eval₂ (q.comp a) y ≠ 0) :
    ∃ z : T, f.eval₂ a z = 0 ∧ q z = y := by
  have hk : RingHom.ker q = maximalIdeal T :=
    eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective q hq)
  obtain ⟨b,rfl⟩ := hq y
  have h0 : (f.map a).eval b ∈ maximalIdeal T := by
    rw [← hk,RingHom.mem_ker,eval_map,hom_eval₂,h]
  have hd : IsUnit ((Ideal.Quotient.mk (maximalIdeal T)) ((derivative (f.map a)).eval b)) := by
    change IsUnit (residue T _)
    apply isUnit_iff_ne_zero.mpr
    rw [Ne,residue_eq_zero_iff,← hk,RingHom.mem_ker,derivative_map,eval_map,hom_eval₂]
    exact d
  obtain ⟨z,hz,hz'⟩ := HenselianRing.is_henselian (I:=maximalIdeal T) _ (hm.map a) b h0 hd
  exact ⟨z,(eval_map a z).symm.trans hz,sub_eq_zero.mp (by
    rw [← map_sub,← RingHom.mem_ker,hk]; exact hz')⟩

theorem eval_comp (a : R →+* T) (q : T →+* F) (x : T) :
    q.comp (eval₂RingHom a x) = eval₂RingHom (q.comp a) (q x) :=
  RingHom.ext fun p ↦ hom_eval₂ p a q x

end Constants

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedSComparable
section


/-! # Divisibility over a local domain with principal maximal ideal -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open IsLocalRing
variable {O : Type u} [CommRing O]

def Comparable (O : Type u) [CommRing O] : Prop :=
  ∀ a b : O, a ∣ b ∨ b ∣ a

theorem comparable_principal [IsNoetherianRing O] [IsLocalRing O] [IsDomain O]
    (hm : (maximalIdeal O).IsPrincipal) : Comparable O := by
  intro a b
  by_cases ha : a=0
  · right; rw [ha]; exact dvd_zero _
  by_cases hb : b=0
  · left; rw [hb]; exact dvd_zero _
  obtain ⟨m,hm'⟩ := exists_maximalIdeal_pow_eq_of_principal O hm
    (Ideal.span ({a}:Set O)) (mt Ideal.span_singleton_eq_bot.mp ha)
  obtain ⟨n,hn'⟩ := exists_maximalIdeal_pow_eq_of_principal O hm
    (Ideal.span ({b}:Set O)) (mt Ideal.span_singleton_eq_bot.mp hb)
  rcases le_total m n with h|h
  · left
    rw [← Ideal.mem_span_singleton,hm']
    exact (Ideal.pow_le_pow_right h) (hn' ▸ Ideal.subset_span (Set.mem_singleton b))
  · right
    rw [← Ideal.mem_span_singleton,hn']
    exact (Ideal.pow_le_pow_right h) (hm' ▸ Ideal.subset_span (Set.mem_singleton a))

theorem Comparable.pick {ι : Type v} (h : Comparable O) (f : ι → O)
    (s : Finset ι) (hs : s.Nonempty) : ∃ i ∈ s, ∀ j ∈ s, f i ∣ f j := by
  induction s using Finset.induction_on with
  | empty => exact (not_nonempty_empty hs).elim
  | @insert a s ha ih =>
    by_cases ht : s.Nonempty
    · obtain ⟨b,hb,hh⟩ := ih ht
      rcases h (f a) (f b) with hab|hba
      · refine ⟨a,mem_insert_self _ _,fun j hj ↦ ?_⟩
        rcases mem_insert.mp hj with rfl|hj
        · exact dvd_refl _
        · exact hab.trans (hh _ hj)
      · refine ⟨b,mem_insert_of_mem hb,fun j hj ↦ ?_⟩
        rcases mem_insert.mp hj with rfl|hj
        · exact hba
        · exact hh _ hj
    · simp [Finset.not_nonempty_iff_eq_empty.mp ht]

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedSParameter
section


/-! # Normalizing a relation modulo a principal divisor -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open Module
variable {T M : Type u} [CommRing T] [IsLocalRing T] [AddCommGroup M] [Module T M]
    {ι : Type v} [Fintype ι] {b : ι → M} {O : Type u} [CommRing O] [IsDomain O]
    {π : T →+* O} {t : T}

structure Parameter (π : T →+* O) (t : T) : Prop where
  surj : Function.Surjective π
  ker : ∀ x, π x = 0 ↔ t ∣ x
  cmp : Comparable O

structure Depth (π : T →+* O) (t : T) (M : Type u) [AddCommGroup M] [Module T M] : Prop
    extends Parameter π t where
  regular : Function.Injective (fun z : M ↦ t • z)
  sat : ∀ a : T, π a ≠ 0 → ∀ z w : M, a • z = t • w → ∃ y : M, z = t • y

namespace Parameter
variable (h : Parameter π t)
include h

omit [IsLocalRing T] in
theorem zero : π t = 0 := (h.ker t).mpr (dvd_refl _)

omit [IsLocalRing T] in
theorem normalize (f : ι → T) {i : ι} (hi : π (f i) ≠ 0) :
    ∃ j, π (f j) ≠ 0 ∧ ∃ b c : ι → T,
      π (b j) = 1 ∧ ∀ k, f k = f j * b k + t*c k := by
  obtain ⟨j,_,hj⟩ := h.cmp.pick (π ∘ f) univ ⟨i,mem_univ _⟩
  have hn : π (f j) ≠ 0 := by
    intro he
    have hji : π (f j) ∣ π (f i) := hj i (mem_univ _)
    rw [he] at hji
    exact hi (zero_dvd_iff.mp hji)
  choose u hu using fun k ↦ hj k (mem_univ _)
  choose b hb using fun k ↦ h.surj (u k)
  have hm (k) : π (f k) = π (f j) * π (b k) := by rw [hb]; exact hu _
  have he (k) : t ∣ f k - f j*b k :=
    (h.ker _).mp (by rw [map_sub,map_mul,← hm,sub_self])
  choose c hc using he
  refine ⟨j,hn,b,c,?_,fun k ↦ sub_eq_iff_eq_add'.mp (hc k)⟩
  exact mul_left_cancel₀ hn ((hm j).symm.trans (mul_one _).symm)

end Parameter

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedSDenom
section



/-! # Division by a scalar prime to the inverted parameter -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

variable {R S : Type u} [CommRing R] [IsDomain R] [CommRing S] [Algebra R S]
  {x : R} [IsLocalization.Away x S]

theorem away_inj (S : Type u) [CommRing S] [Algebra R S] [IsLocalization.Away x S]
    (hx : x ≠ 0) : Function.Injective (algebraMap R S) :=
  IsLocalization.injective S (powers_le_nonZeroDivisors_of_noZeroDivisors hx)

omit [IsDomain R] in
theorem remove_denominator (x : R) [IsLocalization.Away x S] (a : S)
    (h : ∀ (n : ℕ) (r : R), a * algebraMap R S x ^ (n+1) = algebraMap R S r → x ∣ r) :
    ∃ r : R, algebraMap R S r = a := by
  obtain ⟨n,r,hr⟩ := IsLocalization.Away.surj x a
  induction n generalizing r with
  | zero => exact ⟨r,by simpa using hr.symm⟩
  | succ n ih =>
    obtain ⟨s,hs⟩ := h n r hr
    apply ih s
    apply (IsLocalization.Away.algebraMap_isUnit (S:=S) x).mul_left_cancel
    rw [mul_comm _ (a*_ ),mul_assoc,← pow_succ,hr,hs,map_mul]

theorem remove_scalar [hp : (Ideal.span ({x} : Set R)).IsPrime] (hx : x ≠ 0)
    {y : R} (hy : ¬x ∣ y) (a : S) (h : ∃ b : R, algebraMap R S b = algebraMap R S y * a) :
    ∃ r : R, algebraMap R S r = a := by
  obtain ⟨b,hb⟩ := h
  apply remove_denominator x
  intro n r hr
  have e : y*r = b*x^(n+1) := by
    apply away_inj S hx
    rw [map_mul,map_mul,← hr,hb,map_pow,mul_assoc]
  have hh : y*r ∈ Ideal.span ({x}:Set R) := by
    rw [e,Ideal.mem_span_singleton]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ n.succ_ne_zero) _
  exact Ideal.mem_span_singleton.mp ((hp.mem_or_mem hh).resolve_left
    (fun e ↦ hy (Ideal.mem_span_singleton.mp e)))

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedSScalar
section



/-! # A domain is relatively integrally closed away from a prime element -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

variable {R S : Type u} [CommRing R] [IsDomain R] [CommRing S] [Algebra R S]
  {x : R} [IsLocalization.Away x S]

theorem away_integral [hp : (Ideal.span ({x} : Set R)).IsPrime] (hx : x ≠ 0)
    {a : S} (ha : IsIntegral R a) : ∃ r : R, algebraMap R S r = a := by
  let B := integralClosure R S
  have hi : Function.Injective (algebraMap R B) := by
    intro r s h
    exact away_inj S hx (congrArg Subtype.val h)
  have hm : RingHom.ker (algebraMap R B) ≤ Ideal.span ({x}:Set R) := by
    rw [(RingHom.injective_iff_ker_eq_bot _).mp hi]
    exact bot_le
  obtain ⟨Q,_,_,hQ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
    (Ideal.span ({x}:Set R)) (⊥ : Ideal B) hm
  have hxQ : algebraMap R B x ∈ Q := by
    exact Ideal.mem_comap.mp (show x ∈ Q.comap (algebraMap R B) by
      rw [hQ]; exact Ideal.subset_span rfl)
  apply remove_denominator x
  intro n r hr
  have e : (⟨a,ha⟩:B) * algebraMap R B x ^ (n+1) = algebraMap R B r :=
    Subtype.ext hr
  rw [← Ideal.mem_span_singleton,← hQ,Ideal.mem_comap,← e,pow_succ,← mul_assoc]
  exact Q.mul_mem_left _ hxQ

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedEResidue
section





/-! # Extending a residue map to integral roots of unity -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Transvection
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

namespace Specialize
variable {K : Type u} [Field K] {R : Subring K} {E : Type w} [Field E]

abbrev Over (R : Subring K) := integralClosure R K

attribute [local instance] Ideal.Quotient.field

theorem extend (J : Ideal R) [J.IsMaximal] :
    ∃ f : Over R →+* AlgebraicClosure (R ⧸ J),
      ∀ x : R, f (algebraMap R (Over R) x) =
        algebraMap (R ⧸ J) _ (Ideal.Quotient.mk J x) := by
  let A := Over R
  have he : Function.Injective (algebraMap R A) :=
    fun _ _ h ↦ Subtype.ext (congrArg (fun v : A ↦ (v.val : K)) h)
  have h₀ : (⊥ : Ideal A).comap (algebraMap R A) ≤ J := by
    intro x hx
    have h : x = 0 := he ((show algebraMap R A x = 0 from hx).trans (map_zero _).symm)
    rw [h]
    exact Ideal.zero_mem _
  haveI : Algebra.IsIntegral R A := ⟨fun x ↦ integralClosure.isIntegral x⟩
  obtain ⟨P,_,hp,h⟩ := Ideal.exists_ideal_over_prime_of_isIntegral _ _ h₀
  letI : Algebra (R ⧸ J) (A ⧸ P) := Ideal.Quotient.algebraQuotientOfLEComap h.ge
  haveI : IsScalarTower R (R ⧸ J) (A ⧸ P) :=
    IsScalarTower.of_algebraMap_eq (R:=R) (S:=R ⧸ J) (A:=A ⧸ P) (fun _ ↦ rfl)
  haveI : Algebra.IsIntegral (R ⧸ J) (A ⧸ P) := Algebra.IsIntegral.tower_top R
  let j : (A ⧸ P) →ₐ[R ⧸ J] AlgebraicClosure (R ⧸ J) := IsAlgClosed.lift
  exact ⟨j.toRingHom.comp (Ideal.Quotient.mk P),fun x ↦ j.commutes (Ideal.Quotient.mk J x)⟩

variable {m : ℕ} [NeZero m] {z : K}

def integerRoot (R : Subring K) (hz : IsPrimitiveRoot z m) : Over R :=
  ⟨z,IsIntegral.of_pow (NeZero.pos m) (by rw [hz.pow_eq_one]; exact isIntegral_one)⟩

theorem primitive (f : Over R →+* E) (hm : (m:E) ≠ 0)
    (hz : IsPrimitiveRoot z m) : IsPrimitiveRoot (f (integerRoot R hz)) m := by
  apply Primes.reduce_primitive f hm
  refine ⟨Subtype.ext hz.pow_eq_one,fun j hj ↦ hz.dvd_of_pow_eq_one _ ?_⟩
  exact congrArg Subtype.val hj

end Specialize

end BUFM.PositiveBG.RealCohomology.Transvection
end

end


-- RedGValuationStep
section

/-! # Cancellation to bounded order by scalar tests -/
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


theorem slice_divides {t : R} {z : R ⊗[O] K} (h : firstMap O R K t ∣ z)
    (φ : K →ₗ[O] O) : t ∣ slice R φ z := by
  obtain ⟨u,rfl⟩ := h
  rw [mul_comm,slice_mul]
  exact dvd_mul_left _ _

theorem divides_slices [Module.Free O K] {t : R} {z : R ⊗[O] K}
    (h : ∀ φ : K →ₗ[O] O, t ∣ slice R φ z) : firstMap O R K t ∣ z := by
  let b := Module.Free.chooseBasis O K
  let e := TensorProduct.equivFinsuppOfBasisRight (M:=R) b
  have eq (i : Module.Free.ChooseBasisIndex O K) (u : R ⊗[O] K) :
      e u i = slice R (b.coord i) u := by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add a t ha ht => rw [map_add,Finsupp.add_apply,map_add,ha,ht]
    | tmul y c =>
      rw [slice_tmul]
      exact TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply b _ _ _
  conv_rhs => rw [← e.symm_apply_apply z]
  rw [show e.symm (e z) = (e z).sum (fun i r ↦ r ⊗ₜ[O] b i) from
    TensorProduct.equivFinsuppOfBasisRight_symm_apply b (e z), Finsupp.sum]
  apply Finset.dvd_sum
  intro i _
  rw [eq]
  obtain ⟨q,hq⟩ := h (b.coord i)
  refine ⟨q ⊗ₜ[O] b i, ?_⟩
  change _ = (t ⊗ₜ[O] (1 : K)) * _
  rw [hq,Algebra.TensorProduct.tmul_mul_tmul,one_mul]

theorem drop_order [Module.Free O K] (s : R →ₐ[O] D)
    [IsDomain (D ⊗[O] K)] {t : R} (hs : ∀ r, s r = 0 → t ∣ r)
    (hm : ∀ r, t^m * r = 0 → s r = 0)
    {x y : R ⊗[O] K} (h : (firstMap O R K t)^m * (x*y) = 0) :
    firstMap O R K t ∣ x ∨ firstMap O R K t ∣ y := by
  have hx : changeLeft K s (x*y) = 0 := by
    suffices firstMap O D K 0 ∣ changeLeft K s (x*y) by
      rwa [map_zero,zero_dvd_iff] at this
    apply divides_slices
    intro φ
    rw [slice_change,zero_dvd_iff]
    apply hm
    have hh := congrArg (slice R φ) h
    rw [← map_pow,mul_comm,slice_mul,map_zero,mul_comm] at hh
    exact hh
  rw [map_mul,mul_eq_zero] at hx
  have h' (z : R ⊗[O] K) (hz : changeLeft K s z = 0) : firstMap O R K t ∣ z := by
    apply divides_slices
    intro φ
    apply hs
    rw [← slice_change,hz,map_zero]
  exact hx.imp (h' x) (h' y)

end BUFM.TameGeometry.TensorCompletion.Direct
end

end


-- RedGBoundedProduct
section

/-! # A product cannot vanish below the sum of the orders -/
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

theorem bounded_mul {t : R}
    (h : ∀ {m : ℕ} {x y : R}, m < n → t ^ m * (x*y) = 0 → t ∣ x ∨ t ∣ y)
    {a b : ℕ} {x y : R} (ha : ¬t ^ a ∣ x) (hb : ¬t ^ b ∣ y)
    (hm : m + a + b ≤ n) : t ^ m * (x*y) ≠ 0 := by
  induction a generalizing b m x y with
  | zero => exact (ha (by rw [pow_zero];exact one_dvd _)).elim
  | succ a ih =>
    induction b generalizing m x y with
    | zero => exact (hb (by rw [pow_zero];exact one_dvd _)).elim
    | succ b ih' =>
      intro he
      rcases h (by omega : m < n) he with ⟨r,hr⟩ | ⟨r,hr⟩
      · have hr' : ¬ t ^ a ∣ r := by
          intro hd
          rw [hr,pow_succ'] at ha
          exact ha (mul_dvd_mul_left _ hd)
        apply ih (m:=m+1) hr' hb (by omega)
        rwa [hr,mul_assoc t r,← mul_assoc,←pow_succ] at he
      · have hr' : ¬ t ^ b ∣ r := by
          intro hd
          rw [hr,pow_succ'] at hb
          exact hb (mul_dvd_mul_left _ hd)
        apply ih' (m:=m+1) ha hr' (by omega)
        rw [hr,mul_left_comm x t,← mul_assoc,← pow_succ] at he
        exact he

end BUFM.TameGeometry.TensorCompletion.Direct
end

end
