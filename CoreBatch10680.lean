import CoreBatch10653
import CoreBatch10662
import RedERealFixed
import RedEBaseChange
import CoreBatch10613
import Mathlib.RingTheory.Artinian.Module
import Mathlib.LinearAlgebra.Dimension.Finite
import CoreBatch10670
import Mathlib.RingTheory.Filtration
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.ZMod.Basic
import CoreBatch10561
import CoreBatch10649
import CoreBatch00699
import Mathlib.Tactic.LinearCombination
import CoreBatch10571


-- RedPPlaneLift
section



/-! # From a simple plane point over a finite residue field to a point over a finite Galois local extension -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Approx
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 350000
set_option linter.unusedSectionVars false

open Function Module Polynomial IsLocalRing
open scoped Polynomial
variable {R T K F : Type u} [CommRing R] [CommRing T] [Field K] [Field F]

open BUFM.Geometry.EtaleConstruction Reduction.FiniteDVR

namespace Constants
variable [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [Algebra R K] [IsFractionRing R K] [Finite F] [Algebra (ResidueField R) F]

theorem plane (f : R[X][X]) (hm : f.Monic) (δ : R[X])
    (x y : F)
    (h : f.eval₂ (eval₂RingHom ((algebraMap (ResidueField R) F).comp (residue R)) x) y = 0)
    (d : (derivative f).eval₂
      (eval₂RingHom ((algebraMap (ResidueField R) F).comp (residue R)) x) y ≠ 0)
    (ne : δ.eval₂ ((algebraMap (ResidueField R) F).comp (residue R)) x ≠ 0) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : FiniteDimensional K L) (_ : IsGalois K L)
      (s t : L), finrank K L = finrank (ResidueField R) F ∧
      f.eval₂ (eval₂RingHom ((algebraMap K L).comp (algebraMap R K)) s) t = 0 ∧
      δ.eval₂ ((algebraMap K L).comp (algebraMap R K)) s ≠ 0 := by
  obtain ⟨T,m,l,c,a,q,hq,he,L,u,v,w,g,j,hj,hj',hd⟩ := unramified (K:=K) (R:=R) (F:=F)
  obtain ⟨r,rfl⟩ := hq x
  rw [← he,← eval_comp a q r] at h d
  rw [← he,← hom_eval₂ δ a q r] at ne
  obtain ⟨z,hz,_⟩ := simple (eval₂RingHom a r) q hq hm h d
  refine ⟨L,u,v,w,g,j r,j z,hd,?_,?_⟩
  · rw [← hj',← eval_comp a j r,← hom_eval₂ f (eval₂RingHom a r) j z,hz,map_zero]
  · rw [← hj',← hom_eval₂ δ a j r]
    exact fun eq ↦ ne ((congrArg q (hj (eq.trans (map_zero j).symm))).trans (map_zero q))

#print axioms plane

end Constants

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedEGenerator
section



/-! # The deck trace generates the residue field of the real order -/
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

variable {m : ℕ} [NeZero m] {z ω : K}

theorem generator (f : Over R →+* E) (hz : IsPrimitiveRoot z m)
    (hw : ω^m = 1) (x : R) (hx : x.val = ω+ω⁻¹) :
    ∃ d : ℕ, f (algebraMap R (Over R) x) =
      f (integerRoot R hz)^d + (f (integerRoot R hz)^d)⁻¹ := by
  obtain ⟨d,_,hd⟩ := hz.eq_pow_of_pow_eq_one hw
  let a := integerRoot R hz
  let b := integerRoot R hz.inv
  have e : a*b=1 := Subtype.ext (mul_inv_cancel₀ (hz.ne_zero (NeZero.ne m)))
  have hb : f b = (f a)⁻¹ := by
    have h := congrArg f e
    rw [map_mul,map_one] at h
    exact (inv_eq_of_mul_eq_one_right h).symm
  have h : algebraMap R (Over R) x = a^d+b^d := by
    apply Subtype.ext
    change x.val = z^d+(z⁻¹)^d
    rw [inv_pow,hd,hx]
  exact ⟨d, by rw [h,map_add,map_pow,map_pow,hb,inv_pow]⟩

variable [CharZero K] {p : ℕ} [Fact p.Prime] [CharP E p]
  {k : Type v} [Field k]

theorem real_generator (s : R →+* k) (hs : Function.Surjective s) (i : k →+* E)
    (f : Over R →+* E) (hf : ∀ x, f (algebraMap R (Over R) x) = i (s x))
    (h : R = Subring.closure {ω+ω⁻¹,(2*(m:K))⁻¹}) (hz : IsPrimitiveRoot z m)
    (hn : (m:E) ≠ 0) (hw : ω^m = 1) (r : ℕ)
    (hr : f (integerRoot R hz)^(p^r) + (f (integerRoot R hz)^(p^r))⁻¹ =
      f (integerRoot R hz) + (f (integerRoot R hz))⁻¹)
    (x : k) : x^(p^r) = x := by
  obtain ⟨x,rfl⟩ := hs x
  apply i.injective
  rw [map_pow]
  let σ := _root_.iterateFrobenius E p r
  refine by_generators h (f:=σ.comp (i.comp s)) (g:=i.comp s) ?_ ?_ x
  · intro y hy
    obtain ⟨d,hd⟩ := generator f hz hw y hy
    change σ (i (s y)) = i (s y)
    rw [← hf,hd,map_add,map_inv₀,map_pow]
    have e := (primitive f hn hz).ne_zero (NeZero.ne m)
    exact trace_power (pow_ne_zero _ e) e hr d
  · intro y hy
    rw [denominator _ y hy,denominator _ y hy]

end Specialize

end BUFM.PositiveBG.RealCohomology.Transvection
end

end


-- RedETraceSum
section



/-! # Specialization of deck power traces through the integral closure -/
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

open Matrix Slice
variable {m n a : ℕ} [NeZero m] {z ω : K}
  {k : Type v} [Field k] {W : Type z} [Fintype W] [DecidableEq W]

theorem trace_sum {B : GL W ℤ} {P : Matrix W W R} (s : R →+* k) (i : k →+* E)
    (f : Over R →+* E) (hf : ∀ x, f (algebraMap R (Over R) x) = i (s x))
    (hz : IsPrimitiveRoot z m)
    (ht : ∀ j : ℕ, ((cast K B)^j * R.subtype.mapMatrix P).trace =
      ∑ x : Fin n, (z^(a+x.val))^j) (j : ℕ) :
    i ((cast k B)^j * s.mapMatrix P).trace =
      ∑ x : Fin n, (f (integerRoot R hz)^(a+x.val))^j := by
  have h : algebraMap R (Over R) ((cast R B)^j * P).trace =
      ∑ x : Fin n, (integerRoot R hz ^ (a+x.val))^j := by
    apply Subtype.ext
    change R.subtype ((cast R B)^j * P).trace =
      ((Over R).val.toRingHom (∑ x : Fin n, (integerRoot R hz ^ (a+x.val))^j))
    rw [map_deck,map_sum,ht]
    exact sum_congr rfl (fun x _ ↦ by rw [map_pow,map_pow]; rfl)
  rw [← map_deck,← hf,h,map_sum]
  exact sum_congr rfl (fun x _ ↦ by rw [map_pow,map_pow])

end Specialize

end BUFM.PositiveBG.RealCohomology.Transvection
end

end


-- RedSRadical
section




/-! # Nilpotence and the trace radical in characteristic zero -/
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
variable {F A : Type u} [Field F] [CommRing A] [Algebra F A] [Module.Finite F A]

theorem idempotent_of_non_nil [IsArtinianRing A] {x : A} (h : ¬ IsNilpotent x) :
    ∃ a : A, x*a ≠ 0 ∧ (x*a) * (x*a) = x*a := by
  obtain ⟨n,hn⟩ := IsArtinian.range_smul_pow_stabilizes A x
  have hh : x^n ∈ LinearMap.range (x ^ (n+(n+1)) • LinearMap.id : A →ₗ[A] A) := by
    rw [← hn _ (Nat.le_add_right _ _)]
    exact ⟨1,mul_one _⟩
  obtain ⟨y,hy⟩ := hh
  change x^(n+(n+1))*y = x^n at hy
  rw [pow_add,pow_succ] at hy
  let a := x^n*y
  have e : x^n * (x*a) = x^n := by
    dsimp only [a]
    exact (show x^n*(x*(x^n*y)) = x^n*(x^n*x)*y by ring).trans hy
  refine ⟨a,fun he ↦ h ⟨n,by rw [← e,he,mul_zero]⟩,?_⟩
  calc
    _ = x*(x^n*(x*a))*y := by dsimp only [a]; ring
    _ = _ := by rw [e]; dsimp only [a]; ring

theorem radical_nil [CharZero F] (x : A) (h : ∀ y : A, Algebra.trace F A (x*y) = 0) :
    IsNilpotent x := by
  by_contra hn
  haveI : IsArtinianRing A := IsArtinianRing.of_finite F A
  obtain ⟨a,ha,he⟩ := idempotent_of_non_nil hn
  let f := Algebra.lmul F A (x*a)
  have hi : IsIdempotentElem f := by
    unfold IsIdempotentElem f
    rw [← map_mul,he]
  obtain ⟨p,hp⟩ := (LinearMap.isProj_iff_isIdempotentElem f).mpr hi
  have ht := h a
  rw [Algebra.trace_apply] at ht
  have e := hp.trace.symm.trans ht
  have hr : 0 < finrank F p := by
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    refine ⟨⟨f 1,hp.map_mem 1⟩,fun h0 ↦ ha ?_⟩
    have e' : x*a*1 = (0:A) := congrArg Subtype.val h0
    rwa [mul_one] at e'
  exact (Nat.cast_ne_zero.mpr hr.ne') e

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedSGrNil
section



/-! # A graded algebra reduced on homogeneous elements has nonsingular trace in characteristic zero -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open Module Matrix
variable {F A : Type u} [Field F] [CommRing A] [Algebra F A]
  {ι : Type v} [Fintype ι] {b : Basis ι F A} {c : ι → A}

variable {G : Type w} [AddCommGroup G] {g : ι → G}

namespace Graded
variable (h : Graded b g)
include h

theorem radical_part {x : A} (hx : ∀ y : A, Algebra.trace F A (x*y) = 0)
    (s : G) : ∀ y : A, Algebra.trace F A (part b g s x*y) = 0 := by
  apply pairing_of_basis (b := b)
  intro j
  unfold part
  rw [Finset.sum_mul,map_sum]
  by_cases hs : s + g j = 0
  · have hy := hx (b j)
    rw [← b.sum_repr x,Finset.sum_mul,map_sum] at hy
    apply Eq.trans _ hy
    apply sum_congr rfl
    intro i _
    split
    · rfl
    · next hi =>
      rw [zero_mul,map_zero,smul_mul_assoc,map_smul,h.pair_zero,smul_zero]
      exact fun e ↦ hi (add_right_cancel (e.trans hs.symm))
  · apply sum_eq_zero
    intro i _
    split
    · next hi =>
      rw [smul_mul_assoc,map_smul,h.pair_zero (by rwa [hi]),smul_zero]
    · rw [zero_mul,map_zero]

theorem gram_ne_zero [CharZero F]
    (hn : ∀ s : G, ∀ x : A, Homog b g s x → IsNilpotent x → x=0) :
    (gram b).det ≠ 0 := by
  haveI : Module.Finite F A := Module.Finite.of_basis b
  apply gram_of_pairing
  intro x hx
  apply b.repr.injective
  ext i
  have he := hn (g i) _ (part_homog b g (g i) x) (radical_nil _ (h.radical_part hx (g i)))
  rw [map_zero,Finsupp.zero_apply]
  simpa only [part_repr,if_true,map_zero,Finsupp.zero_apply] using
    congrArg (fun y : A ↦ b.repr y i) he

end Graded

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedSRelation
section



/-! # Every relation among minimal generators is divisible by the parameter -/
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

namespace Depth
variable (h : Depth π t M)
include h

theorem in_divisor (hb : Minimal T b) (hs : Submodule.span T (Set.range b) = ⊤)
    (f : ι → T) (hf : ∑ i, f i • b i = 0) (i : ι) : π (f i) = 0 := by
  by_contra hi
  obtain ⟨j,hj,c,d,hc,he⟩ := h.toParameter.normalize f hi
  have e : f j • (∑ k, c k • b k) + t • (∑ k, d k • b k) = 0 := by
    rw [Finset.smul_sum,Finset.smul_sum,← Finset.sum_add_distrib]
    apply Eq.trans _ hf
    apply sum_congr rfl
    intro k _
    rw [← mul_smul,← mul_smul,← add_smul,← he]
  have e' : f j • (∑ k, c k • b k) = t • (-(∑ k, d k • b k)) := by
    rw [smul_neg]
    exact eq_neg_of_add_eq_zero_left e
  obtain ⟨y,hy⟩ := h.sat _ hj _ _ e'
  obtain ⟨u,hu⟩ := (Submodule.mem_span_range_iff_exists_fun T).mp
    (show y ∈ Submodule.span T (Set.range b) by rw [hs]; exact Submodule.mem_top)
  have hw : ∑ k, (c k - t * u k) • b k = 0 := by
    simp only [sub_smul,mul_smul,Finset.sum_sub_distrib,← Finset.smul_sum,hu,hy,sub_self]
  apply hb _ hw j
  apply (IsLocalRing.isUnit_or_isUnit_one_sub_self _).resolve_right
  intro hu'
  have hv := (hu'.map π).ne_zero
  rw [map_sub,map_one,map_sub,map_mul,h.toParameter.zero,hc,zero_mul,sub_zero,sub_self] at hv
  exact hv rfl

theorem divide (hb : Minimal T b) (hs : Submodule.span T (Set.range b) = ⊤)
    (f : ι → T) (hf : ∑ i, f i • b i = 0) :
    ∃ g : ι → T, (∀ i, f i = t * g i) ∧ ∑ i, g i • b i = 0 := by
  choose g hg using fun i ↦ (h.ker _).mp (h.in_divisor hb hs f hf i)
  refine ⟨g,hg,h.regular ?_⟩
  change t • (∑ i, g i • b i) = t • (0:M)
  rw [smul_zero,Finset.smul_sum]
  simpa only [hg,mul_smul] using hf

end Depth

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedSExtract
section



/-! # A basis extracted from any finite spanning set -/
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

namespace Depth
variable (h : Depth π t M)
include h

theorem independent [IsNoetherianRing T] (hb : Minimal T b)
    (hs : Submodule.span T (Set.range b) = ⊤) : LinearIndependent T b := by
  apply Fintype.linearIndependent_iff.mpr
  intro f hf i
  have ht : Ideal.span ({t}:Set T) ≠ ⊤ := by
    rw [Ne,Ideal.span_singleton_eq_top]
    exact fun hu ↦ (hu.map π).ne_zero h.toParameter.zero
  have e : f i ∈ ⨅ n : ℕ, (Ideal.span ({t}:Set T))^n := by
    apply Ideal.mem_iInf.mpr
    intro n
    rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    induction n generalizing f with
    | zero => rw [pow_zero]; exact one_dvd _
    | succ n ih =>
      obtain ⟨g,hg,he⟩ := h.divide hb hs f hf
      rw [pow_succ',hg]
      exact mul_dvd_mul_left t (ih g he)
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ ht] at e
  exact e

theorem extract [IsNoetherianRing T] (s : Finset M)
    (hs : Submodule.span T (s:Set M) = ⊤) :
    ∃ (I : Type u) (_ : Fintype I) (b : Basis I T M), ∀ i, b i ∈ s := by
  obtain ⟨r,hr,hsp,hm⟩ := minimal_subset T s hs
  have he : Submodule.span T (Set.range (fun i : r ↦ i.val)) = ⊤ := by
    rwa [show Set.range (fun i : r ↦ i.val) = (r:Set M) from
      Set.ext fun x ↦ ⟨by rintro ⟨i,rfl⟩; exact i.property,fun hx ↦ ⟨⟨x,hx⟩,rfl⟩⟩]
  let c := Basis.mk (h.independent hm he) (top_le_iff.mpr he)
  exact ⟨r,inferInstance,c,fun i ↦ by rw [show c i = i.val from Basis.mk_apply _ _ _]; exact hr i.property⟩

end Depth

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedSWeight
section





/-! # A diagonal weighting along a cyclic orbit -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

variable {F : Type u} [Field F] {G : Type w} [AddCommGroup G]

theorem weight_of_zero_order {s : G} (h : (addOrderOf s : F) = 0) :
    ∃ w : G → F, ∀ x, w (s+x) = w x + 1 := by
  let H := AddSubgroup.zmultiples s
  let π := QuotientAddGroup.mk' H
  have hh (x : G) : ∃ n : ℤ, n • s = x - (π x).out := by
    apply AddSubgroup.mem_zmultiples_iff.mp
    apply (QuotientAddGroup.eq_iff_sub_mem (N := H)).mp
    exact (Quotient.out_eq' (π x)).symm
  choose n hn using hh
  have e : π s = 0 := (QuotientAddGroup.eq_zero_iff s).mpr
    (AddSubgroup.mem_zmultiples s)
  refine ⟨fun x ↦ (n x : F),fun x ↦ ?_⟩
  have he : ((addOrderOf s : ℕ) : ℤ) ∣ (n (s+x) - n x - 1) := by
    apply addOrderOf_dvd_iff_zsmul_eq_zero.mpr
    rw [sub_zsmul,sub_zsmul,hn,hn,one_zsmul,map_add,e,zero_add]
    abel
  obtain ⟨m,hm⟩ := he
  have hm' := congrArg (fun z : ℤ ↦ (z : F)) hm
  simp only [Int.cast_sub,Int.cast_one,Int.cast_mul,Int.cast_natCast,h,zero_mul] at hm'
  exact sub_eq_iff_eq_add'.mp (sub_eq_zero.mp hm')

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedSOrbit
section



/-! # Weights force all degrees to have order invertible in the base field -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open Module Matrix
variable {F A : Type u} [Field F] [CommRing A] [Algebra F A]
  {ι : Type v} [Fintype ι] {b : Basis ι F A} {c : ι → A}

variable {G : Type w} [AddCommGroup G] {g : ι → G}

namespace Graded
variable (h : Graded b g)
include h

theorem commutator (i : ι) (w : G → F) (hw : ∀ x, w (g i+x) = w x + 1) :
    let D := Matrix.diagonal (fun j ↦ w (g j))
    let M := Algebra.leftMulMatrix b (b i)
    D*M - M*D = M := by
  dsimp
  ext k j
  rw [Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,
    Algebra.leftMulMatrix_eq_repr_mul]
  by_cases he : g k = g i + g j
  · rw [he,hw]
    ring
  · rw [h _ _ _ he,mul_zero,zero_mul,sub_self]

theorem nonzero_order (e : IsUnit (gram b).det) (i : ι) :
    (addOrderOf (g i) : F) ≠ 0 := by
  intro he
  obtain ⟨w,hw⟩ := weight_of_zero_order he
  obtain ⟨c,hc⟩ := dual_of_gram e
  let D := Matrix.diagonal (fun j ↦ w (g j))
  let M := Algebra.leftMulMatrix b (b i)
  let N := Algebra.leftMulMatrix b (c i)
  have hm : D*M-M*D=M := h.commutator i w hw
  have hn : N*M=M*N := by
    unfold M N
    rw [← map_mul,mul_comm, map_mul]
  have ht : (N*M).trace = 0 := by
    calc
      _ = ((D*M-M*D)*N).trace := by rw [hm,hn]
      _ = 0 := by
        rw [sub_mul,Matrix.trace_sub,Matrix.mul_assoc D M N,← hn,
          ← Matrix.mul_assoc,Matrix.trace_mul_cycle D N M,sub_self]
  have hs : Algebra.trace F A (c i * b i) = 0 := by
    rw [Algebra.trace_eq_matrix_trace b, map_mul]
    exact ht
  rw [hc,b.repr_self,Finsupp.single_eq_same] at hs
  exact one_ne_zero hs

end Graded

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedSDescent
section



/-! # A common tame denominator for all degrees -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

variable {d : ℕ} [NeZero d] {F : Type u} [Field F] {ι : Type v} [Fintype ι]

theorem index_of_orders (F : Type u) [Field F] (g : ι → ZMod d)
    (h : ∀ i, (addOrderOf (g i) : F) ≠ 0) :
    ∃ e q : ℕ, d = e*q ∧ (e : F) ≠ 0 ∧ ∀ i, q ∣ (g i).val := by
  let n := ∏ i, addOrderOf (g i)
  let e := Nat.gcd d n
  have hn : (n:F) ≠ 0 := by
    simp only [n,Nat.cast_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ ↦ h i)
  have he : (e : F) ≠ 0 := by
    obtain ⟨m,hm⟩ := Nat.gcd_dvd_right d n
    intro he
    apply hn
    change n = e*m at hm
    rw [hm,Nat.cast_mul,he,zero_mul]
  have hp : 0 < e := Nat.pos_of_ne_zero fun he' ↦ he (by rw [he',Nat.cast_zero])
  obtain ⟨q,hq⟩ := Nat.gcd_dvd_left d n
  change d = e*q at hq
  refine ⟨e,q,hq,he,?_⟩
  intro i
  have h₁ : addOrderOf (g i) ∣ d := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  have h₂ : addOrderOf (g i) ∣ n := Finset.dvd_prod_of_mem _ (mem_univ i)
  have h₃ : e • g i = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (Nat.dvd_gcd h₁ h₂)
  have h₄ : d ∣ e * (g i).val := by
    rw [← ZMod.natCast_zmod_eq_zero_iff_dvd,Nat.cast_mul,ZMod.natCast_zmod_val,← nsmul_eq_mul]
    exact h₃
  exact Nat.dvd_of_mul_dvd_mul_left hp (dvd_trans (dvd_of_eq hq.symm) h₄)

end BUFM.PositiveBG.Specialization.Surface
end

end


-- HZOrder
section


/-! # Bounding and detecting the de Rham filtration -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Periods.FiniteFiltration
universe u v w
open scoped BigOperators Classical
open Function
open Polynomial Finset
variable {R : Type u} [CommRing R] {p j r : ℕ}
variable {W : Type v} [CommRing W] {A : Type w} [CommRing A]
    {n : ℕ} {i : W →+* A} {u : A}

namespace Setup
variable (d : Setup p W A)


variable (κ : A →+* R) (hp : IsUnit (p:R))

include hp in
theorem u_order : κ (d.i d.q)^(p-1) ∣ κ d.u := by
  have hu := congrArg κ d.rel
  rw [map_pow,map_mul,map_natCast] at hu
  apply hp.dvd_mul_left.mp
  rw [← hu]
  exact pow_dvd_pow _ (Nat.sub_le p 1)

include hp in
theorem tail_order (j : ℕ) : κ (d.i d.q)^weight p j ∣ κ d.u^(j+1) := by
  rw [weight,pow_mul]
  exact dvd_trans (pow_dvd_pow_of_dvd (d.u_order κ hp) _) (pow_dvd_pow _ (Nat.le_succ _))

include hp in
theorem order {y : A} (h : y ∈ d.L j) : κ (d.i d.q)^weight p j ∣ κ y := by
  obtain ⟨g,a,rfl⟩ := h
  rw [map_add,map_mul,map_pow,total,map_sum]
  refine dvd_add (Finset.dvd_sum ?_) (dvd_mul_of_dvd_left (d.tail_order κ hp _) _)
  intro t ht
  rw [map_mul,v,map_mul,map_pow,map_pow]
  apply dvd_mul_of_dvd_right
  have h₁ : (p-1)*(j-t)+(p-1)*t = weight p j := by
    rw [← Nat.mul_add,Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp ht))]; rfl
  rw [← h₁,pow_add,pow_mul _ (p-1) t]
  exact mul_dvd_mul_left _ (pow_dvd_pow_of_dvd (d.u_order κ hp) _)


theorem clear {y : A} (h : y ∈ d.T j) :
    ∃ (w : W) (b : A), (p:A)^j*y = d.i w + d.u^(j+1)*b := by
  obtain ⟨f,b,rfl⟩ := box_normal h
  refine ⟨∑ i ∈ range (j+1), f i * p^(j-i) * (d.q^p)^i, (p:A)^j*b,?_⟩
  rw [mul_add,mul_sum,map_sum,mul_left_comm _ (d.u^(j+1))]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  simp only [map_mul,map_pow,map_natCast,d.rel,mul_pow]
  rw [← mul_assoc _ ((p:A)^i),mul_assoc _ ((p:A)^(j-i)),← pow_add,
    Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hi))]
  ring

variable (href : ∀ (a : W) (n : ℕ), κ (d.i d.q)^n ∣ κ (d.i a) → d.q^n ∣ a)

include hp href in
theorem descend {y : A} (h : y ∈ d.T j)
    (hy : κ (d.i d.q)^weight p j ∣ κ y) : (p:A)^j * y ∈ d.L j := by
  obtain ⟨w,b,hw⟩ := d.clear h
  have hv : κ (d.i d.q)^weight p j ∣ κ (d.i w) := by
    rw [eq_sub_iff_add_eq.mpr hw.symm,map_sub,map_mul,map_mul,map_pow κ d.u]
    exact dvd_sub (dvd_mul_of_dvd_right hy _) (dvd_mul_of_dvd_left (d.tail_order κ hp _) _)

  obtain ⟨a,ha⟩ := href _ _ hv
  rw [hw,ha,map_mul,map_pow,mul_comm _ (d.i a)]
  refine (d.L j).add_mem ?_ (d.tail_mem _ _)
  simpa [v,weight] using d.piece_mem (Nat.zero_le j) a

include hp href in
theorem enter (hφ : ∀ a, d.φ a ∈ d.T j) {y : A}
    (hy : κ (d.i d.q)^weight p j ∣ κ y)
    (he : d.φ y = (p:A)^weight p j*y) :
    (p:A)^(j + weight p j)*y ∈ d.L j := by
  rw [pow_add,mul_assoc]
  exact d.descend κ hp href (he ▸ hφ y) (by rw [map_mul]; exact dvd_mul_of_dvd_right hy _)

end Setup


end BUFM.Periods.FiniteFiltration
end

end


-- HZCompare
section



/-! # The inhomogeneous equation and uniqueness after clearing denominators -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Periods.FiniteFiltration
universe u v w
open scoped BigOperators Classical
open Function
open Polynomial Finset
variable {R : Type u} [CommRing R] {p j r : ℕ}
variable {W : Type v} [CommRing W] {A : Type w} [CommRing A]
    {n : ℕ} {i : W →+* A} {u : A}

namespace Setup
variable (d : Setup p W A)


open SeriesRing
variable [IsDomain A] [CharZero A] [Fact p.Prime]
variable {η : W →+* R} (D : Digits p d.q d.σ η)
  [Nontrivial R] [CharP R p]
variable (hφ : ∀ a, d.φ a ∈ d.T j) (sep : Separated p A)
variable {K : Type*} [CommRing K] (κ : A →+* K) (hp : IsUnit (p:K))

theorem scaled_eigen {y : A} (he : d.φ y = (p:A)^r*y) (m : ℕ) :
    d.φ ((p:A)^m*y) = (p:A)^r*((p:A)^m*y) := by
  rw [map_mul,map_pow,map_natCast,he,mul_left_comm]

include hφ D sep hp

theorem compare
    (href : ∀ (a : W) (n : ℕ), κ (d.i d.q)^n ∣ κ (d.i a) → d.q^n ∣ a)
    (hj : 0 < j) (hd : p ∣ j) {S : Type*} [CommRing S] (s : S →+* A)
    (hS : Tails p S) {x y : A}
    (hx : κ (d.i d.q)^weight p j ∣ κ x)
    (hy : κ (d.i d.q)^weight p j ∣ κ y)
    (he : d.φ x = (p:A)^weight p j*x)
    (hf : d.φ y = (p:A)^weight p j*y) (hn : x ≠ 0) :
    ∃ (m : ℕ) (a : S), (p:A)^m*y = s a*x := by

  have h0 : (p:A) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  obtain ⟨k,hk,hk',hnk,m,hm⟩ := d.primitive sep (d.enter κ hp href hφ hx he)
    (d.scaled_eigen he _) (mul_ne_zero (pow_ne_zero _ h0) hn)
  obtain ⟨a,ha⟩ := d.dependent D hφ sep hj hd s hS hk hk' hnk
    (d.enter κ hp href hφ hy hf) (d.scaled_eigen hf _)
  refine ⟨m,a,mul_left_cancel₀ (pow_ne_zero (j+weight p j) h0) ?_⟩
  rw [mul_left_comm,ha,mul_left_comm _ (s a) x,hm,mul_left_comm]

theorem solve_all (hj : 0 < j) (hd : p ∣ j) (hW : Tails p W) (hA : Tails p A)
    (a : A) {N : ℕ} {w : W}
    (hw : κ (d.i d.q)^weight p j ∣ κ ((p:A)^N*a - d.i w)) :
    ∃ (y : A), κ (d.i d.q)^weight p j ∣ κ y ∧
      d.φ y = (p:A)^weight p j * (y + (p:A)^(weight p j+N)*a) := by
  let b := (p:A)^N*a - d.i w
  have h : (p:A)^weight p j * d.i w + d.φ b ∈ d.T j :=
    add_mem (mul_mem (pow_mem (natCast_mem _ _) _) (coeff_mem w)) (hφ _)

  obtain ⟨y,hy,he⟩ := d.solve D hφ sep hj hd hW hA h
  refine ⟨y - (p:A)^weight p j*b,?_,?_⟩
  · rw [map_sub,map_mul]
    exact dvd_sub (d.order κ hp hy) (dvd_mul_of_dvd_right hw _)
  rw [map_sub,map_mul,map_pow,map_natCast,he,pow_add]
  unfold b
  ring

end Setup


end BUFM.Periods.FiniteFiltration
end

end


-- HZAway
section



/-! # Passing to the localization at the period -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Periods.FiniteFiltration
universe u v w
open scoped BigOperators Classical
open Function
open Polynomial Finset
variable {R : Type u} [CommRing R] {p j r : ℕ}
variable {W : Type v} [CommRing W] {A : Type w} [CommRing A]
    {n : ℕ} {i : W →+* A} {u : A}


open Setup

variable [Fact p.Prime]

/-- A compatible embedding of the integral periods, its localization, and
the positive lattice of the filtered field. -/
structure Context (p : ℕ) [Fact p.Prime] {A : Type*} {B : Type*} {E : Type*}
    [CommRing A] [CommRing B] [Field E] [Algebra ℚ_[p] B]
    (i : A →+* B) (ι : B →+* E) (O : Subring E) (κ : A →+* O)
    (F : A →+* A) (φ : B →ₐ[ℚ_[p]] B) (t : A) : Prop where
  inj : Function.Injective i
  val : ∀ x : A, ι (i x) = (κ x).val
  positive : ∀ a, ι (algebraMap ℚ_[p] B a) ∈ O
  intertwine : ∀ x, i (F x) = φ (i x)
  eigen : F t = p * t
  unit : IsUnit (i t)
  represent : ∀ x, ∃ n : ℕ, ∃ a, i a = i t ^ n * x

namespace Context
variable {B : Type*} {E : Type*} [CommRing B] [Nontrivial B] [Field E]
    [Algebra ℚ_[p] B] {i : A →+* B} {ι : B →+* E} {O : Subring E} {κ : A →+* O}
    {F : A →+* A} {φ : B →ₐ[ℚ_[p]] B} {t : A} (h : Context p i ι O κ F φ t)
include h

theorem scaled_period (n : ℕ) :
    φ (i t ^ n) = (p:B)^n * i t^n := by
  rw [map_pow,← h.intertwine,h.eigen,map_mul,map_natCast,mul_pow]

theorem lift (x : B) :
    ∃ j : ℕ, 0 < j ∧ p ∣ j ∧ ∃ a, i a = i t ^ weight p j * x := by
  obtain ⟨n,a,e⟩ := h.represent x
  let j := p*(n+1)
  have hp := (Fact.out : p.Prime).two_le
  have hj : n+1 ≤ j := Nat.le_mul_of_pos_left _ (by omega)
  have hm : n ≤ weight p j :=
    (Nat.le_succ n).trans (hj.trans (Nat.le_mul_of_pos_left _ (by omega)))
  refine ⟨j,by omega,dvd_mul_right _ _,t^(weight p j-n)*a,?_⟩
  rw [map_mul,map_pow,e,← mul_assoc,← pow_add,Nat.sub_add_cancel hm]

theorem order_iff (n : ℕ) (a : A) (x : B) (e : i a = i t ^ n * x) :
    κ t ^ n ∣ κ a ↔ ι x ∈ O := by
  have eq := congrArg ι e
  rw [map_mul,map_pow,h.val,h.val] at eq
  constructor
  · rintro ⟨z,hz⟩
    have hz' := congrArg O.subtype hz
    rw [map_mul,map_pow] at hz'
    have hu : IsUnit (κ t).val := h.val t ▸ h.unit.map ι
    have he : ι x = z.val := (hu.pow n).mul_right_inj.mp (eq.symm.trans hz')
    exact he.symm ▸ z.property
  intro hx
  refine ⟨⟨ι x,hx⟩,?_⟩
  apply (show Function.Injective O.subtype from Subtype.val_injective)
  rw [map_mul,map_pow]
  exact eq

end Context


end BUFM.Periods.FiniteFiltration
end

end


-- HZFixed
section


/-! # Invariants in filtration degree zero -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Periods.FiniteFiltration
universe u v w
open scoped BigOperators Classical
open Function
open Polynomial Finset
variable {R : Type u} [CommRing R] {p j r : ℕ}
variable {W : Type v} [CommRing W] {A : Type w} [CommRing A]
    {n : ℕ} {i : W →+* A} {u : A}


open Setup
variable [Fact p.Prime]
namespace Context
variable {B : Type*} {E : Type*} [CommRing B] [Nontrivial B] [Field E]
    [Algebra ℚ_[p] B] {i : A →+* B} {ι : B →+* E} {O : Subring E} {κ : A →+* O}
    {F : A →+* A} {φ : B →ₐ[ℚ_[p]] B} {t : A} (h : Context p i ι O κ F φ t)
include h


theorem fixed (s : ℤ_[p] →+* A)
    (hs : ∀ a, i (s a) = algebraMap ℚ_[p] B (algebraMap ℤ_[p] ℚ_[p] a))
    (H : ∀ {j : ℕ}, 0 < j → p ∣ j → ∀ y : A, κ t^weight p j ∣ κ y →
      F y = (p:A)^weight p j * y →
      ∃ (m : ℕ) (a : ℤ_[p]), (p:A)^m*y = s a*t^weight p j)
    (x : B) (hx : ι x ∈ O) (he : φ x = x) :
    ∃ a : ℚ_[p], algebraMap ℚ_[p] B a = x := by
  obtain ⟨j,hj,hd,y,hy⟩ := h.lift x
  have hy' : F y = (p:A)^weight p j*y := by
    apply h.inj
    rw [h.intertwine,map_mul i,map_pow i,map_natCast,hy,map_mul,h.scaled_period,he,mul_assoc]
  obtain ⟨m,a,ha⟩ := H hj hd y ((h.order_iff _ _ _ hy).mpr hx) hy'
  have hh := congrArg i ha
  rw [map_mul,map_mul,map_pow,map_natCast,hy,hs,map_pow,mul_left_comm,mul_comm _ (i t ^ _)] at hh
  have huh : (p:B)^m*x = algebraMap ℚ_[p] B (algebraMap ℤ_[p] ℚ_[p] a) :=
    (h.unit.pow _).mul_right_inj.mp hh

  have hn : (p:ℚ_[p])^m ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  refine ⟨((p:ℚ_[p])^m)⁻¹ * algebraMap ℤ_[p] ℚ_[p] a,?_⟩
  rw [map_mul,← huh,← mul_assoc,← map_natCast (algebraMap ℚ_[p] B),← map_pow,
    ← map_mul,inv_mul_cancel₀ hn,map_one,one_mul]

end Context


end BUFM.Periods.FiniteFiltration
end

end


-- HZSurj
section



/-! # An unrestricted right-hand side for the Frobenius difference -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.Periods.FiniteFiltration
universe u v w
open scoped BigOperators Classical
open Function
open Polynomial Finset
variable {R : Type u} [CommRing R] {p j r : ℕ}
variable {W : Type v} [CommRing W] {A : Type w} [CommRing A]
    {n : ℕ} {i : W →+* A} {u : A}


open Setup
variable [Fact p.Prime]
namespace Context
variable {B : Type*} {E : Type*} [CommRing B] [Nontrivial B] [Field E]
    [Algebra ℚ_[p] B] {i : A →+* B} {ι : B →+* E} {O : Subring E} {κ : A →+* O}
    {F : A →+* A} {φ : B →ₐ[ℚ_[p]] B} {t : A} (h : Context p i ι O κ F φ t)
include h


theorem rescale {m : ℕ} {v : B} (hv : ι ((p:B)^m * v) ∈ O) :
    ι v ∈ O := by
  have hn : (p:ℚ_[p])^m ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have he := mul_mem (h.positive (((p:ℚ_[p])^m)⁻¹)) hv
  rw [← map_mul,← mul_assoc,← map_natCast (algebraMap ℚ_[p] B),← map_pow,
    ← map_mul,inv_mul_cancel₀ hn,map_one,one_mul] at he
  exact he

theorem onto
    (H : ∀ {j : ℕ}, 0 < j → p ∣ j → ∀ a : A,
      ∃ (m : ℕ) (y : A), κ t^weight p j ∣ κ y ∧
        F y = (p:A)^weight p j * (y + (p:A)^m*a)) (x : B) :
    ∃ v, ι v ∈ O ∧ φ v - v = x := by
  obtain ⟨j,hj,hd,a,ha⟩ := h.lift x
  obtain ⟨m,y,hy,he⟩ := H hj hd a
  have hp : IsUnit (p:B) := by
    rw [← map_natCast (algebraMap ℚ_[p] B)]
    exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)).map _
  have hmt := (h.unit.pow (weight p j)).mul (hp.pow m)
  obtain ⟨v,hv⟩ : (i t ^ weight p j * (p:B)^m) ∣ i y := hmt.dvd

  refine ⟨v,h.rescale ((h.order_iff _ _ _ (hv.trans (mul_assoc _ _ _))).mp hy),?_⟩
  have hf := congrArg i he
  rw [h.intertwine,map_mul,map_pow,map_natCast,map_add,map_mul i,map_pow i,map_natCast,
    ha,hv,map_mul,map_mul,h.scaled_period,map_pow,map_natCast] at hf
  apply ((hp.pow (weight p j)).mul hmt).mul_right_inj.mp
  linear_combination hf

end Context


end BUFM.Periods.FiniteFiltration
end

end


-- RedGFiniteFieldApprox
section


/-! # Continuous dual coordinates for a finite residue coefficient algebra -/
set_option autoImplicit false
noncomputable section
namespace BUFM.TameGeometry.TensorCompletion.Direct
open Module IsLocalRing Geometry
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 325000


variable {k R : Type u} [Field k] [CommRing R] [IsLocalRing R] [Algebra k R]
    [IsNoetherianRing R] [Finite (ResidueField R)]

theorem field_approximation : Approximable k R := by
  intro n
  let I := maximalIdeal R ^ n
  let B := R ⧸ I
  haveI : Finite (R ⧸ maximalIdeal R) := ‹Finite (ResidueField R)›
  haveI : Finite B := Ideal.finite_quotient_pow (IsNoetherian.noetherian _) n
  haveI : Module.Finite k B := Module.Finite.of_finite
  let b := Module.Free.chooseBasis k B
  let q := Ideal.Quotient.mkₐ k I
  choose v hv using fun i ↦ Ideal.Quotient.mkₐ_surjective k I (b i)
  let f := fun i ↦ (b.coord i).comp q.toLinearMap
  have hf (i) : Adic (f i) := by
    intro m
    refine ⟨n,fun x hx ↦ ?_⟩
    change (b.coord i) (q x) ∈ _
    have h : q x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
    rw [h,map_zero]
    exact zero_mem _
  refine ⟨_,inferInstance,fun i ↦ ⟨f i,hf i⟩,v,fun x ↦ ?_⟩
  apply (Ideal.Quotient.eq (I:=I)).mp
  change q x = q (∑ i, f i x • v i)
  rw [map_sum]
  have hq (i) : q (v i) = b i := hv i
  simp only [map_smul,hq]
  exact (b.sum_repr (q x)).symm

end BUFM.TameGeometry.TensorCompletion.Direct
end

end
