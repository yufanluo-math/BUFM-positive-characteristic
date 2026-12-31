import CoreBatch10601
import RedSCover
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Set.Finite.Range
import CoreBatch10626
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination


-- RedSTermBound
section



/-! # Bounding and saturating individual graded components by their dth powers -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

variable {R V : Type u} [CommRing R] [CommRing V] [Nontrivial V] [Algebra R V]
  {d : ℕ} [NeZero d] {X : V} {a b : Root d X} {i j : ZMod d}

theorem term_integral_iff (i : ZMod d) (v : V) :
    IsIntegral R (term d X i v) ↔ IsIntegral R (v^d * X^i.val) := by
  rw [← IsIntegral.pow_iff (NeZero.pos d),term_pow,
    isIntegral_algebraMap_iff (root_inj d X)]

theorem Good.bound (ha : Good R a) (i : ZMod d) (hx : IsIntegral R X) :
    IsIntegral R (X * coord d X i a) := by
  have hi := (term_integral_iff (R:=R) (X:=X) i _).mp (ha i)
  apply IsIntegral.of_pow (NeZero.pos d)
  rw [mul_pow,mul_comm]
  have he := Nat.add_sub_of_le (ZMod.val_le i)
  rw [show coord d X i a ^ d * X ^ d =
    (coord d X i a ^ d * X ^ i.val) * X ^ (d-i.val) by
      rw [mul_assoc,← pow_add,he]]
  exact hi.mul (hx.pow (d-i.val))

theorem Good.unscale {x y : R} (h : Cover x V) (hy : ¬x∣y)
    (ha : Good R (y • a)) : Good R a := by
  intro i
  have hi := ha i
  rw [cut_apply,LinearMap.map_smul_of_tower,term_integral_iff,smul_pow,
    smul_mul_assoc] at hi
  rw [cut_apply,term_integral_iff]
  exact h.sat_pow hy d hi

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedSLatFinite
section


/-! # The integral homogeneous subalgebra is finite over the base root ring -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open Polynomial Module
variable {R : Type u} [CommRing R] [Nontrivial R] {d : ℕ} [NeZero d] {x : R}
variable {V : Type u} [CommRing V] [Nontrivial V] [Algebra R V]

variable {z : Lat d x V}

def embed_component (d : ℕ) [NeZero d] (x : R) (V : Type u) [CommRing V]
    [Nontrivial V] [Algebra R V] (i : ZMod d) :
    Lat d x V →ₗ[R] (integralClosure R V) := by
  let f := ((coord d (algebraMap R V x) i).restrictScalars R).comp
    ((lattice d x V).toSubmodule.subtype.restrictScalars R)
  let g : Lat d x V →ₗ[R] V := x • f
  exact g.codRestrict (integralClosure R V).toSubmodule (fun z ↦ by
    change IsIntegral R (x • coord d (algebraMap R V x) i z.val)
    rw [Algebra.smul_def]
    exact (lat_good z).bound i isIntegral_algebraMap)

theorem Cover.lat_finite [IsNoetherianRing R] (h : Cover x V) (d : ℕ) [NeZero d] :
    Module.Finite (Root d x) (Lat d x V) := by
  haveI := h.finite
  suffices hh : Module.Finite R (Lat d x V) from
    Module.Finite.of_restrictScalars_finite R _ _
  apply Module.Finite.of_injective (LinearMap.pi (embed_component d x V))
  intro a b he
  apply Subtype.ext
  apply (basis d (algebraMap R V x)).repr.injective
  ext i
  have e : x • coord d (algebraMap R V x) i a.val = x • coord d (algebraMap R V x) i b.val :=
    congrArg (fun z : integralClosure R V ↦ z.val) (congrFun he i)
  rw [Algebra.smul_def,Algebra.smul_def] at e
  exact h.unit.mul_left_cancel e

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedSSaturated
section



/-! # Saturation of the graded model modulo the radical parameter -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open Polynomial Module
variable {R : Type u} [CommRing R] [Nontrivial R] {d : ℕ} [NeZero d] {x : R}
variable {V : Type u} [CommRing V] [Nontrivial V] [Algebra R V]

variable {z : Lat d x V}

omit [Nontrivial R] [Nontrivial V] in
theorem Cover.rad_unit (h : Cover x V) (d : ℕ) [NeZero d] :
    IsUnit (rad d (algebraMap R V x)) := by
  rw [← isUnit_pow_iff (NeZero.ne d),rad_pow]
  exact h.unit.map _

theorem Cover.lat_inj (h : Cover x V) (d : ℕ) [NeZero d] :
    Function.Injective (fun z : Lat d x V ↦ rad d x • z) := by
  intro a b e
  have e' := congrArg (fun z : Lat d x V ↦ z.val) e
  dsimp only at e'
  rw [lat_smul,lat_smul,extend_rad] at e'
  exact Subtype.ext ((h.rad_unit d).mul_left_cancel e')

theorem Cover.lat_sat (h : Cover x V) (a : Root d x) (ha : reduce d x a ≠ 0)
    (z w : Lat d x V) (e : a • z = rad d x • w) :
    ∃ y : Lat d x V, z = rad d x • y := by
  let b := coord d x 0 a
  have hb : ¬ x ∣ b := by
    rw [reduce_apply,Ne,quotient_zero] at ha
    exact ha
  obtain ⟨c,hc⟩ := const_remainder a
  let u := w - c • z
  have ee : algebraMap R (Root d x) b • z = rad d x • u := by
    unfold u
    rw [smul_sub,← e,← mul_smul,← hc,sub_smul,sub_sub_cancel]
  obtain ⟨y,hy⟩ : rad d (algebraMap R V x) ∣ z.val := (h.rad_unit d).dvd
  have gy : Good R y := by
    apply Good.unscale h hb
    have h' := congrArg (fun z : Lat d x V ↦ z.val) ee
    dsimp only at h'
    rw [lat_smul,lat_smul,extend_rad,AlgHom.commutes,hy,mul_left_comm] at h'
    rw [Algebra.smul_def,(h.rad_unit d).mul_left_cancel h']
    exact lat_good u
  refine ⟨⟨y,gy⟩,Subtype.ext ?_⟩
  rw [lat_smul,extend_rad]
  exact hy

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedSPieces
section


/-! # Homogeneous generators of the graded integral model -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open Polynomial Module
variable {R : Type u} [CommRing R] [Nontrivial R] {d : ℕ} [NeZero d] {x : R}
variable {V : Type u} [CommRing V] [Nontrivial V] [Algebra R V]

variable {z : Lat d x V}

def piece (z : Lat d x V) (i : ZMod d) : Lat d x V :=
  ⟨_,(lat_good z).cut i⟩

theorem piece_pure (z : Lat d x V) (i : ZMod d) :
    Pure i (piece z i).val := pure_cut i z.val

theorem sum_piece (z : Lat d x V) : ∑ i, piece z i = z := by
  apply Subtype.ext
  change (lattice d x V).val (∑ i, piece z i) = z.val
  rw [map_sum]
  exact sum_cut z.val

theorem homogeneous_generators (d : ℕ) [NeZero d] (x : R) (V : Type u)
    [CommRing V] [Nontrivial V] [Algebra R V] [Module.Finite (Root d x) (Lat d x V)] :
    ∃ s : Finset (Lat d x V), Submodule.span (Root d x) (s:Set (Lat d x V)) = ⊤ ∧
      ∀ z ∈ s, ∃ i : ZMod d, Pure i z.val := by
  obtain ⟨t,ht⟩ := (Module.Finite.fg_top (R:=Root d x) (M:=Lat d x V))
  let s := (t ×ˢ (univ : Finset (ZMod d))).image (fun p ↦ piece p.1 p.2)
  refine ⟨s,?_,?_⟩
  · apply top_unique
    rw [← ht]
    apply Submodule.span_le.mpr
    intro z hz
    rw [← sum_piece z]
    apply Submodule.sum_mem
    intro i _
    exact Submodule.subset_span (mem_image.mpr
      ⟨(z,i),mem_product.mpr ⟨hz,mem_univ _⟩,rfl⟩)
  · intro z hz
    obtain ⟨⟨y,i⟩,_,rfl⟩ := mem_image.mp hz
    exact ⟨i,piece_pure y i⟩

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedSCut
section


/-! # Projection of an expansion in homogeneous basis elements -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open Polynomial Module
variable {R : Type u} [CommRing R] [Nontrivial R] {d : ℕ} [NeZero d] {x : R}
variable {V : Type u} [CommRing V] [Nontrivial V] [Algebra R V]

variable {z : Lat d x V}

variable {I : Type v} [Fintype I] {b : Basis I (Root d x) (Lat d x V)}
  {g : I → ZMod d}

theorem cut_product {i : ZMod d} {z : Ext d x V} (hz : Pure i z)
    (a : Root d x) (j : ZMod d) :
    cut d (algebraMap R V x) j (extend d x V a * z) =
      extend d x V (cut d x (j-i) a) * z := by
  conv_lhs => arg -1; lhs; arg -1; rw [← sum_cut a]
  rw [map_sum,Finset.sum_mul,map_sum,Finset.sum_eq_single (j-i)]
  · have he := ((pure_cut (j-i) a).extend (V:=V)).mul hz
    rw [sub_add_cancel] at he
    exact he.same
  · intro k _ hk
    exact (((pure_cut k a).extend (V:=V)).mul hz).other
      (fun e ↦ hk (eq_sub_iff_add_eq.mpr e))
  · simp

def Coordinated (b : Basis I (Root d x) (Lat d x V))
    (g : I → ZMod d) : Prop := ∀ i, Pure (g i) (b i).val

theorem piece_smul {i : ZMod d} (hz : Pure i z.val) (a : Root d x) (j : ZMod d) :
    piece (a • z) j = cut d x (j-i) a • z := by
  apply Subtype.ext
  change cut d (algebraMap R V x) j (a • z : Lat d x V).val = _
  rw [lat_smul,lat_smul,cut_product hz]

theorem piece_sum {J : Type w} (s : Finset J) (f : J → Lat d x V) (i : ZMod d) :
    piece (∑ j ∈ s, f j) i = ∑ j ∈ s, piece (f j) i := by
  apply Subtype.ext
  change cut d (algebraMap R V x) i ((lattice d x V).val (∑ j ∈ s, f j)) =
    (lattice d x V).val (∑ j ∈ s, piece (f j) i)
  rw [map_sum,map_sum,map_sum]
  rfl

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedSCoordinates
section


/-! # Homogeneity of the multiplication table -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open Polynomial Module
variable {R : Type u} [CommRing R] [Nontrivial R] {d : ℕ} [NeZero d] {x : R}
variable {V : Type u} [CommRing V] [Nontrivial V] [Algebra R V]

variable {z : Lat d x V}

variable {I : Type v} [Fintype I] {b : Basis I (Root d x) (Lat d x V)}
  {g : I → ZMod d}

namespace Coordinated
variable (h : Coordinated b g)
include h

theorem project (z : Lat d x V) (s : ZMod d) :
    piece z s = ∑ i, cut d x (s-g i) (b.repr z i) • b i := by
  conv_lhs => arg 1; rw [← b.sum_repr z]
  rw [piece_sum]
  exact sum_congr rfl fun i _ ↦ piece_smul (h i) _ _

theorem repr {s : ZMod d} (hz : Pure s z.val) (i : I) :
    Pure (s-g i) (b.repr z i) := by
  have he : piece z s = z := Subtype.ext hz.same
  have h₁ := h.project z s
  rw [he] at h₁
  apply pure_of_cut
  have hx := congrArg (fun v ↦ b.repr v i) h₁
  simp only [map_sum,Finsupp.finset_sum_apply,map_smul,Finsupp.smul_apply,
    Basis.repr_self,Finsupp.single_apply,smul_eq_mul,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',mem_univ,if_true] at hx
  exact hx.symm

theorem structure_constant (i j k : I) :
    Pure (g i + g j - g k) (b.repr (b i * b j) k) :=
  h.repr ((h i).mul (h j)) k

theorem unit_constant (i : I) : Pure (0 - g i) (b.repr 1 i) :=
  h.repr pure_one i

end Coordinated

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedSProjected
section



/-! # Projection of a monic equation onto the degree of its leading term -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open Polynomial Module
variable {R : Type u} [CommRing R] [Nontrivial R] {d : ℕ} [NeZero d] {x : R}
variable {V : Type u} [CommRing V] [Nontrivial V] [Algebra R V]

theorem project_equation {s : ZMod d} {z : Ext d x V} (hz : Pure s z)
    {n : ℕ} (c : ℕ → Root d x)
    (he : z^n + (∑ i ∈ Finset.range n, c i • z^i) = 0) :
    z^n + (∑ i ∈ Finset.range n, cut d x ((n-i) • s) (c i) • z^i) = 0 := by
  have hh := congrArg (cut d (algebraMap R V x) (n • s)) he
  rw [map_add,(hz.pow _).same,map_sum,map_zero] at hh
  apply Eq.trans _ hh
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [sub_nsmul s (mem_range.mp hi).le,Algebra.smul_def (R := Root d x),Algebra.smul_def (R := Root d x),
    ext_map,ext_map,cut_product (hz.pow i),sub_eq_add_neg]

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedSOpen
section


/-! # Inverting the parameter recovers the entire root extension over the puncture -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open Polynomial Module
variable {R : Type u} [CommRing R] [Nontrivial R] {d : ℕ} [NeZero d] {x : R}
variable {V : Type u} [CommRing V] [Nontrivial V] [Algebra R V]

variable {z : Lat d x V}

theorem Cover.clear_finite (h : Cover x V) {I : Type v} [Fintype I] (v : I → V) :
    ∃ n : ℕ, ∀ i, IsIntegral R (x^n • v i) := by
  choose m hm using fun i ↦ h.clear (v i)
  refine ⟨univ.sup m,fun i ↦ ?_⟩
  have hle := Finset.le_sup (f:=m) (mem_univ i)
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hle
  rw [ha,add_comm,pow_add,mul_smul]
  exact (hm i).smul _

theorem Cover.ext_clear (h : Cover x V) (a : Ext d x V) :
    ∃ n : ℕ, Good R (x^n • a) := by
  obtain ⟨n,hn⟩ := h.clear_finite (fun i ↦ coord d (algebraMap R V x) i a)
  refine ⟨n,fun i ↦ ?_⟩
  rw [cut_apply,LinearMap.map_smul_of_tower,term_integral_iff]
  exact ((hn i).pow d).mul (isIntegral_algebraMap.pow _)

theorem Cover.lat_localization (h : Cover x V) (d : ℕ) [NeZero d] :
    IsLocalization.Away
      (algebraMap (Root d x) (Lat d x V) (algebraMap R (Root d x) x))
      (Ext d x V) := by
  have e :
      algebraMap (Lat d x V) (Ext d x V)
        (algebraMap (Root d x) (Lat d x V) (algebraMap R (Root d x) x)) =
      algebraMap R (Ext d x V) x := by
    rw [← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply]
  apply IsLocalization.Away.mk
  · rw [e,IsScalarTower.algebraMap_apply R V (Ext d x V)]
    exact h.unit.map _
  · intro a
    obtain ⟨n,hn⟩ := h.ext_clear a
    refine ⟨n,⟨_,hn⟩,?_⟩
    rw [e,mul_comm,← map_pow,← Algebra.smul_def]
    rfl
  · intro a b hab
    exact ⟨0,congrArg _ (Subtype.ext hab : a = b)⟩

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedPDistinct
section



/-! # Selecting finitely many distinct auxiliary places -/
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

open Function
theorem distinct {ι : Type u} [Finite ι] {X : Type v} (P : ι → X → Prop)
    (h : ∀ i : ι, ∀ S : Set X, S.Finite → ∃ x, x ∉ S ∧ P i x) :
    ∃ f : ι → X, Injective f ∧ ∀ i, P i (f i) := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    obtain ⟨f,hf,hP⟩ := ih (fun i ↦ P (e i)) (fun i ↦ h (e i))
    exact ⟨f ∘ e.symm,hf.comp e.symm.injective,
      fun i ↦ by simpa only [e.apply_symm_apply] using hP (e.symm i)⟩
  | h_empty =>
    exact ⟨fun i ↦ i.elim,fun i ↦ i.elim,fun i ↦ i.elim⟩
  | h_option ih =>
    obtain ⟨f,hf,hP⟩ := ih (fun i ↦ P (some i)) (fun i ↦ h (some i))
    obtain ⟨x,hx,p⟩ := h none (Set.range f) (Set.finite_range _)
    refine ⟨fun o ↦ Option.elim o x f,?_,?_⟩
    · rintro (_|i) (_|j) e
      · rfl
      · exact (hx ⟨j,e.symm⟩).elim
      · exact (hx ⟨i,e⟩).elim
      · exact congrArg some (hf e)
    rintro (_|i)
    · exact p
    · exact hP i

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedPProlong
section



/-! # Counting generic lifts of residual automorphisms -/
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

open BUFM.Geometry.EtaleConstruction Reduction.FiniteDVR

namespace Constants
variable [IsLocalRing R] [Finite (ResidueField R)] [Finite F] [Algebra (ResidueField R) F]

theorem prolong_all {f : R[X]} (hm : f.Monic) (hs : (f.map (residue R)).Separable)
    (hd : f.natDegree = finrank (ResidueField R) F)
    [IsLocalRing (AdjoinRoot f)] [IsNoetherianRing (AdjoinRoot f)]
    [IsAdicComplete (maximalIdeal (AdjoinRoot f)) (AdjoinRoot f)]
    [Finite (ResidueField (AdjoinRoot f))]
    (q : AdjoinRoot f →+* F) (hq : Surjective q)
    (he : q.comp (AdjoinRoot.of f) = (algebraMap (ResidueField R) F).comp (residue R))
    (s : R →+* K) (j : AdjoinRoot f →+* AdjoinRoot (f.map s))
    (hj : j.comp (AdjoinRoot.of f) = (AdjoinRoot.of (f.map s)).comp s)
    (hi : Injective j) [Fact (Irreducible (f.map s))] :
    IsGalois K (AdjoinRoot (f.map s)) := by
  let g := f.map s
  let b := AdjoinRoot.powerBasis' (hm.map s)
  haveI : FiniteDimensional K (AdjoinRoot g) := b.finite
  have d : finrank K (AdjoinRoot g) = finrank (ResidueField R) F :=
    b.finrank.trans ((AdjoinRoot.powerBasis'_dim (hm.map s)).trans ((hm.natDegree_map s).trans hd))
  choose φ hp hφ using aut (AdjoinRoot.of f) (lift_reduction hm hs) q hq he
  choose e he' using fun σ ↦ prolong s j hj (φ σ) (hp σ)
  refine galois_of_lifts d e ?_
  intro σ τ h
  have hw : φ σ = φ τ := by
    apply ext_on_root _ _ ((hp σ).trans (hp τ).symm)
    apply hi
    rw [← he',← he',h]
  ext x
  obtain ⟨t,rfl⟩ := hq x
  rw [← hφ,← hφ,hw]

end Constants

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedPUnramified
section


/-! # Unramified extension of the required residue degree -/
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

open BUFM.Geometry.EtaleConstruction Reduction.FiniteDVR

namespace Constants
variable [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [Algebra R K] [IsFractionRing R K] [Finite F] [Algebra (ResidueField R) F]

theorem unramified :
    ∃ (T : Type u) (_ : CommRing T) (_ : IsLocalRing T) (_ : IsAdicComplete (maximalIdeal T) T)
      (a : R →+* T) (q : T →+* F), Surjective q ∧
      q.comp a = (algebraMap (ResidueField R) F).comp (residue R) ∧
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : FiniteDimensional K L) (_ : IsGalois K L)
      (j : T →+* L), Injective j ∧ j.comp a = (algebraMap K L).comp (algebraMap R K) ∧
      finrank K L = finrank (ResidueField R) F := by
  obtain ⟨f,hm,hi,hs,d,q,hq,he⟩ := present (R:=R) (F:=F)
  obtain ⟨hd,_⟩ := lifted_domain hm hi
  let a := algebraMap R (AdjoinRoot f)
  haveI hm' := (AdjoinRoot.powerBasis' hm).finite
  have ha : a.Finite := finite_map hm'
  obtain ⟨hl,ht⟩ := Patch.CompleteAlgebra.complete_finite a ha
  haveI := IsNoetherianRing.of_finite R (AdjoinRoot f)
  haveI := finite_residue ha
  let s := algebraMap R K
  haveI : Fact (Irreducible (f.map s)) := ⟨hm.irreducible_iff_irreducible_map_fraction_map.mp
    (Monic.irreducible_of_irreducible_map (residue R) f hm hi)⟩
  obtain ⟨j,hj,h⟩ := generic hm s (IsFractionRing.injective R K)
  let b := AdjoinRoot.powerBasis' (hm.map s)
  refine ⟨AdjoinRoot f,inferInstance,hl,ht,a,q,hq,he,AdjoinRoot (f.map s),inferInstance,inferInstance,
    b.finite,prolong_all hm hs d q hq he s j h hj,j,hj,h,?_⟩
  exact b.finrank.trans ((AdjoinRoot.powerBasis'_dim (hm.map s)).trans ((hm.natDegree_map s).trans d))

end Constants

end BUFM.PositiveBG.Specialization.Approx
end

end


-- RedSStretch
section


/-! # The injection of cyclic degrees associated with a divisor of the index -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

variable {d e q : ℕ} [NeZero d] [NeZero e] [NeZero q]

def stretch (_h : d = e*q) (i : ZMod e) : ZMod d := (i.val*q:ℕ)

theorem stretch_val (h : d = e*q) (i : ZMod e) : (stretch h i).val = i.val*q :=
  ZMod.val_natCast_of_lt ((Nat.mul_lt_mul_of_pos_right i.val_lt (NeZero.pos q)).trans_eq h.symm)

theorem stretch_inj (h : d = e*q) : Function.Injective (stretch h) := by
  intro i j hij
  have he := congrArg ZMod.val hij
  rw [stretch_val,stretch_val] at he
  exact ZMod.val_injective e (Nat.eq_of_mul_eq_mul_right (NeZero.pos q) he)

theorem stretch_dvd (h : d = e*q) (i : ZMod e) : q ∣ (stretch h i).val := by
  rw [stretch_val]
  exact dvd_mul_left _ _

theorem stretch_preimage (h : d = e*q) (a : ZMod d) (ha : q ∣ a.val) :
    ∃ i : ZMod e, stretch h i = a := by
  obtain ⟨n,hn⟩ := ha
  have hne : n < e := by
    refine Nat.lt_of_mul_lt_mul_right (show n*q < e*q from ?_)
    rw [mul_comm n,← hn,← h]
    exact a.val_lt
  refine ⟨(n:ZMod e),?_⟩
  rw [stretch,ZMod.val_natCast_of_lt hne,mul_comm,← hn,ZMod.natCast_zmod_val]

omit [NeZero e] [NeZero q] in
theorem val_sub_dvd (hd : q ∣ d) {a b : ZMod d} (ha : q ∣ a.val) (hb : q ∣ b.val) :
    q ∣ (a-b).val := by
  let f := ZMod.castHom hd (ZMod q)
  have he (x : ZMod d) : f x = 0 ↔ q ∣ x.val := by
    rw [← ZMod.natCast_zmod_eq_zero_iff_dvd,← map_natCast f,ZMod.natCast_zmod_val]
  rw [← he,map_sub,(he _).mpr ha,(he _).mpr hb,sub_self]

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedSMagnify
section



/-! # Power inclusion of root rings and its coordinatewise injectivity -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open Polynomial Module
variable {R : Type u} [CommRing R] [Nontrivial R] {d : ℕ} [NeZero d] {x : R}
variable {e q : ℕ} [NeZero e] [NeZero q]

def magnify (h : d=e*q) (x : R) : Root e x →ₐ[R] Root d x :=
  AdjoinRoot.liftHom (equation e x) (rad d x ^ q) (by
    change aeval (rad d x ^ q) (X ^ e - C x) = 0
    rw [map_sub,map_pow,aeval_X,aeval_C,← pow_mul,mul_comm q,← h,rad_pow,sub_self])

omit [Nontrivial R] [NeZero d] [NeZero e] [NeZero q] in
theorem magnify_rad (h : d=e*q) (x : R) :
    magnify h x (rad e x) = rad d x ^ q := AdjoinRoot.liftHom_root _ _

theorem magnify_term (h : d=e*q) (i : ZMod e) (v : R) :
    magnify h x (term e x i v) = term d x (stretch h i) v := by
  rw [term_mul,term_mul,map_mul,AlgHom.commutes,map_pow,magnify_rad,stretch_val,
    ← pow_mul,mul_comm q]

theorem magnify_cut (h : d=e*q) (i : ZMod e) (z : Root e x) :
    cut d x (stretch h i) (magnify h x z) = term d x (stretch h i) (coord e x i z) := by
  conv_lhs => arg -1; arg -1; rw [← sum_cut z]
  rw [map_sum,map_sum,Finset.sum_eq_single i]
  · rw [cut_apply (x:=x) (d:=e),magnify_term,cut_self]
  · intro j _ hj
    rw [cut_apply (x:=x) (d:=e),magnify_term,cut_term,if_neg ((stretch_inj h).ne hj)]
  · simp

theorem magnify_inj (h : d=e*q) (x : R) : Function.Injective (magnify h x) := by
  intro a b he
  apply (basis e x).repr.injective
  ext i
  have hf := congrArg (cut d x (stretch h i)) he
  rw [magnify_cut,magnify_cut] at hf
  have hg := congrArg (coord d x (stretch h i)) hf
  rw [coord_self,coord_self] at hg
  exact hg

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedSRestrict
section



/-! # Compatibility of the root inclusions with base change and integrality -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open Polynomial Module
variable {R : Type u} [CommRing R] [Nontrivial R] {d : ℕ} [NeZero d] {x : R}
variable {e q : ℕ} [NeZero e] [NeZero q]

theorem Pure.magnify {i : ZMod e} {z : Root e x} (hz : Pure i z) (h : d=e*q) :
    Pure (stretch h i) (Surface.magnify h x z) := by
  obtain ⟨v,rfl⟩ := hz
  exact ⟨_,magnify_term h i v⟩

theorem Pure.down {i : ZMod d} {z : Root d x} (hz : Pure i z) (h : d=e*q)
    (hi : q ∣ i.val) :
    ∃ (a : Root e x) (j : ZMod e), Pure j a ∧ Surface.magnify h x a = z := by
  obtain ⟨j,rfl⟩ := stretch_preimage h i hi
  obtain ⟨v,rfl⟩ := hz
  exact ⟨_,j,pure_term j v,magnify_term h j v⟩

variable {V : Type u} [CommRing V] [Nontrivial V] [Algebra R V]

theorem magnify_extend (h : d=e*q) (a : Root e x) :
    magnify h (algebraMap R V x) (extend e x V a) = extend d x V (magnify h x a) := by
  rw [← sum_cut a,map_sum,map_sum,map_sum,map_sum]
  apply sum_congr rfl
  intro i _
  rw [cut_apply,extend_term,magnify_term,magnify_term,extend_term]

omit [Nontrivial R] in
theorem Good.magnify {a : Ext e x V} (ha : Good R a) (h : d=e*q) :
    Good R (Surface.magnify h (algebraMap R V x) a) := by
  rw [← sum_cut a,map_sum]
  apply Good.sum
  intro i _
  exact Good.of_pure ((pure_cut i a).magnify h) ((ha i).map _)

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedSGrow
section


/-! # The inclusion on integral models and its image on homogeneous elements -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open Polynomial Module
variable {R : Type u} [CommRing R] [Nontrivial R] {d : ℕ} [NeZero d] {x : R}
variable {V : Type u} [CommRing V] [Nontrivial V] [Algebra R V]
variable {e q : ℕ} [NeZero e] [NeZero q]

def grow (h : d=e*q) (x : R) (V : Type u) [CommRing V] [Nontrivial V] [Algebra R V] :
    Lat e x V →+* Lat d x V where
  toFun a := ⟨_,(lat_good a).magnify h⟩
  map_one' := Subtype.ext (map_one _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ a.val b.val)
  map_mul' a b := Subtype.ext (map_mul _ a.val b.val)

theorem grow_val (h : d=e*q) (a : Lat e x V) :
    (grow h x V a).val = magnify h (algebraMap R V x) a.val := rfl

theorem grow_inj (h : d=e*q) (x : R) (V : Type u) [CommRing V] [Nontrivial V]
    [Algebra R V] : Function.Injective (grow h x V) := by
  intro a b hab
  exact Subtype.ext (magnify_inj h (algebraMap R V x)
    (congrArg (fun z : Lat d x V ↦ z.val) hab))

theorem grow_smul (h : d=e*q) (r : Root e x) (a : Lat e x V) :
    grow h x V (r • a) = magnify h x r • grow h x V a := by
  apply Subtype.ext
  rw [grow_val,lat_smul,lat_smul,map_mul,magnify_extend,grow_val]

theorem grow_preimage (h : d=e*q) {a : Lat d x V} {i : ZMod d}
    (ha : Pure i a.val) (hi : q ∣ i.val) : ∃ z : Lat e x V, grow h x V z = a := by
  obtain ⟨v,j,hv,he⟩ := ha.down h hi
  have hm : IsIntegral R v := by
    let f := (magnify h (algebraMap R V x)).restrictScalars R
    have hf : Function.Injective f := magnify_inj h (algebraMap R V x)
    apply (isIntegral_algHom_iff f hf).mp
    change IsIntegral R (magnify h (algebraMap R V x) v)
    rw [he]
    exact (lat_good a).integral
  exact ⟨⟨v,Good.of_pure hv hm⟩,Subtype.ext he⟩

end BUFM.PositiveBG.Specialization.Surface
end

end


-- RedSDownSpan
section




/-! # A homogeneous basis supported in a subgroup of degrees descends -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.Surface
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open Polynomial Module
variable {R : Type u} [CommRing R] [Nontrivial R] {d : ℕ} [NeZero d] {x : R}
variable {V : Type u} [CommRing V] [Nontrivial V] [Algebra R V]
variable {e q : ℕ} [NeZero e] [NeZero q]

variable {I : Type v} [Fintype I] {b : Basis I (Root d x) (Lat d x V)}
    {g : I → ZMod d} {c : I → Lat e x V}

theorem independent_down (h : d=e*q) (hc : ∀ i, grow h x V (c i) = b i) :
    LinearIndependent (Root e x) c := by
  apply Fintype.linearIndependent_iff.mpr
  intro u hu i
  have hh := congrArg (grow h x V) hu
  simp only [map_sum,grow_smul,hc,map_zero] at hh
  apply magnify_inj h x
  rw [map_zero]
  exact Fintype.linearIndependent_iff.mp b.linearIndependent
    (fun k ↦ magnify h x (u k)) hh i

theorem Coordinated.pure_span (hb : Coordinated b g)
    (h : d=e*q) (hc : ∀ i, grow h x V (c i) = b i)
    (hq : ∀ i, q ∣ (g i).val) {z : Lat e x V} {j : ZMod e} (hz : Pure j z.val) :
    z ∈ Submodule.span (Root e x) (Set.range c) := by
  have he : q ∣ d := by rw [h]; exact dvd_mul_left q e
  have hh : Pure (stretch h j) (grow h x V z).val := hz.magnify h
  have hk (i : I) : ∃ r : Root e x, magnify h x r = b.repr (grow h x V z) i := by
    obtain ⟨r,_,_,hr⟩ := (hb.repr hh i).down h
      (val_sub_dvd he (stretch_dvd h j) (hq i))
    exact ⟨r,hr⟩
  choose r hr using hk
  apply (Submodule.mem_span_range_iff_exists_fun _).mpr
  refine ⟨r,grow_inj h x V ?_⟩
  simp only [map_sum,grow_smul,hc,hr]
  exact b.sum_repr _

theorem Coordinated.span (hb : Coordinated b g)
    (h : d=e*q) (hc : ∀ i, grow h x V (c i) = b i)
    (hq : ∀ i, q ∣ (g i).val) : ⊤ ≤ Submodule.span (Root e x) (Set.range c) := by
  intro z _
  rw [← sum_piece z]
  exact Submodule.sum_mem _ (fun i _ ↦ hb.pure_span h hc hq (piece_pure z i))

end BUFM.PositiveBG.Specialization.Surface
end

end
