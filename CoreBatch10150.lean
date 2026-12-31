import CoreBatch10136
import CoreBatch10133
import Mathlib.LinearAlgebra.Basis.Submodule
import Mathlib.LinearAlgebra.TensorProduct.Basis
import PencilRHFamily
import PencilRHTracking


-- PencilRHRealization
section


set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
namespace RH
variable {D : Type u} [NormedRing D] [NormedAlgebra ℂ D] [CompleteSpace D] [NormOneClass D]
open Complex Real MeasureTheory
open scoped Interval
variable {a b r d M : ℝ} {w : ℂ} {f : ℂ → D}

namespace Cover
open Slit Matrix
variable {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]

variable {A : Atlas X} {f₁ f₂ : ℂ → X → ℂ} {H : ℂ → Matrix X X ℂ}
variable {c : ℂ}

namespace Frame
variable (P : Frame A) (R : Type u) [CommRing R] [Algebra (Polynomial ℂ) R]
  [IsLocalization.Away A.punctures R]

include P
theorem evaluated_zero (z : A.Open) (φ : A.B R →+* ℂ)
    (hφ : ∀ r, φ (algebraMap R (A.B R) r) = A.atPoint R z r)
    (b : A.B R) (h : ∀ i, A.value R z i b = 0) : φ b = 0 := by
  obtain ⟨v,rfl⟩ := (P.assembled R).2 b
  have he : (P.H z.1).mulVec (fun i => A.atPoint R z (v i)) = 0 := by
    funext i
    have hh := h i
    rw [assemble,Fintype.linearCombination_apply,map_sum] at hh
    change _ = (0:ℂ)
    rw [←hh]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [A.eval_smul,P.col_value,mul_comm]
  have hv : (fun i => A.atPoint R z (v i)) = 0 := by
    apply mulVec_injective_of_isUnit (A := P.H z.1)
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (P.full _ z.2)))
    rw [he,Matrix.mulVec_zero]
  rw [assemble,Fintype.linearCombination_apply,map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Algebra.smul_def,map_mul,hφ,show A.atPoint R z (v j) = 0 from congrFun hv j,zero_mul]

theorem exhaustive (z : A.Open) (φ : A.B R →+* ℂ)
    (hφ : ∀ r, φ (algebraMap R (A.B R) r) = A.atPoint R z r) :
    ∃ i, A.value R z i = φ := by
  by_contra! hn
  have witness (i : X) : ∃ b, A.value R z i b = 0 ∧ φ b ≠ 0 := by
    obtain ⟨a,ha⟩ : ∃ a, A.value R z i a ≠ φ a :=
      not_forall.mp (fun h => hn i (RingHom.ext h))
    let c := algebraMap (Polynomial ℂ) R (Polynomial.C (A.value R z i a))
    refine ⟨a - algebraMap R (A.B R) c,?_,?_⟩
    · rw [map_sub,sub_eq_zero]
      change _ = A.atPoint R z c
      unfold c
      rw [A.evaluate,Polynomial.eval_C]
    · rw [map_sub,hφ,sub_ne_zero]
      unfold c
      rw [A.evaluate,Polynomial.eval_C]
      exact ha.symm
  choose b hb hk using witness
  have h (i : X) : A.value R z i (∏ j, b j) = 0 := by
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hb i)
  exact (show φ (∏ j, b j) ≠ 0 from by
    rw [map_prod];exact Finset.prod_ne_zero_iff.mpr fun i _ => hk i)
    (P.evaluated_zero R z φ hφ _ h)

theorem all_points (z : A.Open) : Bijective (A.valueAlg R z) := by
  letI := (A.atPoint R z).toAlgebra
  refine ⟨P.separate R z,fun φ => ?_⟩
  obtain ⟨i,hi⟩ := P.exhaustive R z φ.toRingHom φ.commutes
  exact ⟨i,AlgHom.ext fun b => DFunLike.congr_fun hi b⟩
end Frame
end Cover
end RH
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
namespace RH
variable {D : Type u} [NormedRing D] [NormedAlgebra ℂ D] [CompleteSpace D] [NormOneClass D]
open Complex Real MeasureTheory
open scoped Interval
variable {a b r d M : ℝ} {w : ℂ} {f : ℂ → D}

namespace Cover
open Slit Matrix
variable {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]

variable {A : Atlas X} {f₁ f₂ : ℂ → X → ℂ} {H : ℂ → Matrix X X ℂ}
variable {c : ℂ}

namespace Atlas
variable (A : Atlas X)

variable (R : Type u) [CommRing R] [Algebra (Polynomial ℂ) R]
  [IsLocalization.Away A.punctures R]

def sample (F : A.B R) (z : ℂ) (i : X) :=
  if hz : z ∉ A.bad then A.value R ⟨z,hz⟩ i F else 0

theorem analytic_sample (F : A.B R) (z : A.Open) (i : X) :
    AnalyticAt ℂ (fun w => A.sample R F w (A.read z.1 w i)) z.1 := by
  obtain ⟨n,s,hs,he⟩ := (show A.cleared F.1 from F.2)
  let Q := fun w : ℂ => A.punctures.eval w ^ n
  have hu : Q z.1 ≠ 0 := pow_ne_zero _ ((A.root_test _).mpr z.2)
  have hQ : AnalyticAt ℂ Q z.1 := by
    simpa [Q,Polynomial.eval_pow] using (A.scalar (A.punctures^n)).smooth z.1 z.2 i
  apply ((hs.smooth z.1 z.2 i).div hQ hu).congr
  filter_upwards [A.bad.finite_toSet.isClosed.isOpen_compl.eventually_mem z.2] with w hw
  change w ∉ A.bad at hw
  rw [Pi.div_apply,he ⟨w,hw⟩,mul_div_cancel_left₀ _ (pow_ne_zero n ((A.root_test _).mpr hw))]
  simp [sample,hw,value]

theorem point_analytic (F : A.B R) (z : A.Open) (i : X) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g z.1 ∧
      ∀ w : A.Open, g w.1 = A.value R w (A.read z.1 w.1 i) F :=
  ⟨_,A.analytic_sample R F z i,fun w => by simp [sample,w.2]⟩
end Atlas
end Cover
end RH
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
namespace RH
variable {D : Type u} [NormedRing D] [NormedAlgebra ℂ D] [CompleteSpace D] [NormOneClass D]
open Complex Real MeasureTheory
open scoped Interval
variable {a b r d M : ℝ} {w : ℂ} {f : ℂ → D}

namespace Cover
open Slit Matrix
variable {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]

variable {A : Atlas X} {f₁ f₂ : ℂ → X → ℂ} {H : ℂ → Matrix X X ℂ}

structure Realized (A : Atlas X) (R : Type u) [CommRing R] [Algebra (Polynomial ℂ) R]
    [IsLocalization.Away A.punctures R] : Prop where
  finite : Module.Finite R (A.B R)
  free : Module.Free R (A.B R)
  etale : Algebra.Etale R (A.B R)
  fibres : ∀ z : A.Open, Bijective (A.valueAlg R z)
  continuation : ∀ (F : A.B R) (z : A.Open) (i : X),
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g z.1 ∧
      ∀ w : A.Open, g w.1 = A.value R w (A.read z.1 w.1 i) F

theorem realized (P : Frame A) (R : Type u) [CommRing R] [Algebra (Polynomial ℂ) R]
    [IsLocalization.Away A.punctures R] : Realized A R := by
  letI : IsNoetherianRing R := IsLocalization.isNoetherianRing (Submonoid.powers A.punctures)
    R inferInstance
  exact ⟨(P.finite_free R).1,(P.finite_free R).2,P.etale R,P.all_points R,A.point_analytic R⟩

/-- Finite étale realization with prescribed permutations across the two exterior
rays, in arbitrary finite degree, over the complex punctured plane. -/
theorem realized_three (σ τ : Equiv.Perm X)
    (R : Type u) [CommRing R] [Algebra (Polynomial ℂ) R]
    [IsLocalization.Away (three σ τ).punctures R] : Realized (three σ τ) R :=
  realized (Classical.choice (frame_three σ τ)) R
end Cover
end RH
end BUFM.PoleProof
end
#print axioms BUFM.PoleProof.RH.Cover.realized_three

end


-- PencilRHPlane
section


set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
namespace RH
variable {D : Type u} [NormedRing D] [NormedAlgebra ℂ D] [CompleteSpace D] [NormOneClass D]
open Complex Real MeasureTheory
open scoped Interval
variable {a b r d M : ℝ} {w : ℂ} {f : ℂ → D}

namespace Cover
open Slit Matrix
variable {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]

namespace Radial
variable {m : ℕ} [NeZero m] {z : ℂ}

theorem cuts (σ : Index m → Equiv.Perm X) :
    (star σ).punctures = Polynomial.X ^ m - 1 := by
  have h := Complex.isPrimitiveRoot_exp m (NeZero.ne _)
  have hp := Polynomial.monic_X_pow_sub_C (1:ℂ) (NeZero.ne m)
  change (∏ a ∈ Polynomial.nthRootsFinset m (1:ℂ),
    (Polynomial.X - Polynomial.C a)) = _
  rw [Polynomial.nthRootsFinset,← Multiset.toFinset_eq h.nthRoots_one_nodup,
    Finset.prod_mk,Polynomial.nthRoots,←Polynomial.eq_prod_roots_of_monic_of_splits_id hp
      (IsAlgClosed.splits _),map_one]

theorem plane (σ : Index m → Equiv.Perm X) (R : Type u)
    [CommRing R] [Algebra (Polynomial ℂ) R]
    [IsLocalization.Away ((Polynomial.X : Polynomial ℂ)^m - 1) R] :
    letI : IsLocalization.Away (star σ).punctures R := by rw [cuts];infer_instance
    Realized (star σ) R := by
  letI : IsLocalization.Away (star σ).punctures R := by rw [cuts];infer_instance
  exact realized (Classical.choice (frame σ)) R
end Radial
end Cover
end RH
end BUFM.PoleProof
end
#print axioms BUFM.PoleProof.RH.Cover.Radial.plane

end


-- PencilRHSpread
section




set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
namespace RH

open Module Purity
open scoped Pointwise
namespace Spread
variable {X : Type u} [Fintype X] {Y : Type v} [Fintype Y]
variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] [Nontrivial R]
variable (b : Basis X R B) (T : B →ₗ[R] R) (x y : Y → B)

variable (S : Type u) [CommRing S] [Algebra S R] [Algebra S B] [IsScalarTower S R B]
    [NoZeroSMulDivisors S R]

def data : Finset R :=
  Finset.univ.image (fun i => b.repr 1 i) ∪
  Finset.univ.image (fun a : X × X × X => b.repr (b a.1 * b a.2.1) a.2.2) ∪
  Finset.univ.image (fun i => T (b i)) ∪
  Finset.univ.image (fun a : Y × X => b.repr (x a.1) a.2) ∪
  Finset.univ.image (fun a : Y × X => b.repr (y a.1) a.2)

theorem subalgebra (h : ∀ r ∈ data b T x y, r ∈ Set.range (algebraMap S R)) :
    ∃ U : Subalgebra S B, ∃ b₀ : Basis X S U,
      (∀ i, (b₀ i).val = b i) ∧ (∀ i, x i ∈ U) ∧ (∀ i, y i ∈ U) ∧
      ∀ i, T (b i) ∈ Set.range (algebraMap S R) := by
  simp only [data,Finset.mem_union,or_imp,forall_and,Finset.forall_mem_image,
    Finset.mem_univ,true_implies,Prod.forall] at h
  obtain ⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩ := h
  let M := Submodule.span S (Set.range b)
  have hM : M * M ≤ M := by
    unfold M
    rw [Submodule.span_mul_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
    exact (b.mem_span_iff_repr_mem S _).mpr (h₂ i j)
  have ho : 1 ∈ M := (b.mem_span_iff_repr_mem S _).mpr h₁
  let U := M.toSubalgebra ho (fun _ _ hx hy => hM (Submodule.mul_mem_mul hx hy))
  refine ⟨U,b.restrictScalars S,fun i => b.restrictScalars_apply S i,?_,?_,h₃⟩
  · exact fun i => (b.mem_span_iff_repr_mem S _).mpr (h₄ i)
  · exact fun i => (b.mem_span_iff_repr_mem S _).mpr (h₅ i)
end Spread
end RH
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
namespace RH

open Module Purity
open scoped Pointwise
namespace Spread
variable {X : Type u} [Fintype X] {Y : Type v} [Fintype Y]
variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] [Nontrivial R]
variable (b : Basis X R B) (T : B →ₗ[R] R) (x y : Y → B)

variable (S : Type u) [CommRing S] [Algebra S R] [Algebra S B] [IsScalarTower S R B]
    [NoZeroSMulDivisors S R]

theorem restrict_trace (U : Subalgebra S B) (b₀ : Basis X S U)
    (ht : ∀ i, T (b₀ i).val ∈ Set.range (algebraMap S R)) :
    ∃ T₀ : U →ₗ[S] S, ∀ a, algebraMap S R (T₀ a) = T a.val := by
  choose t ht using ht
  let T₀ := b₀.constr S t
  have he : (Algebra.linearMap S R).comp T₀ =
      (T.restrictScalars S).comp U.val.toLinearMap := by
    apply b₀.ext
    intro i
    rw [LinearMap.comp_apply,Algebra.linearMap_apply,show T₀ (b₀ i) = t i from
      b₀.constr_basis S t i,ht]
    rfl
  exact ⟨T₀,fun a => DFunLike.congr_fun he a⟩

theorem transfer {U : Subalgebra S B} (T₀ : U →ₗ[S] S)
    (ht : ∀ a, algebraMap S R (T₀ a) = T a.val)
    (hx : ∀ i, x i ∈ U) (hy : ∀ i, y i ∈ U)
    (h : ∀ a, ∑ i, T (y i * a) • x i = a) (a : U) :
    ∑ i, T₀ (⟨y i,hy i⟩ * a) • (⟨x i,hx i⟩ : U) = a := by
  apply (show Injective U.val from fun _ _ h => Subtype.ext h)
  rw [map_sum]
  refine (Finset.sum_congr rfl (fun i _ => ?_)).trans (h a.val)
  rw [map_smul,←IsScalarTower.algebraMap_smul R,ht]
  rfl

theorem descend (h : ∀ r ∈ data b T x y, r ∈ Set.range (algebraMap S R))
    (E : Frames T x y) (hu : ∑ i, x i * y i = 1) :
    ∃ U : Subalgebra S B, ∃ b₀ : Basis X S U,
      (∀ i, (b₀ i).val = b i) ∧ Algebra.FormallyEtale S U := by
  obtain ⟨U,b₀,hb,hx,hy,ht⟩ := subalgebra b T x y S h
  obtain ⟨T₀,he⟩ := restrict_trace T S U b₀ (by simpa only [hb])
  let X₀ (i : Y) : U := ⟨x i,hx i⟩
  let Y₀ (i : Y) : U := ⟨y i,hy i⟩
  have H : Frames T₀ X₀ Y₀ :=
    ⟨transfer T x y S T₀ he hx hy E.left,transfer T y x S T₀ he hy hx E.right⟩
  have HH : Splitting S X₀ Y₀ := by
    refine ⟨?_,fun f g a => H.balance f g a⟩
    apply (show Injective U.val from fun _ _ h => Subtype.ext h)
    rw [map_sum,map_one]
    exact hu
  haveI := Module.Free.of_basis b₀
  exact ⟨U,b₀,hb,HH.formally_etale⟩
end Spread
end RH
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
namespace RH

open Module Purity
open scoped Pointwise
namespace Spread
variable {X : Type u} [Fintype X] {Y : Type v} [Fintype Y]
variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] [Nontrivial R]
variable (b : Basis X R B) (T : B →ₗ[R] R) (x y : Y → B)

variable (S : Type u) [CommRing S] [Algebra S R] [Algebra S B] [IsScalarTower S R B]
    [NoZeroSMulDivisors S R]

theorem repr_restrict (U : Subalgebra S B) (b₀ : Basis X S U)
    (hb : ∀ i, (b₀ i).val = b i) (a : U) (i : X) :
    algebraMap S R (b₀.repr a i) = b.repr a.val i := by
  have he : (Algebra.linearMap S R).comp (b₀.coord i) =
      ((b.coord i).restrictScalars S).comp U.val.toLinearMap := by
    apply b₀.ext
    intro j
    change algebraMap S R (b₀.repr (b₀ j) i) = b.repr (b₀ j).val i
    simp [hb,Basis.repr_self,Finsupp.single_apply]
  exact DFunLike.congr_fun he a

open scoped TensorProduct

variable {C : Type u} [CommRing C] [Algebra S C] (b₀ : Basis X S C)
  (D : Type u) [CommRing D] [Algebra S D]

theorem unit_change (i : X) :
    (b₀.baseChange D).repr (1 : D ⊗[S] C) i = algebraMap S D (b₀.repr 1 i) := by
  rw [Algebra.TensorProduct.one_def,Basis.baseChange_repr_tmul,Algebra.smul_def,mul_one]

theorem structure_change (i j k : X) :
    (b₀.baseChange D).repr (b₀.baseChange D i * b₀.baseChange D j) k =
      algebraMap S D (b₀.repr (b₀ i * b₀ j) k) := by
  rw [Basis.baseChange_apply,Basis.baseChange_apply,Algebra.TensorProduct.tmul_mul_tmul,one_mul,
    Basis.baseChange_repr_tmul,Algebra.smul_def,mul_one]

include b₀ in
theorem etale [IsNoetherianRing D] [Algebra.FormallyEtale S C] :
    Module.Finite D (D ⊗[S] C) ∧ Module.Free D (D ⊗[S] C) ∧ Algebra.Etale D (D ⊗[S] C) := by
  haveI := Module.Finite.of_basis (b₀.baseChange D)
  exact ⟨inferInstance,Module.Free.of_basis (b₀.baseChange D),
    ⟨inferInstance,Algebra.FinitePresentation.of_finiteType.mp (Module.Finite.finiteType _)⟩⟩
end Spread
end RH
end BUFM.PoleProof
end
#print axioms BUFM.PoleProof.RH.Spread.descend
#print axioms BUFM.PoleProof.RH.Spread.etale

end


-- PencilRHTables
section




set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
namespace RH

open Module
namespace Fibres
variable {X : Type u} [Fintype X] {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
  (b : Basis X R B) {K : Type v} [Field K]

structure Table (X : Type u) (K : Type v) where
  one : X → K
  mul : X → X → X → K

def table (ρ : R →+* K) : Table X K where
  one i := ρ (b.repr 1 i)
  mul i j k := ρ (b.repr (b i * b j) k)

structure Solution (t : Table X K) (d : X → K) : Prop where
  unit : ∑ i, t.one i * d i = 1
  mul : ∀ i j, ∑ k, t.mul i j k * d k = d i * d j

theorem char_sum (ρ : R →+* K) (φ : B →+* K)
    (h : ∀ r, φ (algebraMap R B r) = ρ r) (x : B) :
    ∑ i, ρ (b.repr x i) * φ (b i) = φ x := by
  simpa only [map_sum,Algebra.smul_def,map_mul,h] using congrArg φ (b.sum_repr x)

theorem char_sol (ρ : R →+* K) (φ : B →+* K) (h : ∀ r, φ (algebraMap R B r) = ρ r) :
    Solution (table b ρ) (fun i => φ (b i)) :=
  ⟨(char_sum b ρ φ h 1).trans (map_one _),fun i j =>
    (char_sum b ρ φ h (b i * b j)).trans (map_mul _ _ _)⟩

theorem basis_mul [Algebra R K] (F : B →ₗ[R] K)
    (h : ∀ i j, F (b i * b j) = F (b i) * F (b j)) (x y : B) :
    F (x*y) = F x * F y := by
  have hh (i : X) : F.comp (LinearMap.mulLeft R (b i)) =
      (LinearMap.mulLeft R (F (b i))).comp F := b.ext (fun j => h i j)
  have he : F.comp (LinearMap.mulRight R y) = (LinearMap.mulRight R (F y)).comp F :=
    b.ext (fun i => DFunLike.congr_fun (hh i) y)
  exact DFunLike.congr_fun he x

theorem build (ρ : R →+* K) (d : X → K) (h : Solution (table b ρ) d) :
    ∃ φ : B →+* K, (∀ r, φ (algebraMap R B r) = ρ r) ∧ ∀ i, φ (b i) = d i := by
  letI := ρ.toAlgebra
  let F := b.constr R d
  have he (i : X) : F (b i) = d i := Basis.constr_basis _ _ _ _
  have hv (x : B) : F x = ∑ i, ρ (b.repr x i) * d i := by
    have hh := congrArg F (b.sum_repr x)
    simp only [map_sum,map_smul,he] at hh
    simp only [Algebra.smul_def] at hh
    exact hh.symm
  have hu : F 1 = 1 := (hv _).trans h.unit
  have hm (i j : X) : F (b i * b j) = F (b i) * F (b j) := by
    rw [he,he]
    exact (hv _).trans (h.mul _ _)
  let φ := AlgHom.ofLinearMap F hu (basis_mul b F hm)
  exact ⟨φ.toRingHom,φ.commutes,he⟩

theorem char_ext {ρ : R →+* K} {φ ψ : B →+* K}
    (h : ∀ r, φ (algebraMap R B r) = ρ r) (g : ∀ r, ψ (algebraMap R B r) = ρ r)
    (he : ∀ i, φ (b i) = ψ (b i)) : φ = ψ := by
  apply RingHom.ext
  intro x
  rw [←char_sum b ρ φ h,←char_sum b ρ ψ g]
  simp only [he]
end Fibres
end RH
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
namespace RH

open Module
namespace Fibres
variable {X : Type u} [Fintype X] {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
  (b : Basis X R B) {K : Type v} [Field K]

variable [DecidableEq X]

def delta (i j : X) : K := if i = j then 1 else 0

def Split (t : Table X K) : Prop :=
  (∀ i, t.one i = 1) ∧ (∀ i j k, t.mul i j k = delta k i * delta k j)

theorem split_iff {t : Table X K} :
    Split t ↔ ∀ i : X, Solution t (delta i) := by
  have he (i : X) (g : X → K) : ∑ k, g k * delta i k = g i := by simp [delta]
  constructor
  · intro h i
    refine ⟨(he i _).trans (h.1 _),fun j k => (he i _).trans (h.2 j k i)⟩
  · intro h
    exact ⟨fun i => (he i _).symm.trans (h i).unit,
      fun i j k => (he k _).symm.trans ((h k).mul i j)⟩

theorem delta_inj (K : Type v) [Field K] : Injective (delta (X:=X) (K:=K)) := by
  intro i j h
  by_contra hn
  have hh := congrFun h i
  simp [delta,Ne.symm hn] at hh

theorem all_delta {t : Table X K} {d : X → K} (h : Split t) (hd : Solution t d) :
    ∃ i, d = delta i := by
  obtain ⟨i,hi⟩ : ∃ i, d i ≠ 0 := by
    by_contra! h
    have he := hd.unit
    simp [h] at he
  refine ⟨i,funext fun j => ?_⟩
  apply mul_left_cancel₀ hi
  rw [←hd.mul i j]
  simp only [h.2,delta]
  by_cases e : i = j
  · simp [e]
  simp [ite_mul,e,Ne.symm e]

theorem point_mark (ρ : R →+* K) (h : Split (table b ρ)) :
    ∃ φ : X → B →+* K, (∀ i r, φ i (algebraMap R B r) = ρ r) ∧
      (∀ i j, φ i (b j) = delta i j) ∧ Injective φ ∧
      ∀ ψ : B →+* K, (∀ r, ψ (algebraMap R B r) = ρ r) → ∃ i, ψ = φ i := by
  choose φ hφ he using fun i => build b ρ (delta i) (split_iff.mp h i)
  refine ⟨φ,hφ,he,?_,?_⟩
  · intro i j h
    apply delta_inj K
    funext k
    rw [←he,←he,h]
  · intro ψ hψ
    obtain ⟨i,hi⟩ := all_delta h (char_sol b ρ ψ hψ)
    exact ⟨i,char_ext b hψ (hφ i) (fun j => (congrFun hi j).trans (he i j).symm)⟩
end Fibres
end RH
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
namespace RH

open Module
namespace Fibres
variable {X : Type u} [Fintype X] {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
  (b : Basis X R B) {K : Type v} [Field K]

def Converges (s : ℕ → Table X ℂ) (t : Table X ℂ) :=
  (∀ i, Tendsto (fun n => (s n).one i) atTop (𝓝 (t.one i))) ∧
  (∀ i j k, Tendsto (fun n => (s n).mul i j k) atTop (𝓝 (t.mul i j k)))

theorem closed {s : ℕ → Table X ℂ} {t : Table X ℂ} (h : Converges s t)
    {u : ℕ → X → ℂ} {d : X → ℂ} (hu : Tendsto u atTop (𝓝 d))
    (hs : ∀ n, Solution (s n) (u n)) : Solution t d := by
  have hv := tendsto_pi_nhds.mp hu
  refine ⟨?_,fun i j => ?_⟩
  · have hl := tendsto_finset_sum Finset.univ (fun i _ => (h.1 i).mul (hv i))
    exact tendsto_nhds_unique hl
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hs n).unit.symm))
  · have hl := tendsto_finset_sum Finset.univ (fun k _ => (h.2 i j k).mul (hv k))
    exact tendsto_nhds_unique hl
      (((hv i).mul (hv j)).congr' (Eventually.of_forall fun n => ((hs n).mul i j).symm))

variable {Y : Type w} [TopologicalSpace Y] [CompactSpace Y]
  [PreconnectedSpace Y] [FirstCountableTopology Y]

theorem compatible {s : ℕ → Y → Table X ℂ} {t : Y → Table X ℂ}
    {g : ℕ → Y → X → ℂ} {f : Y → X → X → ℂ}
    (h : ∀ (k : ℕ → ℕ) (y : ℕ → Y) (a : Y), Tendsto k atTop atTop →
      Tendsto y atTop (𝓝 a) → Converges (fun n => s (k n) (y n)) (t a))
    (hg : ∀ n y, Solution (s n y) (g n y))
    (hf : ∀ a d, Solution (t a) d → ∃ i, f a i = d) :
    Track.Compatible f g := by
  intro k y a d hk hy hd
  exact hf a d (closed (h k y a hk hy) hd (fun n => hg _ _))

theorem change {T C : Type u} [CommRing T] [CommRing C] [Algebra T C]
    (b' : Basis X T C) (ρ : R →+* K) (ψ : T →+* K)
    (he : ∀ i, ψ (b'.repr 1 i) = ρ (b.repr 1 i))
    (hm : ∀ i j k, ψ (b'.repr (b' i * b' j) k) = ρ (b.repr (b i * b j) k)) :
    table b' ψ = table b ρ := by
  unfold table
  congr 1
  · exact funext he
  · exact funext fun i => funext fun j => funext (hm i j)
end Fibres
end RH
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
namespace RH

open Module
namespace Fibres
variable {X : Type u} [Fintype X] {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
  (b : Basis X R B) {K : Type v} [Field K]

theorem upper [Nontrivial R] {S : Type u} [CommRing S] [Algebra S R] [Algebra S B]
    [IsScalarTower S R B] [NoZeroSMulDivisors S R]
    {U : Subalgebra S B} (b₀ : Basis X S U) (hb : ∀ i, (b₀ i).val = b i) (ρ : R →+* K) :
    table b₀ (ρ.comp (algebraMap S R)) = table b ρ := by
  apply change
  · intro i
    rw [RingHom.comp_apply,Spread.repr_restrict b S U b₀ hb]
    rfl
  · intro i j k
    rw [RingHom.comp_apply,Spread.repr_restrict b S U b₀ hb]
    change ρ (b.repr ((b₀ i).val * (b₀ j).val) k) = _
    rw [hb,hb]

theorem lower (T : Type u) [CommRing T] [Algebra R T] (ρ : T →+* K) :
    table (b.baseChange T) ρ = table b (ρ.comp (algebraMap R T)) := by
  apply change
  · intro i
    rw [Spread.unit_change,RingHom.comp_apply]
  · intro i j k
    rw [Spread.structure_change,RingHom.comp_apply]

theorem preserve [DecidableEq X] {α : R →+* ℂ} {β : R →+* K}
    (h : ∀ x, α x = 0 → β x = 0) (hα : Split (table b α)) :
    Split (table b β) := by
  have hh (x y : R) (e : α x = α y) : β x = β y :=
    sub_eq_zero.mp ((map_sub β _ _).symm.trans
      (h _ (by rw [map_sub,e,sub_self])))
  constructor
  · intro i
    exact (hh _ 1 ((hα.1 i).trans (map_one _).symm)).trans (map_one _)
  · intro i j k
    have he := hα.2 i j k
    simp only [table,delta] at he ⊢
    split_ifs at he ⊢ <;> simp only [mul_zero,zero_mul,mul_one] at he ⊢
    all_goals first
      | exact h _ he
      | exact (hh _ 1 (he.trans (map_one _).symm)).trans (map_one _)

theorem converge {α : R →+* ℂ} {s : ℕ → R →+* ℂ}
    (h : ∀ a, Tendsto (fun n => s n a) atTop (𝓝 (α a))) :
    Converges (fun n => table b (s n)) (table b α) :=
  ⟨fun _ => h _,fun _ _ _ => h _⟩
end Fibres
end RH
end BUFM.PoleProof
end
#print axioms BUFM.PoleProof.RH.Fibres.compatible
#print axioms BUFM.PoleProof.RH.Fibres.point_mark

end


-- PencilRHSpreadSource
section



set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
namespace RH
variable {D : Type u} [NormedRing D] [NormedAlgebra ℂ D] [CompleteSpace D] [NormOneClass D]
open Complex Real MeasureTheory
open scoped Interval
variable {a b r d M : ℝ} {w : ℂ} {f : ℂ → D}

namespace Cover
open Slit Matrix
variable {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]

variable {A : Atlas X} {f₁ f₂ : ℂ → X → ℂ} {H : ℂ → Matrix X X ℂ}
variable {c : ℂ}

namespace Frame
variable (P : Frame A) (R : Type u) [CommRing R] [Algebra (Polynomial ℂ) R]
  [IsLocalization.Away A.punctures R]

open Module

include P in
theorem normalize (hz : (0:ℂ) ∉ A.bad) : ∃ Q : Frame A, Q.H 0 = 1 := by
  have hu := isUnit_iff_ne_zero.mpr (P.full 0 hz)
  let M := (P.H 0)⁻¹
  let G (z : ℂ) := P.H z * M
  have g : Good A G := by
    refine good_iff.mpr fun j => ?_
    have he : (fun z i => G z i j) = (fun z i => ∑ k, M k j * P.H z i k) := by
      funext z i
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [he]
    exact P.good.combo _
  have hh (z : ℂ) (hz : z ∉ A.bad) : (G z).det ≠ 0 := by
    rw [show G z = P.H z * (P.H 0)⁻¹ from rfl,det_mul,det_nonsing_inv]
    exact mul_ne_zero (P.full z hz) (isUnit_iff_ne_zero.mp hu.ringInverse)
  exact ⟨⟨G,g,hh⟩,mul_nonsing_inv (P.H 0) hu⟩

def basis : Basis X R (A.B R) :=
  (Pi.basisFun R X).map (LinearEquiv.ofBijective _ (P.assembled R))

theorem basis_eq (i : X) : P.basis R i = P.col R i := by
  rw [basis,Basis.map_apply,Pi.basisFun_apply]
  change Fintype.linearCombination R (P.col R) (Pi.single i 1) = _
  rw [Fintype.linearCombination_apply,Finset.sum_eq_single i]
  · simp
  · intro j _ h
    rw [Pi.single_eq_of_ne h,zero_smul]
  · simp

theorem basis_value (z : A.Open) (i j : X) :
    A.value R z i (P.basis R j) = P.H z.1 i j := by rw [P.basis_eq];rfl

theorem all_solutions (z : A.Open) (d : X → ℂ)
    (hd : Fibres.Solution (Fibres.table (P.basis R) (A.atPoint R z)) d) :
    ∃ i, P.H z.1 i = d := by
  obtain ⟨φ,hφ,he⟩ := Fibres.build _ _ _ hd
  obtain ⟨i,rfl⟩ := P.exhaustive R z φ hφ
  exact ⟨i,funext fun j => (P.basis_value R z i j).symm.trans (he j)⟩

theorem origin (hz : (0:ℂ) ∉ A.bad) (h : P.H 0 = 1) :
    Fibres.Split (Fibres.table (P.basis R) (A.atPoint R ⟨0,hz⟩)) := by
  apply Fibres.split_iff.mpr
  intro i
  have he : (fun j => A.value R ⟨0,hz⟩ i (P.basis R j)) = Fibres.delta i := by
    funext j
    rw [P.basis_value,h,Matrix.one_apply]
    rfl
  rw [←he]
  exact Fibres.char_sol _ _ _ (fun _ => rfl)
end Frame
end Cover
end RH
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
namespace RH
variable {D : Type u} [NormedRing D] [NormedAlgebra ℂ D] [CompleteSpace D] [NormOneClass D]
open Complex Real MeasureTheory
open scoped Interval
variable {a b r d M : ℝ} {w : ℂ} {f : ℂ → D}

namespace Cover
open Slit Matrix
variable {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]

variable {A : Atlas X} {f₁ f₂ : ℂ → X → ℂ} {H : ℂ → Matrix X X ℂ}
variable {c : ℂ}

namespace Frame
variable (P : Frame A) (R : Type u) [CommRing R] [Algebra (Polynomial ℂ) R]
  [IsLocalization.Away A.punctures R]

open Module Purity

theorem spread [Nontrivial R] :
    ∃ W : Finset R, ∀ (S : Type u) [CommRing S] [Algebra S R] [Algebra S (A.B R)]
      [IsScalarTower S R (A.B R)] [NoZeroSMulDivisors S R],
    (∀ r ∈ W, r ∈ Set.range (algebraMap S R)) →
    ∃ U : Subalgebra S (A.B R), ∃ b₀ : Basis X S U,
      (∀ i, (b₀ i).val = P.basis R i) ∧ Algebra.FormallyEtale S U := by
  obtain ⟨hfin,hfree⟩ := P.finite_free R
  obtain ⟨n,x,y,E⟩ := frames_of_perfect (P.perfect R)
  have hu : ∑ i, x i * y i = 1 := by
    apply A.value_ext R
    intro z i
    rw [map_one]
    letI := (A.atPoint R z).toAlgebra
    let e : ℂ →+* ULift.{u} ℂ := ULift.ringEquiv.symm.toRingHom
    letI := (e.comp (A.atPoint R z)).toAlgebra
    let f : X → A.B R →ₐ[R] ULift.{u} ℂ := fun i =>
      { e.comp (A.value R z i) with commutes' := fun _ => rfl }
    have hf : Injective f := by
      intro j k h
      apply P.separate R z
      exact AlgHom.ext fun b => congrArg ULift.down (DFunLike.congr_fun h b)
    have ht (a : A.B R) : algebraMap R (ULift.{u} ℂ) (A.sum R a) = ∑ j, f j a := by
      change e (A.atPoint R z (A.sum R a)) = _
      rw [A.eval_sum,map_sum]
      rfl
    have hx := E.trace_unit (F:=ULift.{u} ℂ) (J:=X) (f:=f) hf ht i
    exact congrArg ULift.down hx
  exact ⟨Spread.data (P.basis R) (A.sum R) x y,
    fun S _ _ _ _ _ h => Spread.descend (P.basis R) (A.sum R) x y S h E hu⟩
end Frame
end Cover
end RH
end BUFM.PoleProof
end
#print axioms BUFM.PoleProof.RH.Cover.Frame.spread

end


-- PencilRHTemplate
section


set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
namespace RH

namespace Coords
open Polynomial
variable {m : ℕ} [NeZero m]

variable {A : Type v} [CommRing A] {B : Type w} [CommRing B]
    (S T : Type u) [CommRing S] [CommRing T]
    [Algebra (Polynomial A) S] [Algebra (Polynomial B) T]
    [IsLocalization.Away ((X : Polynomial A)^m-1) S]
    [IsLocalization.Away ((X : Polynomial B)^m-1) T]

variable {K : Type*} [Field K] (m)

theorem origin (K : Type*) [Field K] : (0:K)^m ≠ 1 := by simp [zero_pow (NeZero.ne m)]

def value (α : A →+* K) (z : K) (hz : z^m ≠ 1) : S →+* K :=
  IsLocalization.Away.lift ((X : Polynomial A)^m-1) (g:=eval₂RingHom α z) (by
    rw [map_sub,map_pow,map_one,coe_eval₂RingHom,eval₂_X]
    exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hz))

theorem value_poly (α : A →+* K) (z : K) (hz : z^m ≠ 1) (p : Polynomial A) :
    value m S α z hz (algebraMap (Polynomial A) S p) = p.eval₂ α z :=
  IsLocalization.Away.lift_eq _ _ _

theorem value_change (f : A →+* B) (β : B →+* K) (z : K) (hz : z^m ≠ 1) :
    (value m T β z hz).comp (change m S T f) = value m S (β.comp f) z hz := by
  apply IsLocalization.ringHom_ext (Submonoid.powers ((X : Polynomial A)^m-1))
  apply RingHom.ext
  intro p
  simp only [RingHom.comp_apply,change_poly,value_poly,eval₂_map]

theorem origin_preserved (α : A →+* K) (e : K →+* ℂ) (β : A →+* ℂ) (hβ : Injective β)
    (x : S) (hx : value m S β 0 (origin m _) x = 0) :
    value m S α 0 (origin m _) x = 0 := by
  apply e.injective
  rw [map_zero]
  exact at_zero m S _ (e.comp α) β hβ (e.comp (value m S α 0 (origin m K)))
    (fun p => by rw [RingHom.comp_apply,value_poly,hom_eval₂,map_zero])
    (value_poly m S β _ _) x hx

end Coords

end RH
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 36000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
namespace RH
variable {D : Type u} [NormedRing D] [NormedAlgebra ℂ D] [CompleteSpace D] [NormOneClass D]
open Complex Real MeasureTheory
open scoped Interval
variable {a b r d M : ℝ} {w : ℂ} {f : ℂ → D}

namespace Cover
open Slit Matrix
variable {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]

namespace Radial
variable {m : ℕ} [NeZero m] {z : ℂ}

open Module
variable (σ : Index m → Equiv.Perm X)

theorem smooth (hz : z^m ≠ 1) : z ∉ (star σ).bad :=
  fun h => hz ((Polynomial.mem_nthRootsFinset (NeZero.pos m) _).mp h)

abbrev Coeff (Z : Finset ℂ) := Subring.closure (Z : Set ℂ)


variable (Z : Finset ℂ) (S U : Type u) [CommRing S] [Algebra (Polynomial (Coeff Z)) S]
    [IsLocalization.Away ((Polynomial.X : Polynomial (Coeff Z))^m-1) S]
    [CommRing U] [Algebra S U] [Algebra.FormallyEtale S U] (b : Basis X S U)

structure Template where
  Q : Frame (star σ)
  normalize : Q.H 0 = 1
  split : Fibres.Split (Fibres.table b
    (Coords.value m S (Coeff Z).subtype 0 (Coords.origin m _)))
  all : ∀ z (hz : z^m ≠ (1:ℂ)) d,
    Fibres.Solution (Fibres.table b (Coords.value m S (Coeff Z).subtype z hz)) d →
    ∃ i : X, Q.H z i = d

theorem template : ∃ Z : Finset ℂ, ∃ S : Type u, ∃ _ : CommRing S,
    ∃ _ : Algebra (Polynomial (Coeff Z)) S,
    ∃ _ : IsLocalization.Away ((Polynomial.X : Polynomial (Coeff Z))^m-1) S,
    ∃ U : Type u, ∃ _ : CommRing U, ∃ _ : Algebra S U, Algebra.FormallyEtale S U ∧
    ∃ b : Basis X S U, Nonempty (Template σ Z S U b) := by
  have hz := smooth σ (Coords.origin m _)
  obtain ⟨Q,hQ⟩ := (Classical.choice (frame σ)).normalize hz
  obtain ⟨R,_,_,hR⟩ := Coords.same_universe.{u} (Polynomial ℂ) (Polynomial.X^m-1)
  letI : IsLocalization.Away (star σ).punctures R := by rw [cuts];exact hR
  letI : IsDomain R := Coords.domain (A:=ℂ) m R
  obtain ⟨W,hW⟩ := Q.spread R
  obtain ⟨Z,hZ⟩ := Coords.finite_source m R W
  let A := Coeff Z
  obtain ⟨S,_,_,hS⟩ := Coords.same_universe.{u} (Polynomial A) (Polynomial.X^m-1)
  let α := Coords.change m S R A.subtype
  letI := α.toAlgebra
  letI := Algebra.compHom ((star σ).B R) α
  letI : IsScalarTower S R ((star σ).B R) := IsScalarTower.of_algebraMap_eq' rfl
  letI : FaithfulSMul S R := (faithfulSMul_iff_algebraMap_injective S R).mpr
    (Coords.injective m S R A.subtype_injective)
  letI : NoZeroSMulDivisors S R := inferInstance
  obtain ⟨U,b,hb,he⟩ := hW S (hZ A (fun _ h => Subring.subset_closure h) S)
  have ht (z : ℂ) (h : z^m ≠ 1) :
      Fibres.table b (Coords.value m S A.subtype z h) =
      Fibres.table (Q.basis R) ((star σ).atPoint R ⟨z,smooth σ h⟩) := by
    rw [← Fibres.upper (Q.basis R) b hb]
    congr 1
    apply IsLocalization.ringHom_ext
      (Submonoid.powers ((Polynomial.X : Polynomial A)^m-1))
    apply RingHom.ext
    intro p
    change Coords.value m S A.subtype z h (algebraMap _ S p) =
      (star σ).atPoint R ⟨z,smooth σ h⟩ (Coords.change m S R A.subtype (algebraMap _ S p))
    rw [Coords.value_poly,Coords.change_poly,Atlas.evaluate,Polynomial.eval_map]
  refine ⟨Z,S,inferInstance,inferInstance,inferInstance,U,inferInstance,
    inferInstance,he,b,⟨Q,hQ,?_,?_⟩⟩
  · rw [ht]
    exact Q.origin R hz hQ
  · intro z h d
    rw [ht]
    exact Q.all_solutions R _ d

end Radial
end Cover

end RH
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
namespace RH

namespace Numbers
open Cover.Radial

variable {L E : Type u} [Field L] [Field E] [Algebra L E] [Algebra.IsAlgebraic L E]
variable [IsAlgClosed E] (β : E →+* ℂ) (Z : Finset ℂ)

theorem approximate : Dense.Approx β (Coeff Z) := by
  obtain ⟨B,⟨s,hs⟩,hB⟩ := Dense.enough β Z
  have hZ : Coeff Z ≤ B := Subring.closure_le.mpr fun _ h => hB _ h
  exact ⟨fun n => (s n).comp (Subring.inclusion hZ),fun a => hs (Subring.inclusion hZ a)⟩

variable (L)

theorem finite_factor (s : Coeff Z →+* E) :
    ∃ K : IntermediateField L E, FiniteDimensional L K ∧
      ∃ f : Coeff Z →+* K, ∀ a, (f a : E) = s a := by
  let F : Z → E := fun z => s ⟨z,Subring.subset_closure z.prop⟩
  let K := IntermediateField.adjoin L (Set.range F)
  have hK : FiniteDimensional L K :=
    IntermediateField.finiteDimensional_adjoin (fun _ _ => Algebra.IsIntegral.isIntegral _)
  have hm (a : Coeff Z) : s a ∈ K := by
    obtain ⟨z,hz⟩ := a
    induction hz using Subring.closure_induction with
    | mem z hz => exact IntermediateField.subset_adjoin L _ ⟨⟨z,hz⟩,rfl⟩
    | zero => exact show s 0 ∈ K by rw [map_zero];exact zero_mem _
    | one => exact show s 1 ∈ K by rw [map_one];exact one_mem _
    | add x y hx hy a b =>
      change s (⟨x,hx⟩+⟨y,hy⟩) ∈ K
      rw [map_add]
      exact add_mem a b
    | neg x hx a =>
      change s (-⟨x,hx⟩) ∈ K
      rw [map_neg]
      exact neg_mem a
    | mul x y hx hy a b =>
      change s (⟨x,hx⟩*⟨y,hy⟩) ∈ K
      rw [map_mul]
      exact mul_mem a b
  exact ⟨K,hK,s.codRestrict K.toSubring hm,fun _ => rfl⟩

theorem sequence :
    ∃ K : ℕ → IntermediateField L E, (∀ n, FiniteDimensional L (K n)) ∧
    ∃ f : ∀ n, Coeff Z →+* K n,
    ∀ a, Tendsto (fun n => β ((f n a : K n) : E)) atTop (𝓝 (a:ℂ)) := by
  obtain ⟨s,hs⟩ := approximate β Z
  choose K hK hf using fun n => finite_factor L Z (s n)
  choose f h using hf
  exact ⟨K,hK,f,fun a => by simp only [h];exact hs a⟩

end Numbers

end RH
end BUFM.PoleProof
end
#print axioms BUFM.PoleProof.RH.Cover.Radial.template
#print axioms BUFM.PoleProof.RH.Numbers.sequence

end


-- PencilRHArc
section


set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
namespace RH
variable {D : Type u} [NormedRing D] [NormedAlgebra ℂ D] [CompleteSpace D] [NormOneClass D]
open Complex Real MeasureTheory
open scoped Interval
variable {a b r d M : ℝ} {w : ℂ} {f : ℂ → D}

namespace Cover
open Slit Matrix
variable {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]

namespace Radial
variable {m : ℕ} [NeZero m] {z : ℂ}

open Module
namespace Template
variable {σ : Index m → Equiv.Perm X} {Z : Finset ℂ} {S U : Type u}
    [CommRing S] [Algebra (Polynomial (Coeff Z)) S]
    [IsLocalization.Away ((Polynomial.X : Polynomial (Coeff Z))^m-1) S]
    [CommRing U] [Algebra S U] {b : Basis X S U}
    (P : Template σ Z S U b)

theorem distinct {z : ℂ} (hz : z^m ≠ 1) : Injective (P.Q.H z) :=
  fun _ _ eq => by_contra fun h =>
    P.Q.full z (smooth σ hz) (Matrix.det_zero_of_row_eq h eq)

theorem start (i : X) : P.Q.H 0 i = Fibres.delta i := by
  funext j
  rw [P.normalize,Matrix.one_apply]
  rfl

variable {Y : Type w} [TopologicalSpace Y] [CompactSpace Y] [PreconnectedSpace Y]
    [FirstCountableTopology Y]

theorem carry (α : ℕ → Coeff Z →+* ℂ)
    (ha : ∀ x, Tendsto (fun n => α n x) atTop (𝓝 (x:ℂ)))
    (v : Y → ℂ) (hv : Continuous v) (hu : ∀ y, v y ^ m ≠ 1)
    (r : Y → Equiv.Perm X) (hf : ∀ i, Continuous (fun y => P.Q.H (v y) (r y i)))
    (g : ℕ → Y → X → ℂ) (hg : ∀ n, Continuous (g n))
    (hs : ∀ n y, Fibres.Solution (Fibres.table b (Coords.value m S (α n) (v y) (hu y))) (g n y))
    (a c : Y) (i : X) (h : Tendsto (fun n => g n a) atTop (𝓝 (P.Q.H (v a) (r a i)))) :
    Tendsto (fun n => g n c) atTop (𝓝 (P.Q.H (v c) (r c i))) := by
  let f : Y → X → X → ℂ := fun y j => P.Q.H (v y) (r y j)
  let t : Y → Fibres.Table X ℂ :=
    fun y => Fibres.table b (Coords.value m S (Coeff Z).subtype (v y) (hu y))
  refine Track.follow (f:=f) hf (fun y => (P.distinct (hu y)).comp (r y).injective)
    hg (Fibres.compatible (t:=t) ?_ hs ?_) a i h c
  · intro k y a hk hy
    apply Fibres.converge
    exact Coords.joint m S _ _ (fun n => α (k n)) (Coeff Z).subtype
      (fun n => v (y n)) (v a) (fun n => Coords.value_poly m S _ _ _)
      (Coords.value_poly m S _ _ _) (fun x => (ha x).comp hk)
      ((hv.tendsto _).comp hy)
  · intro a d hd
    obtain ⟨j,hj⟩ := P.all (v a) (hu a) d hd
    refine ⟨(r a).symm j,?_⟩
    simp only [f,Equiv.apply_symm_apply,hj]

end Template
end Radial
end Cover
end RH
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
namespace RH
variable {D : Type u} [NormedRing D] [NormedAlgebra ℂ D] [CompleteSpace D] [NormOneClass D]
open Complex Real MeasureTheory
open scoped Interval
variable {a b r d M : ℝ} {w : ℂ} {f : ℂ → D}

namespace Cover
open Slit Matrix
variable {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]

namespace Radial
variable {m : ℕ} [NeZero m] {z : ℂ}

open Module
namespace Template
variable {σ : Index m → Equiv.Perm X} {Z : Finset ℂ} {S U : Type u}
    [CommRing S] [Algebra (Polynomial (Coeff Z)) S]
    [IsLocalization.Away ((Polynomial.X : Polynomial (Coeff Z))^m-1) S]
    [CommRing U] [Algebra S U] {b : Basis X S U}
    (P : Template σ Z S U b)

open scoped TensorProduct

variable [Algebra.FormallyEtale S U]
variable {K : Type u} [Field K] (T : Type u) [CommRing T] [Algebra (Polynomial K) T]
    [IsLocalization.Away ((Polynomial.X : Polynomial K)^m-1) T]

include P in
theorem specialize (e : K →+* ℂ) (f : Coeff Z →+* K) :
    ∃ B : Type u, ∃ _ : CommRing B, ∃ _ : Algebra T B,
      Module.Finite T B ∧ Module.Free T B ∧ Algebra.Etale T B ∧
      ∃ b₀ : Basis X T B,
        Fibres.Split (Fibres.table b₀ (Coords.value m T (RingHom.id K) 0 (Coords.origin m _))) ∧
        ∀ z (hz : z^m ≠ 1),
          Fibres.table b₀ (Coords.value m T e z hz) =
          Fibres.table b (Coords.value m S (e.comp f) z hz) := by
  letI : IsNoetherianRing T := IsLocalization.isNoetherianRing
    (Submonoid.powers ((Polynomial.X : Polynomial K)^m-1)) T inferInstance
  letI := (Coords.change m S T f).toAlgebra
  obtain ⟨h₁,h₂,h₃⟩ := Spread.etale S b T
  refine ⟨T ⊗[S] U,inferInstance,inferInstance,h₁,h₂,h₃,b.baseChange T,?_,?_⟩
  · rw [Fibres.lower]
    change Fibres.Split (Fibres.table b ((Coords.value m T (RingHom.id K) _ _).comp
      (Coords.change m S T f)))
    rw [Coords.value_change,RingHom.id_comp]
    exact Fibres.preserve b
      (Coords.origin_preserved m S f e (Coeff Z).subtype (Coeff Z).subtype_injective) P.split
  · intro z hz
    rw [Fibres.lower]
    exact congrArg (Fibres.table b) (Coords.value_change m S T f e z hz)

end Template
end Radial
end Cover
end RH
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
namespace RH
variable {D : Type u} [NormedRing D] [NormedAlgebra ℂ D] [CompleteSpace D] [NormOneClass D]
open Complex Real MeasureTheory
open scoped Interval
variable {a b r d M : ℝ} {w : ℂ} {f : ℂ → D}

namespace Cover
open Slit Matrix
variable {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]

namespace Radial
variable {m : ℕ} [NeZero m] {z : ℂ}

theorem ray (h : 1 < (z^m).re) (e : (z^m).im = 0) :
    1 < (z / (sector m z).val).re ∧ (z / (sector m z).val).im = 0 := by
  have hz : z ≠ 0 := by
    rintro rfl
    simp [zero_pow (NeZero.ne m)] at h
    exact not_lt.mpr zero_le_one h
  have he : ((z^m).re : ℂ) = z^m := by simpa [e] using Complex.re_add_im (z^m)
  have hp := lt_trans zero_lt_one h
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr (NeZero.pos _)
  rw [sector_val m hz,div_div_eq_mul_div,mul_div_cancel_left₀ _ hz,root,←he,
    ←Complex.ofReal_log hp.le,←Complex.ofReal_natCast,←Complex.ofReal_div,←Complex.ofReal_exp]
  exact ⟨Real.one_lt_exp_iff.mpr (div_pos (Real.log_pos h) hm),rfl⟩

theorem central (h : ∀ i : Index m, (z / i.val).re < 1 ∨ (z/i.val).im ≠ 0)
    {σ : Index m → Equiv.Perm X} (P : Frame (star σ)) (a : z^m ≠ 1) (x : X) :
    ContinuousAt (fun w => P.H w x) z := by
  have he (w : ℂ) : (star σ).read z w = 1 := by
    apply if_neg
    rintro ⟨h₁,h₂,-⟩
    exact (h (sector m z)).elim (not_lt_of_ge (ray h₁ h₂).1.le) (fun hn => hn (ray h₁ h₂).2)
  apply continuousAt_pi.mpr
  intro j
  simpa only [he,Equiv.Perm.one_apply] using (P.good.2 z (smooth σ a) x j).continuousAt

def cross (i : Index m) (t : ℝ) := (2 + (t:ℂ) * I) * i.val

theorem cross_continuous (i : Index m) : Continuous (cross i) :=
  (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).mul continuous_const

theorem cross_axis (i : Index m) (t : ℝ) : (cross i t/i.val).im = t := by
  have h : i.val ≠ 0 := fun e => by
    have := pow_index i
    simp [e,zero_pow (NeZero.ne m)] at this
  rw [cross,mul_div_cancel_right₀ _ h]
  simp

theorem cross_pow (i : Index m) (t : ℝ) :
    cross i t ^ m = (2+(t:ℂ)*I)^m := by rw [cross,mul_pow,pow_index,mul_one]

theorem cross_center (i : Index m) :
    cross i 0 ^ m ≠ 1 ∧ (1 < (cross i 0^m).re ∧ (cross i 0^m).im = 0) ∧
    sector m (cross i 0) = i := by
  have hp : 1 < (2:ℝ)^m := one_lt_pow₀ one_lt_two (NeZero.ne m)
  have he : cross i 0^m = ((2:ℝ)^m : ℝ) := by simp [cross_pow]
  refine ⟨fun h => hp.ne (Complex.ofReal_injective (by rw [Complex.ofReal_one,←he,h])),
    by rw [he];exact ⟨hp,rfl⟩,?_⟩
  have hn : cross i 0 ≠ 0 := by
    intro h
    rw [h,zero_pow (NeZero.ne m)] at he
    exact (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hp).ne') he.symm
  apply Subtype.ext
  have hm : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [sector_val m hn,he,root,←Complex.ofReal_log (zero_lt_one.trans hp).le,
    ←Complex.ofReal_natCast,←Complex.ofReal_div,←Complex.ofReal_exp,Real.log_pow,
    mul_div_cancel_left₀ _ hm,Real.exp_log (by norm_num)]
  simp [cross]

end Radial
end Cover

end RH
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
namespace RH
variable {D : Type u} [NormedRing D] [NormedAlgebra ℂ D] [CompleteSpace D] [NormOneClass D]
open Complex Real MeasureTheory
open scoped Interval
variable {a b r d M : ℝ} {w : ℂ} {f : ℂ → D}

namespace Cover
open Slit Matrix
variable {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]

namespace Radial
variable {m : ℕ} [NeZero m] {z : ℂ}

theorem cross_sign (i : Index m) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 < (cross i t^m).im ↔ 0 < t := by
  let f := fun t : ℝ => (2:ℂ) + t * I
  let g := fun t => ∑ k ∈ Finset.range m, f t ^ k * 2^(m-1-k)
  have hc : Continuous g := continuous_finset_sum _ (fun k _ =>
    (((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).pow _).mul
      continuous_const))
  have hpos : 0 < (g 0).re := by
    unfold g
    rw [Complex.re_sum]
    apply Finset.sum_pos _ ⟨0,Finset.mem_range.mpr (NeZero.pos m)⟩
    intro k _
    have he : f 0 ^ k * 2 ^ (m - 1 - k) = ((2^k * 2 ^ (m - 1 - k) : ℝ) : ℂ) := by simp [f]
    rw [he,Complex.ofReal_re]
    positivity
  filter_upwards [(Complex.continuous_re.comp hc).continuousAt.eventually
    (lt_mem_nhds hpos)] with t ht
  change 0 < (g t).re at ht
  have he : g t * (f t - 2) = f t ^ m - 2^m := geom_sum₂_mul (f t) 2 m
  have hz : ((2:ℂ)^m).im = 0 := by
    have e : (2:ℂ)^m = ((2^m : ℝ) : ℂ) := by simp
    rw [e];rfl
  have hh := congrArg Complex.im he
  rw [Complex.sub_im,hz,sub_zero,show f t - 2 = t * I by simp [f],←mul_assoc,
    Complex.mul_I_im,mul_comm,Complex.re_ofReal_mul] at hh
  rw [cross_pow,show (2 + t * I) = f t from rfl,←hh]
  exact mul_pos_iff_of_pos_right ht

theorem crossing (σ : Index m → Equiv.Perm X) (P : Frame (star σ)) (i : Index m)
    (D : Set ℂ) (hD : D ∈ 𝓝 (cross i 0)) :
    ∃ r : ℝ, 0 < r ∧ closedBall (cross i 0) r ⊆ D ∧
      let ρ := (star σ).read (cross i 0)
      (∀ x, ContinuousOn (fun w => P.H w (ρ w x)) (closedBall (cross i 0) r)) ∧
      (∃ a ∈ closedBall (cross i 0) r, (a/i.val).im < 0 ∧ ρ a = 1) ∧
      ∃ b ∈ closedBall (cross i 0) r, 0 < (b/i.val).im ∧ ρ b = σ i := by
  let q := cross i 0
  let ρ := (star σ).read q
  have hq := cross_center i
  have he : ∀ᶠ w in 𝓝 q, ∀ x, ContinuousAt (fun z => P.H z (ρ z x)) w := by
    apply eventually_all.mpr
    intro x
    simp only [continuousAt_pi]
    exact eventually_all.mpr fun y =>
      (P.good.2 q (smooth σ hq.1) x y).eventually_continuousAt
  obtain ⟨r,hr,hh⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ((eventually_mem_set.mpr hD).and he)
  refine ⟨r,hr,fun z h => (hh h).1,fun x z h => ((hh h).2 x).continuousWithinAt,?_⟩
  have hu := (cross_continuous i).continuousAt.eventually
    (eventually_mem_set.mpr (closedBall_mem_nhds q hr))
  obtain ⟨a,ha,ha',ha''⟩ := (hu.and (cross_sign i)).exists_lt
  obtain ⟨b,hb,hb',hb''⟩ := (hu.and (cross_sign i)).exists_gt
  refine ⟨⟨_,ha',(cross_axis i a).trans_lt ha,?_⟩,⟨_,hb',hb.trans_eq (cross_axis i b).symm,?_⟩⟩
  · exact if_neg (fun h => (not_lt.mpr ha.le) (ha''.mp h.2.2))
  · exact (if_pos ⟨hq.2.1.1,hq.2.1.2,hb''.mpr hb⟩).trans (congrArg σ hq.2.2)

end Radial
end Cover

end RH
end BUFM.PoleProof
end
#print axioms BUFM.PoleProof.RH.Cover.Radial.Template.carry
#print axioms BUFM.PoleProof.RH.Cover.Radial.Template.specialize
#print axioms BUFM.PoleProof.RH.Cover.Radial.crossing

end


-- PencilRHCycleTransport
section


set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
namespace RH
variable {D : Type u} [NormedRing D] [NormedAlgebra ℂ D] [CompleteSpace D] [NormOneClass D]
open Complex Real MeasureTheory
open scoped Interval
variable {a b r d M : ℝ} {w : ℂ} {f : ℂ → D}

namespace Cover
open Slit Matrix
variable {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]

namespace Radial
variable {m : ℕ} [NeZero m] {z : ℂ}

open Module
namespace Template
variable {σ : Index m → Equiv.Perm X} {Z : Finset ℂ} {S U : Type u}
    [CommRing S] [Algebra (Polynomial (Coeff Z)) S]
    [IsLocalization.Away ((Polynomial.X : Polynomial (Coeff Z))^m-1) S]
    [CommRing U] [Algebra S U] {b : Basis X S U}
    (P : Template σ Z S U b)

variable (α : ℕ → Coeff Z →+* ℂ)
    (ha : ∀ x, Tendsto (fun n => α n x) atTop (𝓝 (x:ℂ)))
    {C D : Set ℂ}

variable (m) in
structure Sections (b : Basis X S U) (α : ℕ → Coeff Z →+* ℂ)
    (C : Set ℂ) (f : ℕ → C → X → ℂ) : Prop where
  away : ∀ z : C, z.val^m ≠ 1
  continuous : ∀ n, Continuous (f n)
  sol : ∀ n (z : C), Fibres.Solution
    (Fibres.table b (Coords.value m S (α n) z.val (away z))) (f n z)


include ha in
theorem follow_central [PathConnectedSpace C]
    (hc : ∀ z : C, ∀ i : Index m, (z.val/i.val).re < 1 ∨ (z.val/i.val).im ≠ 0)
    {f : ℕ → C → X → ℂ} (hf : Sections m b α C f)
    (a d : C) (x : X) (hs : Tendsto (fun n => f n a) atTop (𝓝 (P.Q.H a.val x))) :
    Tendsto (fun n => f n d) atTop (𝓝 (P.Q.H d.val x)) := by
  let w := (PathConnectedSpace.joined a d).somePath
  have hv := continuous_subtype_val.comp w.continuous
  have ht (i : X) : Continuous fun t => P.Q.H (w t).val i :=
    continuous_iff_continuousAt.mpr fun t =>
      (central (hc (w t)) P.Q (hf.away (w t)) i).comp (f:=fun t => (w t).val)
        hv.continuousAt
  have hh := P.carry α ha (fun t => (w t).val) hv (fun t => hf.away (w t))
    (fun _ => 1) ht (fun n t => f n (w t)) (fun n => (hf.continuous n).comp w.continuous)
    (fun n t => hf.sol n (w t)) 0 1 x
  simpa only [Path.source,Path.target,Equiv.Perm.one_apply] using
    hh (by simpa only [Path.source,Equiv.Perm.one_apply] using hs)

include ha in
theorem follow_arc {g : ℕ → D → X → ℂ} (hg : Sections m b α D g)
    (i : Index m) (hD : D ∈ 𝓝 (cross i 0)) (x : X) :
    ∃ a d : D, (a.val/i.val).im < 0 ∧ 0 < (d.val/i.val).im ∧
      (Tendsto (fun n => g n a) atTop (𝓝 (P.Q.H a.val x)) →
       Tendsto (fun n => g n d) atTop (𝓝 (P.Q.H d.val (σ i x)))) := by
  obtain ⟨r,hr,hd,hc,⟨a,ha',h₁,h₁'⟩,d,hd',h₂,h₂'⟩ := crossing σ P.Q i D hD
  let Y := closedBall (cross i 0) r
  letI : CompactSpace Y := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  letI : PreconnectedSpace Y := isPreconnected_iff_preconnectedSpace.mp
    (convex_closedBall _ _).isPreconnected
  let f : Y → D := fun y => ⟨y.val,hd y.prop⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  refine ⟨f ⟨a,ha'⟩, f ⟨d,hd'⟩, h₁,h₂,?_⟩
  have hh := P.carry α ha (fun y : Y => y.val) continuous_subtype_val
    (fun y => hg.away (f y)) (fun y => (star σ).read (cross i 0) y.val)
    (fun j => (hc j).restrict) (fun n y => g n (f y))
    (fun n => (hg.continuous n).comp hf) (fun n y => hg.sol n (f y))
    ⟨a,ha'⟩ ⟨d,hd'⟩ x
  simpa only [h₁',h₂',Equiv.Perm.one_apply] using hh

end Template
end Radial
end Cover
end RH
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
namespace RH
variable {D : Type u} [NormedRing D] [NormedAlgebra ℂ D] [CompleteSpace D] [NormOneClass D]
open Complex Real MeasureTheory
open scoped Interval
variable {a b r d M : ℝ} {w : ℂ} {f : ℂ → D}

namespace Cover
open Slit Matrix
variable {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]

namespace Radial
variable {m : ℕ} [NeZero m] {z : ℂ}

open Module
namespace Template
variable {σ : Index m → Equiv.Perm X} {Z : Finset ℂ} {S U : Type u}
    [CommRing S] [Algebra (Polynomial (Coeff Z)) S]
    [IsLocalization.Away ((Polynomial.X : Polynomial (Coeff Z))^m-1) S]
    [CommRing U] [Algebra S U] {b : Basis X S U}
    (P : Template σ Z S U b)

variable (α : ℕ → Coeff Z →+* ℂ)
    (ha : ∀ x, Tendsto (fun n => α n x) atTop (𝓝 (x:ℂ)))
    {C D : Set ℂ}


include P ha in
theorem cycle [PathConnectedSpace C]
    (hc : ∀ z : C, ∀ i : Index m, (z.val/i.val).re < 1 ∨ (z.val/i.val).im ≠ 0)
    (hz : (0:ℂ) ∈ C)
    (i : Index m) (hD : D ∈ 𝓝 (cross i 0)) (x : X) (k : ℕ → X)
    {f h : ℕ → C → X → ℂ} {g : ℕ → D → X → ℂ}
    (hf : Sections m b α C f) (hg : Sections m b α D g) (hh : Sections m b α C h)
    (hstart : ∀ n, f n ⟨0,hz⟩ = Fibres.delta x)
    (hend : ∀ n, h n ⟨0,hz⟩ = Fibres.delta (k n))
    (lower : ∀ z : D, (z.val/i.val).im < 0 →
      ∃ hz : z.val ∈ C, ∀ n, g n z = f n ⟨z.val,hz⟩)
    (upper : ∀ z : D, 0 < (z.val/i.val).im →
      ∃ hz : z.val ∈ C, ∀ n, g n z = h n ⟨z.val,hz⟩) :
    ∀ᶠ n in atTop, k n = σ i x := by
  obtain ⟨a,d,ha',hd,harc⟩ := P.follow_arc α ha hg i hD x
  obtain ⟨ha₀,hl⟩ := lower a ha'
  obtain ⟨hd₀,hu⟩ := upper d hd
  have h₁ := P.follow_central α ha hc hf ⟨0,hz⟩ ⟨a.val,ha₀⟩ x (by
    simp only [hstart,P.start]
    exact tendsto_const_nhds)
  have h₂ := harc (by simpa only [hl] using h₁)
  have h₃ := P.follow_central α ha hc hh ⟨d.val,hd₀⟩ ⟨0,hz⟩ (σ i x)
    (by simpa only [hu] using h₂)
  simp only [hend,P.start] at h₃
  exact Track.anchor (Fibres.delta_inj ℂ) k (σ i x) h₃

end Template
end Radial
end Cover
end RH
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
namespace RH

namespace Coords
open Polynomial
variable {m : ℕ} [NeZero m]

variable {A : Type v} [CommRing A] {B : Type w} [CommRing B]
    (S T : Type u) [CommRing S] [CommRing T]
    [Algebra (Polynomial A) S] [Algebra (Polynomial B) T]
    [IsLocalization.Away ((X : Polynomial A)^m-1) S]
    [IsLocalization.Away ((X : Polynomial B)^m-1) T]

variable {K : Type*} [Field K] (m)

theorem value_of (α : A →+* K) (z : K) (hz : z^m ≠ 1) (φ : S →+* K)
    (hc : ∀ a, φ (algebraMap (Polynomial A) S (C a)) = α a)
    (ht : φ (algebraMap (Polynomial A) S X) = z) :
    φ = value m S α z hz := by
  apply IsLocalization.ringHom_ext (Submonoid.powers ((X : Polynomial A)^m-1))
  apply Polynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply,RingHom.comp_apply,hc,value_poly,eval₂_C]
  · rw [RingHom.comp_apply,RingHom.comp_apply,ht,value_poly,eval₂_X]

theorem value_post {F : Type*} [Field F] (α : A →+* K) (e : K →+* F)
    (z : K) (hz : z^m ≠ 1) (he : e z ^ m ≠ 1) :
    e.comp (value m S α z hz) = value m S (e.comp α) (e z) he := by
  apply value_of
  · intro a
    rw [RingHom.comp_apply,value_poly,eval₂_C,RingHom.comp_apply]
  · rw [RingHom.comp_apply,value_poly,eval₂_X]

theorem value_origin {F : Type*} [Field F] (α : A →+* K) (e : K →+* F) :
    e.comp (value m S α 0 (origin m _)) = value m S (e.comp α) 0 (origin m _) := by
  have h : e 0 ^ m ≠ 1 := by rw [map_zero];exact origin m _
  simpa only [map_zero] using value_post m S α e 0 (origin m _) h

end Coords

end RH
end BUFM.PoleProof
end
#print axioms BUFM.PoleProof.RH.Cover.Radial.Template.cycle

end
