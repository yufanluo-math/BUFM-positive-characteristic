import CoreBatch00284
import CoreBatch00290
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.FieldTheory.Fixed


-- Positive.SteinbergTensor
section



/-! # Embedding a Steinberg factor by fixing the vector away from p -/
noncomputable section
namespace BUFM.Control.Adeles.Grid
open Matrix Module Finset Steinberg
universe u v w
set_option maxHeartbeats 1200000

variable {C : Grid.{u}} {W : C.Shape} {F : Type u} [Field F]
open scoped Classical
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 190000

variable {M Y : Type u} [MulAction C.GroupAt M] {P : Level M Y}
    {S : Set (Y → F)} {T : Translates M} {y : Y → F}
    [Fintype C.V] {η : C.UnitsAtAll →* F}

open Jacquet.Series
variable [TopologicalSpace C.GroupAt] {f : C.GroupAt → F}

variable [IsTopologicalGroup C.GroupAt]

variable {H : Type u} [Group H] [MulAction H M] {U : Subgroup H}
open Topology Filter

open TensorProduct

def levelSpace (P : Level M Y) (V : Submodule F (M → F)) : Set (Y → F) :=
  {y | y ∘ P.π ∈ V}

structure TensorRealization (η : C.UnitsAtAll →* F) (U : Subgroup H)
    (V : Submodule F (M → F)) where
  D : Type u
  [add : AddCommGroup D]
  [mod : Module F D]
  away : U →* Module.End F D
  map : C.special F ⊗[F] D →ₗ[F] (M → F)
  faithful : Function.Injective map
  image : ∀ x, map x ∈ V
  here : ∀ g x v m, map (onSpecial η g x ⊗ₜ[F] v) m = map (x ⊗ₜ[F] v) (g⁻¹ • m)
  there : ∀ (g : U) x v m, map (x ⊗ₜ[F] away g v) m = map (x ⊗ₜ[F] v) (g.val⁻¹ • m)

attribute [instance] TensorRealization.add TensorRealization.mod

namespace TensorRealization
variable {V : Submodule F (M → F)} (D : TensorRealization η U V)
    (hη : ∀ k ∈ allFactors W.K, η (C.determinant k) = 1)
    (ho : IsOpen (allFactors W.K : Set C.GroupAt))
    {v : D.D} (hv : v ≠ 0) (hu : ∀ u : U, D.away u v = v)

def copy (hη : ∀ k ∈ allFactors W.K, η (C.determinant k) = 1)
    (ho : IsOpen (allFactors W.K : Set C.GroupAt)) {v : D.D} (hv : v ≠ 0)
    (hu : ∀ u : U, D.away u v = v) : Copy F W M U where
  η := η
  trivial := hη
  opn := ho
  model := ⟨D.map.comp ((TensorProduct.mk F (C.special F) D.D).flip v),
    D.faithful.comp (fix_vector _ _ hv),fun g x m ↦ D.here g x v m⟩
  away u x m := by
    have he := D.there (u⁻¹) x v m
    rw [hu,Subgroup.coe_inv,inv_inv] at he
    exact he.symm

omit [Fintype C.V] in
theorem subset (P : Level M Y) :
    (D.copy hη ho hv hu).space P ⊆ levelSpace P V := by
  rintro y ⟨x,hx⟩
  have he : D.map (x ⊗ₜ[F] v) = y ∘ P.π := funext hx
  change y ∘ P.π ∈ V
  rw [← he]
  exact D.image _

end TensorRealization

end BUFM.Control.Adeles.Grid

end
end


-- Positive.AwayTensor
section


/-! # Local fixed vectors at the finitely many exceptional places -/
noncomputable section
namespace BUFM.Control.Adeles
open Module
universe u v w
set_option maxHeartbeats 1200000

variable {F I H W : Type u} [Field F] [Group H] [AddCommGroup W] [Module F W]
    {r : H →* Module.End F W}

structure RestrictedTensor (I : Type u) (r : H →* Module.End F W) where
  B : I → Type u
  [add : ∀ i, AddCommGroup (B i)]
  [mod : ∀ i, Module F (B i)]
  rAt : ∀ i, H →* Module.End F (B i)
  ref : ∀ i, B i
  tensor : (∀ i, B i) → W
  nonzero : ∀ x, {i | x i ≠ ref i}.Finite → (∀ i, x i ≠ 0) → tensor x ≠ 0
  equivariant : ∀ x, {i | x i ≠ ref i}.Finite →
    ∀ g, r g (tensor x) = tensor (fun i ↦ rAt i g (x i))

attribute [instance] RestrictedTensor.add RestrictedTensor.mod

namespace RestrictedTensor
variable (D : RestrictedTensor I r)

def Fixed (i : I) (x : D.B i) : Prop :=
  x ≠ 0 ∧ ∀ g, D.rAt i g x = x

theorem fixed {S : Set I} (hs : S.Finite)
    (h : ∀ i ∉ S, D.Fixed i (D.ref i)) (e : ∀ i ∈ S, ∃ x, D.Fixed i x) :
    ∃ x : W, x ≠ 0 ∧ ∀ g, r g x = x := by
  classical
  have hh (i : I) : ∃ x, D.Fixed i x ∧ (i ∉ S → x = D.ref i) := by
    by_cases hi : i ∈ S
    · obtain ⟨x,hx⟩ := e i hi
      exact ⟨x,hx,fun hh ↦ (hh hi).elim⟩
    exact ⟨D.ref i,h i hi,fun _ ↦ rfl⟩
  choose x hx he using hh
  have hf : {i | x i ≠ D.ref i}.Finite :=
    hs.subset fun i hi ↦ Classical.byContradiction fun hn ↦ hi (he i hn)
  exact ⟨D.tensor x,D.nonzero _ hf (fun i ↦ (hx i).1),fun g ↦
    (D.equivariant x hf g).trans (congrArg D.tensor (funext fun i ↦ (hx i).2 g))⟩

end RestrictedTensor
end BUFM.Control.Adeles

end
end


-- Positive.MixedFiniteFibre
section


/-! # Finiteness from a finite fibre with unrelated coefficient universes -/
noncomputable section
namespace BUFM.Series.Separate
open IsLocalRing MvPowerSeries Polar Patch
universe u v
variable {A : Type u} {R B σ : Type v} [CommRing A] [CommRing R] [CommRing B]
    [IsLocalRing A] [IsLocalRing R] [IsLocalRing B] {f : A →+* R}
    {g : R →+* B} [Fintype σ]

section
variable [Algebra A R] [IsLocalHom (algebraMap A R)]

theorem adic_span (V : Submodule A R) (hc : ClosedAt V.toAddSubgroup)
    (h : ∀ x, ∃ y ∈ V, x-y ∈ (maximalIdeal A).map (algebraMap A R)) : V = ⊤ := by
  let I := (maximalIdeal A).map (algebraMap A R)
  have hi : I ≤ maximalIdeal R :=
    Ideal.map_le_iff_le_comap.mpr fun a ha ↦ map_nonunit _ a ha
  apply top_unique
  intro x hm
  clear hm
  apply hc
  intro n
  suffices ∃ y ∈ V, x-y ∈ I^n by
    obtain ⟨y,hy,he⟩ := this
    exact ⟨y,hy,Ideal.pow_right_mono hi n he⟩
  induction n generalizing x with
  | zero => exact ⟨0,V.zero_mem,by rw [pow_zero,Ideal.one_eq_top]; trivial⟩
  | succ n ih =>
    obtain ⟨v,hv,he⟩ := h x
    have he' : x-v ∈ (maximalIdeal A) • (⊤ : Submodule A R) := by
      rw [Ideal.smul_top_eq_map]
      exact he
    suffices ∃ y ∈ V, x-v-y ∈ I^(n+1) by
      obtain ⟨y,hy,hh⟩ := this
      exact ⟨v+y,V.add_mem hv hy,by rwa [← sub_sub]⟩
    refine Submodule.smul_induction_on he' ?_ ?_
    · intro a ha z _
      obtain ⟨y,hy,hh⟩ := @ih z
      refine ⟨a • y,V.smul_mem a hy,?_⟩
      rw [← smul_sub,Algebra.smul_def,pow_succ']
      exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ ha) hh
    · rintro a b ⟨y,hy,he⟩ ⟨z,hz,hf⟩
      exact ⟨y+z,V.add_mem hy hz,by rw [add_sub_add_comm]; exact Submodule.add_mem _ he hf⟩
end

variable [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A] [Finite (ResidueField A)]
    [IsHausdorff (maximalIdeal R) R] [IsLocalHom f]

theorem finite_fibre (h : Finite (R ⧸ Ideal.map f (maximalIdeal A))) : f.Finite := by
  letI := f.toAlgebra
  haveI : IsLocalHom (algebraMap A R) := ‹IsLocalHom f›
  let I := Ideal.map f (maximalIdeal A)
  letI : Fintype (R ⧸ I) := Fintype.ofFinite _
  let e := Fintype.equivFin (R ⧸ I)
  let π := Ideal.Quotient.mk I
  obtain ⟨v,hv⟩ := (Ideal.Quotient.mk_surjective (I := I)).hasRightInverse
  let y := v ∘ e.symm
  refine Module.Finite.mk (Submodule.fg_iff_exists_fin_generating_family.mpr ⟨_,y,
    adic_span _ (closed_span y) ?_⟩)
  intro x
  refine ⟨y (e (π x)),Submodule.subset_span (Set.mem_range_self _),Ideal.Quotient.eq.mp ?_⟩
  unfold y
  rw [Function.comp_apply,Equiv.symm_apply_apply]
  exact (hv (π x)).symm

theorem finite_radical [IsNoetherianRing R] [Finite (ResidueField R)]
    (h : maximalIdeal R ≤ (Ideal.map f (maximalIdeal A)).radical) : f.Finite := by
  obtain ⟨n,hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg h (IsNoetherian.noetherian _)
  haveI : Finite (R ⧸ maximalIdeal R) := ‹Finite (ResidueField R)›
  haveI := Ideal.finite_quotient_pow (IsNoetherian.noetherian (maximalIdeal R)) n
  exact finite_fibre (Finite.of_surjective _ (Ideal.Quotient.factor_surjective hn))

end BUFM.Series.Separate

end
end


-- Positive.ResidueQuadraticNorm
section




/-! # The norm of a quadratic residue field, including characteristic two -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace Hermitian
variable {k R E : Type u} [Field k] [CommRing R] [IsLocalRing R] [Field E]
    {σ : R ≃+* R} {x y u a b : R}

variable [Algebra k E] [Finite E]

theorem residue_norm [FiniteDimensional k E] [IsGalois k E]
    (d : finrank k E = 2) (τ : E ≃ₐ[k] E) (ht : τ ≠ 1) (c : k) :
    ∃ x : E, x * τ x = algebraMap k E c := by
  classical
  obtain ⟨x,rfl⟩ := FiniteField.norm_surjective k E c
  have he : ({τ,1} : Finset (E ≃ₐ[k] E)) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ,IsGalois.card_aut_eq_finrank,d]
    simp [ht]
  refine ⟨x,?_⟩
  rw [Algebra.norm_eq_prod_automorphisms,← he,Finset.prod_insert
    (show τ ∉ ({1} : Finset (E ≃ₐ[k] E)) by simpa using ht),Finset.prod_singleton]
  exact mul_comm _ _

omit [Finite E] in
theorem trace_value (τ : E ≃ₐ[k] E) (ht : τ ≠ 1) : ∃ x : E, x + τ x ≠ 0 := by
  by_contra! h
  have h₂ : (1 : E) + 1 = 0 := by simpa using h 1
  apply ht
  ext z
  change τ z = z
  apply add_left_cancel (a := z)
  rw [h]
  simpa [add_mul] using (congrArg (fun x ↦ x*z) h₂).symm

end Hermitian
end BUFM.PositiveBG

end
end


-- Positive.TraceOneCorrection
section




/-! # The fixed small root of a quadratic correction, without dividing by two -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace Hermitian
variable {k R E : Type u} [Field k] [CommRing R] [IsLocalRing R] [Field E]
    {σ : R ≃+* R} {x y u a b : R}

open Polynomial

theorem quadratic [IsAdicComplete (maximalIdeal R) R] (ha : residue R a = 0) :
    ∃ t : R, residue R t = 0 ∧ t^2 + t = a := by
  let f : R[X] := X^2 + (X - C a)
  have hm : f.Monic := monic_X_pow_add (by rw [degree_X_sub_C]; norm_num)
  have he : f.eval 0 ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff]
    simp only [f,eval_add,eval_pow,eval_X,eval_sub,eval_C,map_add,map_sub,map_pow,map_zero,ha]
    simp
  have hd : IsUnit (residue R (f.derivative.eval 0)) := by
    simp [f,derivative_X_sq]
  obtain ⟨t,ht,hr⟩ := HenselianRing.is_henselian (I:=maximalIdeal R) f hm 0 he hd
  refine ⟨t,by simpa [residue_eq_zero_iff] using hr,?_⟩
  simpa [IsRoot,f,← add_sub_assoc,sub_eq_zero] using ht

theorem unique_quadratic (hx : residue R x = 0) (hy : residue R y = 0)
    (he : x^2 + x = y^2 + y) : x = y := by
  have h : IsUnit (x+y+1) := (residue_ne_zero_iff_isUnit _).mp (by simp [hx,hy])
  apply sub_eq_zero.mp
  apply h.mul_right_cancel
  rw [zero_mul,show (x-y)*(x+y+1) = (x^2+x) - (y^2+y) by ring,he,sub_self]

theorem fixed_quadratic [IsAdicComplete (maximalIdeal R) R] (ha : residue R a = 0)
    (h : σ a = a) : ∃ t : R, σ t = t ∧ t^2 + t = a := by
  obtain ⟨t,ht,he⟩ := quadratic ha
  refine ⟨t,unique_quadratic ?_ ht ?_,he⟩
  · change residue R (σ.toRingHom t) = 0
    by_contra hn
    have hu := (residue_ne_zero_iff_isUnit _).mp hn
    have hu' : IsUnit t := by simpa using (show IsUnit (σ t) from hu).map σ.symm
    exact (residue_ne_zero_iff_isUnit _).mpr hu' ht
  rw [← map_pow,← map_add,he,h]

end Hermitian
end BUFM.PositiveBG

end
end


-- Positive.UnitNormCorrection
section


/-! # Lifting a unit norm with a trace-one direction -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace Hermitian
variable {k R E : Type u} [Field k] [CommRing R] [IsLocalRing R] [Field E]
    {σ : R ≃+* R} {x y u a b : R}

omit [IsLocalRing R] in
theorem fixed_div (hu : IsUnit a) (ha : σ a = a) (hb : σ b = b) :
    ∃ t, σ t = t ∧ a * t = b := by
  obtain ⟨t,ht⟩ := (show a ∣ b from hu.dvd)
  refine ⟨t,hu.mul_left_cancel ?_,ht.symm⟩
  nth_rw 1 [← ha]
  rw [← map_mul,← ht,hb]

theorem unit_of_trace (h : Function.Involutive σ) (hu : u + σ u = 1) : IsUnit u := by
  rcases isUnit_or_isUnit_of_isUnit_add (show IsUnit (u + σ u) by rw [hu]; exact isUnit_one) with a|a
  · exact a
  simpa only [h u] using a.map σ

theorem lift_norm [IsAdicComplete (maximalIdeal R) R]
    (h : Function.Involutive σ) (hu : u + σ u = 1)
    (ha : σ a = a) (hunit : IsUnit a) (hx : residue R (x * σ x) = residue R a) :
    ∃ z : R, z * σ z = a := by
  have h₁ : IsUnit (x * σ x) := (residue_ne_zero_iff_isUnit _).mp
    (hx ▸ (residue_ne_zero_iff_isUnit _).mpr hunit)
  have h₂ : σ (x * σ x) = x * σ x := by rw [map_mul,h x,mul_comm]
  obtain ⟨δ,hδ,eδ⟩ := fixed_div h₁ h₂ (show σ (a - x * σ x) = _ by rw [map_sub,ha,h₂])
  have hδ₀ : residue R δ = 0 := by
    apply mul_left_cancel₀ ((residue_ne_zero_iff_isUnit _).mpr h₁)
    rw [← map_mul,eδ,map_sub,hx,sub_self,mul_zero]
  have h₃ : σ (u * σ u) = u * σ u := by rw [map_mul,h u,mul_comm]
  have hc : σ (u * σ u * δ) = u * σ u * δ := by rw [map_mul,h₃,hδ]
  obtain ⟨t,ht,et⟩ := fixed_quadratic (by rw [map_mul,hδ₀,mul_zero]) hc
  have hou := unit_of_trace h hu
  obtain ⟨v,hv,ev⟩ := fixed_div (hou.mul (hou.map σ)) h₃ ht
  have he : v^2 * (u * σ u) + v = δ := by
    apply (hou.mul (hou.map σ)).mul_left_cancel
    rw [← et,← ev]
    ring
  refine ⟨x * (1 + v * u),?_⟩
  rw [map_mul,map_add,map_one,map_mul,hv]
  calc
    _ = x * σ x * (1 + v * (u + σ u) + v^2 * (u * σ u)) := by ring
    _ = a := by rw [hu,mul_one,add_assoc,add_comm v,he,mul_add,mul_one,eδ]; ring

end Hermitian
end BUFM.PositiveBG

end
end


-- Positive.UnramifiedHermitian
section


/-! # Integral hyperbolic coordinates for an unramified quadratic extension -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace Hermitian
variable {k R E : Type u} [Field k] [CommRing R] [IsLocalRing R] [Field E]
    {σ : R ≃+* R} {x y u a b : R}

/-- Only ring-theoretic consequences of unramifiedness at an inert place. -/
structure Inert (k R : Type u) [Field k] [CommRing R] [IsLocalRing R]
    (σ : R ≃+* R) [Algebra k (ResidueField R)] where
  involution : Function.Involutive σ
  degree : finrank k (ResidueField R) = 2
  τ : ResidueField R ≃ₐ[k] ResidueField R
  nontrivial : τ ≠ 1
  reduce : ∀ x, residue R (σ x) = τ (residue R x)

namespace Inert
variable [Algebra k (ResidueField R)] (h : Inert k R σ)

include h in
theorem trace_one : ∃ u, u + σ u = 1 := by
  obtain ⟨x,hx⟩ := trace_value h.τ h.nontrivial
  obtain ⟨a,rfl⟩ := residue_surjective x
  have ha : IsUnit (a + σ a) := (residue_ne_zero_iff_isUnit _).mp
    (by rw [map_add,h.reduce]; exact hx)
  have he : σ (a + σ a) = a + σ a := by rw [map_add,h.involution a,add_comm]
  obtain ⟨v,hv,ev⟩ := fixed_div ha he (map_one _)
  exact ⟨a*v,by rw [map_mul,hv,← add_mul,ev]⟩

include h in
theorem norm [Finite (ResidueField R)] [IsAdicComplete (maximalIdeal R) R]
    (ha : σ a = a) (hu : IsUnit a) (b : k)
    (hb : residue R a = algebraMap k (ResidueField R) b) : ∃ z : R, z * σ z = a := by
  haveI : FiniteDimensional k (ResidueField R) :=
    FiniteDimensional.of_finrank_pos (by rw [h.degree]; exact Nat.two_pos)
  obtain ⟨x,hx⟩ := residue_norm h.degree h.τ h.nontrivial b
  obtain ⟨y,rfl⟩ := residue_surjective x
  obtain ⟨u,ht⟩ := h.trace_one
  exact lift_norm (x:=y) h.involution ht ha hu (by rw [map_mul,h.reduce,hx,hb])

include h in
theorem minus_one [Finite (ResidueField R)] [IsAdicComplete (maximalIdeal R) R] :
    ∃ z : R, z * σ z = -1 :=
  h.norm (by simp) (by simp) (-1) (by simp)

end Inert

end Hermitian
end BUFM.PositiveBG

end
end


-- Positive.IntegralHyperbolicPlane
section







/-! # A unimodular hyperbolic pair inside the standard Hermitian plane -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace Hermitian
variable {k R E : Type u} [Field k] [CommRing R] [IsLocalRing R] [Field E]
    {σ : R ≃+* R} {x y u a b : R}

variable {ι : Type v} [Fintype ι] [DecidableEq ι]

def gram (σ : R ≃+* R) (M : Matrix ι ι R) : Matrix ι ι R := (M.map σ)ᵀ * M

def plane (R : Type u) [CommRing R] : Matrix (Fin 2) (Fin 2) R := !![0,1;1,0]

def columns (u z : R) := !![1,1-u;z,-u*z]

omit [IsLocalRing R] in
theorem unimodular {z : R} (h : z * σ z = -1) (u : R) : IsUnit (columns u z) := by
  apply (isUnit_iff_isUnit_det _).mpr
  have he : (columns u z).det = -z := by
    simp [columns,det_fin_two]
    ring
  rw [he]
  exact isUnit_iff_exists_inv.mpr ⟨σ z,by rw [neg_mul,h,neg_neg]⟩

omit [IsLocalRing R] in
theorem hyperbolic {z : R} (h : z * σ z = -1) (ht : u + σ u = 1) :
    gram σ (columns u z) = plane R := by
  have hu : σ u = 1 - u := eq_sub_of_add_eq' ht
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gram,plane,columns,mul_apply,Fin.sum_univ_two,hu]
  · linear_combination h
  · linear_combination -u * h
  · linear_combination (u-1) * h
  · linear_combination (1-u) * u * h

theorem Inert.plane_basis [Algebra k (ResidueField R)] [Finite (ResidueField R)]
    [IsAdicComplete (maximalIdeal R) R] (h : Inert k R σ) :
    ∃ A : GL (Fin 2) R, gram σ A.val = plane R := by
  obtain ⟨z,hz⟩ := h.minus_one
  obtain ⟨u,hu⟩ := h.trace_one
  exact ⟨(unimodular hz u).unit,hyperbolic hz hu⟩

end Hermitian
end BUFM.PositiveBG

end
end


-- Positive.HyperbolicBlocks
section




/-! # Orthogonal sums and transport of Hermitian bases -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace Hermitian
variable {k R E : Type u} [Field k] [CommRing R] [IsLocalRing R] [Field E]
    {σ : R ≃+* R} {x y u a b : R}

variable {m n : ℕ}

def append (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (m+n)) (Fin (m+n)) R :=
  reindexAlgEquiv R R finSumFinEquiv (fromBlocks A 0 0 B)

omit [IsLocalRing R] in
theorem append_unit {A : Matrix (Fin m) (Fin m) R} {B : Matrix (Fin n) (Fin n) R}
    (hA : IsUnit A) (hB : IsUnit B) : IsUnit (append A B) := by
  unfold append
  apply IsUnit.map
  rw [isUnit_iff_isUnit_det,det_fromBlocks_zero₂₁]
  exact ((isUnit_iff_isUnit_det _).mp hA).mul ((isUnit_iff_isUnit_det _).mp hB)

omit [IsLocalRing R] in
theorem append_gram (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) R) :
    gram σ (append A B) = append (gram σ A) (gram σ B) := by
  let e := reindexAlgEquiv R R (@finSumFinEquiv m n)
  have he : gram σ (append A B) = e (gram σ (fromBlocks A 0 0 B)) := by
    unfold gram
    rw [map_mul]
    rfl
  rw [he]
  have hz {α β : Type} : (0 : Matrix α β R).map σ = 0 :=
    Matrix.map_zero _ (map_zero _)
  unfold gram
  simp only [fromBlocks_map,hz,fromBlocks_transpose,transpose_zero,fromBlocks_multiply,
    Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add]
  rfl

def hyperbolicForm (R : Type u) [CommRing R] : (n : ℕ) → Matrix (Fin n) (Fin n) R
  | 0 => 1
  | 1 => 1
  | n+2 => append (hyperbolicForm R n) (plane R)

theorem Inert.quasi_split [Algebra k (ResidueField R)] [Finite (ResidueField R)]
    [IsAdicComplete (maximalIdeal R) R] (h : Inert k R σ) (n : ℕ) :
    ∃ A : GL (Fin n) R, gram σ A.val = hyperbolicForm R n := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨1,by simp [gram,hyperbolicForm,Matrix.map_one _ (map_zero σ) (map_one σ)]⟩
  | one => exact ⟨1,by simp [gram,hyperbolicForm,Matrix.map_one _ (map_zero σ) (map_one σ)]⟩
  | more n ih _ =>
    obtain ⟨A,hA⟩ := ih
    obtain ⟨B,hB⟩ := h.plane_basis
    refine ⟨(append_unit A.isUnit B.isUnit).unit,?_⟩
    rw [IsUnit.unit_spec,append_gram,hA,hB,hyperbolicForm]

end Hermitian
end BUFM.PositiveBG

end
end


-- Positive.HermitianPoints
section


/-! # Points of the integral unitary group of the identity form -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace Hermitian
variable {R O : Type u} [CommRing R] [CommRing O] {σ : R ≃+* R}
    {ι : Type v} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι R}

def adj (σ : R ≃+* R) (A : Matrix ι ι R) := (σ.toRingHom.mapMatrix A)ᵀ

theorem adj_one : adj σ (1 : Matrix ι ι R) = 1 := by
  rw [adj,map_one,transpose_one]

theorem adj_mul : adj σ (A * B) = adj σ B * adj σ A := by
  rw [adj,map_mul,transpose_mul]; rfl

def matrices (σ : R ≃+* R) (ι : Type v) [Fintype ι] [DecidableEq ι] :
    Submonoid (Matrix ι ι R) where
  carrier := {A | adj σ A * A = 1}
  one_mem' := by change adj σ (1 : Matrix ι ι R) * 1 = 1; rw [adj_one,one_mul]
  mul_mem' {A B} ha hb := by
    change adj σ (A * B) * (A * B) = 1
    rw [adj_mul,Matrix.mul_assoc,← Matrix.mul_assoc (adj σ A),
      show adj σ A * A = 1 from ha,one_mul]
    exact hb

theorem adj_adj (h : Function.Involutive σ) (A : Matrix ι ι R) : adj σ (adj σ A) = A := by
  ext i j
  exact h (A i j)

theorem adj_mem (h : Function.Involutive σ) (A : matrices σ ι) :
    adj σ A.val ∈ matrices σ ι := by
  change adj σ (adj σ A.val) * adj σ A.val = 1
  rw [adj_adj h,Matrix.mul_eq_one_comm]
  exact A.prop

def pointsGroup (h : Function.Involutive σ) : Group (matrices σ ι) where
  inv A := ⟨adj σ A.val,adj_mem h A⟩
  inv_mul_cancel A := Subtype.ext A.prop

theorem inGL (A : matrices σ ι) : IsUnit A.val :=
  Matrix.isUnit_of_left_inverse (show adj σ A.val * A.val = 1 from A.prop)

end Hermitian
end BUFM.PositiveBG

end
end


-- Positive.CompactHermitianPoints
section



/-! # Compactness of the integral unitary group -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace Hermitian
variable {R O : Type u} [CommRing R] [CommRing O] {σ : R ≃+* R}
    {ι : Type v} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι R}

variable [TopologicalSpace R] [IsTopologicalRing R]

omit [IsTopologicalRing R] in
theorem continuous_adj (h : Continuous σ) :
    Continuous (adj (ι:=ι) σ) := by
  have hc : Continuous (fun A : Matrix ι ι R ↦ A.map σ) :=
    continuous_id.matrix_map h
  exact hc.matrix_transpose

theorem continuous_product :
    ContinuousMul (matrices σ ι) := by infer_instance

theorem compact [CompactSpace R] [T2Space R] (h : Continuous σ) :
    CompactSpace (matrices σ ι) := by
  haveI : CompactSpace (Matrix ι ι R) := inferInstanceAs (CompactSpace (ι → ι → R))
  have hc : IsClosed (matrices σ ι : Set (Matrix ι ι R)) :=
    isClosed_eq ((continuous_adj h).mul continuous_id) continuous_const
  exact isCompact_iff_compactSpace.mp hc.isCompact

end Hermitian
end BUFM.PositiveBG

end
end


-- Positive.SplitHermitianPoints
section


/-! # The split projection and the opposite inverse transpose -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace Hermitian
variable {R O : Type u} [CommRing R] [CommRing O] {σ : R ≃+* R}
    {ι : Type v} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι R}

abbrev exchange (O : Type u) [CommRing O] : O × O ≃+* O × O := RingEquiv.prodComm

def split (O : Type u) [CommRing O] (ι : Type v) [Fintype ι] [DecidableEq ι] :
    matrices (exchange O) ι →* GL ι O where
  toFun A := GeneralLinearGroup.map (RingHom.fst O O) (inGL A).unit
  map_one' := by
    change GeneralLinearGroup.map (RingHom.fst O O) _ = _
    have he : (inGL (1 : matrices (exchange O) ι)).unit = 1 := Units.ext rfl
    rw [he,map_one]
  map_mul' A B := by
    have he : (inGL (A*B)).unit = (inGL A).unit * (inGL B).unit := Units.ext rfl
    rw [he,map_mul]

theorem opposite (A : matrices (exchange O) ι) :
    (RingHom.snd O O).mapMatrix A.val = (split O ι A).invᵀ := by
  have ha : ((RingHom.snd O O).mapMatrix A.val)ᵀ = (split O ι A).inv := by
    apply Units.eq_inv_of_mul_eq_one_right (u := split O ι A)
    rw [show (split O ι A).val = (RingHom.fst O O).mapMatrix A.val from rfl]
    change (RingHom.fst O O).mapMatrix (adj (exchange O) A.val) * _ = _
    rw [← map_mul,show adj (exchange O) A.val * A.val = 1 from A.prop,map_one]
  simpa using congrArg Matrix.transpose ha

theorem split_injective : Function.Injective (split O ι) := by
  intro A B h
  have h₁ := congrArg Units.val h
  have h₂ : (RingHom.snd O O).mapMatrix A.val = (RingHom.snd O O).mapMatrix B.val := by
    rw [opposite,opposite,h]
  apply Subtype.ext
  ext i j
  · exact congrArg (fun x ↦ x i j) h₁
  · exact congrArg (fun x ↦ x i j) h₂

end Hermitian
end BUFM.PositiveBG

end
end


-- Positive.SplitUnitaryIsomorphism
section


/-! # The split integral points identify with the entire general linear group -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace Hermitian
variable {R O : Type u} [CommRing R] [CommRing O] {σ : R ≃+* R}
    {ι : Type v} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι R}

def graph (A : GL ι O) : Matrix ι ι (O × O) := Matrix.of fun i j ↦ (A.val i j,A.inv j i)

theorem graph_mem (A : GL ι O) : graph A ∈ matrices (exchange O) ι := by
  let M := adj (exchange O) (graph A) * graph A
  have h₁ : (RingHom.fst O O).mapMatrix M = (RingHom.fst O O).mapMatrix 1 := by
    rw [show M = _ from rfl,map_mul,map_one]
    exact A.inv_val
  have h₂ : (RingHom.snd O O).mapMatrix M = (RingHom.snd O O).mapMatrix 1 := by
    rw [show M = _ from rfl,map_mul,map_one]
    change A.valᵀ * A.invᵀ = 1
    rw [← transpose_mul,A.inv_val,transpose_one]
  change M = 1
  ext i j
  · exact congrArg (fun x ↦ x i j) h₁
  · exact congrArg (fun x ↦ x i j) h₂

theorem split_surjective : Function.Surjective (split O ι) :=
  fun A ↦ ⟨⟨graph A,graph_mem A⟩,Units.ext rfl⟩

def identify (O : Type u) [CommRing O] (ι : Type v) [Fintype ι] [DecidableEq ι] :
    matrices (exchange O) ι ≃* GL ι O :=
  MulEquiv.ofBijective (split O ι) ⟨split_injective,split_surjective⟩

end Hermitian
end BUFM.PositiveBG

end
end


-- Positive.ReductionAtSplitPlace
section



/-! # Openness of the principal level in the split unitary group -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace Hermitian
variable {R O : Type u} [CommRing R] [CommRing O] {σ : R ≃+* R}
    {ι : Type v} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι R}

variable [TopologicalSpace O] [T2Space O] [CompactSpace O] [IsTopologicalRing O]
    [IsLocalRing O]

/-- The nonunits are open because the pairs of mutually inverse elements
form a compact set. No finiteness hypothesis on the residue field is needed. -/
theorem reduction_lc : IsLocallyConstant (residue O) := by
  let C := {a : O × O | a.1 * a.2 = 1}
  have hc : IsClosed C := isClosed_eq (continuous_fst.mul continuous_snd) continuous_const
  have he : Prod.fst '' C = {x : O | IsUnit x} := by
    ext x
    constructor
    · rintro ⟨⟨a,b⟩,h,rfl⟩
      exact isUnit_iff_exists_inv.mpr ⟨b,h⟩
    intro hx
    obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp hx
    exact ⟨(x,b),hb,rfl⟩
  have ho := (hc.isCompact.image continuous_fst).isClosed.isOpen_compl
  rw [he] at ho
  apply IsLocallyConstant.iff_isOpen_fiber_apply.mpr
  intro x
  have he' : {a : O | residue O a = residue O x} =
      (fun y ↦ y-x) ⁻¹' {y : O | IsUnit y}ᶜ := by
    ext y
    change residue O y = residue O x ↔ ¬ IsUnit (y-x)
    rw [← residue_ne_zero_iff_isUnit,map_sub,not_ne_iff,sub_eq_zero]
  change IsOpen {a : O | residue O a = residue O x}
  rw [he']
  exact ho.preimage (continuous_id.sub continuous_const)

theorem level_lc :
    IsLocallyConstant ((GeneralLinearGroup.map (residue O)).comp (identify O ι).toMonoidHom) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have h (i j : ι) :
      IsLocallyConstant (fun y : matrices (exchange O) ι ↦ residue O (y.val i j).1) := by
    have hc : Continuous (fun y : matrices (exchange O) ι ↦ y.val) := continuous_subtype_val
    exact reduction_lc.comp_continuous (hc.matrix_elem i j).fst
  have hf : ∀ᶠ y : matrices (exchange O) ι in nhds x,
      ∀ i j, residue O (y.val i j).1 = residue O (x.val i j).1 :=
    Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦
      (IsLocallyConstant.iff_eventually_eq _).mp (h i j) x
  exact hf.mono fun y hy ↦ Units.ext (Matrix.ext hy)

end Hermitian
end BUFM.PositiveBG

end
end


-- Positive.FixedByInvolution
section



/-! # Unramified integral bases from a nontrivial residue involution -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace Hermitian
variable {k R E : Type u} [Field k] [CommRing R] [IsLocalRing R] [Field E]
    {σ : R ≃+* R} {x y u a b : R}

abbrev invariants (t : E ≃+* E) := FixedPoints.subfield (Subgroup.zpowers t) E

def overInvariants (t : E ≃+* E) : E ≃ₐ[invariants t] E :=
  AlgEquiv.ofRingEquiv (f := t) fun x ↦ x.prop ⟨t,Subgroup.mem_zpowers t⟩

theorem quadratic_over_invariants {t : E ≃+* E} (hs : Function.Involutive t) (ht : t ≠ 1) :
    finrank (invariants t) E = 2 := by
  have he : Nat.card (Subgroup.zpowers t) = 2 := by
    rw [Nat.card_zpowers]
    apply orderOf_eq_prime _ ht
    rw [pow_two]
    ext a
    exact hs a
  haveI : Finite (Subgroup.zpowers t) := Nat.finite_of_card_ne_zero (by rw [he]; decide)
  letI := Fintype.ofFinite (Subgroup.zpowers t)
  exact (FixedPoints.finrank_eq_card _ _).trans ((Nat.card_eq_fintype_card).symm.trans he)

def inert_of_reduction (s : Function.Involutive σ)
    {t : ResidueField R ≃+* ResidueField R} (ht : t ≠ 1)
    (h : ∀ x, residue R (σ x) = t (residue R x)) : Inert (invariants t) R σ where
  involution := s
  degree := quadratic_over_invariants (by
    intro x
    obtain ⟨y,rfl⟩ := residue_surjective x
    rw [← h,← h,s y]) ht
  τ := overInvariants t
  nontrivial := fun he ↦ ht (RingEquiv.ext fun x ↦ DFunLike.congr_fun he x)
  reduce := h

theorem quasi_of_reduction [Finite (ResidueField R)] [IsAdicComplete (maximalIdeal R) R]
    (s : Function.Involutive σ) {t : ResidueField R ≃+* ResidueField R} (ht : t ≠ 1)
    (h : ∀ x, residue R (σ x) = t (residue R x)) (n : ℕ) :
    ∃ A : GL (Fin n) R, gram σ A.val = hyperbolicForm R n :=
  (inert_of_reduction s ht h).quasi_split n

end Hermitian
end BUFM.PositiveBG

end
end


-- Positive.UnitarySubgroup
section


/-! # The closed subgroup of unitary matrices over a field or integral ring -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace Hermitian
variable {R O : Type u} [CommRing R] [CommRing O] {σ : R ≃+* R}
    {ι : Type v} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι R}

def subgroup (σ : R ≃+* R) (ι : Type v) [Fintype ι] [DecidableEq ι] :
    Subgroup (GL ι R) where
  carrier := {g | g.val ∈ matrices σ ι}
  one_mem' := (matrices σ ι).one_mem
  mul_mem' hx hy := (matrices σ ι).mul_mem hx hy
  inv_mem' {g} hg := by
    have he : (g⁻¹).val = adj σ g.val := Units.inv_eq_of_mul_eq_one_left hg
    have h : adj σ g.val * adj σ (g⁻¹).val = 1 := by
      rw [← adj_mul,← Units.val_mul,inv_mul_cancel,Units.val_one,adj_one]
    rw [← he] at h
    exact Matrix.mul_eq_one_comm.mp h

theorem membership {g : GL ι R} : g ∈ subgroup σ ι ↔ (g⁻¹).val = adj σ g.val :=
  ⟨fun h ↦ Units.inv_eq_of_mul_eq_one_left h,fun h ↦ by
    change adj σ g.val * g.val = 1
    rw [← h,← Units.val_mul,inv_mul_cancel,Units.val_one]⟩

theorem sub_closed [TopologicalSpace R] [T2Space R] (h : Continuous σ) :
    IsClosed (subgroup σ ι : Set (GL ι R)) := by
  have e : (subgroup σ ι : Set (GL ι R)) =
      {g : GL ι R | (g⁻¹).val = adj σ g.val} := Set.ext fun _ ↦ membership
  rw [e]
  exact isClosed_eq Units.continuous_coe_inv ((continuous_adj h).comp Units.continuous_val)

def change {τ : O ≃+* O} (f : R →+* O) (h : ∀ r, f (σ r) = τ (f r)) :
    subgroup σ ι →* subgroup τ ι :=
  ((GeneralLinearGroup.map f).comp (subgroup σ ι).subtype).codRestrict _ fun g ↦ by
    rw [membership]
    change ((GeneralLinearGroup.map f g.val)⁻¹).val = adj τ (GeneralLinearGroup.map f g.val).val
    rw [← map_inv]
    ext i j
    rw [GeneralLinearGroup.map_apply,membership.mp g.prop]
    exact h _

end Hermitian
end BUFM.PositiveBG

end
end
