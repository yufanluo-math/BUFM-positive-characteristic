import CoreBatch00388
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import CoreBatch00296
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.LinearAlgebra.PiTensorProduct
import CoreBatch00312
import CoreBatch00425
import CoreBatch00255
import BUFM.HenselBasis
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs


-- Positive.TheMapOverTheCMFieldIsDeterminedByTheSection
section


/-! # Recovering the unique map over the CM field from the restriction to constants -/
noncomputable section
namespace BUFM.Reduction.FieldView
open Primes Module NumberField
open scoped Classical
universe u
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 325000

namespace Rigidity
variable {K : Type u} [Field K] [NumberField K] {x y : K} {n : ℕ}

variable {F N H : Type u} [Field F] [Field N] [Field H]
    [Algebra F N] [Algebra F H] [Algebra N K] [Algebra H K]
    (Q : FieldView F N) (W : FieldView F H) (D : FieldView H K)

def Constants : Prop :=
  ∀ z : N, D.e (W.e (Q.subfield z)) = algebraMap K _ (algebraMap N K z)

variable {Q W D}

def vertical (h : Constants Q W D) : FieldView N K := by
  let f := Q.e.symm.toRingEquiv.trans (W.e.toRingEquiv.trans D.e.toRingEquiv)
  refine ⟨⟨f.toEquiv,map_mul f,map_add f,?_⟩⟩
  intro z
  change D.e (W.e (Q.e.symm (algebraMap N _ z))) = _
  rw [← Q.over,Q.e.symm_apply_apply,h,← IsScalarTower.algebraMap_apply N K]

omit [NumberField K] in
theorem Constants.closure (h : Constants Q W D) (x : AlgebraicClosure F) :
    (vertical h).e (Q.e x) = D.e (W.e x) := by
  change D.e (W.e (Q.e.symm (Q.e x))) = _
  rw [Q.e.symm_apply_apply]

omit [NumberField K] in
theorem Constants.restriction (h : Constants Q W D) (g : GK K) :
    Q.emb ((vertical h).emb g) = W.emb (D.emb g) := by
  apply AlgEquiv.ext
  intro x
  apply W.e.injective
  apply D.e.injective
  change D.e (W.e (actOn (Q.emb ((vertical h).emb g)) x)) =
    D.e (W.e (actOn (W.emb (D.emb g)) x))
  rw [← h.closure,Q.compat,(vertical h).compat,h.closure,W.compat,D.compat]

variable [Algebra F K] [IsScalarTower F N K] [IsScalarTower F H K]

theorem constants_of_square {Z : FieldView N K}
    (h : ∀ g, Q.emb (Z.emb g) = W.emb (D.emb g)) : Constants Q W D :=
  square_label h

end Rigidity
end BUFM.Reduction.FieldView

end
end


-- Positive.TheLinearConsequenceOfLocalMonodromyAtOne
section



/-! # The characteristic polynomial and fixed hyperplane at one -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil
open Module Matrix Polynomial
universe u v w
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 380000
variable {R k : Type*} [CommRing R] [Field k]
    {W V : Type*} [Fintype W] [DecidableEq W] [AddCommGroup V] [Module k V]
    {n : ℕ}

variable [FiniteDimensional k V]

theorem square_of_nilpotent (f : End k V) (hn : f^n = 0)
    (hd : finrank k V ≤ finrank k (LinearMap.ker f) + 1) : f^2 = 0 := by
  have hle : LinearMap.ker f ≤ LinearMap.ker (f^2) := by
    rw [sq]
    exact LinearMap.ker_le_ker_comp f f
  rcases hle.eq_or_lt with e|h
  · have e' : LinearMap.ker (f^1) = LinearMap.ker (f^Nat.succ 1) := by
      rw [pow_one]
      exact e
    have h := Module.End.ker_pow_constant e' n
    rw [pow_add,hn,mul_zero,LinearMap.ker_zero,pow_one] at h
    rw [LinearMap.ker_eq_top.mp h,zero_pow (by decide : 2 ≠ 0)]
  have h' := Submodule.finrank_lt_finrank_of_lt h
  apply LinearMap.ker_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  have hb := Submodule.finrank_le (LinearMap.ker (f^2))
  omega

/-- The two assertions of BLGHT, Lemma 4.3(2). -/
def atOne (T : End k V) (n : ℕ) : Prop :=
  T.charpoly = (X-1)^n ∧ n-1 ≤ finrank k (LinearMap.ker (T-1))

theorem atOne.square {T : End k V} (h : atOne T n) : (T-1)^2 = 0 := by
  obtain ⟨hc,hk⟩ := h
  apply square_of_nilpotent (n:=n)
  · have e := T.aeval_self_charpoly
    rwa [hc,map_pow,map_sub,aeval_X,map_one] at e
  rw [← T.charpoly_natDegree,hc,natDegree_pow,show (X-1 : k[X]).natDegree = 1 by simpa using (natDegree_X_sub_C (1:k)),mul_one]
  omega

end BUFM.PositiveBG.RealCohomology.IntegralPencil

end
end


-- Positive.AProjectionCommutingWithFrobenius
section



/-! # An invariant projection for a single semisimple operator -/
noncomputable section
namespace BUFM.Isobaric.FrobeniusAction
open Matrix Module LinearMap Submodule
open scoped Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 350000
variable {G F V I : Type u} [Group G] [Field F] [AddCommGroup V] [Module F V] [Group I]
    {r : G →* Module.End F V} {U : Submodule F V} {P : Module.End F V} {a : G} {i : I →* G}
open PositiveBG.TraceCriterion

theorem commute_projection (hu : Stable r U) (ha : (r a).IsSemisimple) :
    ∃ P : Module.End F V, IsProj U P ∧ Commute (r a) P := by
  have hu' : U ∈ (r a).invtSubmodule := (Module.End.mem_invtSubmodule _).mpr (fun {_} hx ↦ hu a _ hx)
  obtain ⟨W,hw,h⟩ := Module.End.isSemisimple_iff.mp ha _ hu'
  refine ⟨project h,⟨projected h,fun x hx ↦ project_left h hx⟩,?_⟩
  apply LinearMap.ext
  intro x
  have he := project_right h (((Module.End.mem_invtSubmodule _).mp hw) (remaining h x))
  rw [map_sub,map_sub,project_left h (hu a _ (projected h x))] at he
  exact (sub_eq_zero.mp he).symm

def act (r : G →* Module.End F V) (g : G) (P : Module.End F V) : Module.End F V :=
  r g * P * r g⁻¹

theorem one_act : act r 1 P = P := by
  simp [act]

theorem mul_act (g h : G) : act r (g*h) P = act r g (act r h P) := by
  simp only [act,_root_.mul_inv_rev,map_mul,mul_assoc]

theorem inverse_pair (g : G) (x : V) : r g (r g⁻¹ x) = x := by
  rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one,Module.End.one_apply]

end BUFM.Isobaric.FrobeniusAction

end
end


-- Positive.TheFiniteOrbitOfAProjection
section


/-! # Finiteness of the orbit of a projection fixed by Frobenius -/
noncomputable section
namespace BUFM.Isobaric.FrobeniusAction
open Matrix Module LinearMap Submodule
open scoped Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 350000
variable {G F V I : Type u} [Group G] [Field F] [AddCommGroup V] [Module F V] [Group I]
    {r : G →* Module.End F V} {U : Submodule F V} {P : Module.End F V} {a : G} {i : I →* G}
open PositiveBG.TraceCriterion

def orbit (r : G →* Module.End F V) (P : Module.End F V) :=
  Set.range (fun g ↦ act r g P)

theorem fixed (h : Commute (r a) P) : act r a P = P := by
  rw [act,h.eq,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]

def covering (r : G →* Module.End F V) (P : Module.End F V) (i : I →* G)
    (hn : ∀ g t, ∃ u, i u = g * i t * g⁻¹) : Subgroup G where
  carrier := {g | ∃ t, act r g P = act r (i t) P}
  one_mem' := ⟨1,by rw [map_one]⟩
  mul_mem' := by
    rintro x y ⟨t,ht⟩ ⟨s,hs⟩
    obtain ⟨z,hz⟩ := hn x s
    refine ⟨z*t,?_⟩
    rw [mul_act,hs,← mul_act,map_mul,mul_act (i z),← ht,← mul_act,hz,mul_assoc,inv_mul_cancel,mul_one]
  inv_mem' := by
    rintro x ⟨t,ht⟩
    obtain ⟨z,hz⟩ := hn x⁻¹ t⁻¹
    refine ⟨z,?_⟩
    rw [hz,inv_inv,mul_act,ht,← mul_act,mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one]

theorem orbit_finite (hn : ∀ g t, ∃ u, i u = g * i t * g⁻¹)
    (hg : ∀ B : Subgroup G, (∀ t, i t ∈ B) → a ∈ B → ∀ g, g ∈ B)
    (hi : (Set.range (r.comp i)).Finite) (hp : Commute (r a) P) : (orbit r P).Finite := by
  apply ((hi.prod hi).image (fun t ↦ t.1 * P * t.2)).subset
  rintro _ ⟨g,rfl⟩
  obtain ⟨t,ht⟩ := hg (covering r P i hn) (fun t ↦ ⟨t,rfl⟩)
    ⟨1,by rw [map_one,one_act,fixed hp]⟩ g
  exact ⟨(r (i t),r (i t)⁻¹),⟨⟨t,rfl⟩,⟨t⁻¹,by rw [MonoidHom.comp_apply,map_inv]⟩⟩,ht.symm⟩

end BUFM.Isobaric.FrobeniusAction

end
end


-- Positive.AverageOfConjugateProjections
section


/-! # The orbit average still projects onto the given invariant space -/
noncomputable section
namespace BUFM.Isobaric.FrobeniusAction
open Matrix Module LinearMap Submodule
open scoped Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 350000
variable {G F V I : Type u} [Group G] [Field F] [AddCommGroup V] [Module F V] [Group I]
    {r : G →* Module.End F V} {U : Submodule F V} {P : Module.End F V} {a : G} {i : I →* G}
open PositiveBG.TraceCriterion

def move (g : G) (x : orbit r P) : orbit r P :=
  ⟨act r g x.val,by
    obtain ⟨h,hh⟩ := x.prop
    exact ⟨g*h,(mul_act g h).trans (congrArg (act r g) hh)⟩⟩

def permute (r : G →* Module.End F V) (P : Module.End F V) (g : G) :
    Equiv.Perm (orbit r P) where
  toFun := move g
  invFun := move g⁻¹
  left_inv x := Subtype.ext (by
    change act r g⁻¹ (act r g x.val) = x.val
    rw [← mul_act,inv_mul_cancel,one_act])
  right_inv x := Subtype.ext (by
    change act r g (act r g⁻¹ x.val) = x.val
    rw [← mul_act,mul_inv_cancel,one_act])

theorem is_projection (hu : Stable r U) (hp : IsProj U P) (x : orbit r P) :
    IsProj U x.val := by
  obtain ⟨x,⟨g,rfl⟩⟩ := x
  refine ⟨fun t ↦ hu g _ (hp.map_mem _),fun t ht ↦ ?_⟩
  change r g (P (r g⁻¹ t)) = t
  rw [hp.map_id _ (hu _ _ ht),inverse_pair]

variable [Fintype (orbit r P)]

def average (r : G →* Module.End F V) (P : Module.End F V) [Fintype (orbit r P)] :
    Module.End F V :=
  (Fintype.card (orbit r P) : F)⁻¹ • ∑ t : orbit r P, t.val

theorem average_projects [CharZero F] (hu : Stable r U) (hp : IsProj U P) :
    IsProj U (average r P) := by
  haveI : Nonempty (orbit r P) := ⟨⟨P,1,one_act⟩⟩
  constructor
  · intro x
    rw [average,LinearMap.smul_apply,LinearMap.sum_apply]
    exact U.smul_mem _ (U.sum_mem fun t _ ↦ (is_projection hu hp t).map_mem x)
  intro x hx
  have h (t : orbit r P) := (is_projection hu hp t).map_id x hx
  have hn : (Fintype.card (orbit r P) : F) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [average,LinearMap.smul_apply,LinearMap.sum_apply,h,Finset.sum_const,
    Finset.card_univ,← Nat.cast_smul_eq_nsmul F,inv_smul_smul₀ hn]

end BUFM.Isobaric.FrobeniusAction

end
end


-- Positive.CompleteReducibilityFromOneOperator
section


/-! # Complete reducibility from one semisimple operator and a finite normal image -/
noncomputable section
namespace BUFM.Isobaric.FrobeniusAction
open Matrix Module LinearMap Submodule
open scoped Classical
universe u
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 350000
variable {G F V I : Type u} [Group G] [Field F] [AddCommGroup V] [Module F V] [Group I]
    {r : G →* Module.End F V} {U : Submodule F V} {P : Module.End F V} {a : G} {i : I →* G}
open PositiveBG.TraceCriterion

theorem average_equivariant [Fintype (orbit r P)] : Map r r (average r P) := by
  intro g x
  rw [average,LinearMap.smul_apply,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.sum_apply,
    map_smul,map_sum]
  apply congrArg ((Fintype.card (orbit r P) : F)⁻¹ • ·)
  symm
  refine Fintype.sum_equiv (permute r P g) _ _ fun t ↦ ?_
  change r g (t.val x) = r g (t.val (r g⁻¹ (r g x)))
  rw [← Module.End.mul_apply (r g⁻¹),← map_mul,inv_mul_cancel,map_one,Module.End.one_apply]

theorem split [CharZero F] (hn : ∀ g t, ∃ u, i u = g * i t * g⁻¹)
    (hg : ∀ B : Subgroup G, (∀ t, i t ∈ B) → a ∈ B → ∀ g, g ∈ B)
    (hi : (Set.range (r.comp i)).Finite) (ha : (r a).IsSemisimple) : Split r := by
  intro U hu
  obtain ⟨P,hp,h⟩ := commute_projection hu ha
  letI := (orbit_finite hn hg hi h).fintype
  refine ⟨LinearMap.ker (average r P),?_,(average_projects hu hp).isCompl⟩
  intro g x hx
  rw [LinearMap.mem_ker] at hx ⊢
  rw [average_equivariant g,hx,map_zero]

end BUFM.Isobaric.FrobeniusAction

end
end


-- Positive.SeparatingATensorFactor
section


/-! # Separating one factor in an unordered dependent tensor product -/
noncomputable section
namespace BUFM.Jacquet.Parabolic
open Module LinearMap
open scoped TensorProduct
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
variable {I F : Type u} [Field F] (V : I → Type u)
    [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]

def insertIndex (i : I) : (Unit ⊕ {j : I // j ≠ i}) ≃ I := by
  classical
  refine Equiv.ofBijective (Sum.elim (fun _ ↦ i) Subtype.val) ⟨?_,?_⟩
  · rintro (a|a) (b|b) h
    · exact congrArg Sum.inl (Subsingleton.elim a b)
    · exact (b.prop h.symm).elim
    · exact (a.prop h).elim
    · exact congrArg Sum.inr (Subtype.ext h)
  · intro j
    by_cases h : j = i
    · exact ⟨Sum.inl (),h.symm⟩
    exact ⟨Sum.inr ⟨j,h⟩,rfl⟩

open PiTensorProduct

variable (F)
abbrev rest (i : I) := ⨂[F] j : {j // j ≠ i}, V j.val

def splitOne (i : I) : (⨂[F] j, V j) ≃ₗ[F] V i ⊗[F] rest F V i :=
  (reindex F V (insertIndex i).symm).trans <|
    (tmulEquivDep F (fun j ↦ V (insertIndex i j))).symm.trans <|
      TensorProduct.congr (subsingletonEquiv (R:=F) (M:=V i) ()) (LinearEquiv.refl F _)

theorem splitOne_tprod (i : I) (x : ∀ j, V j) :
    splitOne F V i (⨂ₜ[F] j, x j) =
      x i ⊗ₜ[F] (⨂ₜ[F] j : {j // j ≠ i}, x j.val) := by
  simp only [splitOne,LinearEquiv.trans_apply]
  erw [reindex_tprod (R:=F) (s:=V) (insertIndex i).symm x]
  erw [tmulEquivDep_symm_apply F (fun j ↦ V (insertIndex i j)) (fun j ↦ x (insertIndex i j)),
    TensorProduct.congr_tmul (R:=F)]
  change (subsingletonEquiv (R:=F) (M:=V i) ()) (⨂ₜ[F] _ : Unit, x i) ⊗ₜ[F]
    (⨂ₜ[F] j : {j // j ≠ i}, x j.val) = _
  rw [subsingletonEquiv_apply_tprod]

end BUFM.Jacquet.Parabolic

end
end


-- Positive.TensorOfOneNontrivialAction
section


/-! # Moving one nontrivial action to the first tensor factor -/
noncomputable section
namespace BUFM.Jacquet.Parabolic
open Module LinearMap
open scoped TensorProduct
universe u
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
variable {I F : Type u} [Field F] (V : I → Type u)
    [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]

theorem split_map (i : I) (f : ∀ j, Module.End F (V j))
    (h : ∀ j, j ≠ i → f j = LinearMap.id) (x : ⨂[F] j, V j) :
    splitOne F V i (PiTensorProduct.map f x) =
      TensorProduct.map (f i) LinearMap.id (splitOne F V i x) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c v =>
    have he : (fun j : {j // j ≠ i} ↦ (f j.val) (v j.val)) =
        (fun j : {j // j ≠ i} ↦ v j.val) := by
      funext j
      rw [h _ j.prop,LinearMap.id_apply]
    rw [map_smul,map_smul,map_smul,map_smul,PiTensorProduct.map_tprod,
      splitOne_tprod,splitOne_tprod,TensorProduct.map_tmul,LinearMap.id_apply]
    simp only [he]
  | add _ _ hx hy =>
    rw [map_add,map_add,map_add,map_add,hx,hy]

end BUFM.Jacquet.Parabolic

end
end


-- Positive.LeviTensorPresentation
section



/-! # One exterior tensor product on the entire inducing parabolic -/
noncomputable section
namespace BUFM.Jacquet.Parabolic
open Module LinearMap
open scoped TensorProduct Multiplicative
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 420000
variable {G F V W Δ : Type u} [Group G] [Field F] [Group Δ]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {K B P : Subgroup G} {A : CompactModule F Δ} {T : CompactModule F K}

open Topology Filter
variable [TopologicalSpace G] [IsTopologicalGroup G] {ρ : P →* Module.End F V}

namespace Presentation
variable {S : Presentation B K T}

structure Levi (S : Presentation B K T) where
  I : Type u
  [finite : Fintype I]
  V : I → Type u
  [add : ∀ i, AddCommGroup (V i)]
  [module : ∀ i, Module F (V i)]
  factors : ∀ i, S.par →* Module.End F (V i)
  degree : S.par →* Multiplicative ℤ
  op : IsOpen (degree.ker : Set S.par)
  scale : Multiplicative ℤ →* Fˣ
  e : S.space ≃ₗ[F] (⨂[F] i, V i)
  action : ∀ k x, e (S.inducing k x) =
    (scale (degree k)).val • PiTensorProduct.map (fun i ↦ factors i k) (e x)

attribute [instance] Levi.finite Levi.add Levi.module

namespace Levi
variable (L : S.Levi) [TopologicalSpace Δ]

structure At (A : CompactModule F Δ) where
  i : L.I
  matchSpace : L.V i ≃ₗ[F] A.space
  enter : Δ →* S.par
  continuous : Continuous enter
  inside : ∀ k, (enter k).val ∈ K
  here : ∀ k x, matchSpace (L.factors i (enter k) x) = A.act k (matchSpace x)
  elsewhere : ∀ j, j ≠ i → ∀ k, L.factors j (enter k) = 1

end Levi
end Presentation
end BUFM.Jacquet.Parabolic

end
end


-- Positive.TwistedLeviOnIntegralModels
section



/-! # The normalized tensor representation of a standard block parabolic -/
noncomputable section
namespace BUFM.Jacquet.Parabolic
open Matrix Module Control
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 420000
variable {I ι : Type u} [LinearOrder I] [Fintype I] [LinearOrder ι] [Fintype ι]
    {P : Panel.Place.{u}}

variable {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]

namespace Blocks
open scoped TensorProduct Multiplicative
variable {F : Type u} [Field F] {d : Blocks ι D}
    {C : ∀ i, CompactModule F (P.hyp (D i))} {T : CompactModule F (P.hyp ι)}

def tensor (d : Blocks ι D) (C : ∀ i, CompactModule F (P.hyp (D i)))
    (r : ∀ i, GL (D i) P.F →* Module.End F (C i).space)
    (degree : d.group P →* Multiplicative ℤ) (scale : Multiplicative ℤ →* Fˣ) :
    d.group P →* Module.End F (⨂[F] i, (C i).space) where
  toFun g := (scale (degree g)).val • PiTensorProduct.map (fun i ↦ r i (d.project P i g))
  map_one' := by simp only [map_one,Units.val_one,one_smul,PiTensorProduct.map_one]
  map_mul' g h := by
    simp only [map_mul,Units.val_mul,PiTensorProduct.map_mul]
    rw [smul_mul_assoc,mul_smul_comm,MulAction.mul_smul]

variable [TopologicalSpace P.F] [IsTopologicalRing P.F]

structure Induces (d : Blocks ι D) (C : ∀ i, CompactModule F (P.hyp (D i)))
    (T : CompactModule F (P.hyp ι)) where
  r : ∀ i, GL (D i) P.F →* Module.End F (C i).space
  compact : ∀ i (k : P.hyp (D i)), r i k.val = (C i).act k
  degree : d.group P →* Multiplicative ℤ
  op : IsOpen (degree.ker : Set (d.group P))
  scale : Multiplicative ℤ →* Fˣ
  X : Submodule F (smoothVectors (d.tensor C r degree scale))
  stable : Preserved (translate (d.tensor C r degree scale)) X
  target : GL ι P.F →* Module.End F T.space
  integral : ∀ k : P.hyp ι, target k.val = T.act k
  project : X →ₗ[F] T.space
  onto : Function.Surjective project
  intertwines : ∀ g x, project (stable.subaction g x) = target g (project x)

end Blocks
end BUFM.Jacquet.Parabolic

end
end


-- Positive.IndividualFactorsOfBlockInduction
section


/-! # The full matrix parabolic realizes each tensor factor at its integral subgroup -/
noncomputable section
namespace BUFM.Jacquet.Parabolic
open Matrix Module Control
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 420000
variable {I ι : Type u} [LinearOrder I] [Fintype I] [LinearOrder ι] [Fintype ι]
    {P : Panel.Place.{u}}

variable {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]

namespace Blocks
open scoped TensorProduct Multiplicative
variable {F : Type u} [Field F] {d : Blocks ι D}
    {C : ∀ i, CompactModule F (P.hyp (D i))} {T : CompactModule F (P.hyp ι)}

variable [TopologicalSpace P.F] [IsTopologicalRing P.F]
namespace Induces
variable (a : d.Induces C T)

def present : Presentation (P.standardB ι) (P.hyp ι) T where
  par := d.group P
  upper := d.upper P
  space := ⨂[F] i, (C i).space
  inducing := d.tensor C a.r a.degree a.scale
  X := a.X
  stable := a.stable
  target := a.target
  restrict := a.integral
  project := a.project
  onto := a.onto
  intertwines := a.intertwines

def levi : a.present.Levi where
  I := I
  V i := (C i).space
  factors i := (a.r i).comp (d.project P i)
  degree := a.degree
  op := a.op
  scale := a.scale
  e := LinearEquiv.refl F _
  action _ _ := rfl

def standard (i : I) : a.levi.At (C i) where
  i := i
  matchSpace := LinearEquiv.refl F _
  enter := d.compact P i
  continuous := d.compact_cont P i
  inside := d.inside P i
  here k x := by
    change a.r i (d.project P i (d.insert P i k.val)) x = (C i).act k x
    rw [d.at_insert,a.compact]
  elsewhere j hj k := by
    change a.r j (d.project P j (d.insert P i k.val)) = 1
    rw [d.off_insert _ _ _ _ hj,map_one]

end Induces
end Blocks
end BUFM.Jacquet.Parabolic

end
end


-- Positive.IsolatingOneLeviAction
section


/-! # All blockwise scalar and tensor tests follow from the single inducing action -/
noncomputable section
namespace BUFM.Jacquet.Parabolic
open Module LinearMap
open scoped TensorProduct Multiplicative
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 420000
variable {G F V W Δ : Type u} [Group G] [Field F] [Group Δ]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {K B P : Subgroup G} {A : CompactModule F Δ} {T : CompactModule F K}

open Topology Filter
variable [TopologicalSpace G] [IsTopologicalGroup G] {ρ : P →* Module.End F V}

namespace Presentation
variable {S : Presentation B K T}

namespace Levi
variable {L : S.Levi} [TopologicalSpace Δ] (D : L.At A)

theorem At.tensor_equiv (k : Δ) (x : L.V D.i ⊗[F] W) :
    TensorProduct.congr D.matchSpace (LinearEquiv.refl F W)
      (TensorProduct.map (L.factors D.i (D.enter k)) LinearMap.id x) =
    TensorProduct.map (A.act k) LinearMap.id
      (TensorProduct.congr D.matchSpace (LinearEquiv.refl F W) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rw [TensorProduct.map_tmul,TensorProduct.congr_tmul,
      TensorProduct.congr_tmul,TensorProduct.map_tmul,D.here]; rfl
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]

def At.factor : S.FactorAt A where
  V := rest F L.V D.i
  decompose := L.e.trans ((splitOne F L.V D.i).trans
    (TensorProduct.congr D.matchSpace (LinearEquiv.refl F _)))
  enter := D.enter
  inside := D.inside
  degree := L.degree.comp D.enter
  op := L.op.preimage D.continuous
  scale := L.scale
  tensor k x := by
    simp only [LinearEquiv.trans_apply,MonoidHom.comp_apply,L.action,map_smul]
    rw [split_map L.V D.i (fun j ↦ L.factors j (D.enter k))
      (fun j hj ↦ D.elsewhere j hj k), D.tensor_equiv]

end Levi
end Presentation
end BUFM.Jacquet.Parabolic

end
end


-- Positive.CollectingScalarsFromTheIndividualTensorFactors
section


/-! # Collecting one scalar from each factor of a finite tensor product -/
noncomputable section
namespace BUFM.Jacquet.Parabolic
open Matrix Module Control
open scoped TensorProduct
universe u
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 540000
variable {I F : Type u} [Fintype I] [Field F]
    {V W : I → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module F (W i)]

theorem move_scalar_factors (e : ∀ i, V i ≃ₗ[F] W i)
    (r : ∀ i, Module.End F (V i)) (s : ∀ i, Module.End F (W i)) (a : I → F)
    (h : ∀ i x, e i (r i x) = a i • s i (e i x)) (x : ⨂[F] i, V i) :
    PiTensorProduct.congr e (PiTensorProduct.map r x) =
      (∏ i, a i) • PiTensorProduct.map s (PiTensorProduct.congr e x) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c v =>
    rw [map_smul,map_smul,map_smul,map_smul,smul_comm (∏ i, a i) c]
    congr 1
    rw [PiTensorProduct.map_tprod,PiTensorProduct.congr_tprod,
      PiTensorProduct.congr_tprod,PiTensorProduct.map_tprod]
    simp only [h]
    exact MultilinearMap.map_smul_univ _ _ _
  | add _ _ hx hy =>
    rw [map_add,map_add,map_add,map_add,hx,hy,smul_add]

end BUFM.Jacquet.Parabolic

end
end


-- Positive.ThePermutationMatrixNormalizingTheFullDiagonalTorus
section


/-! # An explicit normalizer of the full diagonal torus -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 1400000

open Finset Jacquet Jacquet.Series Jacquet.Marked
variable {P : Place.{u}} {ι F : Type u} [Field F] [LinearOrder ι] [Fintype ι]
    {n l : ℕ} {w : F} {e : ι ≃o Fin n} {σ : Equiv.Perm ι}
    {χ ψ : ι → P.Fˣ →* F}
    {D : Frame P ι n} {d : P.Valuation}


namespace TorusInduction
def reorder (F : Type u) [Field F] (σ : Equiv.Perm ι) : Matrix ι ι F :=
  Matrix.of fun i j ↦ if i = σ j then 1 else 0

theorem inverse_reorder (F : Type u) [Field F] (σ : Equiv.Perm ι) :
    reorder F σ * reorder F σ.symm = 1 := by
  ext i j
  simp only [mul_apply,reorder,of_apply,mul_ite,mul_one,mul_zero,Matrix.one_apply]
  rw [Finset.sum_ite_eq' _ (σ.symm j)]
  simp

def representative (F : Type u) [Field F] (σ : Equiv.Perm ι) : GL ι F :=
  ⟨reorder F σ, reorder F σ.symm, inverse_reorder F σ, inverse_reorder F σ.symm⟩

theorem diagonal_conjugation (P : Place.{u}) (σ : Equiv.Perm ι) (t : ι → P.Fˣ) :
    representative P.F σ * P.fullTorus ι t =
      P.fullTorus ι (t ∘ σ.symm) * representative P.F σ := by
  apply Units.ext
  rw [Units.val_mul,Units.val_mul,Place.torus_matrix,Place.torus_matrix]
  ext i j
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
  simp only [representative,reorder,of_apply]
  by_cases h : i = σ j
  · subst i
    simp
  simp [h]

end TorusInduction
end BUFM.Control.Panel

end
end


-- Positive.AssociationAndSmoothnessOfTheFullTorusCharacters
section


/-! # Association and smoothness for characters of the whole diagonal torus -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 1400000

open Finset Jacquet Jacquet.Series Jacquet.Marked
variable {P : Place.{u}} {ι F : Type u} [Field F] [LinearOrder ι] [Fintype ι]
    {n l : ℕ} {w : F} {e : ι ≃o Fin n} {σ : Equiv.Perm ι}
    {χ ψ : ι → P.Fˣ →* F}
    {D : Frame P ι n} {d : P.Valuation}


namespace TorusInduction
def associated (P : Place.{u}) (χ ψ : (ι → P.Fˣ) →* F) : Prop :=
  ∃ (x : GL ι P.F) (e : (ι → P.Fˣ) ≃* (ι → P.Fˣ)),
    (∀ t, x * P.fullTorus ι t = P.fullTorus ι (e t) * x) ∧ (∀ t, χ (e t) = ψ t)

theorem permuted (χ : ι → P.Fˣ →* F) (σ : Equiv.Perm ι) :
    associated P (diagonalCharacter χ 1) (diagonalCharacter (χ ∘ σ) 1) := by
  let e : (ι → P.Fˣ) ≃* (ι → P.Fˣ) :=
    { toFun := fun t ↦ t ∘ σ.symm
      invFun := fun t ↦ t ∘ σ
      left_inv := by intro x; ext i; simp
      right_inv := by intro x; ext i; simp
      map_mul' := by intro x y; rfl }
  refine ⟨representative P.F σ,e,diagonal_conjugation P σ,?_⟩
  intro t
  change ∏ i, χ i (t (σ.symm i)) = ∏ i, χ (σ i) (t i)
  symm
  exact Finset.prod_equiv σ (fun _ ↦ by simp) (fun _ _ ↦ by simp)


omit [LinearOrder ι] in
theorem smooth_character [TopologicalSpace P.Fˣ] [ContinuousMul P.Fˣ]
    (χ : ι → P.Fˣ →* F) (h : ∀ i, IsOpen ((χ i).ker : Set P.Fˣ)) :
    IsOpen ((diagonalCharacter χ 1).ker : Set (ι → P.Fˣ)) := by
  let U := fun i : ι ↦ (fun x : ι → P.Fˣ ↦ x i) ⁻¹' ((χ i).ker : Set P.Fˣ)
  have ho : IsOpen (⋂ i, U i) :=
    isOpen_iInter_of_finite (fun i ↦ (h i).preimage (continuous_apply i))
  have hu : (1 : ι → P.Fˣ) ∈ ⋂ i, U i :=
    Set.mem_iInter.mpr fun i ↦ (χ i).ker.one_mem
  apply Subgroup.isOpen_of_mem_nhds _ (g:=1)
  refine Filter.mem_of_superset (ho.mem_nhds hu) fun x hx ↦ ?_
  change ∏ i, χ i (x i) = 1
  exact Finset.prod_eq_one fun i _ ↦ MonoidHom.mem_ker.mp (Set.mem_iInter.mp hx i)

end TorusInduction
end BUFM.Control.Panel

end
end


-- Positive.MatchingRepeatedLinearFactors
section



/-! # Reordering a finite product of linear factors with multiplicities -/
noncomputable section
namespace BUFM.SatakePolynomial
open Matrix Module Polynomial
open scoped Classical
universe u v w
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 280000
variable {F : Type u} [Field F] {n : ℕ} {ι : Type v} [Fintype ι]
    {A : Matrix (Fin n) (Fin n) F}

variable {κ : Type w} [Fintype κ]

theorem roots (a : ι → F) :
    (∏ i, (X - C (a i))).roots = Finset.univ.val.map a := by
  have h := Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map a)
  simpa only [Multiset.map_map,Function.comp_def] using h

theorem matching (a : ι → F) (b : κ → F) (h : ∏ i, (X - C (a i)) = ∏ j, (X - C (b j))) :
    ∃ e : ι ≃ κ, ∀ i, a i = b (e i) := by
  have he := congrArg Polynomial.roots h
  rw [roots,roots] at he
  have hc (x : F) : Fintype.card {i // a i = x} = Fintype.card {j // b j = x} := by
    have hc := congrArg (Multiset.count x) he
    rw [Multiset.count_map,Multiset.count_map] at hc
    rw [Fintype.card_subtype,Fintype.card_subtype]
    simp only [show ∀ y : F, y = x ↔ x = y from fun _ ↦ eq_comm]
    exact hc
  let u := fun x ↦ Fintype.equivOfCardEq (hc x)
  exact ⟨Equiv.ofFiberEquiv u, fun i ↦ (Equiv.ofFiberEquiv_map u i).symm⟩

end BUFM.SatakePolynomial

end
end
