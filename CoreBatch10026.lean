import CoreBatch10021
import CoreBatch10012
import CoreBatch10022


-- Positive.TransportingAnyFiniteActionThroughTheZeroFibreFunctor
section


/-! # Transport of finite monodromy sets through the zero fibre functor -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base
open scoped TensorProduct Polynomial Classical
open Reduction Primes
universe u
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 390000
variable {K H : Type u} [Field K] [Field H] [Algebra K H]
    {m : ℕ} {Γ : Type u} [Group Γ] {pr : Γ →* GK K}
    {U : Base K m}

variable [TopologicalSpace Γ] [NeZero m] {P : LinePaths pr m} {q : U.GenericSurjection pr}
    {Y : Type u} {ρ : Γ →* Equiv.Perm Y}

def PathsOn.realize {C : CoverOn U} (X : PathsOn q P C)
    (e : Y ≃ C.atZero) (he : ∀ g y, e (ρ g y) = X.action g (e y)) :
    FibreData q P ρ where
  A := C.A
  generic := e.trans X.generic
  act := by
    intro g a y
    change g (X.generic (e y) a) = X.generic (e (ρ (q.η g) y)) a
    rw [he,X.atGeneric]
  zero := {
    e := e.trans (C.coordinate (initial K m))
    equivariant := by
      intro g y a
      change actOn g (e y a) = e (ρ (P.zero g) y) a
      rw [he,X.zero] }
  fibre W t ht := {
    e := (e.trans (X.path W t ht)).trans (C.coordinate ht)
    equivariant := by
      intro g y a
      change actOn g (X.path W t ht (e y) a) = X.path W t ht (e (ρ (P.path W t ht g) y)) a
      rw [he,X.atSection] }

theorem Classification.fibres (h : (chosen K m).Classification P) : P.GeometricFibres := by
  obtain ⟨q,X,hX⟩ := h
  refine ⟨q,?_⟩
  intro Y _ _ ρ hc
  obtain ⟨C,e,he⟩ := hX Y ρ hc
  exact ⟨(X C).realize e he⟩

end BUFM.PositiveBG.LinePaths.GeometricLine.Base

end
end


-- Positive.NaturalityOfTheGeometricTransportOnAllFiniteEtaleAlgebras
section


/-! # Pullback and fixed points attached to rational sections of covers -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base
open scoped TensorProduct Polynomial Classical
open Reduction Primes
universe u
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 390000
variable {K H : Type u} [Field K] [Field H] [Algebra K H]
    {m : ℕ} {Γ : Type u} [Group Γ] {pr : Γ →* GK K}
    {U : Base K m}

variable [TopologicalSpace Γ] [NeZero m] {P : LinePaths pr m}
    {Y : Type u} {ρ : Γ →* Equiv.Perm Y}


namespace Equivalence
variable (E : Equivalence U P) {C D : CoverOn U}

theorem natural (f : D.A →ₐ[U.R] C.A) (g : Γ) (x : C.atZero) :
    ((E.T C).generic ((E.T C).action g x)).comp f =
      (E.T D).generic ((E.T D).action g
        ((E.T D).generic.symm (((E.T C).generic x).comp f))) := by
  let F := fun y ↦ (E.T D).generic.symm (((E.T C).generic y).comp f)
  have h := (E.fullFaithful C D F).mpr ⟨f,fun y ↦ (E.T D).generic.apply_symm_apply _⟩
  exact ((E.T D).generic.apply_symm_apply _).symm.trans (congrArg (E.T D).generic (h g x))

theorem fixed (f : D.A →ₐ[U.R] U.R) (g : Γ) (x : C.atZero) :
    (E.T D).action g ((E.T D).generic.symm ((Algebra.ofId U.R U.Ω).comp f)) =
      (E.T D).generic.symm ((Algebra.ofId U.R U.Ω).comp f) := by
  let z := (E.T D).generic.symm ((Algebra.ofId U.R U.Ω).comp f)
  have h := (E.fullFaithful C D (fun _ ↦ z)).mpr (by
    refine ⟨(Algebra.ofId U.R C.A).comp f,fun y ↦ ?_⟩
    rw [show z = _ from rfl]
    rw [Equiv.apply_symm_apply]
    exact AlgHom.ext fun d ↦ ((E.T C).generic y).commutes (f d) |>.symm)
  exact (h g x).symm
end Equivalence
end BUFM.PositiveBG.LinePaths.GeometricLine.Base

end
end


-- Positive.EveryIdempotentIsConstantAlongTheArithmeticOrbits
section


/-! # The algebraic interpretation of connectedness on the zero fibre -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base
open scoped TensorProduct Polynomial Classical
open Reduction Primes
universe u
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 390000
variable {K H : Type u} [Field K] [Field H] [Algebra K H]
    {m : ℕ} {Γ : Type u} [Group Γ] {pr : Γ →* GK K}
    {U : Base K m}

variable [TopologicalSpace Γ] [NeZero m] {P : LinePaths pr m}
    {Y : Type u} {ρ : Γ →* Equiv.Perm Y}


namespace Equivalence
variable (E : Equivalence U P) {C D : CoverOn U}

def pair (U : Base K m) : CoverOn U := by
  letI : IsNoetherianRing U.R := IsLocalization.isNoetherianRing
    (Submonoid.powers ((Polynomial.X : K[X]) ^ m - 1)) U.R inferInstance
  exact { A := Bool → U.R, etale := Orbits.split_etale _ }

omit [NeZero m] in
theorem evaluations (e : C.A) (he : IsIdempotentElem e) (x : C.A →ₐ[U.R] U.Ω) :
    ∃ f : (pair U).A →ₐ[U.R] U.R,
      x.comp (Orbits.classifyIdem U.R he) = (Algebra.ofId U.R U.Ω).comp f := by
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp (he.map x) with h | h
  · refine ⟨Pi.evalAlgHom U.R (fun _ : Bool ↦ U.R) false,AlgHom.ext fun p ↦ ?_⟩
    change x (algebraMap U.R C.A (p true) * e + algebraMap U.R C.A (p false) * (1-e)) =
      algebraMap U.R U.Ω (p false)
    simp only [map_add,map_mul,map_sub,map_one,h,mul_zero,sub_zero,mul_one,zero_add,AlgHom.commutes]
  · refine ⟨Pi.evalAlgHom U.R (fun _ : Bool ↦ U.R) true,AlgHom.ext fun p ↦ ?_⟩
    change x (algebraMap U.R C.A (p true) * e + algebraMap U.R C.A (p false) * (1-e)) =
      algebraMap U.R U.Ω (p true)
    simp only [map_add,map_mul,map_sub,map_one,h,mul_zero,sub_self,mul_one,add_zero,AlgHom.commutes]

theorem stable (e : C.A) (he : IsIdempotentElem e) (x : C.atZero) (g : Γ) :
    (E.T C).generic ((E.T C).action g x) e = (E.T C).generic x e := by
  obtain ⟨f,hf⟩ := evaluations e he ((E.T C).generic x)
  have h := E.natural (C:=C) (D:=pair U) (Orbits.classifyIdem U.R he) g x
  rw [hf,E.fixed f g x,Equiv.apply_symm_apply,← hf] at h
  let a : Bool → U.R := fun b ↦ if b then 1 else 0
  have eq : Orbits.classifyIdem U.R he a = e := by simp [a,Orbits.classifyIdem]
  exact eq ▸ (show (E.T C).generic ((E.T C).action g x) (Orbits.classifyIdem U.R he a) =
    (E.T C).generic x (Orbits.classifyIdem U.R he a) from DFunLike.congr_fun h a)
end Equivalence
end BUFM.PositiveBG.LinePaths.GeometricLine.Base

end
end


-- Positive.TransitivityOnTheGenericFibreFromTransitivityOfTheFiniteSet
section


/-! # Transitivity on the geometric generic fibre -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base
open scoped TensorProduct Polynomial Classical
open Reduction Primes
universe u
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 390000
variable {K H : Type u} [Field K] [Field H] [Algebra K H]
    {m : ℕ} {Γ : Type u} [Group Γ] {pr : Γ →* GK K}
    {U : Base K m}

variable [TopologicalSpace Γ] [NeZero m] {P : LinePaths pr m}
    {Y : Type u} {ρ : Γ →* Equiv.Perm Y}


namespace Equivalence
variable (E : Equivalence U P) {C D : CoverOn U}

theorem connected [FaithfulSMul U.R U.Ω] (x : C.atZero)
    (horb : ∀ y, ∃ g, (E.T C).action g x = y)
    (e : C.A) (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  have hall (z : C.A →ₐ[U.R] U.Ω) : z e = (E.T C).generic x e := by
    obtain ⟨y,rfl⟩ := (E.T C).generic.surjective z
    obtain ⟨g,rfl⟩ := horb y
    exact E.stable e he x g
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp (he.map ((E.T C).generic x)) with h | h
  · exact .inl (Orbits.detect (R:=U.R) (Ω:=U.Ω) fun z ↦ (hall z).trans (h.trans (map_zero z).symm))
  · exact .inr (Orbits.detect (R:=U.R) (Ω:=U.Ω) fun z ↦ (hall z).trans (h.trans (map_one z).symm))

theorem generic_orbit [CharZero K] [Finite C.atZero]
    (x : C.atZero) (horb : ∀ y, ∃ g, (E.T C).action g x = y)
    (y : C.atZero) :
    ∃ σ : U.Ω ≃ₐ[U.R] U.Ω, σ.toAlgHom.comp ((E.T C).generic x) = (E.T C).generic y := by
  obtain ⟨hR,hΩ,h₀⟩ := Orbits.coordinate K U
  obtain ⟨hA,ht,hg⟩ := Orbits.fraction (R:=U.R) (Ω:=U.Ω)
  haveI : Finite (C.A →ₐ[U.R] U.Ω) := Finite.of_equiv C.atZero (E.T C).generic
  exact Orbits.transitive (FractionRing U.R) (E.connected x horb) _ _
end Equivalence
end BUFM.PositiveBG.LinePaths.GeometricLine.Base

end
end


-- Positive.RealizingTheRegularOrbitOfEachNormalCover
section



/-! # Regular covers detect equality by evaluation at their distinguished points -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base
open scoped TensorProduct Polynomial Classical
open Reduction Primes
universe u
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 390000
variable {K H : Type u} [Field K] [Field H] [Algebra K H]
    {m : ℕ} {Γ : Type u} [Group Γ] {pr : Γ →* GK K}
    {U : Base K m}

variable [TopologicalSpace Γ] [NeZero m] {P : LinePaths pr m}
    {Y : Type u} {ρ : Γ →* Equiv.Perm Y}


namespace Equivalence
variable (E : Equivalence U P) {C D : CoverOn U}

open Specialization.RadicalCover.Generic
variable {V W : OpenNormalSubgroup Γ} {σ τ : U.Ω ≃ₐ[U.R] U.Ω} {g h : Γ}

def Regular (V : OpenNormalSubgroup Γ) (x : C.atZero) : Prop :=
  Function.Surjective (fun g ↦ (E.T C).action g x) ∧
  ∀ g h, (E.T C).action g x = (E.T C).action h x ↔ projAt V g = projAt V h

omit [NeZero m] in
theorem action_lc [IsTopologicalGroup Γ] (V : OpenNormalSubgroup Γ) :
    IsLocallyConstant ((MulAction.toPermHom (Γ ⧸ V.toSubgroup) (Γ ⧸ V.toSubgroup)).comp
      (projAt V)) :=
  ((IsLocallyConstant.iff_continuous (projAt V)).mpr QuotientGroup.continuous_mk).comp
    (MulAction.toPermHom (Γ ⧸ V.toSubgroup) (Γ ⧸ V.toSubgroup))

theorem regular [IsTopologicalGroup Γ] [CompactSpace Γ] (V : OpenNormalSubgroup Γ) :
    ∃ (C : CoverOn U) (x : C.atZero), Finite C.atZero ∧ E.Regular V x := by
  obtain ⟨C,e,he⟩ := E.essential (Γ ⧸ V.toSubgroup) _ (action_lc V)
  have h (g : Γ) : (E.T C).action g (e 1) = e (projAt V g) := by
    rw [← he]
    exact congrArg e (mul_one _)
  refine ⟨C,e 1,Finite.of_equiv _ e,?_,fun g h' ↦ by rw [h,h,e.injective.eq_iff]⟩
  intro z
  obtain ⟨y,rfl⟩ := e.surjective z
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective V.toSubgroup y
  exact ⟨g,h g⟩
end Equivalence
end BUFM.PositiveBG.LinePaths.GeometricLine.Base

end
end


-- Positive.MappingARegularOrbitToEveryPointWithTheGivenStabilizer
section


/-! # Every point fixed by an open normal subgroup is detected on the regular cover -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base
open scoped TensorProduct Polynomial Classical
open Reduction Primes
universe u
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 390000
variable {K H : Type u} [Field K] [Field H] [Algebra K H]
    {m : ℕ} {Γ : Type u} [Group Γ] {pr : Γ →* GK K}
    {U : Base K m}

variable [TopologicalSpace Γ] [NeZero m] {P : LinePaths pr m}
    {Y : Type u} {ρ : Γ →* Equiv.Perm Y}


namespace Equivalence
variable (E : Equivalence U P) {C D : CoverOn U}

open Specialization.RadicalCover.Generic
variable {V W : OpenNormalSubgroup Γ} {σ τ : U.Ω ≃ₐ[U.R] U.Ω} {g h : Γ}

def Fixed (V : OpenNormalSubgroup Γ) (x : C.atZero) : Prop :=
  ∀ g : Γ, g ∈ V → (E.T C).action g x = x

theorem factor {x : C.atZero} {y : D.atZero} (hx : E.Regular V x) (hy : E.Fixed V y) :
    ∃ j : D.A →ₐ[U.R] C.A, ∀ g, (E.T D).generic ((E.T D).action g y) =
      ((E.T C).generic ((E.T C).action g x)).comp j := by
  let a := (E.T C).action
  let b := (E.T D).action
  have compat (g h : Γ) (e : a g x = a h x) : b g y = b h y := by
    have u : g⁻¹ * h ∈ V := QuotientGroup.eq.mp ((hx.2 g h).mp e)
    have hy' : b (g⁻¹ * h) y = y := hy _ u
    calc
      _ = b g (b (g⁻¹ * h) y) := congrArg (b g) hy'.symm
      _ = _ := by rw [← Equiv.Perm.mul_apply,← map_mul,mul_inv_cancel_left]
  choose r hr using hx.1
  let f : C.atZero → D.atZero := fun z ↦ b (r z) y
  have eq (g : Γ) : f (a g x) = b g y := compat _ g (hr _)
  have he : ∀ g z, f (a g z) = b g (f z) := by
    intro g z
    obtain ⟨h,hh⟩ := hx.1 z
    change a h x = z at hh
    rw [← hh,eq,← Equiv.Perm.mul_apply,← map_mul,eq,map_mul,Equiv.Perm.mul_apply]
  obtain ⟨j,hj⟩ := (E.fullFaithful C D f).mp he
  exact ⟨j,fun g ↦ by change (E.T D).generic (b g y) = _; rw [← eq];exact hj _⟩
end Equivalence
end BUFM.PositiveBG.LinePaths.GeometricLine.Base

end
end


-- Positive.OneComparisonOnARegularCoverControlsItsWholeQuotient
section


/-! # The two finite lifting statements on a regular cover -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base
open scoped TensorProduct Polynomial Classical
open Reduction Primes
universe u
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 390000
variable {K H : Type u} [Field K] [Field H] [Algebra K H]
    {m : ℕ} {Γ : Type u} [Group Γ] {pr : Γ →* GK K}
    {U : Base K m}

variable [TopologicalSpace Γ] [NeZero m] {P : LinePaths pr m}
    {Y : Type u} {ρ : Γ →* Equiv.Perm Y}


namespace Equivalence
variable (E : Equivalence U P) {C D : CoverOn U}

open Specialization.RadicalCover.Generic
variable {V W : OpenNormalSubgroup Γ} {σ τ : U.Ω ≃ₐ[U.R] U.Ω} {g h : Γ}

def test (V : OpenNormalSubgroup Γ) (σ : U.Ω ≃ₐ[U.R] U.Ω) (g : Γ) : Prop :=
  ∀ (D : CoverOn U) (y : D.atZero), E.Fixed V y → ∀ a,
    σ ((E.T D).generic y a) = (E.T D).generic ((E.T D).action g y) a

theorem test_mono (hw : W ≤ V) (he : E.test W σ g) : E.test V σ g :=
  fun D y hy ↦ he D y (fun b hb ↦ hy b (hw hb))

theorem on_regular {x : C.atZero} (hx : E.Regular V x)
    (he : σ.toAlgHom.comp ((E.T C).generic x) = (E.T C).generic ((E.T C).action g x)) :
    E.test V σ g := by
  intro D y hy a
  obtain ⟨j,hj⟩ := E.factor hx hy
  have h1 := hj 1
  simp only [map_one,Equiv.Perm.one_apply] at h1
  rw [h1,hj g]
  exact DFunLike.congr_fun he (j a)

variable [IsTopologicalGroup Γ] [CompactSpace Γ]

theorem lift_at (σ : U.Ω ≃ₐ[U.R] U.Ω) (V : OpenNormalSubgroup Γ) :
    ∃ g : Γ, E.test V σ g := by
  obtain ⟨C,x,_,hx⟩ := E.regular V
  obtain ⟨y,hy⟩ := (E.T C).generic.surjective (σ.toAlgHom.comp ((E.T C).generic x))
  obtain ⟨g,hg⟩ := hx.1 y
  exact ⟨g,E.on_regular hx (hy.symm.trans (congrArg (E.T C).generic hg.symm))⟩

theorem realize_at [CharZero K] (g : Γ) (V : OpenNormalSubgroup Γ) :
    ∃ σ : U.Ω ≃ₐ[U.R] U.Ω, E.test V σ g := by
  obtain ⟨C,x,hf,hx⟩ := E.regular V
  obtain ⟨σ,hσ⟩ := E.generic_orbit x hx.1 ((E.T C).action g x)
  exact ⟨σ,E.on_regular hx hσ⟩
end Equivalence
end BUFM.PositiveBG.LinePaths.GeometricLine.Base

end
end


-- Positive.TheSimultaneousGenericActionByCompactnessOnBothSides
section


/-! # Common solutions of the finite tests on either compact group -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base
open scoped TensorProduct Polynomial Classical
open Reduction Primes
universe u
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 390000
variable {K H : Type u} [Field K] [Field H] [Algebra K H]
    {m : ℕ} {Γ : Type u} [Group Γ] {pr : Γ →* GK K}
    {U : Base K m}

variable [TopologicalSpace Γ] [NeZero m] {P : LinePaths pr m}
    {Y : Type u} {ρ : Γ →* Equiv.Perm Y}


namespace Equivalence
variable (E : Equivalence U P) {C D : CoverOn U}

open Specialization.RadicalCover.Generic
variable {V W : OpenNormalSubgroup Γ} {σ τ : U.Ω ≃ₐ[U.R] U.Ω} {g h : Γ}

variable [IsTopologicalGroup Γ] [CompactSpace Γ] [TotallyDisconnectedSpace Γ]

theorem choose_all {Z : Type u} [TopologicalSpace Z] [CompactSpace Z]
    (S : OpenNormalSubgroup Γ → Set Z)
    (hm : ∀ V W, W ≤ V → S W ⊆ S V)
    (hn : ∀ V, (S V).Nonempty) (hc : ∀ V, IsClosed (S V)) :
    ∃ z : Z, ∀ V, z ∈ S V := by
  have hd : Directed (· ⊇ ·) S :=
    fun V W ↦ ⟨V ⊓ W,hm _ _ inf_le_left,hm _ _ inf_le_right⟩
  obtain ⟨W,_⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhd_of_one
    isOpen_univ (Set.mem_univ (1:Γ))
  haveI : Nonempty (OpenNormalSubgroup Γ) := ⟨W⟩
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    S hd hn (fun V ↦ (hc V).isCompact) hc
  exact ⟨z,Set.mem_iInter.mp hz⟩

theorem lift (σ : U.Ω ≃ₐ[U.R] U.Ω) : ∃ g : Γ, ∀ V, E.test V σ g := by
  apply choose_all (fun V ↦ {g | E.test V σ g}) (fun _ _ h _ ↦ E.test_mono h) (E.lift_at σ)
  intro V
  simp only [test,Set.setOf_forall]
  refine isClosed_iInter fun D ↦ isClosed_iInter fun y ↦
    isClosed_iInter fun _ ↦ isClosed_iInter fun a ↦ ?_
  have hc := ((E.T D).lc y).comp (fun z ↦ (E.T D).generic z a)
  simpa only [Function.comp_def,eq_comm] using (hc.isClosed_fiber (σ ((E.T D).generic y a)))
end Equivalence
end BUFM.PositiveBG.LinePaths.GeometricLine.Base

end
end


-- Positive.TheReverseLiftingFromEveryElementOfTheArithmeticGroup
section


/-! # A single automorphism realizes a prescribed arithmetic action on all fibres -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base
open scoped TensorProduct Polynomial Classical
open Reduction Primes
universe u
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 390000
variable {K H : Type u} [Field K] [Field H] [Algebra K H]
    {m : ℕ} {Γ : Type u} [Group Γ] {pr : Γ →* GK K}
    {U : Base K m}

variable [TopologicalSpace Γ] [NeZero m] {P : LinePaths pr m}
    {Y : Type u} {ρ : Γ →* Equiv.Perm Y}


namespace Equivalence
variable (E : Equivalence U P) {C D : CoverOn U}

open Specialization.RadicalCover.Generic
variable {V W : OpenNormalSubgroup Γ} {σ τ : U.Ω ≃ₐ[U.R] U.Ω} {g h : Γ}

variable [IsTopologicalGroup Γ] [CompactSpace Γ] [TotallyDisconnectedSpace Γ]

theorem realize [CharZero K] (g : Γ) : ∃ σ : U.Ω ≃ₐ[U.R] U.Ω, ∀ V, E.test V σ g := by
  obtain ⟨_,hΩ,h₀⟩ := Orbits.coordinate K U
  obtain ⟨hA,ht,hg⟩ := Orbits.fraction (R:=U.R) (Ω:=U.Ω)
  let L := FractionRing U.R
  let S (V : OpenNormalSubgroup Γ) :=
    {τ : U.Ω ≃ₐ[L] U.Ω | E.test V (τ.restrictScalars U.R) g}
  have hn (V) : (S V).Nonempty := by
    obtain ⟨σ,hσ⟩ := E.realize_at g V
    obtain ⟨τ,rfl⟩ := Orbits.lifts L σ
    exact ⟨τ,hσ⟩
  have hc (V) : IsClosed (S V) := by
    simp only [S,test,Set.setOf_forall]
    refine isClosed_iInter fun D ↦ isClosed_iInter fun y ↦
      isClosed_iInter fun _ ↦ isClosed_iInter fun a ↦ ?_
    exact (Orbits.point_lc (L:=L) ((E.T D).generic y a)).isClosed_fiber
      ((E.T D).generic ((E.T D).action g y) a)
  obtain ⟨τ,hτ⟩ := choose_all S (fun _ _ h _ ↦ E.test_mono h) hn hc
  exact ⟨τ.restrictScalars U.R,hτ⟩
end Equivalence
end BUFM.PositiveBG.LinePaths.GeometricLine.Base

end
end


-- Positive.TheActionOnAllFibresDeterminesTheArithmeticElement
section


/-! # Uniqueness and passage from normal tests to arbitrary fibres -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base
open scoped TensorProduct Polynomial Classical
open Reduction Primes
universe u
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 390000
variable {K H : Type u} [Field K] [Field H] [Algebra K H]
    {m : ℕ} {Γ : Type u} [Group Γ] {pr : Γ →* GK K}
    {U : Base K m}

variable [TopologicalSpace Γ] [NeZero m] {P : LinePaths pr m}
    {Y : Type u} {ρ : Γ →* Equiv.Perm Y}


namespace Equivalence
variable (E : Equivalence U P) {C D : CoverOn U}

open Specialization.RadicalCover.Generic
variable {V W : OpenNormalSubgroup Γ} {σ τ : U.Ω ≃ₐ[U.R] U.Ω} {g h : Γ}

def agrees (σ : U.Ω ≃ₐ[U.R] U.Ω) (g : Γ) : Prop :=
  ∀ (C : CoverOn U) (x : C.atZero) a,
    σ ((E.T C).generic x a) = (E.T C).generic ((E.T C).action g x) a

variable [IsTopologicalGroup Γ] [CompactSpace Γ] [TotallyDisconnectedSpace Γ]

theorem agrees_all (h : ∀ V, E.test V σ g) : E.agrees σ g := by
  intro C x
  obtain ⟨V,hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhd_of_one
    (((E.T C).lc x).isOpen_fiber x) (by simp)
  exact h V C x (fun _ hz ↦ hV hz)

theorem unique (e : E.agrees σ g) (e' : E.agrees σ h) : g = h := by
  apply eq_of_covers
  intro V
  obtain ⟨C,x,_,hx⟩ := E.regular V
  apply (hx.2 g h).mp
  apply (E.T C).generic.injective
  exact AlgHom.ext fun a ↦ (e C x a).symm.trans (e' C x a)

theorem exists_agree (σ : U.Ω ≃ₐ[U.R] U.Ω) : ∃ g : Γ, E.agrees σ g :=
  (E.lift σ).imp fun _ ↦ E.agrees_all
end Equivalence
end BUFM.PositiveBG.LinePaths.GeometricLine.Base

end
end


-- Positive.ConstructingTheGenericSurjectionFromTheFiniteEtaleEquivalence
section


/-! # The generic homomorphism and its restriction to constants -/
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base
open scoped TensorProduct Polynomial Classical
open Reduction Primes
universe u
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 390000
variable {K H : Type u} [Field K] [Field H] [Algebra K H]
    {m : ℕ} {Γ : Type u} [Group Γ] {pr : Γ →* GK K}
    {U : Base K m}

variable [TopologicalSpace Γ] [NeZero m] {P : LinePaths pr m}
    {Y : Type u} {ρ : Γ →* Equiv.Perm Y}


namespace Equivalence
variable (E : Equivalence U P) {C D : CoverOn U}

open Specialization.RadicalCover.Generic
variable {V W : OpenNormalSubgroup Γ} {σ τ : U.Ω ≃ₐ[U.R] U.Ω} {g h : Γ}

variable [IsTopologicalGroup Γ] [CompactSpace Γ] [TotallyDisconnectedSpace Γ]

def genericMap : (U.Ω ≃ₐ[U.R] U.Ω) →* Γ where
  toFun σ := (E.exists_agree σ).choose
  map_one' := E.unique (E.exists_agree 1).choose_spec (by
    intro C x a
    rw [map_one,Equiv.Perm.one_apply]
    rfl)
  map_mul' σ τ := E.unique (E.exists_agree (σ * τ)).choose_spec (by
    intro C x a
    rw [AlgEquiv.mul_apply,(E.exists_agree τ).choose_spec C x a,
      (E.exists_agree σ).choose_spec C _ a,map_mul,Equiv.Perm.mul_apply])

theorem atGeneric (σ : U.Ω ≃ₐ[U.R] U.Ω) : E.agrees σ (E.genericMap σ) :=
  (E.exists_agree σ).choose_spec

def surjection [CharZero K] : U.GenericSurjection pr where
  η := E.genericMap
  onto g := by
    obtain ⟨σ,hσ⟩ := E.realize g
    exact ⟨σ,E.unique (E.atGeneric σ) (E.agrees_all hσ)⟩
  constants σ c := by
    obtain ⟨C,x,a,he⟩ := E.constants c
    have h := he 1
    rw [map_one,map_one,Equiv.Perm.one_apply] at h
    change (E.T C).generic x a = U.embed c at h
    exact (congrArg σ h.symm).trans ((E.atGeneric σ C x a).trans (he _))

include E in
theorem classify [CharZero K] : U.Classification P :=
  ⟨E.surjection,fun C ↦ ⟨(E.T C).action,(E.T C).zero,(E.T C).generic,
    fun σ ↦ E.atGeneric σ C,(E.T C).path,(E.T C).atSection⟩,E.essential⟩
end Equivalence
end BUFM.PositiveBG.LinePaths.GeometricLine.Base

end
end


-- Positive.InterpretingTheTwoArrowsWithTheFormalLocalParameter
section


/-! # The two arrows from the generic and local points on the formal disc -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical
universe u
namespace Generic
variable {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H]
set_option maxHeartbeats 3900000

variable {K F : Type u} [Field K] [Field F] {w : RootIdeal K} {v : Place K} {t : K}
    {j₀ : AlgebraicClosure K →+* F} {a : F} {gen : GK F →* H} {sectionMap : GK K →* H}
    {loop : H}
set_option synthInstance.maxHeartbeats 390000


def AtThePuncturedDisc (w : RootIdeal K) (t : K) (sectionMap : GK K →* H) (loop : H) : Prop :=
  ∃ (L : Type u) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L)
    (f : AlgebraicClosure K →+* L),
    Nonempty (DiscDiagram (localConstants f) (localParameter L) w t sectionMap loop)

omit [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H] in
theorem AtThePuncturedDisc.covers [CharZero K] (h : AtThePuncturedDisc w t sectionMap loop)
    (hw : w.IsPrime) : AtFiniteCovers w t sectionMap loop := by
  obtain ⟨L,hL,hc,hac,f,⟨X⟩⟩ := h
  haveI : CharZero (PowerSeries L) := (PowerSeries.constantCoeff L).charZero
  haveI : CharZero (punctured L) := IsFractionRing.charZero _
  have hn : localParameter L ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (PowerSeries L) (punctured L))).mpr
      PowerSeries.X_irreducible.ne_zero
  refine ⟨L,hL,hc,hac,f,X.f.comp X.generic,X.cont.comp X.generic_cont,X.turns,?_⟩
  exact X.finite hw hn (z:=PowerSeries.X (R:=L)) PowerSeries.X_irreducible rfl

end Generic
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.EquivariantTransportBetweenTwoFibresOfTheSameRootCover
section



/-! # Transport between the two sets of roots using one point on each -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical
universe u
namespace Generic
variable {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H]
set_option maxHeartbeats 3900000

variable {K F : Type u} [Field K] [Field F] {w : RootIdeal K} {v : Place K} {t : K}
    {j₀ : AlgebraicClosure K →+* F} {a : F} {gen : GK F →* H} {sectionMap : GK K →* H}
    {loop : H}
set_option synthInstance.maxHeartbeats 390000



namespace Transport
variable (j₀ : AlgebraicClosure K →+* F) (ht : t ≠ 0) (i : Level w)

def label (ht : t ≠ 0) (x : Fibre t i) : rootsOfUnity i.degree (AInt K) :=
  (transitive ht (point t i) x).choose

theorem label_action (ht : t ≠ 0) (x : Fibre t i) (z : rootsOfUnity i.degree (AInt K)) :
    label i ht (rotate x z) = label i ht x * z := by
  apply Covers.rotate_free ht (point t i)
  rw [← rotate_twice]
  exact (transitive ht (point t i) (rotate x z)).choose_spec.trans
    (congrArg (fun y ↦ rotate y z) (transitive ht (point t i) x).choose_spec.symm)

def root (a : F) (i : Level w) :=
  (IsAlgClosed.exists_pow_nat_eq (algebraMap F (AlgebraicClosure F) a) (NeZero.pos i.degree)).choose

def moved (a : F) (ht : t ≠ 0) (i : Level w) (x : Fibre t i) :=
  root a i * constants j₀ (label i ht x).val.val.val

theorem equation (a : F) (ht : t ≠ 0) (i : Level w) (x : Fibre t i) :
    (moved j₀ a ht i x) ^ i.degree = algebraMap F _ a := by
  rw [moved,mul_pow,unit_power,mul_one]
  exact (IsAlgClosed.exists_pow_nat_eq (algebraMap F (AlgebraicClosure F) a)
    (NeZero.pos i.degree)).choose_spec

theorem equivariant (a : F) (ht : t ≠ 0) (i : Level w) (x : Fibre t i)
    (z : rootsOfUnity i.degree (AInt K)) :
    moved j₀ a ht i (rotate x z) = moved j₀ a ht i x * constants j₀ z.val.val.val := by
  rw [moved,moved,label_action,mul_assoc]
  exact congrArg (root a i * ·) (map_mul (constants j₀) _ _)

end Transport

end Generic
end BUFM.PositiveBG.Specialization.RadicalCover

end
end


-- Positive.TheTwoRootFibresFromTheGeometricRadicalQuotient
section



/-! # The compact radical quotient realizes the comparison of both fibres -/
noncomputable section
namespace BUFM.PositiveBG.Specialization.RadicalCover
open Reduction Primes RootAction RootAction.Radical
open scoped Classical
universe u
namespace Generic
variable {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H]
set_option maxHeartbeats 3900000

variable {K F : Type u} [Field K] [Field F] {w : RootIdeal K} {v : Place K} {t : K}
    {j₀ : AlgebraicClosure K →+* F} {a : F} {gen : GK F →* H} {sectionMap : GK K →* H}
    {loop : H}
set_option synthInstance.maxHeartbeats 390000



variable [NumberField K] [CharZero F] (j₀ : AlgebraicClosure K →+* F) (ha : a ≠ 0)
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Algebra R F] [IsFractionRing R F] {z : R}

def actualFibres (ht : t ≠ 0) (hz : Irreducible z) (he : a = algebraMap R F z)
    (s : inertia w →* GroupAt j₀ ha w)
    (hs : ∀ (i : Level w) (x : inertia w) (r : Fibre t⁻¹ i),
      (rotate r (coord j₀ ha i (s x))).val = actOn x.val r.val) :
    RootFibres (GroupAt j₀ ha w) j₀ a w t :=
  let C := covers j₀ ha w hz he (inv_ne_zero ht)
  { generic := proj j₀ ha w
    generic_cont := QuotientGroup.continuous_mk
    special := s
    perm := C.perm
    lc := C.continuous
    deck := C.deck
    power := C.power
    detects := fun b hb ↦ C.detects b 1 (fun i x ↦ (hb i x).trans
      (show C.perm i 1 x = x by rw [map_one]; rfl).symm)
    transport := Transport.moved j₀ a (inv_ne_zero ht)
    root := Transport.equation j₀ a (inv_ne_zero ht)
    labels := Transport.equivariant j₀ a (inv_ne_zero ht)
    at_generic := fun i x g ↦
      (Transport.equivariant j₀ a (inv_ne_zero ht) i x (kummer j₀ ha i g)).trans
        (acts j₀ ha i g (Transport.equation j₀ a (inv_ne_zero ht) i x)).symm
    at_special := fun i x g ↦ hs i g x }

end Generic
end BUFM.PositiveBG.Specialization.RadicalCover

end
end
