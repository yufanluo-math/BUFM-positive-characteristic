import JacGlobalLines



/-! # The central fibre of the odd pencil

Use the origin section of the geometric fundamental group. Its finite-level
actions are Jacobi sums. Base change on constants and equivariant path
transport give the local characters over any of the auxiliary CM fields.
The crystalline columns already constructed for these characters remove
the centre from the comparison hypothesis.
-/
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
open Matrix Module Finset BUFM.PositiveBG BUFM.Dwork.Fermat BUFM.Singular.Central.Fourier
open BUFM.Dwork BUFM.Dwork.DualPair BUFM.Dwork.DualPair.Integral BUFM.Dwork.DualPair.Integral.Diagonal
open SinglePlace CharacterPair CharacterPair.IntegralStalk Ground Ground.Projective
open Hodge.TateFixed Hodge.TateFixed.Inertial RealCohomology.Descent
open BUFM.Control.Adeles.Pieces BUFM.Reduction
open scoped TensorProduct
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 510000

open SinglePlace.Hodge BUFM.Dwork.Matching BUFM.Primes BaseChange.Satake.Cuspidal.LocalWD
namespace HodgeColumn
variable {K N ι : Type u} [Field K] [Field N] [Fintype ι] [DecidableEq ι]
    [NumberField K] [NumberField N] [Algebra N K] {D : Numbers}
    {e : ι ≃ Index D.r} {ζ : N} {hz : IsPrimitiveRoot ζ D.m}
    {p : ℕ} [Fact p.Prime] (O : Operators e hz)
    (ρ : GK K →* Matrix O.W O.W ℤ_[p])
    {x : K} (hx : x^D.m ≠ 1) (C : Cp.{u} p)
    (s : AlgebraicClosure K →+* TateFixed.A p)


open Crystalline Crystalline.Rational Crystalline.Rational.Logarithm.Change
open LocalModel LocalModel.PeriodField LocalModel.ScalarPeriods.FieldData
open DR
attribute [local instance] Ground.LogField.base
variable {B : Model p} {ℒ : Logarithm B} {t : B.Rˣ} (X : Ground.DeRham.{u} ℒ t)
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1020000

open SinglePlace.Induction SinglePlace.OrdinaryGrading
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
open BUFM.Periods.Weil.RationalDescent Trivialization
open AtCoefficient.PrimitiveDescent ReferenceLabel BUFM.PoleProof.Section
open Shared Trivialization.FermatGround
attribute [local instance] PeriodField.fieldBase
set_option maxHeartbeats 24000000
set_option synthInstance.maxHeartbeats 1400000
set_option maxRecDepth 6600

open LinePaths.GeometricLine LinePaths.GeometricLine.Base LinePaths.GeometricLine.Base.GeometricPoint
open IntegralLine SeparateLevels Meridians.ComplexPoints Levels
open Jacobi.Local BUFM.Singular.Central
open BUFM.PositiveBG.Hypersurface

variable {F H W : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    {p m a : ℕ} [NeZero m] [Fact p.Prime] (w : FieldView F H)
    [Fintype W] [DecidableEq W] {β : AlgebraicClosure F →+* ℂ} {V : Compass.Integral m W}
    {T : Levels β V p}

/- The base-field path at zero from JrGeoZeroRoots, with its finite-level action as in JrGeoZeroTrace. -/
omit [NumberField F] [NumberField H] in
theorem at_initial (U : Base F m) (x : U.R) :
    w.e (U.evaluate (initial F m) x) = U.evaluate (initial H m) x := by
  have e : w.e.toAlgHom.comp (U.evaluate (initial F m)) = U.evaluate (initial H m) := by
    apply determined_by_X
    rw [AlgHom.comp_apply,evaluate_X,evaluate_X,map_zero,map_zero,map_zero]
  exact DFunLike.congr_fun e x

def startPath (m : ℕ) [NeZero m] : Between w (0:H) (initial H m) where
  send B := by
    let U := chosen F m
    letI := (U.evaluate (initial F m)).toRingHom.toAlgebra
    letI := (U.evaluate (initial H m)).toRingHom.toAlgebra
    let e : AlgebraicClosure F ≃ₐ[U.R] AlgebraicClosure H :=
      { w.e.toRingEquiv with commutes' := at_initial w U }
    exact
      { toFun := fun x ↦ e.toAlgHom.comp x
        invFun := fun x ↦ e.symm.toAlgHom.comp x
        left_inv := fun x ↦ points_equal fun a ↦ e.symm_apply_apply (x a)
        right_inv := fun x ↦ points_equal fun a ↦ e.apply_symm_apply (x a) }
  natural _ _ := points_equal fun _ ↦ rfl
  constants R _ _ _ i x e r := congrArg w.e (e r)

theorem origin_action {B : Compass.Integral m W} (T : SeparateLevels.Level β B p a) (g : GK H)
    (x : W → ZMod (p^a)) :
    T.action (startPath w m) g x = T.origin (w.emb g) x := by
  apply (T.label (startPath w m)).injective
  refine (FibrePairs.orbit_eq _ g x).trans ?_
  let A := GroundLine.changeBase p (chosen F m) T.V
  have h : T.zero (T.origin (w.emb g) x) = move (w.emb g) (T.zero x) :=
    FibrePairs.orbit_eq T.zero (w.emb g) x
  change move g ((startPath w m).send A (T.zero x)) =
    (startPath w m).send A (T.zero (T.origin (w.emb g) x))
  rw [h]
  exact points_equal fun y ↦ (w.compat g (T.zero x y)).symm

end HodgeColumn
end BUFM.PoleProof
end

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
open Matrix Module Finset BUFM.PositiveBG BUFM.Dwork.Fermat BUFM.Singular.Central.Fourier
open BUFM.Dwork BUFM.Dwork.DualPair BUFM.Dwork.DualPair.Integral BUFM.Dwork.DualPair.Integral.Diagonal
open SinglePlace CharacterPair CharacterPair.IntegralStalk Ground Ground.Projective
open Hodge.TateFixed Hodge.TateFixed.Inertial RealCohomology.Descent
open BUFM.Control.Adeles.Pieces BUFM.Reduction
open scoped TensorProduct
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 510000

open SinglePlace.Hodge BUFM.Dwork.Matching BUFM.Primes BaseChange.Satake.Cuspidal.LocalWD
namespace HodgeColumn
variable {K N ι : Type u} [Field K] [Field N] [Fintype ι] [DecidableEq ι]
    [NumberField K] [NumberField N] [Algebra N K] {D : Numbers}
    {e : ι ≃ Index D.r} {ζ : N} {hz : IsPrimitiveRoot ζ D.m}
    {p : ℕ} [Fact p.Prime] (O : Operators e hz)
    (ρ : GK K →* Matrix O.W O.W ℤ_[p])
    {x : K} (hx : x^D.m ≠ 1) (C : Cp.{u} p)
    (s : AlgebraicClosure K →+* TateFixed.A p)


open Crystalline Crystalline.Rational Crystalline.Rational.Logarithm.Change
open LocalModel LocalModel.PeriodField LocalModel.ScalarPeriods.FieldData
open DR
attribute [local instance] Ground.LogField.base
variable {B : Model p} {ℒ : Logarithm B} {t : B.Rˣ} (X : Ground.DeRham.{u} ℒ t)
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1020000

open SinglePlace.Induction SinglePlace.OrdinaryGrading
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
open BUFM.Periods.Weil.RationalDescent Trivialization
open AtCoefficient.PrimitiveDescent ReferenceLabel BUFM.PoleProof.Section
open Shared Trivialization.FermatGround
attribute [local instance] PeriodField.fieldBase
set_option maxHeartbeats 24000000
set_option synthInstance.maxHeartbeats 1400000
set_option maxRecDepth 6600

open LinePaths.GeometricLine LinePaths.GeometricLine.Base LinePaths.GeometricLine.Base.GeometricPoint
open IntegralLine SeparateLevels Meridians.ComplexPoints Levels
open Jacobi.Local BUFM.Singular.Central
open BUFM.PositiveBG.Hypersurface

variable {F H W : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    {p m a : ℕ} [NeZero m] [Fact p.Prime] (w : FieldView F H)
    [Fintype W] [DecidableEq W] {β : AlgebraicClosure F →+* ℂ} {V : Compass.Integral m W}
    {T : Levels β V p}

variable [Algebra F N] [Algebra H K]
    (Q : FieldView F N) (Q' : FieldView H K) (hc : FieldView.Rigidity.Constants Q w Q')

include hc in
theorem constants_view :
    ∃ Z : FieldView N K, ∀ g, w.emb (Q'.emb g) = Q.emb (Z.emb g) := by
  let E := (Q.e.symm.toRingEquiv.trans w.e.toRingEquiv).trans Q'.e.toRingEquiv
  have h (x : N) : E (algebraMap N (AlgebraicClosure N) x) =
      algebraMap N (AlgebraicClosure K) x := by
    rw [IsScalarTower.algebraMap_apply N K (AlgebraicClosure K)]
    exact hc x
  let Z : FieldView N K := ⟨{ E with commutes' := h }⟩
  have he (x : AlgebraicClosure F) : Z.e (Q.e x) = Q'.e (w.e x) := by
    change Q'.e (w.e (Q.e.symm (Q.e x))) = _
    rw [AlgEquiv.symm_apply_apply]
  refine ⟨Z,fun g => ?_⟩
  apply AlgEquiv.ext
  intro x
  apply Q.e.injective
  apply Z.e.injective
  change Z.e (Q.e (actOn (w.emb (Q'.emb g)) x)) =
    Z.e (Q.e (actOn (Q.emb (Z.emb g)) x))
  rw [he,w.compat,Q'.compat,Q.compat,Z.compat,he]

theorem two_starts (c : T.Tower) (g : GK H) (g' : GK N) (he : w.emb g = Q.emb g') :
    c.stalk (startPath w m) g = c.stalk (startPath Q m) g' := by
  apply (c.entries (startPath w m) g).unique
  intro a ha i j
  rw [c.entries,origin_action,origin_action,he]

end HodgeColumn
end BUFM.PoleProof
end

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
open Matrix Module Finset BUFM.PositiveBG BUFM.Dwork.Fermat BUFM.Singular.Central.Fourier
open BUFM.Dwork BUFM.Dwork.DualPair BUFM.Dwork.DualPair.Integral BUFM.Dwork.DualPair.Integral.Diagonal
open SinglePlace CharacterPair CharacterPair.IntegralStalk Ground Ground.Projective
open Hodge.TateFixed Hodge.TateFixed.Inertial RealCohomology.Descent
open BUFM.Control.Adeles.Pieces BUFM.Reduction
open scoped TensorProduct
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 510000

open SinglePlace.Hodge BUFM.Dwork.Matching BUFM.Primes BaseChange.Satake.Cuspidal.LocalWD
namespace HodgeColumn
variable {K N ι : Type u} [Field K] [Field N] [Fintype ι] [DecidableEq ι]
    [NumberField K] [NumberField N] [Algebra N K] {D : Numbers}
    {e : ι ≃ Index D.r} {ζ : N} {hz : IsPrimitiveRoot ζ D.m}
    {p : ℕ} [Fact p.Prime] (O : Operators e hz)
    (ρ : GK K →* Matrix O.W O.W ℤ_[p])
    {x : K} (hx : x^D.m ≠ 1) (C : Cp.{u} p)
    (s : AlgebraicClosure K →+* TateFixed.A p)


open Crystalline Crystalline.Rational Crystalline.Rational.Logarithm.Change
open LocalModel LocalModel.PeriodField LocalModel.ScalarPeriods.FieldData
open DR
attribute [local instance] Ground.LogField.base
variable {B : Model p} {ℒ : Logarithm B} {t : B.Rˣ} (X : Ground.DeRham.{u} ℒ t)
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1020000

open SinglePlace.Induction SinglePlace.OrdinaryGrading
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
open BUFM.Periods.Weil.RationalDescent Trivialization
open AtCoefficient.PrimitiveDescent ReferenceLabel BUFM.PoleProof.Section
open Shared Trivialization.FermatGround
attribute [local instance] PeriodField.fieldBase
set_option maxHeartbeats 24000000
set_option synthInstance.maxHeartbeats 1400000
set_option maxRecDepth 6600

open LinePaths.GeometricLine LinePaths.GeometricLine.Base LinePaths.GeometricLine.Base.GeometricPoint
open IntegralLine SeparateLevels Meridians.ComplexPoints Levels
open Jacobi.Local BUFM.Singular.Central
open BUFM.PositiveBG.Hypersurface

open ProjectiveBetti
variable {J B : Type u} [Fintype J] [Field B]
    {m : ℕ} [NeZero m] {ξ : N} (hξ : IsPrimitiveRoot ξ m)
    (hp : ¬p ∣ m) (Y : Lattice N J m)

include hp hξ in
theorem order_unit : IsUnit (Fintype.card (J → rootsOfUnity m N) : ℤ_[p]) := by
  rw [Fintype.card_fun,(anchor_primitive hξ).card_rootsOfUnity',Nat.cast_pow]
  apply IsUnit.pow
  by_contra h
  have h₀ := mem_nonunits_iff.mpr h
  rw [← IsLocalRing.mem_maximalIdeal,← PadicInt.ker_toZMod,RingHom.mem_ker,map_natCast,
    CharP.cast_eq_zero_iff _ p] at h₀
  exact hp h₀

theorem from_reductions (ρ₀ : rootsOfUnity m N ≃* rootsOfUnity m B) (q : ℕ)
    (A : Matrix Y.W Y.W ℤ_[p])
    (he : ∀ a : ℕ, 0 < a → (PadicInt.toZModPow a).mapMatrix A =
      Fermat.fermatEnd Y (Fermat.reduced_unit hξ _ hp a) ρ₀ q) :
    (algebraMap ℤ_[p] ℚ_[p]).mapMatrix A =
      Fermat.fermatEnd Y (unit_card p _) ρ₀ q := by
  have hG := order_unit (J:=J) hξ hp
  have hi : A = Fermat.fermatEnd Y hG ρ₀ q := by
    apply Matrix.ext
    intro i j
    apply PadicInt.ext_of_toZModPow.mp
    intro a
    rcases Nat.eq_zero_or_pos a with h|h
    · subst a
      haveI : Subsingleton (ZMod (p^0)) := by rw [pow_zero]; infer_instance
      exact Subsingleton.elim _ _
    have ht := he a h
    rw [← Fermat.fermatEnd_map Y hG ρ₀ _ (PadicInt.toZModPow a)] at ht
    exact congrArg (fun X => X i j) ht
  rw [hi,Fermat.fermatEnd_map Y hG ρ₀ (unit_card p _) (algebraMap ℤ_[p] ℚ_[p])]

end HodgeColumn
end BUFM.PoleProof
end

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
open Matrix Module Finset BUFM.PositiveBG BUFM.Dwork.Fermat BUFM.Singular.Central.Fourier
open BUFM.Dwork BUFM.Dwork.DualPair BUFM.Dwork.DualPair.Integral BUFM.Dwork.DualPair.Integral.Diagonal
open SinglePlace CharacterPair CharacterPair.IntegralStalk Ground Ground.Projective
open Hodge.TateFixed Hodge.TateFixed.Inertial RealCohomology.Descent
open BUFM.Control.Adeles.Pieces BUFM.Reduction
open scoped TensorProduct
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 510000

open SinglePlace.Hodge BUFM.Dwork.Matching BUFM.Primes BaseChange.Satake.Cuspidal.LocalWD
namespace HodgeColumn
variable {K N ι : Type u} [Field K] [Field N] [Fintype ι] [DecidableEq ι]
    [NumberField K] [NumberField N] [Algebra N K] {D : Numbers}
    {e : ι ≃ Index D.r} {ζ : N} {hz : IsPrimitiveRoot ζ D.m}
    {p : ℕ} [Fact p.Prime] (O : Operators e hz)
    (ρ : GK K →* Matrix O.W O.W ℤ_[p])
    {x : K} (hx : x^D.m ≠ 1) (C : Cp.{u} p)
    (s : AlgebraicClosure K →+* TateFixed.A p)


open Crystalline Crystalline.Rational Crystalline.Rational.Logarithm.Change
open LocalModel LocalModel.PeriodField LocalModel.ScalarPeriods.FieldData
open DR
attribute [local instance] Ground.LogField.base
variable {B : Model p} {ℒ : Logarithm B} {t : B.Rˣ} (X : Ground.DeRham.{u} ℒ t)
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1020000

open SinglePlace.Induction SinglePlace.OrdinaryGrading
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
open BUFM.Periods.Weil.RationalDescent Trivialization
open AtCoefficient.PrimitiveDescent ReferenceLabel BUFM.PoleProof.Section
open Shared Trivialization.FermatGround
attribute [local instance] PeriodField.fieldBase
set_option maxHeartbeats 24000000
set_option synthInstance.maxHeartbeats 1400000
set_option maxRecDepth 6600

open LinePaths.GeometricLine LinePaths.GeometricLine.Base LinePaths.GeometricLine.Base.GeometricPoint
open IntegralLine SeparateLevels Meridians.ComplexPoints Levels
open Jacobi.Local BUFM.Singular.Central
open BUFM.PositiveBG.Hypersurface

variable {F H W : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    {p m a : ℕ} [NeZero m] [Fact p.Prime] (w : FieldView F H)
    [Fintype W] [DecidableEq W] {β : AlgebraicClosure F →+* ℂ} {V : Compass.Integral m W}
    {T : Levels β V p}

variable [Algebra F N] [Algebra H K]
    (Q : FieldView F N) (Q' : FieldView H K) (hc : FieldView.Rigidity.Constants Q w Q')

open GoodPencil
attribute [local instance] PositiveBG.CharacterPair.atResidue
variable (O₀ : BUFM.Singular.Central.Orientation D.m (Slots (Matching.labels D e)))
    (Y : BUFM.Singular.Central.Marking N D.m (Equiv.refl (Slots (Matching.labels D e))))
    {X₀ : Compass.Integral D.m Y.W}
    (T₀ : BettiCovers β X₀ Y.U.basis O₀ p) (o : Odd (D.m-3+1))

theorem good_at_start (hp : ¬p ∣ D.m)
    (h : Fermat.oddExplicit Q hz O₀ Y T₀ o)
    (c : (BettiCovers.levels T₀ o).Tower) :
    at_good Y.projective (rationalize (c.stalk (startPath Q D.m))) hz := by
  intro z hu hv
  haveI := res_max z.v
  apply from_reductions hz hp
  intro a ha
  apply Matrix.ext_of_mulVec_single
  intro i
  exact ((c.agrees (startPath Q D.m) z.φ⁻¹ a ha (Pi.single i 1)).symm.trans
    ((origin_action Q _ _ _).trans ((h a ha).2 hp z hu hv _)))

end HodgeColumn
end BUFM.PoleProof
end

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
open Matrix Module Finset BUFM.PositiveBG BUFM.Dwork.Fermat BUFM.Singular.Central.Fourier
open BUFM.Dwork BUFM.Dwork.DualPair BUFM.Dwork.DualPair.Integral BUFM.Dwork.DualPair.Integral.Diagonal
open SinglePlace CharacterPair CharacterPair.IntegralStalk Ground Ground.Projective
open Hodge.TateFixed Hodge.TateFixed.Inertial RealCohomology.Descent
open BUFM.Control.Adeles.Pieces BUFM.Reduction
open scoped TensorProduct
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 510000

open SinglePlace.Hodge BUFM.Dwork.Matching BUFM.Primes BaseChange.Satake.Cuspidal.LocalWD
namespace HodgeColumn
variable {K N ι : Type u} [Field K] [Field N] [Fintype ι] [DecidableEq ι]
    [NumberField K] [NumberField N] [Algebra N K] {D : Numbers}
    {e : ι ≃ Index D.r} {ζ : N} {hz : IsPrimitiveRoot ζ D.m}
    {p : ℕ} [Fact p.Prime] (O : Operators e hz)
    (ρ : GK K →* Matrix O.W O.W ℤ_[p])
    {x : K} (hx : x^D.m ≠ 1) (C : Cp.{u} p)
    (s : AlgebraicClosure K →+* TateFixed.A p)


open Crystalline Crystalline.Rational Crystalline.Rational.Logarithm.Change
open LocalModel LocalModel.PeriodField LocalModel.ScalarPeriods.FieldData
open DR
attribute [local instance] Ground.LogField.base
variable {B : Model p} {ℒ : Logarithm B} {t : B.Rˣ} (X : Ground.DeRham.{u} ℒ t)
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1020000

open SinglePlace.Induction SinglePlace.OrdinaryGrading
open BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
open BUFM.Periods.Weil.RationalDescent Trivialization
open AtCoefficient.PrimitiveDescent ReferenceLabel BUFM.PoleProof.Section
open Shared Trivialization.FermatGround
attribute [local instance] PeriodField.fieldBase
set_option maxHeartbeats 24000000
set_option synthInstance.maxHeartbeats 1400000
set_option maxRecDepth 6600

open LinePaths.GeometricLine LinePaths.GeometricLine.Base LinePaths.GeometricLine.Base.GeometricPoint
open IntegralLine SeparateLevels Meridians.ComplexPoints Levels
open Jacobi.Local BUFM.Singular.Central
open BUFM.PositiveBG.Hypersurface

variable {F H W : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    {p m a : ℕ} [NeZero m] [Fact p.Prime] (w : FieldView F H)
    [Fintype W] [DecidableEq W] {β : AlgebraicClosure F →+* ℂ} {V : Compass.Integral m W}
    {T : Levels β V p}

variable [Algebra F N] [Algebra H K]
    (Q : FieldView F N) (Q' : FieldView H K) (hc : FieldView.Rigidity.Constants Q w Q')

open GoodPencil
attribute [local instance] PositiveBG.CharacterPair.atResidue
variable (O₀ : BUFM.Singular.Central.Orientation D.m (Slots (Matching.labels D e)))
    (Y : BUFM.Singular.Central.Marking N D.m (Equiv.refl (Slots (Matching.labels D e))))
    {X₀ : Compass.Integral D.m Y.W}
    (T₀ : BettiCovers β X₀ Y.U.basis O₀ p) (o : Odd (D.m-3+1))

include hc in
theorem origin_any (hp : ¬p ∣ D.m) (hs : D.m ∣ p-1)
    (h : Fermat.oddExplicit Q hz O₀ Y T₀ o)
    (c : (BettiCovers.levels T₀ o).Tower)
    (u : ((OddFrame.project (Y:=Y.projective) Y.U (oddIndex e)).ops hz).OneTurn)
    (d : Levels.Transport.changes (BettiCovers.levels T₀ o)
      ((OddFrame.project (Y:=Y.projective) Y.U (oddIndex e)).ops hz).circleMatrix)
    {h₀ : (0:H)^D.m ≠ 1} (η : Between w 0 h₀) :
    Columns.arithmeticLines ((OddFrame.project (Y:=Y.projective) Y.U (oddIndex e)).ops hz) ((c.stalk η).comp Q'.emb) hs := by
  obtain ⟨Z,hZ⟩ := constants_view w Q Q' hc
  obtain ⟨M,hU,hM⟩ := d (startPath w D.m) η
  refine from_fermat (hz:=hz) (OddFrame.project (Y:=Y.projective) Y.U (oddIndex e)) Z hs
    (c.stalk (startPath Q D.m)) ((c.stalk η).comp Q'.emb)
    (continuous_matrix (c.continuous _)) (good_at_start Q O₀ Y T₀ o hp h c) M ?_ ?_
  · intro g
    exact (hM (Q'.emb g) _ _ (c.entries _ _) (c.entries _ _)).symm.trans
      (congrArg (fun a => M.val * a) (two_starts w Q c _ _ (hZ g)))
  · intro g
    exact hU _ (fun i => u.central i g)

end HodgeColumn
end BUFM.PoleProof
end

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {A : Generators pr} {hz : IsPrimitiveRoot ζ D.m}

open Coefficient Crystalline
variable {Φ : RationalTheory.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

open Integral Integral.Diagonal RealCohomology.Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open scoped Classical

open CyclicCover

open BUFM.PositiveBG.Based
open LinePaths.GeometricLine.Base.GeometricPoint

open Monodromy IntegralStalk RadicalCover.Generic
variable {O : Operators e hz} {R : RootLoops pr D.m} {F : FermatAction O Q p}

open Splitting Splitting.OpenLine Splitting.Unramified Splitting.Branch

variable {C : PointedLine L D.m} {S : RootLoops C.pr D.m}
open GoodPencil

open LinePaths.GeometricLine.Base CategoryTheory
variable {n : ℕ}

open IntegralLine

open IntegralLine.SeparateLevels

open Bundle Hodge PlaceRing RealCohomology.LocalParameter
open Crystalline.Rational Crystalline.Rational.Logarithm.Change SinglePlace.Induction
open Hodge.TateFixed TateFixed.Inertial
variable (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀)
set_option maxHeartbeats 17000000

open RealCohomology.Descent.TwistedTrace
open Hypersurface RealCohomology.IntegralPencil.PrimeAction
attribute [local instance] Middle.movingResidue

attribute [local instance] Middle.fullResidue
variable {V : OddValues L O}

open Meridians.ComplexPoints
variable {β : AlgebraicClosure L →+* ℂ} {s₁ : Compass.AnalyticAt β D.m}
    {X : Compass.Integral D.m O.W}

open Levels.Transport

open Ground.Projective FermatRank.ScalarChange
variable {C₀ : Graded (Ground.Line N D.m) (symmetry (labels D e) N)}
    {r₀ : Full C₀} {j₀ : N →+* ℂ} (Hc : marked j₀ C₀ r₀)

open Crystalline.Rational.Logarithm.Change
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
variable {Ω : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}

open BUFM.PoleProof.HodgeColumn BUFM.PoleProof.Ordinary

def awayTaylor (O : Operators e hz)
    {β : AlgebraicClosure L →+* ℂ}
    {X : Compass.Integral D.m O.W}
    (Q : FieldView L N) {p : ℕ} [Fact p.Prime] (T : Levels β X p) (R₀ : Kummer.CrystallineRings)
    (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris) (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (hs : D.m ∣ p-1) (c : T.Tower) : Prop :=
  ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [IsGalois L H] [Algebra N K] [Algebra H K] [Algebra L K]
    [IsScalarTower L H K] [IsScalarTower L N K]
    (w : FieldView L H) (Q' : FieldView H K),
    RealBase H → finrank H K = 2 →
    FieldView.Rigidity.Constants Q w Q' →
    ∀ (t : H) (ht : t ^ D.m ≠ 1), BUFM.Disc.Near p H t → t ≠ 0 →
      let η := Between.chosenPath w t ht
      let ρ := (c.stalk η).comp Q'.emb
      IntegralStalk.pointTaylor O ρ R₀ H₀ h₀ P₀ (algebraMap H K t) hs (oddDegree D).le
          (slot_count (admissible D e).injective)

variable {T : Levels β X p} {R₀ H₀ h₀ P₀ Hc}


open LocalModel.ScalarPeriods.FieldData

set_option maxHeartbeats 24000000
set_option maxRecDepth 6900
set_option synthInstance.maxHeartbeats 1320000

open LocalFrobenius
def crystalLines (T : Ground.Rings.{u}) : Prop :=
  ∀ {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
      (z : Primes.Frobenius K) (ha : Primes.below z.v = p),
    eigenLines (position (localPoint z ha)) T

theorem awayTaylor.complete {H₀ : Ω.base.rings.BaseLaws}
    {h₀ : Valid Ω.base.rings.cris} {m₀ : Shared.Matches Ω.family}
    (P : Shared.Criteria Ω.family m₀ H₀ h₀) (hSen : senRational)
    (hh : crystalLines Ω)
    (hs : D.m ∣ p-1) (c : T.Tower)
    (ha : ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
        [Algebra L H] [Algebra N K] [Algebra H K]
        (w : FieldView L H) (Q' : FieldView H K),
        FieldView.Rigidity.Constants Q w Q' →
        ∀ {h₀ : (0:H) ^ D.m ≠ 1} (η : Between w 0 h₀),
        Columns.arithmeticLines O ((c.stalk η).comp Q'.emb) hs)
    (h : awayTaylor O Q T Ω.base.rings H₀ h₀ (P.fields hSen) hs c) :
    zeroTaylor O Q T Ω.base.rings H₀ h₀ (P.fields hSen) hs c := by
  intro H K _ _ _ _ _ _ _ _ _ _ _ w Q' hH hK hc z hx hz'
  rcases eq_or_ne z 0 with h'|h'
  · subst z
    rw [map_zero]
    exact Columns.arithmeticLines.point O _ P hSen hs hh (ha w Q' hc (Between.chosenPath w 0 hx))
  exact h w Q' hH hK hc z hx hz' h'

end CharacterPair
end BUFM.PositiveBG
end

set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {A : Generators pr} {hz : IsPrimitiveRoot ζ D.m}

open Coefficient Crystalline
variable {Φ : RationalTheory.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

open Integral Integral.Diagonal RealCohomology.Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open scoped Classical

open CyclicCover

open BUFM.PositiveBG.Based
open LinePaths.GeometricLine.Base.GeometricPoint

open Monodromy IntegralStalk RadicalCover.Generic
variable {O : Operators e hz} {R : RootLoops pr D.m} {F : FermatAction O Q p}

open Splitting Splitting.OpenLine Splitting.Unramified Splitting.Branch

variable {C : PointedLine L D.m} {S : RootLoops C.pr D.m}
open GoodPencil

open Integral.Diagonal.Ground

open Crystalline.Rational Crystalline.Rational.Logarithm.Change
variable (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀)

open SinglePlace.Hodge.TateFixed.Inertial

open Integral.Diagonal.Ground.Projective

open RealCohomology.Descent.ProjectiveBetti

open LinePaths.GeometricLine.Base.GeometricPoint.Meridians

open IntegralLine.SeparateLevels

set_option maxHeartbeats 4400000

open Integral.NodalOrbit Control.Adeles.Pieces SinglePlace.Middle

open BUFM.PoleProof.HodgeColumn BUFM.PoleProof.Ordinary.LocalFrobenius
open Meridians.ComplexPoints
inductive TaylorAwayData (Ω : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}) (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) : Prop
  | sheaves

    (atTwo : Hypersurface.Charts.RelativePencil (OK L) D.m 2 → ∃ (Y₀ : PencilCheck.Levels (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U 2),
        let C₀ := Y₀.cover.betti (oddOrigin hD D e) (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        BUFM.PoleProof.Fermat.oddExplicit Q hz (oddOrigin hD D e)
          (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)) C₀
          (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd) ∧
        let T := BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        ∀ c : T.Tower, oddMapsTrace ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T c)
    (atSplit :
      ∃ b : ℕ,
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2 * (D.n+1) < ℓ → ∀ hsplit : D.m ∣ ℓ-1,
      Hypersurface.Charts.RelativePencil (OK L) D.m ℓ →
      ∃ (Y₀ : PencilCheck.Levels (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U ℓ),
        let C₀ := Y₀.cover.betti (oddOrigin hD D e) (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        BUFM.PoleProof.Fermat.oddExplicit Q hz (oddOrigin hD D e)
          (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)) C₀
          (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd) ∧
        let T := BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
        ∀ c : T.Tower, oddMapsTrace ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T c ∧
        awayTaylor ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T R₀ H₀ h₀ P₀ hsplit c)

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime

def TaylorAway (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u})
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      TaylorAwayData T hF hD F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) Q hr hn d hz e



set_option maxRecDepth 7200
set_option maxHeartbeats 27000000
set_option synthInstance.maxHeartbeats 920000

theorem TaylorAway.restore {hF : BUFM.Singular.Central.Fourier.Chenevert.{u}}
    {hD : BUFM.Singular.Central.FermatTopology.{u}}
    {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (hU : crystalLines T)
    (X : TaylorAway hF hD T H) :
    TaylorZero hF hD T H := by
  intro H₀ h₀ m hs i c d₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  obtain ⟨t,w⟩ := X H₀ h₀ m hs i d₀ Q hr hn d D ζ hz e
  let Y := oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)
  let o := BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd
  have hc : Chebotarev L := (BUFM.Theorem13.chebotarev L).quotients
  have hv := markedRotations e hz Y.projective (oddIndex e) Y.U
    (oddMark_normalization hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)) Y.agrees
  refine .sheaves t ?_
  obtain ⟨b,hb⟩ := w
  refine ⟨b,?_⟩
  intro ℓ hℓ hb' h₁ h₂ h
  obtain ⟨Y₀,he,hu⟩ := hb ℓ hb' h₁ h₂ h
  have hp : ¬ ℓ ∣ D.m := by
    intro hd
    have hf := hℓ.out.one_lt
    have := Nat.le_of_dvd (show 0 < ℓ-1 by omega) (hd.trans h₂)
    omega
  let C₀ := Y₀.cover.betti (oddOrigin hD D e) o
  obtain ⟨hs',c₀⟩ := BUFM.PoleProof.Fermat.odd_assemble Q hz (oddOrigin hD D e) Y C₀ o
    hc hr hn d hp hv he
  have h₁ := BUFM.PoleProof.Fermat.odd_geometric Q hz (oddOrigin hD D e) Y C₀ o
    hr d hp he c₀ (hu c₀).1
  have hn' := BUFM.PoleProof.Fermat.odd_compatible Q hz (oddOrigin hD D e) Y C₀ o
    hc hr hn d hp rfl rfl h₁ hs'
  let O := (OddFrame.project (Y:=Y.projective) Y.U (oddIndex e)).ops hz
  let U := BettiCovers.levels C₀ o
  have ht : oddRationalZero O Q U := by
    obtain ⟨B,hB⟩ := BettiCovers.recover (oddOrigin hD D e) C₀ (Equiv.refl _)
      Q.subfield.toRingHom hz (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd) (PencilCheck.compatible.natural _ C₀ (Equiv.refl _) _ (oddDegree D) hn')
    refine ⟨B,fun a ha ↦ ?_⟩
    obtain ⟨ha₁,ha₂,ha₃⟩ := hB a ha
    exact ⟨ha₁,ha₂,ha₃,h₁.charts.lift.trace a ha⟩
  have sh : SphereDuality Y.U Y.projective.Q.val :=
    (oddOrigin hD D e).sphere (oddDegree D) D.odd (slot_count (admissible D e).injective)
  have pc : OddFrame.pairing (Y:=Y.projective) Y.U :=
    ⟨BUFM.Singular.Cell.Horn.sphere_class _,sh.intersection⟩
  have u : O.OneTurn := (OddFrame.fibre (Y:=Y.projective) Y.U (oddIndex e) hz Y.agrees
    (pc.disk (oddIndex e)).node).toLocal.one.variation.turn

  obtain ⟨Z,hZ⟩ := odd_at_origin Q hr hn d O (ht.counts.test.separate hr hn d c₀.addition)
  have hX : Levels.Transport.changes U O.circleMatrix := Levels.Transport.changes_of_fits (Compass.analytic _ D.m)
    (Hypersurface.slot_dimension D) hv hc O.ranks (anchor_primitive hz) hp hZ.1
  refine ⟨Y₀,he,fun c' => ⟨(hu c').1,?_⟩⟩
  refine awayTaylor.complete (Ω:=T) (@Shared.criteria T.family m H₀ h₀ i (c.withScalar d₀).full)
    hs hU h₂ c' ?_ (hu c').2
  intro H' K' _ _ _ _ _ _ _ w' Q' hk h₀ η
  exact origin_any w' Q Q' hk (oddOrigin hD D e) Y C₀ o hp h₂ he c' u hX η

open SinglePlace.Hodge.TateFixed.Inertial LocalModel.ScalarPeriods.FieldData
open Crystalline.Rational.Logarithm.Change.Ground.Radicals
theorem TaylorAway.tilt {hF : BUFM.Singular.Central.Fourier.Chenevert.{u}}
    {hD : BUFM.Singular.Central.FermatTopology.{u}}
    {C : Tilt.Package.{u}} {hs : RationalSen.tensorCriterion}
    {hf : ∀ p : ℕ, ∀ [Fact p.Prime], completedFixed p} {h : Tilt.input C}
    {H : SemistableComparisons (Tilt.full C hs hf h)}
    (X : TaylorAway hF hD (Tilt.full C hs hf h) H) :
    TaylorZero hF hD (Tilt.full C hs hf h) H :=
  TaylorAway.restore (T:=Tilt.full C hs hf h)
    (fun _ _ ↦ tilted_lines _ C hs hf h) X


end CharacterPair
end BUFM.PositiveBG
end

open Lean HypothesisTransfer
set_option maxHeartbeats 2000000000
set_option maxRecDepth 65000
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let old ← CMReduction.theoremAt env `BUFM.Theorem13.via_taylor
  let (xs,q) := expose old.type `source
  let g := xs[5]!
  unless g.n == `g && g.d.isAppOf `BUFM.PositiveBG.CharacterPair.TaylorZero do
    throwError "unexpected odd premise"
  let levels := g.d.getAppFn.constLevels!
  let data := g.d.getAppArgs
  let n := `BUFM.PositiveBG.CharacterPair.TaylorAway
  let ys := xs.set! 5 {g with d := mkAppN (mkConst n levels) data}
  let args := #[data[0]!,data[1]!] ++ data[2]!.getAppArgs ++ #[data[3]!,g.x]
  let h := mkAppN (mkConst (n ++ `tilt) levels) args
  let call := mkAppN (mkConst old.name (old.levelParams.map Level.param)) ((ys.map (·.x)).set! 5 h)
  register {
    name := `BUFM.Theorem13.via_center, levelParams := old.levelParams,
    type := HypothesisTransfer.bind ys q, value := HypothesisTransfer.bind ys call true}




