import CoreBatch19287
import CoreBatch19286


-- PencilMatrixOdd
section



set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

set_option maxHeartbeats 1200000

open Dwork.Fermat Dwork.Matching Dwork.Hecke Periods Jacquet Primes
namespace AtCoefficient
variable {p m q : ℕ} [Fact p.Prime] [NeZero m]
    {E L S : Type u} [Field E] [Field L]
    {ι : Type u} [Fintype ι] {s : ι → ZMod m}
    {ν : Slope E q} {α : ι → E}
    {G : Type u} [Group G] {a : ℕ → E}
    {D : Dwork.Numbers} {e : ι ≃ Dwork.Index D.r}
set_option maxHeartbeats 2500000

open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
variable [DecidableEq ι] {T : G →* GL ι E}
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 420000
open Bundle Weil
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 560000

open Origin.PrimeFiltration

namespace PrimitiveDescent
variable {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
open RealCohomology.IntegralPencil.PrimeAction CharacterPair.IntegralStalk

variable [Algebra ℚ_[p] E] {K₀ : Type u} [Field K₀] [Algebra ℚ_[p] K₀]
    [FiniteDimensional ℚ_[p] K₀] (i : K₀ →ₐ[ℚ_[p]] E)

open CommonFibre Weil.Splitting.CrystalInput Projected
open RationalDescent Trivialization
variable {W : Type u} [Fintype W] [DecidableEq W]
    (Z : Crystalline.RationalPeriods ℚ_[p] G)
    {B : PlaceData p E Z.F} {x₀ : PrimeField.{u} p} {ξ₀ : Eˣ}
    {hx : IsPrimitiveRoot (via B.embed x₀) D.m}

    (u : symmetry (labels D e) E →* Matrix W W E)
    (V₁ : G →* Matrix W W ℚ_[p]) (χ : G →* ℚ_[p]ˣ)
set_option maxHeartbeats 11000000

open Crystalline
set_option maxHeartbeats 16000000

variable {φ : Z.R →ₐ[ℚ_[p]] Z.R} {z : Z.Rˣ}
    (P : AtPlace Z B.L B.t B.σ φ z)
    (hφ : ∀ y, φ (Z.j y) = Z.j (B.σ y))
    (U : symmetry (labels D e) E →* Matrix W W ℚ_[p])

open Ground
namespace ReferenceLabel
variable [IsAlgClosure ℚ_[p] E] {N K : Type u} [Field N] [Field K] [CharZero K] [Algebra N K]
    {ζ : N} {hz : IsPrimitiveRoot ζ D.m} {hξ : IsPrimitiveRoot ξ₀ D.m}
    {t : K} {ht : t ^ D.m ≠ 1} {Y : Ground.Family (labels D e) N}
    {b : K →+* B.L} {hs : ∃ y, IsPrimitiveRoot (via B.embed y) D.m}
    (U₀ : symmetry (labels D e) N →* Matrix W W ℚ_[p]) 
open Ground.Projective FermatRank.ScalarChange
variable [CharZero N] {C₀ : Graded (Ground.Line N D.m) (symmetry (labels D e) N)}
    {r₀ : Full C₀} {j₀ : N →+* ℂ} {H : marked j₀ C₀ r₀}

open Crystalline.Rational.Logarithm.Change
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
variable {Ω : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}

open scoped TensorProduct

open BUFM.PoleProof.Section
set_option maxRecDepth 5500
set_option maxHeartbeats 21000000
set_option synthInstance.maxHeartbeats 1300000

def splitScope {L : Type u} [Field L] [Algebra ℚ_[p] L]
    (e₀ : Z.F →ₐ[ℚ_[p]] L) (σ : Z.F ≃ₐ[ℚ_[p]] Z.F)
    (P : AtPlace Z L e₀ σ φ z) : Prop :=
  let id₀ : Z.F ≃ₐ[ℚ_[p]] Z.F := AlgEquiv.refl
  letI := e₀.toRingHom.toAlgebra
  letI := (Z.j.comp id₀.toAlgHom).toRingHom.toAlgebra
  ∃ (O : Subring P.B.D) (t : P.B.D), t ≠ 0 ∧ t ∈ O ∧
    (∀ a, P.Λ a = {x | t^(-a) * x ∈ O}) ∧
    (∀ z, P.B.j (algebraMap ℚ_[p] Z.R z) ∈ O) ∧
    (∀ z, P.B.i z ∈ O) ∧
    ∀ {I : Type u} [Fintype I] [DecidableEq I] (w : I → ℤ), (∀ i, 0 ≤ w i) →
      ∀ u : I → ℤ_[p]ˣ,
        let X := (down p).toRingHom.mapMatrix (diagonal fun i ↦ rationalValue.{u} (u i) (w i))
        ∃ τ : I → Z.Rˣ,
          (diagonal fun i ↦ (τ i).val).map φ =
            (diagonal fun i ↦ (τ i).val) * X.map (algebraMap ℚ_[p] Z.R) ∧
          ∀ l, ∃ d : P.B.D, P.B.j (τ l).val = d * t ^ w l ∧ d ∈ O ∧ d⁻¹ ∈ O

def matrixFirst {L : Type u} [Field L] [Algebra ℚ_[p] L]
    (e₀ : Z.F →ₐ[ℚ_[p]] L) (σ : Z.F ≃ₐ[ℚ_[p]] Z.F)
    (P : AtPlace Z L e₀ σ φ z)
    (U₀ : symmetry (labels D e) N →* Matrix W W ℚ_[p]) (b₀ : K →+* L)
    (t : K) (hs : D.m ∣ p-1) : Prop :=
  let I := Characters (Slots (labels D e)) D.m
  let j := b₀.comp (algebraMap N K)
  let C : (Slots (labels D e) → rootsOfUnity D.m N) →* Matrix I I (PrimeField.{u} p) :=
    rep (BUFM.PoleProof.Section.character (via e₀) j hs)
  ∃ (X : Matrix I I (PrimeField.{u} p)) (U : mapsAt (labels D e) L I),
    frobeniusAt (via e₀) j hs X ∧
    lifted ((via e₀).mapMatrix.toMonoidHom.comp
      (C.comp (symmetry (labels D e) N).subtype)) j (b₀ t) U ∧
  let id₀ : Z.F ≃ₐ[ℚ_[p]] Z.F := AlgEquiv.refl
  letI := e₀.toRingHom.toAlgebra
  letI := (Z.j.comp id₀.toAlgHom).toRingHom.toAlgebra
  ∃ (a₀ : I ≃ W) (M : Matrix I I Z.R), IsUnit M.det ∧
    (∀ g, (V₁ g).map (algebraMap ℚ_[p] Z.R) * (rect a₀ M).map (Z.σ g) = rect a₀ M) ∧
    M.map φ = M * ((down p).toRingHom.mapMatrix X).map (algebraMap ℚ_[p] Z.R) ∧
    (∀ a, (U₀ a).map (algebraMap ℚ_[p] Z.R) * rect a₀ M =
      rect a₀ M * ((down p).toRingHom.mapMatrix (C a.val)).map (algebraMap ℚ_[p] Z.R)) ∧
    ∀ q ≤ D.m-2, ∀ Y l, (M.map P.B.j *ᵥ (P.B.i ∘ U q Y)) l ∈ P.Λ ((D.m:ℤ)-2-q)
open BUFM.PoleProof
set_option linter.unusedSectionVars false
theorem matrixFirst.restore {L : Type u} [Field L] [Algebra ℚ_[p] L]
    (e₀ : Z.F →ₐ[ℚ_[p]] L) (σ : Z.F ≃ₐ[ℚ_[p]] Z.F)
    (P : AtPlace Z L e₀ σ φ z) (hφ : ∀ y, φ (Z.j y) = Z.j (σ y))
    (U₀ : symmetry (labels D e) N →* Matrix W W ℚ_[p]) {b₀ : K →+* L}
    (hs : D.m ∣ p-1) (h₂ : 2 ≤ D.m) (hc : Fintype.card (Slots (labels D e)) = D.m)
    (hz : IsPrimitiveRoot ζ D.m) (ht : t ^ D.m ≠ 1)
    (hc₀ : splitScope Z e₀ σ P) (h : matrixFirst Z V₁ e₀ σ P U₀ b₀ t hs) :
    rawFirst Z V₁ e₀ σ P hφ U₀ b₀ t hs := by
  haveI : CharZero L := charZero_of_injective_ringHom b₀.injective
  let I := Characters (Slots (labels D e)) D.m
  let j := b₀.comp (algebraMap N K)
  let C : (Slots (labels D e) → rootsOfUnity D.m N) →* Matrix I I (PrimeField.{u} p) :=
    rep (BUFM.PoleProof.Section.character (via e₀) j hs)
  let id₀ : Z.F ≃ₐ[ℚ_[p]] Z.F := AlgEquiv.refl
  letI := e₀.toRingHom.toAlgebra
  letI := (Z.j.comp id₀.toAlgHom).toRingHom.toAlgebra
  obtain ⟨X,U,hX,hU,a₀,M,hM,hg,hF,ha,hlow⟩ := h
  obtain ⟨u,rfl⟩ := prescribed (via e₀) j hs hz D.odd h₂ hc hX
  let R := (down p).toRingHom.mapMatrix (diagonal fun i ↦ rationalValue.{u} (u i) (Ground.index i))
  have hk : ∀ z, algebraMap Z.F Z.R (algebraMap ℚ_[p] Z.F z) = algebraMap ℚ_[p] Z.R z :=
    Z.j.commutes
  refine ⟨u,U,hU,bridge a₀ M hM Z.F ℚ_[p],?_,⟨?_,?_⟩,?_⟩
  · exact fun g ↦ bridge_fixed a₀ M hM (Z.σ g).toAlgHom (V₁ g)
      (fun z ↦ (Z.fixed (Z.j z)).mpr ⟨z,rfl⟩ g) (hg g)
  · exact bridge_frobenius a₀ M hM hk φ σ hφ R hF
  · obtain ⟨O,T,hT,hT',hΛ,hk',hL,hτ⟩ := hc₀
    obtain ⟨τ,hτ,hz'⟩ := hτ Ground.index (fun z ↦ by
      obtain ⟨a,_,b⟩ := Sand.poleDegree_spec hc z
      omega) u
    have ht' : (b₀ t)^D.m ≠ 1 := fun e ↦ ht (b₀.injective (by rw [_root_.map_pow,e,_root_.map_one]))
    obtain ⟨B,hB⟩ := Sand.period_basis hc U ht' hU.1 hU.2.1 rfl
    rw [← realizes U B ht' hU.1 hc hB]
    refine bridge_filtration a₀ M hM P.B.j P.B.i B O T hT hT' hΛ hk' hL φ.toRingHom τ
      (R.map (algebraMap ℚ_[p] Z.R)) Ground.index hF hτ hz' ?_ ?_
    · intro x hx h
      letI := scalarRing P.B.j ℚ_[p]
      have hh : overGround P.B.j ℚ_[p] x ∈ P.Λ 0 := by
        rw [hΛ,Set.mem_setOf_eq,neg_zero,zpow_zero,one_mul]
        exact h
      obtain ⟨q,rfl⟩ := (P.basic x).mp ⟨hx,hh⟩
      change ((overGround P.B.j ℚ_[p]) (algebraMap ℚ_[p] _ q))⁻¹ ∈ O
      rw [(overGround P.B.j ℚ_[p]).commutes,← map_inv₀]
      exact hk' _
    intro l r
    rw [hB,(Sand.poleDegree_spec hc l).2.2]
    exact hlow _ (Sand.poleDegree_spec hc l).1 (Sand.monomialClass L (Sand.term hc l)) r
  exact fun a ↦ bridge_equivariant a₀ M hM hk (U₀ a)
    ((down p).toRingHom.mapMatrix (C a.val)) (ha a)


end ReferenceLabel
end PrimitiveDescent
end AtCoefficient
end BUFM.PositiveBG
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
open BUFM.Control.Adeles.Pieces
open scoped TensorProduct
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 510000

open BUFM.PositiveBG.Crystalline Crystalline.Rational Crystalline.Rational.Logarithm.Change
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open BUFM.Periods.Weil.RationalDescent Trivialization
open Ground.Projective.FermatRank.ScalarChange
open Bundle LocalModel LocalModel.PeriodField LocalModel.ScalarPeriods.FieldData
open Shared Trivialization.FermatGround
namespace Section

open AtCoefficient.PrimitiveDescent AtCoefficient.PrimitiveDescent.ReferenceLabel
open SinglePlace.Induction SinglePlace.OrdinaryGrading
variable {p : ℕ} [Fact p.Prime]
attribute [local instance] Ground.LogField.base PeriodField.fieldBase
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1400000

def scopedFields (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ {V : Type u} [Field V] [NumberField V] (v : PointAt V p),
    let d := position v
    letI : IsDomain (PlaceRing.O v.v) := (SinglePlace.OrdinaryGrading.integral v).domain
    letI : Field (localField v) := @FractionRing.field _ _ (SinglePlace.OrdinaryGrading.integral v).domain
    letI := structureMap v
    splitScope (localPeriods (h₀ p) d) (completionOver d (h₀ p))
      (constantOperator d (h₀ p) (H₀.all.stable p)) (P₀ v)

theorem scope_actual {Ω : Ground.Rings.{u}} (H₀ : Ω.base.rings.BaseLaws)
    (h₀ : Valid Ω.base.rings.cris) (m : Shared.Matches Ω.family)
    (C : Shared.Criteria Ω.family m H₀ h₀) (hs : senRational)
    (hu : Ordinary.eigenUnits Ω p) :
    scopedFields Ω.base.rings H₀ h₀ (C.fields hs) p := by
  intro V _ _ v
  let d := position v
  letI : IsDomain (PlaceRing.O v.v) := (SinglePlace.OrdinaryGrading.integral v).domain
  letI : Field (localField v) := @FractionRing.field _ _ (SinglePlace.OrdinaryGrading.integral v).domain
  letI := structureMap v
  let Z := Ω.base.rings
  let X := Ω.atPrime p
  let P := Ω.family.field p
  let W := Ω.family.order p
  refine ⟨W.O.toSubring,W.t,W.nz,W.positive,fun _ ↦ rfl,?_,?_,?_⟩
  · intro z
    change crystalline P (algebraMap ℚ_[p] _ z) ∈ W.O
    rw [(crystalline P).commutes]
    exact W.O.algebraMap_mem _
  · intro z
    let a := ((identifyLocal d) z).down.val
    obtain ⟨x,hx,_⟩ := W.closure a
    change P.ι a ∈ W.O
    rw [← hx]
    exact x.prop
  intro I _ _ w hw u
  choose b hb _ hz hz' using hu
  let f := fun i ↦ b (u i) * (Z.t p)^(w i).toNat
  let τ : I → (ULift.{u} (Z.cris p).R)ˣ :=
    fun i ↦ Units.map ULift.ringEquiv.symm.toMonoidHom (f i)
  refine ⟨τ,?_,?_⟩
  · ext r l
    by_cases he : r = l
    · subst l
      rw [Matrix.map_apply,Matrix.diagonal_apply_eq,Matrix.diagonal_mul,Matrix.map_apply,
        RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.diagonal_apply_eq,mul_comm]
      have h := Ordinary.tate_eigen (p:=p) (D:=Z.periods.log p) (t:=Z.t p) (b:=b (u r))
        (d:=(w r).toNat) (H₀.tate p).frobenius (hb (u r))
      change ULift.up (Z.φ p (f r).val) = ULift.up
        (algebraMap ℚ_[p] _ (AtCoefficient.PrimitiveDescent.down p (rationalValue (u r) (w r))) *
          (f r).val)
      rw [rationalValue,RingEquiv.apply_symm_apply]
      exact congrArg ULift.up h
    rw [Matrix.map_apply,Matrix.diagonal_apply_ne _ he,_root_.map_zero,Matrix.diagonal_mul,
      Matrix.map_apply,RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.diagonal_apply_ne _ he,
      _root_.map_zero,_root_.map_zero,mul_zero]
  intro r
  refine ⟨X.V.ι (b (u r)).val,?_,hz _,?_⟩
  · change X.V.inclusion (Polynomial.C (ULift.up (f r).val)) =
      X.V.ι (b (u r)).val * (X.V.ι (Z.t p).val)^w r
    rw [X.V.constant_copy,← Int.toNat_of_nonneg (hw r),zpow_natCast]
    simp only [f,Int.toNat_natCast,Units.val_mul,Units.val_pow_eq_pow_val,
      _root_.map_mul,_root_.map_pow]
  have he : X.V.ι ((b (u r))⁻¹).val = (X.V.ι (b (u r)).val)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← _root_.map_mul,Units.inv_mul,_root_.map_one]
  rw [← he]
  exact hz' _

end Section
end BUFM.PoleProof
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
variable {B : Rings.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

namespace IntegralStalk
variable {X : Betti A e hz}

open Integral Integral.Diagonal Hypersurface
open RealCohomology.IntegralPencil.PrimeAction
open scoped Classical
variable (T : IntegralStalk X δ p) (C : ScalarChoice hz k p)

open GoodPencil
variable {β t : K} {v : Place K} (J : Path δ pr Q')
attribute [local instance] Middle.fibreResidue'
open Bundle Hodge
variable {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
    {ξ : V.Dˣ} (hx : IsPrimitiveRoot ξ D.m)
    (Φ : RationalTheory.{u})

open PlaceRing RealCohomology.LocalParameter

open PrimitiveDescent
set_option maxHeartbeats 19000000

open Ground
open Hodge.TateFixed
variable (Y : Ground.Family (labels D e) N) {x : K} (ht : x ^ D.m ≠ 1)

open Crystalline.Rational Crystalline.Rational.Logarithm.Change SinglePlace.Induction
variable (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)

variable (P₀ : ComparisonFields.{u} R₀ H₀ h₀)

open scoped TensorProduct
open Ground.Projective TateFixed.Inertial
variable (O₁ : Operators e hz) (ρ : GK K →* Matrix O₁.W O₁.W ℤ_[p])

open Ground.Projective FermatRank.ScalarChange
variable {C₀ : Graded (Ground.Line N D.m) (symmetry (labels D e) N)}
    {r₀ : Full C₀} {j₀ : N →+* ℂ} (Hc : marked j₀ C₀ r₀)


open SinglePlace.OrdinaryGrading

open Crystalline.Rational.Logarithm.Change
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
variable {Ω : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}

def pointMatrix (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (x : K) (hs : D.m ∣ p-1) : Prop :=
  ∀ (v : atPrime K p) (a : O v.val), atField v.val x = into (O v.val) a →
    a ∈ maximalIdeal (O v.val) → IsUnit (1-a^D.m) →
    ∀ (w : RootIdeal K) (hw : Above w v.val),
      let w₀ : PointAt K p := ⟨v.val,w,(not_iff_not.mp Primes.below_ne).mpr v.property,hw⟩
      let d₀ := position w₀
      let Z := localPeriods (h₀ p) d₀
      letI : IsDomain (PlaceRing.O w₀.v) := (SinglePlace.OrdinaryGrading.integral w₀).domain
      letI : Field (localField w₀) := @FractionRing.field _ _ (SinglePlace.OrdinaryGrading.integral w₀).domain
      letI := structureMap w₀
      let T := completionOver d₀ (h₀ p)
      let σ := constantOperator d₀ (h₀ p) (H₀.all.stable p)
      ReferenceLabel.matrixFirst Z
          (((algebraMap ℤ_[p] ℚ_[p]).mapMatrix).toMonoidHom.comp (ρ.comp (decomp w).subtype))
          T σ (P₀ w₀)
          (originalAction p O₁) (PlaceRing.atField w₀.v) x hs

variable {R₀ H₀ h₀ P₀ ht Hc}

theorem pointMatrix.raw (hs : D.m ∣ p-1)
    (h₂ : 2 ≤ D.m) (hc : Fintype.card (Slots (labels D e)) = D.m)
    (hscope : BUFM.PoleProof.Section.scopedFields R₀ H₀ h₀ P₀ p)
    (hx : x ^ D.m ≠ 1) (h : pointMatrix O₁ ρ R₀ H₀ h₀ P₀ x hs) :
    pointRaw O₁ ρ R₀ H₀ h₀ P₀ x hs := by
  intro v a ha hm hu' w hw
  let w₀ : PointAt K p := ⟨v.val,w,(not_iff_not.mp Primes.below_ne).mpr v.property,hw⟩
  let d₀ := position w₀
  letI : IsDomain (PlaceRing.O w₀.v) := (SinglePlace.OrdinaryGrading.integral w₀).domain
  letI : Field (localField w₀) := @FractionRing.field _ _ (SinglePlace.OrdinaryGrading.integral w₀).domain
  letI := structureMap w₀
  exact ReferenceLabel.matrixFirst.restore _ _ _ _ (P₀ w₀)
    (fun y ↦ (operator_identifies d₀ (h₀ p) (H₀.all.stable p) y).symm)
    (originalAction p O₁) hs h₂ hc hz hx (hscope w₀) (h v a ha hm hu' w hw)



end IntegralStalk
end CharacterPair
end BUFM.PositiveBG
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

def oddMatrixStalk (O : Operators e hz)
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
    ∀ (t : H) (ht : t ^ D.m ≠ 1),
      let η := Between.chosenPath w t ht
      letI := matrixOrder ι
      have ht' : (algebraMap H K t) ^ D.m ≠ 1 := by
        rw [← map_pow]
        exact fun h ↦ ht ((algebraMap H K).injective (h.trans (map_one _).symm))
      let ρ := (c.stalk η).comp Q'.emb
      (∀ s : AlgebraicClosure K →+* TateFixed.A p,
        residues O ρ (liftCompletion (standardCp p)) s (algebraMap H K t)) ∧
      (∀ (v : atPrime K p) (a : PlaceRing.O v.val), atField v.val (algebraMap H K t) = into (PlaceRing.O v.val) a →
        a ∉ maximalIdeal (PlaceRing.O v.val) → IsUnit (a^D.m-1) →
        ∃ (w : RootIdeal K) (hw : Above w v.val),
          let d := Rational.Completion.point v w hw
          ∃ z : Rational.Position d, crystalFrame (R₀.cris p) z.lift (localMatrix ρ d)) ∧
        IntegralStalk.pointMatrix O ρ R₀ H₀ h₀ P₀ (algebraMap H K t) hs

variable {T : Levels β X p} {R₀ H₀ h₀ P₀ Hc}


theorem oddMatrixStalk.raw (h₂ : 2 ≤ D.m) (hc : Fintype.card (Slots (labels D e)) = D.m)
    (hscope : BUFM.PoleProof.Section.scopedFields R₀ H₀ h₀ P₀ p)
    (hs : D.m ∣ p-1) (c : T.Tower) (h : oddMatrixStalk O Q T R₀ H₀ h₀ P₀ hs c) :
    oddRawStalk O Q T R₀ H₀ h₀ P₀ hs c := by
  intro H K _ _ _ _ _ _ _ _ _ _ _ w Q' hH hK hr z hx
  obtain ⟨hh,hsm,hp⟩ := h w Q' hH hK hr z hx
  have hz' : (algebraMap H K z) ^ D.m ≠ 1 := by
    rw [← map_pow]
    exact fun h ↦ hx ((algebraMap H K).injective (h.trans (map_one _).symm))
  exact ⟨hh,hsm,IntegralStalk.pointMatrix.raw O _ hs h₂ hc hscope hz' hp⟩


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

inductive MatrixOddData (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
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
        oddMatrixStalk ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T R₀ H₀ h₀ P₀ hsplit c)

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime

def MatrixOdd (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u})
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      MatrixOddData hF hD F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) Q hr hn d hz e



set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 920000

theorem MatrixOdd.restore {hF : BUFM.Singular.Central.Fourier.Chenevert.{u}}
    {hD : BUFM.Singular.Central.FermatTopology.{u}}
    {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (hU : ∀ (p : ℕ) [Fact p.Prime], BUFM.PoleProof.Ordinary.eigenUnits T p)
    (X : MatrixOdd hF hD T H) :
    PencilCheckOddReduced hF hD T H := by
  apply HomogeneousOdd.restore hU
  intro H₀ h₀ m hs i c d₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  obtain ⟨t,w⟩ := X H₀ h₀ m hs i d₀ Q hr hn d D ζ hz e
  refine .sheaves t ?_
  obtain ⟨b,hb⟩ := w
  refine ⟨b,?_⟩
  intro ℓ hℓ hb' h₁ h₂ h
  obtain ⟨Y₀,he,hu⟩ := hb ℓ hb' h₁ h₂ h
  refine ⟨Y₀,he,fun c' ↦ ⟨(hu c').1,?_⟩⟩
  exact oddMatrixStalk.raw (oddDegree D).le (slot_count (admissible D e).injective)
    (BUFM.PoleProof.Section.scope_actual H₀ h₀ m (@Shared.criteria T.family m H₀ h₀ i (c.withScalar d₀).full) hs (hU ℓ)) h₂ c' (hu c').2

open SinglePlace.Hodge.TateFixed.Inertial LocalModel.ScalarPeriods.FieldData
open Crystalline.Rational.Logarithm.Change.Ground.Radicals
theorem MatrixOdd.tilt {hF : BUFM.Singular.Central.Fourier.Chenevert.{u}}
    {hD : BUFM.Singular.Central.FermatTopology.{u}}
    {C : Tilt.Package.{u}} {hs : RationalSen.tensorCriterion}
    {hf : ∀ p : ℕ, ∀ [Fact p.Prime], completedFixed p} {h : Tilt.input C}
    {H : SemistableComparisons (Tilt.full C hs hf h)}
    (X : MatrixOdd hF hD (Tilt.full C hs hf h) H) :
    PencilCheckOddReduced hF hD (Tilt.full C hs hf h) H :=
  MatrixOdd.restore (T:=Tilt.full C hs hf h)
    (fun p _ ↦ BUFM.PoleProof.Ordinary.tilt_eigen (p:=p) C hs hf h) X


end CharacterPair
end BUFM.PositiveBG
end


end


-- PencilFormsOdd
section



set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

set_option maxHeartbeats 1200000

open Dwork.Fermat Dwork.Matching Dwork.Hecke Periods Jacquet Primes
namespace AtCoefficient
variable {p m q : ℕ} [Fact p.Prime] [NeZero m]
    {E L S : Type u} [Field E] [Field L]
    {ι : Type u} [Fintype ι] {s : ι → ZMod m}
    {ν : Slope E q} {α : ι → E}
    {G : Type u} [Group G] {a : ℕ → E}
    {D : Dwork.Numbers} {e : ι ≃ Dwork.Index D.r}
set_option maxHeartbeats 2500000

open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
open scoped Classical
variable [DecidableEq ι] {T : G →* GL ι E}
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 420000
open Bundle Weil
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 560000

open Origin.PrimeFiltration

namespace PrimitiveDescent
variable {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
open RealCohomology.IntegralPencil.PrimeAction CharacterPair.IntegralStalk

variable [Algebra ℚ_[p] E] {K₀ : Type u} [Field K₀] [Algebra ℚ_[p] K₀]
    [FiniteDimensional ℚ_[p] K₀] (i : K₀ →ₐ[ℚ_[p]] E)

open CommonFibre Weil.Splitting.CrystalInput Projected
open RationalDescent Trivialization
variable {W : Type u} [Fintype W] [DecidableEq W]
    (Z : Crystalline.RationalPeriods ℚ_[p] G)
    {B : PlaceData p E Z.F} {x₀ : PrimeField.{u} p} {ξ₀ : Eˣ}
    {hx : IsPrimitiveRoot (via B.embed x₀) D.m}

    (u : symmetry (labels D e) E →* Matrix W W E)
    (V₁ : G →* Matrix W W ℚ_[p]) (χ : G →* ℚ_[p]ˣ)
set_option maxHeartbeats 11000000

open Crystalline
set_option maxHeartbeats 16000000

variable {φ : Z.R →ₐ[ℚ_[p]] Z.R} {z : Z.Rˣ}
    (P : AtPlace Z B.L B.t B.σ φ z)
    (hφ : ∀ y, φ (Z.j y) = Z.j (B.σ y))
    (U : symmetry (labels D e) E →* Matrix W W ℚ_[p])

open Ground
namespace ReferenceLabel
variable [IsAlgClosure ℚ_[p] E] {N K : Type u} [Field N] [Field K] [CharZero K] [Algebra N K]
    {ζ : N} {hz : IsPrimitiveRoot ζ D.m} {hξ : IsPrimitiveRoot ξ₀ D.m}
    {t : K} {ht : t ^ D.m ≠ 1} {Y : Ground.Family (labels D e) N}
    {b : K →+* B.L} {hs : ∃ y, IsPrimitiveRoot (via B.embed y) D.m}
    (U₀ : symmetry (labels D e) N →* Matrix W W ℚ_[p]) 
open Ground.Projective FermatRank.ScalarChange
variable [CharZero N] {C₀ : Graded (Ground.Line N D.m) (symmetry (labels D e) N)}
    {r₀ : Full C₀} {j₀ : N →+* ℂ} {H : marked j₀ C₀ r₀}

open Crystalline.Rational.Logarithm.Change
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
variable {Ω : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}

open scoped TensorProduct

open BUFM.PoleProof.Section
set_option maxRecDepth 5500
set_option maxHeartbeats 21000000
set_option synthInstance.maxHeartbeats 1300000
open BUFM.PoleProof
open BUFM.Singular.Central.Fourier
def formsFirst {L : Type u} [Field L] [Algebra ℚ_[p] L]
    (e₀ : Z.F →ₐ[ℚ_[p]] L) (σ : Z.F ≃ₐ[ℚ_[p]] Z.F)
    (P : AtPlace Z L e₀ σ φ z)
    (U₀ : symmetry (labels D e) N →* Matrix W W ℚ_[p]) (b₀ : K →+* L)
    (t : K) (hs : D.m ∣ p-1) : Prop :=
  let I := Characters (Slots (labels D e)) D.m
  let j := b₀.comp (algebraMap N K)
  let C : (Slots (labels D e) → rootsOfUnity D.m N) →* Matrix I I (PrimeField.{u} p) :=
    rep (BUFM.PoleProof.Section.character (via e₀) j hs)
  ∃ (X : Matrix I I (PrimeField.{u} p)) (T : Sand.forms (Slots (labels D e)) D.m (b₀ t) ≃ₗ[L] (I → L)),
    frobeniusAt (via e₀) j hs X ∧
    (∀ (a : symmetry (labels D e) N) q, q ≤ D.m-2 →
      ∀ P Q : MvPolynomial.homogeneousSubmodule (Slots (labels D e)) L (q*D.m),
        Q.val = Residue.substitute (Sand.scaleAt j a.val) P.val →
        (via e₀).mapMatrix (C a.val) *ᵥ T (Sand.represent D.m q (b₀ t) P) =
          T (Sand.represent D.m q (b₀ t) Q)) ∧
  let id₀ : Z.F ≃ₐ[ℚ_[p]] Z.F := AlgEquiv.refl
  letI := e₀.toRingHom.toAlgebra
  letI := (Z.j.comp id₀.toAlgHom).toRingHom.toAlgebra
  ∃ (a₀ : I ≃ W) (M : Matrix I I Z.R), IsUnit M.det ∧
    (∀ g, (V₁ g).map (algebraMap ℚ_[p] Z.R) * (rect a₀ M).map (Z.σ g) = rect a₀ M) ∧
    M.map φ = M * ((down p).toRingHom.mapMatrix X).map (algebraMap ℚ_[p] Z.R) ∧
    (∀ a, (U₀ a).map (algebraMap ℚ_[p] Z.R) * rect a₀ M =
      rect a₀ M * ((down p).toRingHom.mapMatrix (C a.val)).map (algebraMap ℚ_[p] Z.R)) ∧
    ∀ q ≤ D.m-2, ∀ Y l, (M.map P.B.j *ᵥ (P.B.i ∘ T (Sand.represent D.m q (b₀ t) Y))) l ∈ P.Λ ((D.m:ℤ)-2-q)

set_option linter.unusedSectionVars false
theorem formsFirst.matrix {L : Type u} [Field L] [Algebra ℚ_[p] L]
    (e₀ : Z.F →ₐ[ℚ_[p]] L) (σ : Z.F ≃ₐ[ℚ_[p]] Z.F)
    (P : AtPlace Z L e₀ σ φ z)
    (U₀ : symmetry (labels D e) N →* Matrix W W ℚ_[p]) {b₀ : K →+* L}
    (hs : D.m ∣ p-1) (h₂ : 2 ≤ D.m) (hc : Fintype.card (Slots (labels D e)) = D.m)
    (ht : t ^ D.m ≠ 1) (h : formsFirst Z V₁ e₀ σ P U₀ b₀ t hs) :
    matrixFirst Z V₁ e₀ σ P U₀ b₀ t hs := by
  haveI : CharZero L := charZero_of_injective_ringHom b₀.injective
  have ht' : (b₀ t)^D.m ≠ 1 := fun e ↦ ht (b₀.injective (by rw [_root_.map_pow,e,_root_.map_one]))
  obtain ⟨X,T,hX,hT,a₀,M,hM,hg,hF,ha,hlow⟩ := h
  refine ⟨X,Sand.direct (b₀ t) hc T,hX,⟨Sand.direct_descends _ hc ht' T,
    Sand.direct_spans _ hc h₂ ht' T,?_⟩,a₀,M,hM,hg,hF,ha,?_⟩
  · exact fun a ↦ Sand.direct_natural _ hc T _ _ a.prop _ (hT a)
  exact fun q hq Y l ↦ hlow q hq (Sand.polynomial (b₀ t) hc _ Y) l


end ReferenceLabel
end PrimitiveDescent
end AtCoefficient
end BUFM.PositiveBG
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

def formsTate (x : K) : Prop :=
  letI := (valuesOnK C s).toAlgebra
  ∃ V : ∀ q, Sand.gradedForms (Slots (labels D e)) D.m x q →ₗ[K] (O.W → C.C),
    Sand.spansGraded x V ∧
    (∀ (z : symmetry (labels D e) N) q, q ≤ D.m-2 →
      ∀ P Q : MvPolynomial.homogeneousSubmodule (Slots (labels D e)) K (q*D.m),
        Q.val = Residue.substitute (Sand.scaleAt (algebraMap N K) z.val) P.val →
        (Int.castRingHom C.C).mapMatrix (O.a z.val) *ᵥ V q (Sand.symbol D.m q x P) =
          V q (Sand.symbol D.m q x Q)) ∧
    ∀ (a : stabilizer s) q, q ≤ D.m-2 → ∀ b, galois O ρ C s a *ᵥ
      (TateFixed.operation C a.val ∘ V q b) =
      Inertial.factor C a.val (-((D.m:ℤ)-2-q)) • V q b

include hx in
theorem formsTate.residues (h : formsTate O ρ C s x) : residues O ρ C s x := by
  letI := (valuesOnK C s).toAlgebra
  obtain ⟨V,hV,hz,hg⟩ := h
  have hm := slot_count (admissible D e).injective
  exact ⟨Sand.gradedLift x V,Sand.graded_descends _ hm (oddDegree D).le hx V,
    Sand.graded_spans x V hV,hz,fun a q hq P ↦ hg a q hq (Sand.symbol D.m q x P)⟩


end HodgeColumn
end BUFM.PoleProof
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
variable {B : Rings.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

namespace IntegralStalk
variable {X : Betti A e hz}

open Integral Integral.Diagonal Hypersurface
open RealCohomology.IntegralPencil.PrimeAction
open scoped Classical
variable (T : IntegralStalk X δ p) (C : ScalarChoice hz k p)

open GoodPencil
variable {β t : K} {v : Place K} (J : Path δ pr Q')
attribute [local instance] Middle.fibreResidue'
open Bundle Hodge
variable {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
    {ξ : V.Dˣ} (hx : IsPrimitiveRoot ξ D.m)
    (Φ : RationalTheory.{u})

open PlaceRing RealCohomology.LocalParameter

open PrimitiveDescent
set_option maxHeartbeats 19000000

open Ground
open Hodge.TateFixed
variable (Y : Ground.Family (labels D e) N) {x : K} (ht : x ^ D.m ≠ 1)

open Crystalline.Rational Crystalline.Rational.Logarithm.Change SinglePlace.Induction
variable (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)

variable (P₀ : ComparisonFields.{u} R₀ H₀ h₀)

open scoped TensorProduct
open Ground.Projective TateFixed.Inertial
variable (O₁ : Operators e hz) (ρ : GK K →* Matrix O₁.W O₁.W ℤ_[p])

open Ground.Projective FermatRank.ScalarChange
variable {C₀ : Graded (Ground.Line N D.m) (symmetry (labels D e) N)}
    {r₀ : Full C₀} {j₀ : N →+* ℂ} (Hc : marked j₀ C₀ r₀)


open SinglePlace.OrdinaryGrading

open Crystalline.Rational.Logarithm.Change
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime
variable {Ω : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}

def pointForms (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (x : K) (hs : D.m ∣ p-1) : Prop :=
  ∀ (v : atPrime K p) (a : O v.val), atField v.val x = into (O v.val) a →
    a ∈ maximalIdeal (O v.val) → IsUnit (1-a^D.m) →
    ∀ (w : RootIdeal K) (hw : Above w v.val),
      let w₀ : PointAt K p := ⟨v.val,w,(not_iff_not.mp Primes.below_ne).mpr v.property,hw⟩
      let d₀ := position w₀
      let Z := localPeriods (h₀ p) d₀
      letI : IsDomain (PlaceRing.O w₀.v) := (SinglePlace.OrdinaryGrading.integral w₀).domain
      letI : Field (localField w₀) := @FractionRing.field _ _ (SinglePlace.OrdinaryGrading.integral w₀).domain
      letI := structureMap w₀
      let T := completionOver d₀ (h₀ p)
      let σ := constantOperator d₀ (h₀ p) (H₀.all.stable p)
      ReferenceLabel.formsFirst Z
          (((algebraMap ℤ_[p] ℚ_[p]).mapMatrix).toMonoidHom.comp (ρ.comp (decomp w).subtype))
          T σ (P₀ w₀)
          (originalAction p O₁) (PlaceRing.atField w₀.v) x hs

variable {R₀ H₀ h₀ P₀ ht Hc}

theorem pointForms.matrix (hs : D.m ∣ p-1)
    (h₂ : 2 ≤ D.m) (hc : Fintype.card (Slots (labels D e)) = D.m)
    (hx : x ^ D.m ≠ 1) (h : pointForms O₁ ρ R₀ H₀ h₀ P₀ x hs) :
    pointMatrix O₁ ρ R₀ H₀ h₀ P₀ x hs := by
  intro v a ha hm hu' w hw
  let w₀ : PointAt K p := ⟨v.val,w,(not_iff_not.mp Primes.below_ne).mpr v.property,hw⟩
  let d₀ := position w₀
  letI : IsDomain (PlaceRing.O w₀.v) := (SinglePlace.OrdinaryGrading.integral w₀).domain
  letI : Field (localField w₀) := @FractionRing.field _ _ (SinglePlace.OrdinaryGrading.integral w₀).domain
  letI := structureMap w₀
  exact ReferenceLabel.formsFirst.matrix _ _ _ _ (P₀ w₀)
    (originalAction p O₁) hs h₂ hc hx (h v a ha hm hu' w hw)



end IntegralStalk
end CharacterPair
end BUFM.PositiveBG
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

def oddFormsStalk (O : Operators e hz)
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
    ∀ (t : H) (ht : t ^ D.m ≠ 1),
      let η := Between.chosenPath w t ht
      letI := matrixOrder ι
      have ht' : (algebraMap H K t) ^ D.m ≠ 1 := by
        rw [← map_pow]
        exact fun h ↦ ht ((algebraMap H K).injective (h.trans (map_one _).symm))
      let ρ := (c.stalk η).comp Q'.emb
      (∀ s : AlgebraicClosure K →+* TateFixed.A p,
        BUFM.PoleProof.HodgeColumn.formsTate O ρ (liftCompletion (standardCp p)) s (algebraMap H K t)) ∧
      (∀ (v : atPrime K p) (a : PlaceRing.O v.val), atField v.val (algebraMap H K t) = into (PlaceRing.O v.val) a →
        a ∉ maximalIdeal (PlaceRing.O v.val) → IsUnit (a^D.m-1) →
        ∃ (w : RootIdeal K) (hw : Above w v.val),
          let d := Rational.Completion.point v w hw
          ∃ z : Rational.Position d, crystalFrame (R₀.cris p) z.lift (localMatrix ρ d)) ∧
        IntegralStalk.pointForms O ρ R₀ H₀ h₀ P₀ (algebraMap H K t) hs

variable {T : Levels β X p} {R₀ H₀ h₀ P₀ Hc}


theorem oddFormsStalk.matrix (h₂ : 2 ≤ D.m) (hc : Fintype.card (Slots (labels D e)) = D.m)
    (hs : D.m ∣ p-1) (c : T.Tower) (h : oddFormsStalk O Q T R₀ H₀ h₀ P₀ hs c) :
    oddMatrixStalk O Q T R₀ H₀ h₀ P₀ hs c := by
  intro H K _ _ _ _ _ _ _ _ _ _ _ w Q' hH hK hr z hx
  obtain ⟨hh,hsm,hp⟩ := h w Q' hH hK hr z hx
  have hz' : (algebraMap H K z) ^ D.m ≠ 1 := by
    rw [← map_pow]
    exact fun h ↦ hx ((algebraMap H K).injective (h.trans (map_one _).symm))
  exact ⟨fun s ↦ BUFM.PoleProof.HodgeColumn.formsTate.residues O _ hz' _ s (hh s),
    hsm,IntegralStalk.pointForms.matrix O _ hs h₂ hc hz' hp⟩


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

inductive FormsOddData (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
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
        oddFormsStalk ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T R₀ H₀ h₀ P₀ hsplit c)

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime

def FormsOdd (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (hD : BUFM.Singular.Central.FermatTopology.{u}) (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u})
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      FormsOddData hF hD F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) Q hr hn d hz e



set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 920000

theorem FormsOdd.restore {hF : BUFM.Singular.Central.Fourier.Chenevert.{u}}
    {hD : BUFM.Singular.Central.FermatTopology.{u}}
    {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (hU : ∀ (p : ℕ) [Fact p.Prime], BUFM.PoleProof.Ordinary.eigenUnits T p)
    (X : FormsOdd hF hD T H) :
    PencilCheckOddReduced hF hD T H := by
  apply MatrixOdd.restore hU
  intro H₀ h₀ m hs i c d₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  obtain ⟨t,w⟩ := X H₀ h₀ m hs i d₀ Q hr hn d D ζ hz e
  refine .sheaves t ?_
  obtain ⟨b,hb⟩ := w
  refine ⟨b,?_⟩
  intro ℓ hℓ hb' h₁ h₂ h
  obtain ⟨Y₀,he,hu⟩ := hb ℓ hb' h₁ h₂ h
  refine ⟨Y₀,he,fun c' ↦ ⟨(hu c').1,?_⟩⟩
  exact oddFormsStalk.matrix (oddDegree D).le (slot_count (admissible D e).injective)
    h₂ c' (hu c').2

open SinglePlace.Hodge.TateFixed.Inertial LocalModel.ScalarPeriods.FieldData
open Crystalline.Rational.Logarithm.Change.Ground.Radicals
theorem FormsOdd.tilt {hF : BUFM.Singular.Central.Fourier.Chenevert.{u}}
    {hD : BUFM.Singular.Central.FermatTopology.{u}}
    {C : Tilt.Package.{u}} {hs : RationalSen.tensorCriterion}
    {hf : ∀ p : ℕ, ∀ [Fact p.Prime], completedFixed p} {h : Tilt.input C}
    {H : SemistableComparisons (Tilt.full C hs hf h)}
    (X : FormsOdd hF hD (Tilt.full C hs hf h) H) :
    PencilCheckOddReduced hF hD (Tilt.full C hs hf h) H :=
  FormsOdd.restore (T:=Tilt.full C hs hf h)
    (fun p _ ↦ BUFM.PoleProof.Ordinary.tilt_eigen (p:=p) C hs hf h) X


end CharacterPair
end BUFM.PositiveBG
end

end


-- PencilCupWeightsOdd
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
open Function
open BUFM.PositiveBG BUFM.Reduction BUFM.Primes NumberField
open LinePaths.GeometricLine LinePaths.GeometricLine.Base
open LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial
open CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
open IntegralLine
namespace Pole
variable {K : Type u} [Field K] [NumberField K]
    {m p : ℕ} [NeZero m] [Fact p.Prime] {U : Base K m}
    {P : PointedLine K m}

open Meridians Meridians.ComplexPoints PadicInt PlaceRing
open BUFM.PositiveBG.Based CharacterPair
open IntegralLine.SeparateLevels IntegralLine.SeparateLevels.Levels
open IntegralLine.SeparateLevels.Levels.Transport
variable {β : AlgebraicClosure K →+* ℂ} {s : Compass.AnalyticAt β m}
    {hm : 2 < m} {W L : Type u} [Fintype W] [DecidableEq W] [Field L] [NumberField L] [Algebra K L]
    {V : Compass.Integral m W} {T : Levels β V p} {A : FiniteMonodromy P.Γ W p}
    {v : Place L} {t : L}
set_option maxHeartbeats 3200000

open Matrix RealCohomology RealCohomology.IntegralPencil Descent.ProjectiveBetti
open BUFM.Dwork.DualPair.Integral.Diagonal SinglePlace Mirror Control.Adeles.Pieces
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 560000

variable {M : ZMod m → Matrix W W ℤ}
theorem preserves (e : marks T s hm P A) (hv : V.Acts M) (x : P.pr.ker)
    {U₀ : Matrix W W ℤ} (hc : ∀ i, (M i)ᵀ * U₀ * M i = U₀) :
    (A.action x.val)ᵀ * (Int.castRingHom _).mapMatrix U₀ * A.action x.val =
      (Int.castRingHom _).mapMatrix U₀ := by
  apply FiniteMonodromy.ext_integral
  intro a
  by_cases ha : 0 < a
  · let f := (Int.castRingHom (ZMod (p^a))).mapMatrix (m := W)
    have he : (toZModPow a).mapMatrix ((Int.castRingHom ℤ_[p]).mapMatrix U₀) = f U₀ := by
      ext i j
      change toZModPow a ((U₀ i j : ℤ_[p])) = (U₀ i j : ZMod (p^a))
      exact map_intCast _ _
    have hl : IsLocallyConstant (A.r a) := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro g
      filter_upwards [Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr
        fun j ↦ (A.lc a i j).eventually_eq g] with y hy
      exact Matrix.ext hy
    rw [map_mul,map_mul,show (toZModPow a).mapMatrix (A.action x.val)ᵀ =
         ((toZModPow a).mapMatrix (A.action x.val))ᵀ from rfl, A.reduce,he]
    apply on_pairing ((Compass.standard P s hm).realize.dense P) hl _ x
    intro i
    rw [e.circle hv ha]
    have hh := congrArg f (hc i)
    rw [map_mul,map_mul] at hh
    exact hh
  obtain rfl : a = 0 := Nat.eq_zero_of_not_pos ha
  haveI : Subsingleton (ZMod (p^0)) := by rw [pow_zero]; infer_instance
  exact Subsingleton.elim _ _

omit [NumberField K] in
theorem read_pair {R : Type*} [CommRing R]
    {U J : Matrix W W R} {q : R}
    (h : ∀ x y, (U *ᵥ x) ⬝ᵥ (J *ᵥ (U *ᵥ y)) = q * (x ⬝ᵥ (J *ᵥ y))) :
    Uᵀ * J * U = q • J := by
  ext i j
  have hh := h (Pi.single i 1) (Pi.single j 1)
  rw [←vecMul_transpose, ←dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
    single_dotProduct, single_dotProduct, mulVec_single, mulVec_single] at hh
  simpa only [MulOpposite.op_one,one_smul,one_mul,transpose_apply,smul_apply, smul_eq_mul] using hh

theorem cup_origin {g : GK K} {Z : Matrix W W ℤ_[p]} {J : Matrix W W ℤ}
    (e : T.atOrigin g Z)
    (h : ∀ a ha, (T a ha).hasAddition ∧ (T a ha).cupFunction J) :
    Zᵀ * (Int.castRingHom _).mapMatrix J * Z =
      ((epsilon K p g)^((2:ℤ)-m)).val • (Int.castRingHom _).mapMatrix J := by
  apply FiniteMonodromy.ext_integral
  intro a
  by_cases ha : 0 < a
  · have he : (toZModPow a).mapMatrix ((Int.castRingHom ℤ_[p]).mapMatrix J) =
        (Int.castRingHom _).mapMatrix J := by
      ext i j
      exact map_intCast (toZModPow a) (J i j)
    have ht : (toZModPow a).mapMatrix Z = (T a ha).columns g := by
      apply Matrix.ext_of_mulVec_single
      intro j
      exact (e a ha _).symm.trans ((h a ha).1.linear _ g _)
    have hn (z : ℤ_[p]) (B : Matrix W W ℤ_[p]) :
        (toZModPow a).mapMatrix (z • B) = (toZModPow a z) • (toZModPow a).mapMatrix B := by
      ext i j
      exact map_mul (toZModPow a) z (B i j)
    rw [map_mul,map_mul,show (toZModPow a).mapMatrix Zᵀ =
         ((toZModPow a).mapMatrix Z)ᵀ from rfl,hn,ht,he]
    exact read_pair ((h a ha).2.multiplier _ (h a ha).1 g)
  obtain rfl : a = 0 := Nat.eq_zero_of_not_pos ha
  haveI : Subsingleton (ZMod (p^0)) := by rw [pow_zero]; infer_instance
  exact Subsingleton.elim _ _

omit [NumberField L] in
theorem fibre_cup (u : marks T s hm P A) (hv : V.Acts M) {J : Matrix W W ℤ}
    (hx : ∀ i, (M i)ᵀ * J * M i = J)
    {u₀ : FieldView K L} {ht : t^m ≠ 1}
    (η : Between u₀ t ht) (g : GK L)
    {Z : Matrix W W ℤ_[p]} (e : T.entries η g Z)
    (h : ∀ a ha, (T a ha).hasAddition ∧ (T a ha).cupFunction J) :
    Zᵀ * (Int.castRingHom _).mapMatrix J * Z =
      ((epsilon K p (u₀.emb g))^((2:ℤ)-m)).val • (Int.castRingHom _).mapMatrix J := by
  let z := Paths.via P.identify (basedPath P η) g
  let x := P.sections.zero (u₀.emb g)
  let k : P.pr.ker := ⟨z*x⁻¹,by
    change P.pr (z*x⁻¹) = 1
    dsimp only [z,x]
    rw [map_mul,map_inv,transported_element,P.sections.proj,mul_inv_cancel]⟩
  have hZ : Z = A.action k.val * A.action x := by
    rw [← map_mul]
    change Z = A.action (z*x⁻¹*x)
    rw [inv_mul_cancel_right]
    exact e.unique (u.specialize η g)

  have hc := cup_origin (u.origin (u₀.emb g)) h
  change (A.action x)ᵀ * _ * A.action x = _ at hc
  rw [hZ,transpose_mul,←mul_assoc _ (A.action k.val) (A.action x),
    mul_assoc (A.action x)ᵀ, mul_assoc (A.action x)ᵀ, preserves u hv k hx, hc]

omit [NumberField K] in
theorem square_det {J : GL W ℤ} {Z : Matrix W W ℤ_[p]} {q : ℤ_[p]}
    (h : Zᵀ * (Int.castRingHom _).mapMatrix J.val * Z =
      q • (Int.castRingHom _).mapMatrix J.val) : Z.det ^ 2 = q ^ Fintype.card W := by
  have hi : IsUnit ((Int.castRingHom ℤ_[p]).mapMatrix J.val).det := by
    rw [←RingHom.map_det]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp J.isUnit).map _
  apply hi.mul_right_cancel
  rw [sq,mul_right_comm]
  simpa only [det_mul,det_transpose,det_smul] using congrArg Matrix.det h

end Pole
end BUFM.PoleProof
end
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


variable {T : Levels β X p}
open Meridians


def stalkDet (T : Levels β X p) : Prop :=
    ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
      [Algebra L H] [Algebra H K] (w : FieldView L H) (Q' : FieldView H K)
      {t : H} {ht : t ^ D.m ≠ 1} (c : T.Tower) (η : Between w t ht) (g : GK K),
      (c.stalk η (Q'.emb g)).det ^ 2 =
        (((epsilon K p g)^((2:ℤ)-D.m)).val) ^ Fintype.card O.W
theorem oddAtZero.stalkDet
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (hv : X.Acts O.circleMatrix) (E : Chebotarev L) (hp : ¬p ∣ D.m)
    (h : oddAtZero O Q T) (u : O.OneTurn)
    : stalkDet T := by
  let P := (generic_gives_all GenericSets.affine_sites).line L D.m
  let s := Compass.analytic β D.m
  have c := h.tower hr hn d hv E hp
  obtain ⟨Z,hZ⟩ := odd_at_origin Q hr hn d O (h.separate hr hn d c.addition)
  obtain ⟨A,hA⟩ := Levels.realize P s (Hypersurface.slot_dimension D) hv E O.ranks (anchor_primitive hz) hp hZ.1
  change Levels.Transport.marks T s (Hypersurface.slot_dimension D) P A at hA
  intro H K _ _ _ _ _ _ w Q' t ht b η g

  have hc := BUFM.PoleProof.Pole.fibre_cup hA hv u.pair η (Q'.emb g) (b.entries η (Q'.emb g))
    (fun a ha ↦ ⟨c.addition a ha,(h.choose_spec a ha).2.1⟩)
  rw [w.cyclotomic,Q'.cyclotomic] at hc
  exact BUFM.PoleProof.Pole.square_det (J:=O.J) hc

open Integral.NodalOrbit Control.Adeles.Pieces SinglePlace.Middle
set_option maxRecDepth 6200
set_option synthInstance.maxHeartbeats 1320000
theorem stalkDet_odd (hF : BUFM.Singular.Central.Fourier.Chenevert.{u})
    (hD : BUFM.Singular.Central.FermatTopology.{u}) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) (E : Chebotarev L) {p : ℕ} [Fact p.Prime] (hp : ¬p ∣ D.m)
    (C₀ : BettiCovers (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U.integral (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U.basis (oddOrigin hD D e) p)
    (hc : BettiCovers.natural (oddOrigin hD D e) C₀ (Equiv.refl _) Q.subfield.toRingHom)
    (hz₀ : let T := BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
       oddTraceZero ((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz) Q T) :
    stalkDet (O:=((OddFrame.project (Y:=(oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).projective) (oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)).U (oddIndex e)).ops hz)) (BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)) := by
  let G := oddMark hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)
  let O := (OddFrame.project (Y:=G.projective) G.U (oddIndex e)).ops hz
  let T := BettiCovers.levels C₀ (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd)
  have hv := markedRotations e hz G.projective (oddIndex e) G.U
    (oddMark_normalization hF Q hz e ((oddOrigin hD D e).middle (oddDegree D) D.odd)) G.agrees
  have ht : oddRationalZero O Q T := by
    obtain ⟨B,hB⟩ := BettiCovers.recover (oddOrigin hD D e) C₀ (Equiv.refl _)
      Q.subfield.toRingHom hz (BUFM.Singular.Central.Orientation.odd_degree (oddDegree D) D.odd) hc
    refine ⟨B,fun a ha ↦ ?_⟩
    obtain ⟨ha₁,ha₂,ha₃⟩ := hB a ha
    exact ⟨ha₁,ha₂,ha₃,hz₀ a ha⟩
  have sh : SphereDuality G.U G.projective.Q.val :=
    (oddOrigin hD D e).sphere (oddDegree D) D.odd (slot_count (admissible D e).injective)
  have pc : OddFrame.pairing (Y:=G.projective) G.U :=
    ⟨BUFM.Singular.Cell.Horn.sphere_class _,sh.intersection⟩
  have u : O.OneTurn := (OddFrame.fibre (Y:=G.projective) G.U (oddIndex e) hz G.agrees
    (pc.disk (oddIndex e)).node).toLocal.one.variation.turn
  intro H K _ _ _ _ _ _ w Q' t h c η g
  exact oddAtZero.stalkDet (O:=O) (Q:=Q) (T:=T) hr hn d hv E hp ht.counts.test u w Q' c η g


end CharacterPair
end BUFM.PositiveBG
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
open BUFM.Control.Adeles.Pieces
open scoped TensorProduct
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 510000

open BUFM.PositiveBG.Crystalline Crystalline.Rational Crystalline.Rational.Logarithm.Change
open SinglePlace.Hodge.TateFixed Inertial OverUnramified
open BUFM.Periods.Weil.RationalDescent Trivialization
open Ground.Projective.FermatRank.ScalarChange
open Bundle LocalModel LocalModel.PeriodField LocalModel.ScalarPeriods.FieldData
open Shared Trivialization.FermatGround
namespace DR
open SinglePlace.Hodge BUFM.Periods.Weil.Splitting.Spectral.Unprojected
attribute [local instance] cpBase Ground.LogField.base
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 730000


variable {J W : Type u} [Fintype J] [Fintype W] [DecidableEq W] {m : ℕ} [NeZero m]
    {E : Type u} [Field E]

theorem opposite (hc : Fintype.card J = m) (h₂ : 2 ≤ m) (z : Characters J m) :
    Ground.index z + Ground.index (Ground.permute (-1) z) = (m:ℤ)-2 := by
  have h := Jacobi.sum_neg hc h₂ z
  change (∑ i, ((Ground.permute (-1) z).val i).val) = m * _ at h
  rw [MirrorArithmetic.total_index hc] at h
  have hx := Nat.eq_of_mul_eq_mul_left (NeZero.pos m) h
  have he := Sand.poleDegree_spec hc (Ground.permute (-1) z)
  have hz := Sand.poleDegree_spec hc z
  omega

theorem paired (hc : Fintype.card J = m) (h₂ : 2 ≤ m)
    (e : W ≃ Characters J m) (a : E) (ha : a ≠ 0) :
    (∏ i : W, a ^ (-Ground.index (e i))) ^ 2 =
      (a ^ ((2:ℤ)-m)) ^ Fintype.card W := by
  let u := e.trans ((Ground.permute (-1)).trans e.symm)
  let f (i : W) := a ^ (-Ground.index (e i))
  have h (i : W) : f i * f (u i) = a ^ ((2:ℤ)-m) := by
    dsimp only [f,u,Equiv.trans_apply]
    rw [Equiv.apply_symm_apply,← zpow_add₀ ha,← neg_add,opposite hc h₂, neg_sub]
  change (∏ i, f i) ^ 2 = _
  rw [sq]
  have he := Equiv.prod_comp u f
  conv_lhs => rhs; rw [← he]
  rw [← Finset.prod_mul_distrib]
  simp only [h,Finset.prod_const,Finset.card_univ]

def weighted (t : E) (w : W → ℤ) (M : Matrix W W E) :=
  M * diagonal fun j ↦ t ^ (-w j)

theorem weighted_entry (t : E) (w : W → ℤ) (M : Matrix W W E) (i j : W) :
    weighted t w M i j = t ^ (-w j) * M i j := by
  rw [weighted,mul_diagonal,mul_comm]

theorem weighted_nonzero {t : E} (w : W → ℤ) {M : Matrix W W E}
    (ht : t ≠ 0) (hM : M.det ≠ 0) : (weighted t w M).det ≠ 0 := by
  rw [weighted,det_mul,det_diagonal]
  exact mul_ne_zero hM (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ zpow_ne_zero _ ht)

theorem weighted_transform {t χ : E} (w : W → ℤ) {M R : Matrix W W E}
    (σ : E →+* E) (ht : σ t = χ * t)
    (hM : R * M.map σ = M) :
    R * (weighted t w M).map σ = weighted t w M * diagonal fun j ↦ χ ^ (-w j) := by
  rw [weighted,Matrix.map_mul,← mul_assoc,hM,mul_assoc]
  congr 1
  ext i j
  rw [Matrix.map_apply,Matrix.mul_diagonal]
  by_cases e : i = j
  · subst i
    rw [diagonal_apply_eq,map_zpow₀,ht,mul_zpow,mul_comm]
  rw [diagonal_apply_ne _ e,map_zero,zero_mul]

theorem weighted_square {t χ : E} {w : W → ℤ} {M R : Matrix W W E}
    (σ : E →+* E) (ht : σ t = χ * t)
    (hM : R * M.map σ = M) (hR : R.det ^ 2 = (∏ j, χ ^ (-w j)) ^ 2)
    (hχ : χ ≠ 0) : σ ((weighted t w M).det ^ 2) = (weighted t w M).det ^ 2 := by
  have he := congrArg Matrix.det (weighted_transform w σ ht hM)
  rw [det_mul,det_mul,det_diagonal] at he
  have h : R.det ^ 2 ≠ 0 := hR ▸ pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ zpow_ne_zero _ hχ)
  apply mul_left_cancel₀ h
  rw [map_pow,RingHom.map_det,← mul_pow]
  change (R.det * ((weighted t w M).map σ).det)^2 = _
  rw [he,mul_pow,hR,mul_comm]

variable {p : ℕ} [Fact p.Prime] {B : Model p} {D : Logarithm B}
    {t : B.Rˣ} (X : Ground.DeRham.{u} D t)
abbrev CpL (p : ℕ) [Fact p.Prime] := liftCompletion.{u} (standardCp p)
def proj : X.O →+* (CpL.{u} p).C :=
  (Inertial.down (standardCp p)).symm.toRingHom.comp X.θ.toRingHom
def coeff : ℤ_[p] →+* X.O := X.canonical.toRingHom.comp (TateFixed.base p)
def scalar : ℤ_[p] →+* X.V.Y :=
  (algebraMap ℚ_[p] X.V.Y).comp (algebraMap ℤ_[p] ℚ_[p])

theorem scalar_eq (a : ℤ_[p]) : (coeff X a).val = scalar X a := by
  change X.period.ι (algebraMap ℚ_[p] _ ((algebraMap ℤ_[p] ℚ_[p]) a)) =
    algebraMap ℚ_[p] X.V.Y ((algebraMap ℤ_[p] ℚ_[p]) a)
  exact congrArg Subtype.val (X.canonical.commutes ((algebraMap ℤ_[p] ℚ_[p]) a))

theorem scalar_zpow (c : ℤ_[p]ˣ) (n : ℤ) : scalar X (c^n).val = scalar X c.val ^ n := by
  change (Units.map (scalar X).toMonoidHom (c^n)).val = _
  rw [_root_.map_zpow,Units.val_zpow_eq_zpow_val]
  rfl

theorem proj_canonical (x : TateFixed.A p) : proj X (X.canonical x) = emb (CpL.{u} p) x := by
  obtain ⟨y,hy,he⟩ := X.parameter.closure x
  have h : y = X.canonical x := Subtype.ext hy
  rw [← h]
  exact congrArg ((Inertial.down (standardCp p)).symm) he

theorem proj_action (g : G p) (x : X.O) :
    ∃ y : X.O, y.val = X.ρ g x.val ∧ TateFixed.operation (CpL.{u} p) g (proj X x) = proj X y := by
  obtain ⟨y,hy,he⟩ := X.onPlus g x
  refine ⟨y,hy,(Inertial.down (standardCp p)).injective ?_⟩
  rw [Inertial.equivariant]
  exact he

theorem proj_nonzero (hs : senRational) (hf : completedFixed p)
    (H : OpenSubgroup (G p)) (a : X.O)
    (hn : a.val ≠ 0) (ha : ∀ g : H, X.ρ g.val (a.val^2) = a.val^2) : proj X a ≠ 0 := by
  obtain ⟨z,hz⟩ := X.parameter.algebraic_on_open hs hf H.toSubgroup H.isOpen (a.val^2)
    (fun g hg ↦ ha ⟨g,hg⟩)
  have e : X.canonical z = a^2 := Subtype.ext hz
  have he : z ≠ 0 := by
    intro h
    rw [h,map_zero] at hz
    exact pow_ne_zero 2 hn hz.symm
  have hh := (map_ne_zero (emb (CpL.{u} p))).mpr he
  rw [← proj_canonical X,e,map_pow] at hh
  exact fun h ↦ hh (by rw [h,zero_pow (by decide : 2 ≠ 0)])

theorem reduced_nonsingular (hs : senRational) (hf : completedFixed p)
    (H : OpenSubgroup (G p)) (r : H → Matrix W W ℤ_[p])
    (hc : Fintype.card J = m) (h₂ : 2 ≤ m) (e : W ≃ Characters J m)
    (M : Matrix W W X.V.Y) (A : Matrix W W X.O)
    (hR : ∀ g : H, (r g).det ^ 2 = ((χ g.val)^((2:ℤ)-m)).val ^ Fintype.card W)
    (hM : M.det ≠ 0)
    (hg : ∀ g : H, (scalar X).mapMatrix (r g) * M.map (X.ρ g.val) = M)
    (hA : X.O.val.toRingHom.mapMatrix A = weighted (X.V.ι t.val) (Ground.index ∘ e) M) :
    ((proj X).mapMatrix A).det ≠ 0 := by
  rw [← RingHom.map_det]
  have he : A.det.val = (weighted (X.V.ι t.val) (Ground.index ∘ e) M).det := by
    rw [← hA,← RingHom.map_det]
    rfl
  apply proj_nonzero X hs hf H
  · rw [he]
    exact weighted_nonzero _ X.uniformizer_ne_zero hM
  intro g
  let a := scalar X (χ g.val).val
  have ha : a ≠ 0 := ((χ g.val).isUnit.map (scalar X)).ne_zero
  have hq : ((scalar X).mapMatrix (r g)).det ^ 2 = (∏ i : W, a ^ (-Ground.index (e i))) ^ 2 := by
    rw [paired hc h₂ e a ha,← RingHom.map_det,← map_pow,hR,map_pow,scalar_zpow]
  rw [he]
  exact weighted_square (w:=Ground.index ∘ e) (χ:=a) (X.ρ g.val).toRingEquiv.toRingHom
    (X.tate g.val) (hg g) hq ha



theorem integer_action (A : Matrix W W ℤ) (x y : W → X.O)
    (h : (Int.castRingHom X.V.Y).mapMatrix A *ᵥ (Subtype.val ∘ x) = Subtype.val ∘ y) :
    (Int.castRingHom (CpL.{u} p).C).mapMatrix A *ᵥ (proj X ∘ x) = proj X ∘ y := by
  have eqn (R : Type u) [CommRing R] (f : X.O →+* R) :
      ((Int.castRingHom X.O).mapMatrix A).map f = (Int.castRingHom R).mapMatrix A := by
    ext i j
    exact map_intCast f (A i j)
  have e : (Int.castRingHom X.O).mapMatrix A *ᵥ x = y := by
    funext i
    apply Subtype.ext
    change X.O.val.toRingHom _ = _
    rw [RingHom.map_mulVec,eqn]
    exact congrFun h i
  rw [← eqn _ (proj X)]
  funext i
  rw [← RingHom.map_mulVec,e]
  rfl

theorem tate_action (r : Matrix W W ℤ_[p]) (g : G p) (n : ℤ) (x : W → X.O)
    (h : (scalar X).mapMatrix r *ᵥ (X.ρ g ∘ Subtype.val ∘ x) =
      (scalar X (χ g).val ^ n) • (Subtype.val ∘ x)) :
    ((emb (CpL.{u} p)).comp (TateFixed.base p)).mapMatrix r *ᵥ
      (TateFixed.operation (CpL.{u} p) g ∘ proj X ∘ x) =
        Inertial.factor (CpL.{u} p) g n • (proj X ∘ x) := by
  choose y hv hy using fun i ↦ proj_action X g (x i)
  have ee : ((coeff X).mapMatrix r).map X.O.val.toRingHom = (scalar X).mapMatrix r := by
    ext i j
    exact scalar_eq X _
  have eq : ((coeff X).mapMatrix r).map (proj X) =
      ((emb (CpL.{u} p)).comp (TateFixed.base p)).mapMatrix r := by
    ext i j
    exact proj_canonical X _
  have e : (coeff X).mapMatrix r *ᵥ y = coeff X ((χ g)^n).val • x := by
    funext i
    apply Subtype.ext
    change X.O.val.toRingHom _ = X.O.val.toRingHom (coeff X ((χ g)^n).val * x i)
    rw [RingHom.map_mulVec,ee,map_mul]
    have hh : X.O.val.toRingHom ∘ y = X.ρ g ∘ Subtype.val ∘ x := funext hv
    rw [hh,h]
    change scalar X (χ g).val ^ n * (x i).val = (coeff X _).val * (x i).val
    rw [scalar_eq,scalar_zpow]
  rw [←eq,show TateFixed.operation (CpL.{u} p) g ∘ proj X ∘ x = proj X ∘ y from funext hy]
  funext i
  rw [← RingHom.map_mulVec,e]
  change proj X (X.canonical _ * x i) = _
  rw [map_mul,proj_canonical]
  rfl

theorem normalized_action (r : Matrix W W ℤ_[p]) (g : G p) (n : ℤ) (x : W → X.O)
    (v : W → X.V.Y)
    (h : (scalar X).mapMatrix r *ᵥ (X.ρ g ∘ v) = v)
    (hx : Subtype.val ∘ x = (X.V.ι t.val ^ n) • v) :
    ((emb (CpL.{u} p)).comp (TateFixed.base p)).mapMatrix r *ᵥ
      (TateFixed.operation (CpL.{u} p) g ∘ proj X ∘ x) =
        Inertial.factor (CpL.{u} p) g n • (proj X ∘ x) := by
  apply tate_action X r g n
  rw [hx]
  have he : X.ρ g ∘ ((X.V.ι t.val ^ n) • v) =
      ((scalar X (χ g).val * X.V.ι t.val)^n) • (X.ρ g ∘ v) := by
    funext i
    rw [Function.comp_apply,Pi.smul_apply,smul_eq_mul,map_mul,map_zpow₀,X.tate]
    rfl
  rw [he,mulVec_smul,h,mul_zpow,MulAction.mul_smul]

end DR
end BUFM.PoleProof
end


end
