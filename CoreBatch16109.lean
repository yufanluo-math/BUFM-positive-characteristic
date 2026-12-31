import Lean
import Verify
import CoreBatch16105


-- OddPeriodTransport
section





/-! # Transport of the labelled comparison at each moving odd fibre -/

noncomputable section
namespace BUFM.Periods.Weil.RationalDescent.Trivialization
open scoped Classical TensorProduct
open Module TensorProduct
universe u v w
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 470000

open BUFM.Periods.Weil.Splitting BUFM.PositiveBG.Crystalline
variable {K L V R D : Type u} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [CommRing R] [Algebra K R] [Field D] [Algebra K D]
    {k : Type v} [Field k] [Algebra k R] [Algebra k K] {G : Type u}
    {t : G → R ≃ₐ[K] R}
open Integral ComparisonMaps
variable {σ : K ≃ₐ[k] K} {v : K → ℚ} {P : Arithmetic L t σ v}
    {W : Type u} [AddCommGroup W] [Module k W]

theorem Arithmetic.geometric.change_space {ψ : V → V} {f : ℤ → Submodule L (L ⊗[K] V)}
    {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)} (b : W ≃ₗ[k] W)
    (h : P.geometric ψ f e) : P.geometric ψ f (change e b) := by
  letI := scalarRing P.B.j k
  obtain ⟨hφ,d,he,hd⟩ := h
  refine ⟨fun x ↦ ?_,change d b,fun x ↦ ?_,fun j x ↦ ?_⟩
  · rw [change_value,change_value,push_base,hφ]
  · change b.toLinearMap.baseChange _ (d (push P.B.j x)) =
      push (overGround P.B.j k) (b.toLinearMap.baseChange _ (e x))
    rw [he,push_base]
  exact (hd j x).trans (Canonical.step_equiv b P.Λ j (d x)).symm
end BUFM.Periods.Weil.RationalDescent.Trivialization
end

noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput.Projected.CoefficientFields
open Matrix Module
open scoped TensorProduct Classical
open BUFM.PositiveBG.Crystalline BUFM.Periods.Weil.RationalDescent
open BUFM.Periods.Weil.RationalDescent.ComparisonMaps Trivialization
universe u
set_option maxHeartbeats 6100000
set_option synthInstance.maxHeartbeats 550000
variable {F W W' G S : Type u} [Field F] [Fintype W] [DecidableEq W]
    [Fintype W'] [DecidableEq W'] [Group G] {p : ℕ} [Fact p.Prime]
    {K L : Type u} [Field K] [Field L] [Algebra ℚ_[p] K] [Algebra K L]
    {Z : RationalPeriods ℚ_[p] G} [Algebra K Z.R] {t : G → Z.R ≃ₐ[K] Z.R}
    {σ : K ≃ₐ[ℚ_[p]] K} {v : K → ℚ} {P : Trivialization.Arithmetic L t σ v}
    {R : Matrix W W ℚ_[p]} {V V' : G →* Matrix W' W' ℚ_[p]}
    {d : S → L →+* F} {D : S → ℤ → Submodule F (W → F)}

def PrimeComparison.change_basis (C : PrimeComparison Z P R V d D)
    (U : GL W' ℚ_[p]) (h : ∀ g, U.val * V g = V' g * U.val) :
    PrimeComparison Z P R V' d D where
  f := C.f
  flags := C.flags
  anti := C.anti
  lo := C.lo
  hi := C.hi
  e := ComparisonMaps.change C.e (GeneralLinearGroup.toLin U).toLinearEquiv
  galois := by
    intro g x
    rw [change_value,change_operator _ _ (V g).mulVecLin _ ?_ _,C.galois]
    intro y
    change U.val *ᵥ (V g *ᵥ y) = V' g *ᵥ (U.val *ᵥ y)
    rw [mulVec_mulVec,mulVec_mulVec,h]
  filtered := C.filtered.change_space _
theorem PrimeComparison.change_symmetry (C : PrimeComparison Z P R V d D)
    (U : GL W' ℚ_[p]) (h : ∀ g, U.val * V g = V' g * U.val)
    {a : Matrix W W K} {b : Matrix W' W' ℚ_[p]} (hb : U.val * b = b * U.val)
    (ha : ∀ x, value C.e (a *ᵥ x) = b.mulVecLin.baseChange Z.R (value C.e x))
    (x : W → K) : value (C.change_basis U h).e (a *ᵥ x) =
      b.mulVecLin.baseChange Z.R (value (C.change_basis U h).e x) := by
  let T := (GeneralLinearGroup.toLin U).toLinearEquiv
  change value (ComparisonMaps.change C.e T) (a *ᵥ x) =
    b.mulVecLin.baseChange Z.R (value (ComparisonMaps.change C.e T) x)
  rw [change_value,change_value,ha]
  have e (y : W' → ℚ_[p]) : T.toLinearMap (b.mulVecLin y) = b.mulVecLin (T.toLinearMap y) := by
    change U.val *ᵥ (b *ᵥ y) = b *ᵥ (U.val *ᵥ y)
    rw [mulVec_mulVec,mulVec_mulVec,hb]
  generalize value C.e x = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add y z hy hz => rw [map_add,map_add,map_add,map_add,hy,hz]
  | tmul r y => rw [LinearMap.baseChange_tmul,LinearMap.baseChange_tmul,
      LinearMap.baseChange_tmul,LinearMap.baseChange_tmul,e]
end BUFM.Periods.Weil.Splitting.CrystalInput.Projected.CoefficientFields
end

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
    {b : K →+* B.L} (X : One B hx hz hξ ht Y b)

variable {V₂ : G →* Matrix W W ℚ_[p]}

omit [IsAlgClosure ℚ_[p] E] in
theorem first.change (S : GL W ℚ_[p]) (e₀ : ∀ g, S.val * V₁ g = V₂ g * S.val)
    (e₁ : ∀ a, S.val * U a = U a * S.val)
    (h : first Z V₁ P hφ U X) : first Z V₂ P hφ U X := by
  let id₀ : Z.F ≃ₐ[ℚ_[p]] Z.F := AlgEquiv.refl
  letI := B.t.toRingHom.toAlgebra
  letI := (Z.j.comp id₀.toAlgHom).toRingHom.toAlgebra
  obtain ⟨C, hc⟩ := h
  exact ⟨C.change_basis S e₀,fun a x ↦ C.change_symmetry S e₀ (e₁ a) (hc a) x⟩
end ReferenceLabel
end PrimitiveDescent
end AtCoefficient
end BUFM.PositiveBG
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

variable {O₁ : Operators e hz} {ρ ρ' : GK K →* Matrix O₁.W O₁.W ℤ_[p]}
    {S : GL O₁.W ℤ_[p]}

def rationalOnCp (C : Cp.{u} p) : ℚ_[p] →+* C.C :=
  (emb C).comp (algebraMap ℚ_[p] (TateFixed.A p))

theorem operate_rational (C : Cp.{u} p) (g : TateFixed.G p)
    {J : Type u} [Fintype J] [DecidableEq J] (M : Matrix J J ℚ_[p]) (v : J → C.C) :
    TateFixed.operation C g ∘ ((rationalOnCp C).mapMatrix M *ᵥ v) =
      (rationalOnCp C).mapMatrix M *ᵥ (TateFixed.operation C g ∘ v) := by
  let σ := (TateFixed.operation C g).toRingHom
  have eh : σ.mapMatrix ((rationalOnCp C).mapMatrix M) = (rationalOnCp C).mapMatrix M := by
    ext i j
    exact (TateFixed.on_base _ _ _).trans (congrArg (emb C) (g.commutes (M i j)))
  exact (funext (σ.map_mulVec ((rationalOnCp C).mapMatrix M) v)).trans
    (congrArg (fun A ↦ A *ᵥ (σ ∘ v)) eh)

omit [NumberField N] [DecidableEq ι] in
theorem symmetry_rational {R : Type*} [CommRing R] (f : ℤ_[p] →+* R)
    (hS : ∀ a : symmetry (labels D e) N, S.val * (Int.castRingHom ℤ_[p]).mapMatrix (O₁.a a.val) =
      (Int.castRingHom ℤ_[p]).mapMatrix (O₁.a a.val) * S.val)
    (a : symmetry (labels D e) N) :
    f.mapMatrix S.val * (Int.castRingHom R).mapMatrix (O₁.a a.val) =
      (Int.castRingHom R).mapMatrix (O₁.a a.val) * f.mapMatrix S.val := by
  have he : f.mapMatrix ((Int.castRingHom ℤ_[p]).mapMatrix (O₁.a a.val)) =
      (Int.castRingHom R).mapMatrix (O₁.a a.val) :=
    Matrix.ext fun i j ↦ map_intCast f (O₁.a a.val i j)
  rw [← he,← map_mul,← map_mul,hS]
omit [NumberField N] [DecidableEq ι] in
theorem pointHodge.change {D₀ : Ground.Projective.Relative (labels D e) N}
    {C : Cp.{u} p} {s : AlgebraicClosure K →+* TateFixed.A p}
    (hS : ∀ a : symmetry (labels D e) N, S.val * (Int.castRingHom ℤ_[p]).mapMatrix (O₁.a a.val) =
      (Int.castRingHom ℤ_[p]).mapMatrix (O₁.a a.val) * S.val)
    (hρ : ∀ g, S.val * ρ g = ρ' g * S.val)
    (h : pointHodge O₁ ρ D₀ ht C s) : pointHodge O₁ ρ' D₀ ht C s := by
  letI := (atSection (algebraMap N K) ht).toAlgebra
  letI := (valuesOnK C s).toAlgebra
  let f := algebraMap ℤ_[p] ℚ_[p]
  let i := rationalOnCp C
  let B := f.mapMatrix S.val
  let Z := GeneralLinearGroup.map (i.comp f) S
  obtain ⟨U,hU,hg⟩ := h
  refine ⟨U.trans (GeneralLinearGroup.toLin Z).toLinearEquiv,?_,?_⟩
  · intro a v
    change (Int.castRingHom C.C).mapMatrix (O₁.a a.val) *ᵥ ((i.comp f).mapMatrix S.val *ᵥ U (1 ⊗ₜ[K] v)) =
      (i.comp f).mapMatrix S.val *ᵥ U _
    rw [mulVec_mulVec,← symmetry_rational _ hS,← mulVec_mulVec]
    exact congrArg ((i.comp f).mapMatrix S.val *ᵥ ·) (hU a v)
  intro a j v
  let y := (D₀.C.d j).baseChange K v
  let g := atEmbedding s a
  let z := U (1 ⊗ₜ[K] y)
  have hB : B * f.mapMatrix (ρ g) = f.mapMatrix (ρ' g) * B :=
    (map_mul f.mapMatrix _ _).symm.trans ((congrArg f.mapMatrix (hρ g)).trans (map_mul f.mapMatrix _ _))
  have e : i.mapMatrix (f.mapMatrix (ρ g)) *ᵥ (TateFixed.operation C a.val ∘ z) =
      Inertial.factor C a.val (-j) • z := hg a j v
  change i.mapMatrix (f.mapMatrix (ρ' g)) *ᵥ
      (TateFixed.operation C a.val ∘ (i.mapMatrix B *ᵥ z)) =
      Inertial.factor C a.val (-j) • (i.mapMatrix B *ᵥ z)
  rw [operate_rational,mulVec_mulVec,← map_mul,← hB,map_mul,← mulVec_mulVec,e,mulVec_smul]
omit [NumberField N] [Algebra N K] [DecidableEq ι] in
theorem pointSmooth.change {B : Rational.Models}
    (hρ : ∀ g, S.val * ρ g = ρ' g * S.val)
    (h : pointSmooth O₁ ρ B x) : pointSmooth O₁ ρ' B x := by
  intro v a e₀ hu w hw
  let d := Rational.position (Rational.Completion.point v w hw)
  exact (h v a e₀ hu w hw).integral_change (U:=S)
    (r':=fun g ↦ ρ' (Rational.Completion.localMap d g)) (fun g ↦ hρ _)

variable {Y R₀ H₀ h₀ P₀ κ hx ht}

omit [NumberField N] in
theorem pointLabel.change
    (hS : ∀ a : symmetry (labels D e) N, S.val * (Int.castRingHom ℤ_[p]).mapMatrix (O₁.a a.val) =
      (Int.castRingHom ℤ_[p]).mapMatrix (O₁.a a.val) * S.val)
    (hρ : ∀ g, S.val * ρ g = ρ' g * S.val)
    (h : pointLabel O₁ ρ R₀ H₀ h₀ P₀ κ hx Y ht) :
    pointLabel O₁ ρ' R₀ H₀ h₀ P₀ κ hx Y ht := by
  letI : Algebra ℚ_[p] (Closure V.D) := (intoClosure (V:=V) κ.toRingHom).toAlgebra
  letI : IsAlgClosure ℚ_[p] (Closure V.D) := field_at_prime κ
  let f := algebraMap ℤ_[p] ℚ_[p]
  intro v a ea ha hu w hw
  let l := fraction_root (localMap V) (inject_local V) hx
  obtain ⟨C,hC⟩ := h v a ea ha hu w hw
  refine ⟨C,ReferenceLabel.first.change _ _ _ _ _ _ (GeneralLinearGroup.map f S) ?_ ?_ hC⟩
  · intro g
    exact (map_mul f.mapMatrix _ _).symm.trans ((congrArg f.mapMatrix (hρ g.val)).trans
      (map_mul f.mapMatrix _ _))
  intro b
  exact symmetry_rational f hS (matchGroup (labels D e) l (anchor_primitive hz) b)
end IntegralStalk
end CharacterPair
end BUFM.PositiveBG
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

def OddPeriodFibre (O : Operators e hz)
    {β : AlgebraicClosure L →+* ℂ}
    {X : Compass.Integral D.m O.W}
    (Q : FieldView L N) {p : ℕ} [Fact p.Prime] (T : Levels β X p) (R₀ : Kummer.CrystallineRings)
    (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris) (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Y : Ground.Projective.Relative (labels D e) N) : Prop :=
  ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [IsGalois L H] [Algebra N K] [Algebra H K] [Algebra L K]
    [IsScalarTower L H K] [IsScalarTower L N K]
    (w : FieldView L H) (Q' : FieldView H K),
    RealBase H → finrank H K = 2 →
    FieldView.Rigidity.Constants Q w Q' →
    ∀ (t : H) (ht : t ^ D.m ≠ 1), ∃ η : Between w t ht,
      letI := matrixOrder ι
      have ht' : (algebraMap H K t) ^ D.m ≠ 1 := by
        rw [← map_pow]
        exact fun h ↦ ht ((algebraMap H K).injective (h.trans (map_one _).symm))
      ∀ ρ : GK K →* Matrix O.W O.W ℤ_[p], (∀ g, T.entries η (Q'.emb g) (ρ g)) →
      (∀ s : AlgebraicClosure K →+* TateFixed.A p,
        IntegralStalk.pointHodge O ρ Y ht' (liftCompletion (standardCp p)) s) ∧
      IntegralStalk.pointSmooth O ρ R₀.cris (algebraMap H K t) ∧
        ∀ {V₁ : Curves.Valuation.{u} p} [CharZero V₁.D] (κ : ℤ_[p] ≃+* V₁.D)
          {ξ : V₁.Dˣ} (hx : IsPrimitiveRoot ξ D.m),
        IntegralStalk.pointLabel O ρ R₀ H₀ h₀ P₀ κ hx Y.coordinates ht'

variable {T : Levels β X p} {R₀ H₀ h₀ P₀}

omit [NumberField N] in
theorem OddPeriodFibre.all (d : changes T O.circleMatrix) (r : T.recovers)
    (u : O.OneTurn) {Y : Ground.Projective.Relative (labels D e) N}
    (h : OddPeriodFibre O Q T R₀ H₀ h₀ P₀ Y) :
    OddArithmeticPeriods O Q T R₀ H₀ h₀ P₀ Y := by
  intro H K _ _ _ _ _ _ _ _ _ _ _ w Q' hH hK hs z hx η
  dsimp only
  intro ρ hρ
  obtain ⟨η',hη'⟩ := h w Q' hH hK hs z hx
  obtain ⟨S,hS,hs'⟩ := d η' η
  obtain ⟨ρ',_,hρ'⟩ := r.restrict η' Q'.emb Q'.continuous
  obtain ⟨a,b,c⟩ := hη' ρ' (fun g ↦ (hρ' g).entries)
  have eq (g) : S.val * ρ' g = ρ g * S.val := hs' _ _ _ (hρ' g).entries (hρ g)
  have ec (t : symmetry (labels D e) N) :
      S.val * (Int.castRingHom ℤ_[p]).mapMatrix (O.a t.val) =
        (Int.castRingHom ℤ_[p]).mapMatrix (O.a t.val) * S.val :=
    hS _ (fun i ↦ u.central i t)
  exact ⟨fun s ↦ (a s).change _ ec eq,b.change eq,fun κ _ he ↦ (c κ he).change ec eq⟩
end CharacterPair
end BUFM.PositiveBG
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

open Integral.Diagonal.Ground

open Crystalline.Rational Crystalline.Rational.Logarithm.Change
variable (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀)

open SinglePlace.Hodge.TateFixed.Inertial

open Integral.Diagonal.Ground.Projective

open RealCohomology.Descent.ProjectiveBetti

open LinePaths.GeometricLine.Base.GeometricPoint.Meridians

open IntegralLine.SeparateLevels

inductive OddPeriodPaths (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) : Prop
  | sheaves
    (s : ComplexPoints.Compass.AnalyticAt (ComplexPoints.Compass.geometric
      (hz.map_of_injective Q.subfield.injective)) D.m) (Y : OnProjective e N)
    (X : ComplexPoints.Compass.Integral D.m (Y.ops hz).W)
    (hd : X.Rotates (Y.ops hz).B.val)
    (hc : ∀ v, X.turn 0 v = (Y.ops hz).C.val *ᵥ v)
    (hb : (Y.ops hz).AtInfinity X)
    (hp : (Y.ops hz).LocalVariation)
    (atTwo : ∃ (Z : OddValues L (Y.ops hz)) (T : Levels (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) X 2),
        OddStalkFibre (Y.ops hz) Q T Z ∧
        OddArithmeticZero (Y.ops hz) Q T ∧
        OddTraceFibre (Y.ops hz) Q T)
    (atSplit : ∃ (C : Graded (Integral.Diagonal.Ground.Line N D.m)
      (symmetry (labels D e) N)) (hC : FermatRank.ScalarChange.complexFibres (Y.ops hz).j C) (b : ℕ),
      let D₀ := FermatRank.family hz C (hC.formula hz (Y.ops hz).j C)
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2 * (D.n+1) < ℓ → D.m ∣ ℓ-1 →
      ∃ (Z : OddValues L (Y.ops hz)) (T : Levels (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) X ℓ),
        OddStalkFibre (Y.ops hz) Q T Z ∧
        OddArithmeticZero (Y.ops hz) Q T ∧
        OddTraceFibre (Y.ops hz) Q T ∧
        OddPeriodFibre (Y.ops hz) Q T R₀ H₀ h₀ P₀ D₀)

theorem OddPeriodPaths.traces (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) :
    Chebotarev L → OddPeriodPaths R₀ H₀ h₀ P₀ Q hr hn d hz e →
    OddTraces R₀ H₀ h₀ P₀ Q hr hn d hz e := by
  rintro E ⟨s,Y,X,hd,hc,hb,hp,⟨Z,T,a,b,c⟩,⟨G,hG,f,k⟩⟩
  have hv : X.Acts (Y.ops hz).circleMatrix := hd.all (Y.ops hz).period hc
  refine .sheaves s Y X hd hc hb hp ⟨Z,T,a,b,c⟩ ⟨G,hG,f,?_⟩
  dsimp only
  intro ℓ hl g i j
  obtain ⟨Z',T',a',b',c',d'⟩ := k ℓ g i j
  have hu : ¬ℓ ∣ D.m := by
    intro he
    have hℓ : ℓ ∣ ℓ-1 := he.trans j
    have := Nat.le_of_dvd (show 0 < ℓ-1 by omega) hℓ
    omega
  have r' := a'.recovers s hv E hu
  exact ⟨Z',T',a',b',c',d'.all (a'.changes s hv E hu) r' hp.turn⟩

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime

def OddFromPeriods (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u})
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      OddPeriodPaths F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) Q hr hn d hz e

theorem OddFromPeriods.traces {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (X : OddFromPeriods T H)
    (E : ∀ (L : Type u) [Field L] [NumberField L], Chebotarev L) : OddFromTraces T H := by
  intro H₀ h₀ m hs i c d₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  exact OddPeriodPaths.traces _ _ _ _ _ _ _ _ _ _ (E L) (X H₀ h₀ m hs i d₀ Q hr hn d D ζ hz e)

end CharacterPair
end BUFM.PositiveBG
end

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime

set_option synthInstance.maxHeartbeats 800000

open BaseChange.Satake.Cuspidal Crystalline
open Published
open Rational.Logarithm.Change.Ground.Radicals
open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent.EveryField.{u})
    (Λ : LocalDictionaries d.theorems.fields.allFields.family.weilSystem) (Z : Published.CuspidalModel.GlobalForms.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Published.CuspidalModel.Whittaker Z.realizations Z.single.models)
    (iC : Published.CuspidalModel.RestrictionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U)) (m₁ : Published.CuspidalModel.HeckeIndependence (Z.model U))
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
    (P : Tilt.Package.{u})
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)
    (hx : Tilt.Envelope.integralSeries P)

variable (hΦ : (∀ (p : ℕ) [Fact p.Prime], Tilt.fractions (P.F.crystal p)) ∧ Tilt.Division.filteredSurjective P)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.CanonicalPeriods (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.tate.envelope.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.LocalAndTransfer (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (hr : LocalWD.Polar.FinitePairs.FunctionalAttachment (Tilt.base P.F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))

variable (A : Potential.CMAtGoodPrimes (Tilt.base P.F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromPeriods (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.tate.envelope.density)) hP.localData.solutions)
    (c' : Published.CuspidalModel.InductionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.LiftingOrdinaryClass (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (e : RealCohomology.IntegralPencil.EvenFromPeriods.{u} (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_odd_periods : Boston.Inertial.{u,u} :=
  torsion_from_even_periods d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,CharacterPair.OddFromPeriods.traces g.2 (fun K _ _ ↦ (E₁.split K).quotients)⟩
    c' a₀ r e M

theorem away_from_odd_periods : Boston.FiniteImage.{u,u} :=
  away_from_even_periods d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,CharacterPair.OddFromPeriods.traces g.2 (fun K _ _ ↦ (E₁.split K).quotients)⟩
    c' a₀ r e M

theorem statements_from_odd_periods : Boston.FullResults.{u} :=
  statements_from_even_periods d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,CharacterPair.OddFromPeriods.traces g.2 (fun K _ _ ↦ (E₁.split K).quotients)⟩
    c' a₀ r e M

theorem witt_from_odd_periods : Deformation.FullWittCorollary.{u} :=
  witt_from_even_periods d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,CharacterPair.OddFromPeriods.traces g.2 (fun K _ _ ↦ (E₁.split K).quotients)⟩
    c' a₀ r e M
end BUFM.PositiveBG

end



end


-- IndependentAttachment
section





/-! # Identifying Galois representations from separate local comparisons -/

noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TensorLabel
namespace LocalGround
open Matrix Module Primes Reduction
open scoped Classical TensorProduct
open BUFM.Periods.Weil.Splitting
universe u v w
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 480000
variable {K E : Type u} [Field K] [NumberField K] [Field E] [CharZero E]
    {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* E}
    (D : CompletionData κ) (τ : AlgebraicClosure K →+* E)
attribute [local instance] completeScalars

open Weights
variable {ι : Type u} [Fintype ι] [LinearOrder ι]
    {r : GK K →* GL ι E} {m : ℤ}
omit [NumberField K] [CharZero E]

variable {s : GK K →* GL ι E} {X : GL ι E}

def onTensor (X : GL ι E) :
    ((ι → E) ⊗[ground κ τ] D.C) ≃ₗ[E] ((ι → E) ⊗[ground κ τ] D.C) :=
  TensorProduct.AlgebraTensorModule.congr
    (GeneralLinearGroup.toLin X).toLinearEquiv (LinearEquiv.refl (ground κ τ) D.C)

theorem onTensor_twist (h : ∀ g, X * r g * X⁻¹ = s g)
    (σ : group κ τ) (x : (ι → E) ⊗[ground κ τ] D.C) :
    onTensor D τ X (twist D τ r m σ x) =
      twist D τ s m σ (onTensor D τ X x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | tmul v z =>
    have eq (b : ι → E) (a : D.C) : onTensor D τ X (b ⊗ₜ[ground κ τ] a) =
        (X.val *ᵥ b) ⊗ₜ[ground κ τ] a := rfl
    rw [twist_pure,eq,eq,twist_pure,mulVec_mulVec,mulVec_mulVec]
    let g := toGlobal τ κ σ
    have e : X.val * (r g).val = (s g).val * X.val :=
      congrArg Units.val (mul_inv_eq_iff_eq_mul.mp (h g))
    rw [e]

theorem fixed_transport (h : ∀ g, X * r g * X⁻¹ = s g) (m : ℤ) :
    (fixedSpace D τ r m).map (onTensor D τ X).toLinearMap = fixedSpace D τ s m := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩ σ
    exact (onTensor_twist D τ h σ x).symm.trans (congrArg _ (hx σ))
  intro y hy
  obtain ⟨x,rfl⟩ := (onTensor D τ X).surjective y
  refine ⟨x,fun σ ↦ (onTensor D τ X).injective ?_,rfl⟩
  exact (onTensor_twist D τ h σ x).trans (hy σ)
end LocalGround
end BUFM.PositiveBG.SinglePlace.Hodge.TensorLabel
end

noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TensorLabel
namespace LocalGround
open Matrix Module Primes Reduction
open scoped Classical TensorProduct
open BUFM.Periods.Weil.Splitting
universe u v w
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 480000
variable {K E : Type u} [Field K] [NumberField K] [Field E] [CharZero E]
    {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* E}
    (D : CompletionData κ) (τ : AlgebraicClosure K →+* E)
attribute [local instance] completeScalars

open Weights
variable {ι : Type u} [Fintype ι] [LinearOrder ι]
    {r : GK K →* GL ι E} {m : ℤ}

variable {s : GK K →* GL ι E} {X : GL ι E}

variable {Ω : Type u} [Field Ω] [CharZero Ω]
    {j : E →+* Ω} {a : (K →ₐ[ℚ] Ω) → ι → ℤ}

omit [CharZero E] in
theorem labelled.transport (h : ∀ g, X * r g * X⁻¹ = s g)
    (hr : labelled κ j r a) : labelled κ j s a := by
  obtain ⟨B,hB⟩ := hr
  refine ⟨B,fun f hf m ↦ ?_⟩
  obtain ⟨d,e⟩ := hB f hf m
  let T := (onTensor B f X).ofSubmodules _ _ (fixed_transport B f h m)
  exact ⟨Module.Finite.of_surjective T.toLinearMap T.surjective,T.finrank_eq.symm.trans e⟩
end LocalGround
end BUFM.PositiveBG.SinglePlace.Hodge.TensorLabel
end

noncomputable section
namespace BUFM.PositiveBG.SinglePlace.OrdinaryGrading
open Matrix Module IsLocalRing Reduction Primes Induction PlaceRing
universe u
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 360000
variable {K ι E : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι] [Field E]
    [CharZero E] {ℓ : ℕ} [Fact ℓ.Prime]
    {R S : GK K →* GL ι E} {X : GL ι E} {P : DirectArtin.Family.{u}} {i : ℤ_[ℓ] →+* E}
open Periods Periods.Weil Crystalline

theorem OnField.transport (h : ∀ g, X * R g * X⁻¹ = S g) (a : OnField P i R) :
    OnField P i S := by
  intro v
  letI := structureMap v
  letI := (coeff i).toAlgebra
  letI := (placeTopology v.v).top
  haveI : FiniteDimensional ℚ_[ℓ] (localField v) := finite v
  obtain ⟨F,U,b,ψ,hb,hψ,hu⟩ := a v
  exact ⟨F.move h,U,b,ψ,hb,hψ,hu⟩
end BUFM.PositiveBG.SinglePlace.OrdinaryGrading
end

noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions CyclicTower
open LocalComparison.Common Form.Normalized
universe u
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 310000

open Coefficient DescentPrime Primes.Marking.Ambient.Projection
open LocalComparison LocalComparison.Operators

open LocalIndices.Roster.CMFactors

open Intrinsic PlaceRing Dwork.Hecke
namespace LocalWD.Polar
variable {W : Spectra.{u}} {P : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity P}
    {P₁ : PlaceRing.DirectArtin.Family.{u}} {U : Operations W P₁.weilSystem} {E : ArtinInputs.{u}}
open SplitComparison Periods.LocalComparison
open SplitComparison.AtPrime
variable {D₀ : FiniteSystems P₁}
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 660000

open WD.SingleLift
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
  {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
  {c : Coefficient.Comparison V.D} {π : (W.systems K (Fintype.card ι)).Rep}
  {t : GK K →* GL ι (Closure V.D)}

open BaseChange.OrdinaryDual.OrdinaryPair

open Crystalline OrdinaryGrading Hodge.TateFixed.Inertial
open Periods Isobaric.WeilFactors
variable {B : RationalTheory.{u}}

variable {Φ : Rational.PeriodRings} {hΦ : Rational.StableLaws Φ}

open PlaceRing.LocalWeil

open Rational.Logarithm.Change.AttachedParameter
set_option maxHeartbeats 13000000
set_option maxHeartbeats 9400000
set_option synthInstance.maxHeartbeats 580000

open WD.SingleLift.OpenMonodromy.LocalFormula

open Rational.Logarithm.Change.AttachedParameter.PeriodModule
open PlaceRing.DirectArtin

open Induction
namespace FinitePairs
variable {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N]
  [Algebra L N] {Q : FieldView L N} {n : ℕ}

open Published Published.CuspidalModel
variable {Y : Published.CuspidalData.{u}} {A : Published.CuspidalModel.Family Y.factors}

open Potential
variable {s : GK K →* GL ι (Closure V.D)} {X : GL ι (Closure V.D)}
    {x : (Y.factors.all K (Fintype.card ι)).Rep}

omit [Fact p.Prime] [CharZero V.D] [NumberField K] in
theorem indexed_transport (h : ∀ g, X * t g * X⁻¹ = s g) :
    ∃ U : GL (Fin (Fintype.card ι)) (Closure V.D),
    ∀ g, U.val * indexed t g = indexed s g * U.val := by
  let f := reindexAlgEquiv (Closure V.D) (Closure V.D) (Fintype.equivFin ι)
  refine ⟨Units.map f.toMonoidHom X,fun g ↦ ?_⟩
  change f X.val * f (t g).val = f (s g).val * f X.val
  rw [← map_mul,← map_mul]
  exact congrArg f (congrArg Units.val (mul_inv_eq_iff_eq_mul.mp (h g)))

omit [CharZero V.D] in
theorem HasFunctionalPolarizations.pull {t s : GK N →* GL ι (Closure V.D)}
    {π : (Y.packets.spectrum.systems N (Fintype.card ι)).Rep}
    (h : ∀ g, X * t g * X⁻¹ = s g) (a : HasFunctionalPolarizations Y A Q π c s) :
    HasFunctionalPolarizations Y A Q π c t := by
  intro hn z hz hp C ψ hψ
  obtain ⟨τ,g,hg,⟨b⟩⟩ := a hn z hz hp C ψ hψ
  obtain ⟨U,hU⟩ := indexed_transport h
  exact ⟨τ,g,hg,b.pull U hU⟩

theorem ordinary_transport
    (h : ∀ g, X * t g * X⁻¹ = s g) (a : OrdinaryComparison W P₁ π c s) :
    OrdinaryComparison W P₁ π c t :=
  fun level ho ↦ a level (ho.transport h)
end FinitePairs
end LocalWD.Polar
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational
open Primes Reduction IsLocalRing Matrix Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u v
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 480000
variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

open IntermediateField
open Periods.LocalComparison Periods.LocalComparison.PeriodEquation
open scoped TensorProduct
open Periods.Weil.Splitting.Spectral.CharacterPeriods

namespace Logarithm
open Polynomial
variable {B : Model p} (D : Logarithm B) {F : Type u} [Field F]

open Filter Topology BUFM.Periods.Weil.RationalDescent
open BUFM.Periods.Weil.RationalDescent.Constants
open scoped Polynomial

open BUFM.Periods.Weil
namespace Change
open OverUnramified

open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
variable {z : Frobenius K} {e₀ : Primes.below z.v = p}
    {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁} {g : LocalWeil.group z}

variable {D} {n : ℕ} {s : decomp z.w →* Matrix (Fin n) (Fin n) F}

open BUFM.Periods.LocalComparison.Descent
set_option maxHeartbeats 6750000

open BUFM.Jacquet RationalDescent RationalDescent.CoordinateComparison
open Periods.Weil.Splitting.Spectral.Unprojected ComparisonMaps
open BUFM.PositiveBG.SinglePlace.Hodge.TateFixed

open ModuleComparison BUFM.Isobaric
open scoped TensorProduct
namespace AttachedParameter
variable [Algebra ℚ_[p] F] {ρ : LocalWeil.group z →* Matrix (Fin n) (Fin n) F}

namespace PeriodModule
variable {s' : decomp z.w →* Matrix (Fin n) (Fin n) F} (L : PeriodModule D z e₀ s)

def rebase (r : decomp z.w →* Matrix (Fin n) (Fin n) L.E)
    (hr : L.E.val.toRingHom.mapMatrix.toMonoidHom.comp r = s')
    (S : GL (Fin n) L.E) (hS : ∀ g, S.val * L.t g = r g * S.val) :
    PeriodModule D z e₀ s' := by
  letI := L.j.toAlgebra
  let f := reindexAlgEquiv L.E L.E (Equiv.ulift.{u}.symm : Fin n ≃ ULift.{u} (Fin n))
  let X := Units.map f.toMonoidHom S
  let T := (GeneralLinearGroup.toLin X).toLinearEquiv.restrictScalars ℚ_[p]
  refine { L with
    t := r
    realizes := hr
    e := ComparisonMaps.change L.e T
    coefficients := ?_
    galois := ?_
    frob := ?_ }
  · intro a x
    rw [change_value,change_operator _ _ (scalarOp ℚ_[p] _ a) _ ?_ _,L.coefficients,change_value]
    intro y
    exact map_smul (GeneralLinearGroup.toLin X).toLinearEquiv a y
  · intro g x
    rw [change_value,change_operator _ _
      (matrixOp ℚ_[p] (BUFM.Isobaric.reorder Equiv.ulift.{u}.symm L.t) g) _ ?_ _,L.galois,change_value]
    intro y
    change f S.val *ᵥ (f (L.t g) *ᵥ y) = f (r g) *ᵥ (f S.val *ᵥ y)
    rw [mulVec_mulVec,mulVec_mulVec,← map_mul,← map_mul,hS]
  · intro x
    rw [change_value,change_operator _ _ LinearMap.id _ ?_ _,L.frob,change_value]
    intro y
    rfl

theorem rebase_traces
    (U : GL (Fin n) F) (h : ∀ g, U.val * s g = s' g * U.val)
    (hu : ∀ i j, U.val i j ∈ L.E) (hv : ∀ i j, U.inv i j ∈ L.E)
    (ht : ∀ g i j, s' g i j ∈ L.E)
    (hτ : L.periodTraces ρ) :
    ∃ M : PeriodModule D z e₀ s', M.E = L.E ∧ M.periodTraces ρ := by
  let f : Matrix (Fin n) (Fin n) L.E →+* Matrix (Fin n) (Fin n) F := L.E.val.toRingHom.mapMatrix
  have hf : Function.Injective f := by
    intro A B hAB
    apply Matrix.ext
    intro i j
    exact Subtype.ext (congrArg (fun C : Matrix (Fin n) (Fin n) F ↦ C i j) hAB)
  let T : Matrix (Fin n) (Fin n) L.E := Matrix.of fun i j ↦ ⟨U.val i j,hu i j⟩
  let T' : Matrix (Fin n) (Fin n) L.E := Matrix.of fun i j ↦ ⟨U.inv i j,hv i j⟩
  have hT : f T = U.val := rfl
  have hT' : f T' = U.inv := rfl
  let S : GL (Fin n) L.E := ⟨T,T',hf (by rw [map_mul,hT,hT',U.val_inv,map_one]),
    hf (by rw [map_mul,hT',hT,U.inv_val,map_one])⟩
  obtain ⟨r,hr⟩ := SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Polar.over_chosen_coefficients s' L.E ht
  have hS (g) : S.val * L.t g = r g * S.val := by
    apply hf
    have h₁ : f (L.t g) = s g := DFunLike.congr_fun L.realizes g
    have h₂ : f (r g) = s' g := DFunLike.congr_fun hr g
    rw [map_mul,map_mul,show f S.val = U.val from hT,h₁,h₂,h]
  exact ⟨L.rebase r hr S hS,rfl,hτ⟩

open IntermediateField
theorem matrix_field [Algebra.IsAlgebraic ℚ_[p] F] (E : IntermediateField ℚ_[p] F)
    [FiniteDimensional ℚ_[p] E] (U : GL (Fin n) F) :
    ∃ M : IntermediateField ℚ_[p] F, FiniteDimensional ℚ_[p] M ∧ E ≤ M ∧
      (∀ i j, U.val i j ∈ M) ∧ (∀ i j, U.inv i j ∈ M) ∧
      ∀ A B : Matrix (Fin n) (Fin n) F, U.val * A = B * U.val →
        (∀ i j, B i j ∈ E) → ∀ i j, A i j ∈ M := by
  classical
  let f := fun x : Bool × Fin n × Fin n ↦
    (if x.1 then U.val else U.inv) x.2.1 x.2.2
  let T := Finset.univ.image f
  let R := IntermediateField.adjoin ℚ_[p] (T : Set F)
  haveI : FiniteDimensional ℚ_[p] R := IntermediateField.finiteDimensional_adjoin
    fun x _ ↦ (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  let M := E ⊔ R
  have h (x) : f x ∈ M := le_sup_right (a:=E)
    (IntermediateField.subset_adjoin ℚ_[p] (T : Set F)
      (show f x ∈ T from Finset.mem_image_of_mem f (Finset.mem_univ x)))
  have hu (i j) : U.val i j ∈ M := h (true,i,j)
  have hv (i j) : U.inv i j ∈ M := h (false,i,j)
  have hc {A B : Matrix (Fin n) (Fin n) F}
      (ha : ∀ i j, A i j ∈ M) (hb : ∀ i j, B i j ∈ M) (i j) : (A * B) i j ∈ M := by
    rw [Matrix.mul_apply]
    exact sum_mem (fun k _ ↦ mul_mem (ha i k) (hb k j))
  refine ⟨M,finiteDimensional_sup _ _,le_sup_left,hu,hv,?_⟩
  intro A B hAB hb
  have e : A = U.inv * (B * U.val) := by rw [← hAB,← mul_assoc,U.inv_val,one_mul]
  rw [e]
  exact hc hv (hc (fun i j ↦ (show E ≤ M from le_sup_left) (hb i j)) hu)

end PeriodModule
end AttachedParameter
end Change
end Logarithm
end BUFM.PositiveBG.Crystalline.Rational
end

noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
open Matrix Module IsLocalRing Reduction Primes Completions CyclicTower
open LocalComparison.Common Form.Normalized
universe u
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 310000

open Coefficient DescentPrime Primes.Marking.Ambient.Projection
open LocalComparison LocalComparison.Operators

open LocalIndices.Roster.CMFactors

open Intrinsic PlaceRing Dwork.Hecke
namespace LocalWD.Polar
variable {W : Spectra.{u}} {P : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity P}
    {P₁ : PlaceRing.DirectArtin.Family.{u}} {U : Operations W P₁.weilSystem} {E : ArtinInputs.{u}}
open SplitComparison Periods.LocalComparison
open SplitComparison.AtPrime
variable {D₀ : FiniteSystems P₁}
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 660000

open WD.SingleLift
variable {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
  {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
  {c : Coefficient.Comparison V.D} {π : (W.systems K (Fintype.card ι)).Rep}
  {t : GK K →* GL ι (Closure V.D)}

open BaseChange.OrdinaryDual.OrdinaryPair

open Crystalline OrdinaryGrading Hodge.TateFixed.Inertial
open Periods Isobaric.WeilFactors
variable {B : RationalTheory.{u}}

variable {Φ : Rational.PeriodRings} {hΦ : Rational.StableLaws Φ}

open PlaceRing.LocalWeil

open Rational.Logarithm.Change.AttachedParameter
set_option maxHeartbeats 13000000
set_option maxHeartbeats 9400000
set_option synthInstance.maxHeartbeats 580000

open WD.SingleLift.OpenMonodromy.LocalFormula

open Rational.Logarithm.Change.AttachedParameter.PeriodModule
open PlaceRing.DirectArtin

open Induction
namespace FinitePairs
variable {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N]
  [Algebra L N] {Q : FieldView L N} {n : ℕ}

open Published Published.CuspidalModel
variable {Y : Published.CuspidalData.{u}} {A : Published.CuspidalModel.Family Y.factors}

open Potential
variable {s : GK K →* GL ι (Closure V.D)} {X : GL ι (Closure V.D)}
    {x : (Y.factors.all K (Fintype.card ι)).Rep}

omit [Fact p.Prime] [NumberField K] [CharZero V.D] in
theorem inverse_change (h : ∀ g, X * t g * X⁻¹ = s g) :
    ∀ g, X⁻¹ * s g * (X⁻¹)⁻¹ = t g := by
  intro g
  rw [← h g,inv_inv,← mul_assoc,← mul_assoc,inv_mul_cancel,one_mul,
    mul_assoc,inv_mul_cancel,mul_one]

theorem periods_transport
    (h : ∀ g, X * t g * X⁻¹ = s g) (a : ReferencePeriods Φ R W π c s) :
    ReferencePeriods Φ R W π c t := by
  letI := fieldStructure V
  haveI := coefficient_closed V
  haveI := IsAlgClosure.isAlgebraic (R:=ℚ_[p]) (K:=Closure V.D)
  obtain ⟨U,hU⟩ := indexed_transport (inverse_change h)
  intro v e₀ E hE hEt
  obtain ⟨M,hM,hEM,hu,hv,hm⟩ := matrix_field E U
  obtain ⟨b,hb,L,hML,hτ⟩ := a v e₀ M hM (fun g ↦ hm _ _ (hU g.val) (hEt g))
  let y := replaceLift (reference v) hb
  obtain ⟨L',e,hτ'⟩ := L.rebase_traces (s':=(indexed t).comp (decomp y.w).subtype)
    U (fun g ↦ hU g.val) (fun i j ↦ hML (hu i j)) (fun i j ↦ hML (hv i j))
    (fun g i j ↦ hML (hEM (hEt g i j))) hτ
  exact ⟨b,hb,L',e.symm ▸ hEM.trans hML,hτ'⟩

/-- A second realization need only have the right first eigenvalue almost everywhere. -/
def Observed (Y : Published.CuspidalData.{u}) (A : Published.CuspidalModel.Family Y.factors)
    (c : Coefficient.Comparison V.D)
    (x : (Y.factors.all K (Fintype.card ι)).Rep)
    (H : (GK K →* GL ι (Closure V.D)) → Prop) : Prop :=
  ∃ s : GK K →* GL ι (Closure V.D), SingleBlock.Semisimple s.range ∧
    (letI := Valued.mk' c.A.valuation
     Continuous fun g ↦ (s g).val) ∧ FirstAt Y A c x s ∧ H s

omit [Fact p.Prime] in
theorem Observed.agree
    (l : LocalClassification Y) (C : Chebotarev K)
    (ht : AttachedAt Y.packets.spectrum c x t)
    {H : (GK K →* GL ι (Closure V.D)) → Prop}
    (o : Observed Y A c x H) :
    ∃ (s : GK K →* GL ι (Closure V.D)) (X : GL ι (Closure V.D)),
      (∀ g, X * t g * X⁻¹ = s g) ∧ H s := by
  obtain ⟨s,hs,hc,he,hH⟩ := o
  obtain ⟨X,h⟩ := FirstAt.unique l C ht hs hc he
  exact ⟨s,X,h,hH⟩

/-- Separate consequences of the automorphic attachment theorems.
Each test may be satisfied by its own semisimple model. -/

structure IndependentAttachment (Φ : Rational.PeriodRings) (Y : Published.CuspidalData.{u})
    (A : Published.CuspidalModel.Family Y.factors)
    : Prop where
  real : ∀ {N ι : Type u} [Field N] [NumberField N] [Fintype ι] [LinearOrder ι]
    (π : (Y.packets.spectrum.systems N (Fintype.card ι)).Rep),
    RealBase N → (A.cusps.π π).byDual (A.cusps.π π) →
    ∀ a : Highest.Weight N (Fintype.card ι), Highest.OfWeight (Y.packets.spectrum.systems N _).classes π a →
    ∀ {p : ℕ} [Fact p.Prime] (V : Curves.Valuation.{u} p) [CharZero V.D]
      (c : Coefficient.Comparison V.D),
      let κ := (Coefficient.canonical p V.D).exists.choose
      (∃ t : GK N →* GL ι (Closure V.D),
        (WithSeparateMaps fun Q' ↦ AtReference Q'.family.weilSystem Y.packets.spectrum π c t)) ∧
      Observed Y A c π (fun t ↦ Hodge.TensorLabel.LocalGround.labelled (Seed.fieldInc κ) (c.j.symm.trans std.symm).toRingHom t
          (Highest.numbers a)) ∧
        (a = 0 → Observed Y A c π fun t ↦ WithSeparateMaps fun Q' ↦ OrdinaryComparison Y.packets.spectrum Q'.family π c t)
  cm : ∀ {L N ι : Type u} [Field L] [NumberField L] [Field N] [NumberField N]
    [Algebra L N] [Fintype ι] [LinearOrder ι] (Q : FieldView L N)
    (π : (Y.packets.spectrum.systems N (Fintype.card ι)).Rep) (a : Highest.Weight N (Fintype.card ι)),
    ∀ _ : CM Q, CMFunctions A π →
       Highest.OfWeight (Y.packets.spectrum.systems N _).classes π a →
    ∀ {p : ℕ} [Fact p.Prime] (V : Curves.Valuation.{u} p) [CharZero V.D]
      (c : Coefficient.Comparison V.D),
      let κ := (Coefficient.canonical p V.D).exists.choose
      (∃ t : GK N →* GL ι (Closure V.D),
        (WithSeparateMaps fun Q' ↦ AtReference Q'.family.weilSystem Y.packets.spectrum π c t)) ∧
      Observed Y A c π (fun t ↦ Hodge.TensorLabel.LocalGround.labelled (Seed.fieldInc κ) (c.j.symm.trans std.symm).toRingHom t (Highest.numbers a)) ∧
        Observed Y A c π (fun t ↦ WithSeparateMaps fun Q' ↦ ReferencePeriods Φ Q'.family.weilSystem Y.packets.spectrum π c t) ∧
        Observed Y A c π (HasFunctionalPolarizations Y A Q π c)

theorem IndependentAttachment.assemble (D : IndependentAttachment Φ Y A)
    (l : LocalClassification Y) (A₀ : ArtinInputs.{u})
    (C : ∀ (K : Type u) [Field K] [NumberField K], Chebotarev K) :
    FunctionalAttachment Φ Y A := by
  constructor
  · intro N ι _ _ _ _ π hn hd a ha p _ V _ c
    obtain ⟨⟨t,ht⟩,h₁,h₂⟩ := D.real π hn hd a ha V c
    have he := reference_attached A₀ ht
    obtain ⟨s,X,hX,hS⟩ := h₁.agree l (C N) he
    refine ⟨t,ht,Hodge.TensorLabel.LocalGround.labelled.transport (inverse_change hX) hS,?_⟩
    intro h
    obtain ⟨u,W,hW,Q',hQ',hU⟩ := (h₂ h).agree l (C N) he
    exact ⟨Q',hQ',ordinary_transport hW hU⟩
  · intro L N ι _ _ _ _ _ _ _ Q π a hq hc ha p _ V _ c
    obtain ⟨⟨t,ht⟩,h₁,h₂,h₃⟩ := D.cm Q π a hq hc ha V c
    have he := reference_attached A₀ ht
    obtain ⟨s,X,hX,hS⟩ := h₁.agree l (C N) he
    obtain ⟨u,W,hW,Q',hQ',hU⟩ := h₂.agree l (C N) he
    obtain ⟨v,T,hT,hV⟩ := h₃.agree l (C N) he
    exact ⟨t,ht,Hodge.TensorLabel.LocalGround.labelled.transport (inverse_change hX) hS,
      ⟨Q',hQ',periods_transport hW hU⟩,HasFunctionalPolarizations.pull hT hV⟩

end FinitePairs
end LocalWD.Polar
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal
end

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime

set_option synthInstance.maxHeartbeats 800000

open BaseChange.Satake.Cuspidal Crystalline
open Published
open Rational.Logarithm.Change.Ground.Radicals
open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent.EveryField.{u})
    (Λ : LocalDictionaries d.theorems.fields.allFields.family.weilSystem) (Z : Published.CuspidalModel.GlobalForms.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Published.CuspidalModel.Whittaker Z.realizations Z.single.models)
    (iC : Published.CuspidalModel.RestrictionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U)) (m₁ : Published.CuspidalModel.HeckeIndependence (Z.model U))
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
    (P : Tilt.Package.{u})
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)
    (hx : Tilt.Envelope.integralSeries P)

variable (hΦ : (∀ (p : ℕ) [Fact p.Prime], Tilt.fractions (P.F.crystal p)) ∧ Tilt.Division.filteredSurjective P)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.CanonicalPeriods (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.tate.envelope.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.LocalAndTransfer (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (hr : LocalWD.Polar.FinitePairs.IndependentAttachment (Tilt.base P.F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))

variable (A : Potential.CMAtGoodPrimes (Tilt.base P.F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromPeriods (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.tate.envelope.density)) hP.localData.solutions)
    (c' : Published.CuspidalModel.InductionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.LiftingOrdinaryClass (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (e : RealCohomology.IntegralPencil.EvenFromPeriods.{u} (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_independent_attachment : Boston.Inertial.{u,u} :=
  let E := E₁.artinFromExtensions d.theorems
    (fun K _ _ ↦ (B K).normGroups d.theorems.fields.test)
  torsion_from_odd_periods d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL
    (hr.assemble hL.1 E (fun K _ _ ↦ (E₁.split K).quotients))
    A S T₀ g c' a₀ r e M

theorem away_from_independent_attachment : Boston.FiniteImage.{u,u} :=
  let E := E₁.artinFromExtensions d.theorems
    (fun K _ _ ↦ (B K).normGroups d.theorems.fields.test)
  away_from_odd_periods d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL
    (hr.assemble hL.1 E (fun K _ _ ↦ (E₁.split K).quotients))
    A S T₀ g c' a₀ r e M

theorem statements_from_independent_attachment : Boston.FullResults.{u} :=
  let E := E₁.artinFromExtensions d.theorems
    (fun K _ _ ↦ (B K).normGroups d.theorems.fields.test)
  statements_from_odd_periods d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL
    (hr.assemble hL.1 E (fun K _ _ ↦ (E₁.split K).quotients))
    A S T₀ g c' a₀ r e M

theorem witt_from_independent_attachment : Deformation.FullWittCorollary.{u} :=
  let E := E₁.artinFromExtensions d.theorems
    (fun K _ _ ↦ (B K).normGroups d.theorems.fields.test)
  witt_from_odd_periods d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL
    (hr.assemble hL.1 E (fun K _ _ ↦ (E₁.split K).quotients))
    A S T₀ g c' a₀ r e M
end BUFM.PositiveBG

end



end


-- BasedLoopImages
section





/-! # Simultaneous transport of a basis along one loop -/

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians.Analytic
open scoped Classical
open Topology Set
universe u v w
set_option maxHeartbeats 4100000
set_option synthInstance.maxHeartbeats 390000
variable {Y : Type u} [TopologicalSpace Y] {S A B : Set ℂ} {p : Y → S}
variable {I : Type v} {X : Type w}
namespace Cuts

universe w'
variable {J : Type w'} [Finite J]
    {D : Cuts S I} {hp : IsCoveringMap p} {b : X ≃ Fibre p 0}
    {q : ℂ × (J → Y)} {a d : J → X}

def charts (s : J → Sheet p A) : Set (ℂ × (J → Y)) :=
  {q | q.1 ∈ A ∧ ∀ j, q.2 j ∈ Set.range (s j).f}

theorem charts_open (hc : IsCoveringMap p) (ho : IsOpen S)
    (ha : Patch S A) (s : J → Sheet p A) : IsOpen (charts s) := by
  apply (ha.opened.preimage continuous_fst).inter
  change IsOpen {q : ℂ × (J → Y) | ∀ j, q.2 j ∈ Set.range (s j).f}
  rw [show {q : ℂ × (J → Y) | ∀ j, q.2 j ∈ Set.range (s j).f} =
    ⋂ j, {q | q.2 j ∈ Set.range (s j).f} by ext q; simp]
  exact isOpen_iInter_of_finite fun j ↦ ((s j).open_range hc ho ha.opened).preimage
    ((continuous_apply j).comp continuous_snd)

def throughAll (D : Cuts S I) (hp : IsCoveringMap p) (b : X ≃ Fibre p 0)
    (a : J → X) : Set (ℂ × (J → Y)) :=
  charts (fun j ↦ D.mark hp b (a j)) ∪
    ⋃ i, charts (fun j ↦ D.lowerBridge hp i (D.mark hp b (a j)))

theorem throughAll_open (D : Cuts S I) (hp : IsCoveringMap p)
    (b : X ≃ Fibre p 0) (a : J → X) : IsOpen (D.throughAll hp b a) :=
  (charts_open hp D.opened D.main _).union
    (isOpen_iUnion fun i ↦ charts_open hp D.opened (D.side i) _)

omit [Finite J] in
theorem throughAll_cover (D : Cuts S I) (hp : IsCoveringMap p) (b : X ≃ Fibre p 0)
    (h : q.1 ∈ S) (e : ∀ j, (p (q.2 j)).val = q.1) :
    ∃ a, q ∈ D.throughAll hp b a := by
  have eq {A : Set ℂ} (hA : Patch S A) (ha : q.1 ∈ A)
      (η : X ≃ Sheet p A) : ∃ a : J → X, q ∈ charts (fun j ↦ η (a j)) := by
    have hx (j : J) : ∃ x, q.2 j ∈ Set.range (η x).f := by
      obtain ⟨s,hs⟩ := hA.through hp (x:=q.2 j) (by rw [e]; exact ha)
      refine ⟨η.symm s,?_⟩
      rw [η.apply_symm_apply]
      exact ⟨_,hs⟩
    choose a ha' using hx
    exact ⟨a,ha,ha'⟩
  rcases D.cover q.1 h with hc|⟨i,hi⟩
  · obtain ⟨a,ha⟩ := eq D.main hc (D.mark hp b)
    exact ⟨a,Or.inl ha⟩
  obtain ⟨a,ha⟩ := eq (D.side i) hi ((D.mark hp b).trans (D.lowerBridge hp i))
  exact ⟨a,Or.inr (Set.mem_iUnion.mpr ⟨i,ha⟩)⟩

def Step (D : Cuts S I) (hp : IsCoveringMap p) (b : X ≃ Fibre p 0)
    (a d : J → X) : Prop :=
  ∃ i, ∀ j, D.meridian hp b i (a j) = d j

omit [Finite J] in
theorem throughAll_mixed (e : ∀ j, (p (q.2 j)).val = q.1) {i : I}
    (ha : q ∈ charts (fun j ↦ D.lowerBridge hp i (D.mark hp b (a j))))
    (hd : q ∈ charts (fun j ↦ D.mark hp b (d j))) :
    Relation.EqvGen (D.Step hp b) a d := by
  let s (j) := D.lowerBridge hp i (D.mark hp b (a j))
  have hl (j) : Meet (D.mark hp b (a j)) (s j) (D.lower i) :=
    (crossing_iff hp D.main (D.side i) (D.below i) (D.lower_subset i) _ _).mp rfl
  have he {U : Set ℂ} (hu : q.1 ∈ U) (j : J) : Meet (D.mark hp b (d j)) (s j) U := by
    obtain ⟨x,hx⟩ := hd.2 j
    obtain ⟨y,hy⟩ := ha.2 j
    have eq : x.val = q.1 := by rw [← (D.mark hp b (d j)).over x,hx,e]
    exact ⟨x,y,eq.symm ▸ hu,hx.trans hy.symm⟩
  have h : q.1 ∈ D.central ∩ D.outer i := ⟨hd.1,ha.1⟩
  rw [D.split] at h
  rcases h with lo|hi
  · have had : a = d := funext fun j ↦ lower_unique hp (hl j) (he lo j)
    subst d
    exact .refl _
  exact .rel _ _ ⟨i,fun j ↦ (D.meridian_iff hp b i _ _).mpr ⟨s j,hl j,he hi j⟩⟩

omit [Finite J] in
theorem throughAll_overlap (e : ∀ j, (p (q.2 j)).val = q.1)
    (ha : q ∈ D.throughAll hp b a) (hd : q ∈ D.throughAll hp b d) :
    Relation.EqvGen (D.Step hp b) a d := by
  have same {A : Set ℂ} (hA : Patch S A) (η : X ≃ Sheet p A)
      (hx : q ∈ charts (fun j ↦ η (a j))) (hy : q ∈ charts (fun j ↦ η (d j))) :
      Relation.EqvGen (D.Step hp b) a d := by
    have had : a = d := by
      ext j
      obtain ⟨x,he⟩ := hx.2 j
      obtain ⟨y,hf⟩ := hy.2 j
      exact η.injective (Sheet.unique hp hA _ _ (he.trans hf.symm))
    subst d
    exact .refl _
  rcases ha with ha|ha
  · rcases hd with hd|hd
    · exact same D.main (D.mark hp b) ha hd
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hd
    exact .symm _ _ (throughAll_mixed e hi ha)
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp ha
  rcases hd with hd|hd
  · exact throughAll_mixed e hi hd
  obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hd
  have hik := D.unique i k q.1 hi.1 hk.1
  subst k
  exact same (D.side i) ((D.mark hp b).trans (D.lowerBridge hp i)) hi hk

theorem throughAll_join (D : Cuts S I) (hp : IsCoveringMap p) (b : X ≃ Fibre p 0)
    {C : Set (ℂ × (J → Y))} (hc : IsPreconnected C)
    (hs : ∀ q ∈ C, q.1 ∈ S ∧ ∀ j, (p (q.2 j)).val = q.1)
    (ha : (0,fun j ↦ (b (a j)).val) ∈ C)
    (hd : (0,fun j ↦ (b (d j)).val) ∈ C) :
    Relation.EqvGen (D.Step hp b) a d := by
  let O (T : (J → X) → Prop) := {q | ∃ z, T z ∧ q ∈ D.throughAll hp b z}
  have ho (T) : IsOpen (O T) := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro q ⟨z,hz,he⟩
    exact ⟨_,fun _ ht ↦ ⟨z,hz,ht⟩,D.throughAll_open hp b z,he⟩
  let T := Relation.EqvGen (D.Step hp b) a
  let F := fun z ↦ ¬ T z
  have h : C ⊆ O T ∪ O F := by
    intro q hq
    obtain ⟨z,hz⟩ := D.throughAll_cover hp b (hs q hq).1 (hs q hq).2
    by_cases ht : T z
    · exact Or.inl ⟨z,ht,hz⟩
    · exact Or.inr ⟨z,ht,hz⟩
  have h₀ (z : J → X) : (0,fun j ↦ (b (z j)).val) ∈ D.throughAll hp b z :=
    Or.inl ⟨D.base,fun j ↦ ⟨_,D.at_origin hp b (z j)⟩⟩
  by_contra hn
  obtain ⟨q,hq,⟨x,hx,h₁⟩,⟨y,hy,h₂⟩⟩ := hc (O T) (O F) (ho T) (ho F) h
    ⟨_,ha,a,.refl _,h₀ a⟩ ⟨_,hd,d,hn,h₀ d⟩
  exact hy (.trans _ _ _ hx (throughAll_overlap (hs q hq).2 h₁ h₂))

theorem along (D : Cuts S I) (hp : IsCoveringMap p) (b : X ≃ Fibre p 0)
    (γ : C(unitInterval,S)) (h₀ : (γ 0).val = 0) (h₁ : (γ 1).val = 0)
    (h : ∀ j, ∃ F : C(unitInterval,Y), (∀ t, p (F t) = γ t) ∧
       F 0 = (b (a j)).val ∧ F 1 = (b (d j)).val) :
    Relation.EqvGen (D.Step hp b) a d := by
  choose F hf hfa hfd using h
  let f := fun t ↦ ((γ t).val,fun j ↦ F j t)
  have hc : Continuous f :=
    (continuous_subtype_val.comp γ.continuous).prodMk (continuous_pi fun j ↦ (F j).continuous)
  apply D.throughAll_join hp b (isPreconnected_range hc)
  · rintro _ ⟨t,rfl⟩
    exact ⟨(γ t).prop,fun j ↦ congrArg Subtype.val (hf j t)⟩
  · exact ⟨0,Prod.ext h₀ (funext hfa)⟩
  · exact ⟨1,Prod.ext h₁ (funext hfd)⟩

end Cuts
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians.Analytic
end

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
open scoped TensorProduct Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open IntegralLine Filter Topology Analytic
universe u v w
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 390000
namespace ComplexPoints
namespace Compass
open Analytic.Radial Analytic.Rotation
variable {m : ℕ} [NeZero m] {k : ZMod m}
open Matrix
variable {W : Type u} [Fintype W] [DecidableEq W]

namespace Integral
variable {V : Integral m W} {A : Matrix W W ℤ} {Γ : Type u} [Group Γ]

/-- Integral action obtained by lifting one based loop to the cohomology covering. -/
def circuit (V : Integral m W) (A : Matrix W W ℤ) : Prop :=
  ∃ γ : C(unitInterval,Plane.{u} m), (γ 0).val = 0 ∧ (γ 1).val = 0 ∧
    ∀ x, ∃ F : C(unitInterval,V.Y), (∀ t, V.p (F t) = γ t) ∧
       F 0 = (V.base x).val ∧ F 1 = (V.base (A *ᵥ x)).val

theorem word_on_columns (r : Γ →* Matrix W W ℤ)
    (h : ∀ i, ∃ g, ∀ x, V.turn i x = r g *ᵥ x)
    {a d : W → (W → ℤ)}
    (e : Relation.EqvGen ((separated m).cuts.Step V.cover V.base) a d) :
    ∃ g, ∀ j, r g *ᵥ a j = d j := by
  induction e with
  | rel a d e =>
    obtain ⟨i,hi⟩ := e
    obtain ⟨g,hg⟩ := h i.down
    exact ⟨g,fun j ↦ (hg (a j)).symm.trans (hi j)⟩
  | refl a => exact ⟨1,fun j ↦ by rw [map_one,one_mulVec]⟩
  | symm a d _ ih =>
    obtain ⟨g,hg⟩ := ih
    exact ⟨g⁻¹,fun j ↦ by rw [← hg j,mulVec_mulVec,← map_mul,inv_mul_cancel,map_one,one_mulVec]⟩
  | trans a d f _ _ ih₁ ih₂ =>
    obtain ⟨g,hg⟩ := ih₁
    obtain ⟨k,hk⟩ := ih₂
    exact ⟨k*g,fun j ↦ by rw [map_mul,← mulVec_mulVec,hg,hk]⟩

theorem circuit.generated (ha : V.circuit A) (r : Γ →* Matrix W W ℤ)
    (h : ∀ i, ∃ g, ∀ x, V.turn i x = r g *ᵥ x) : ∃ g, r g = A := by
  obtain ⟨γ,h₀,h₁,hγ⟩ := ha
  let a : W → (W → ℤ) := fun i ↦ Pi.single i 1
  have e := (separated m).cuts.along V.cover V.base (a:=a) (d:=fun i ↦ A *ᵥ a i)
    γ h₀ h₁ (fun i ↦ hγ (a i))
  obtain ⟨g,hg⟩ := word_on_columns r h e
  exact ⟨g,Matrix.ext_of_mulVec_single hg⟩

end Integral
end Compass
end ComplexPoints
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
end

noncomputable section
namespace BUFM.PositiveBG.RealCohomology
open Matrix Module IsLocalRing Reduction Primes SinglePlace Dwork.DualPair.Integral
open Dwork.DualPair.Integral.Diagonal Dwork.Correction Coefficient Middle Mirror
open AtCoefficient Control.Adeles.Pieces Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 470000
variable {K ι Γ : Type u} [Field K] [Fintype ι] [LinearOrder ι]
    [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K}
    {p m : ℕ} [Fact p.Prime] [NeZero m] {V : Curves.Valuation.{u} p}
namespace IntegralPencil
open Completions Specialization SingleBlock OrderedFlag CutAt Reduction.Avoidance
    Dwork.Binary AuxiliaryPrime Isometries GoodPencil RelativeFrobenius
open Crystalline PlaceRing OrdinaryGrading
variable {C : Betti m K} {ω : AlgebraicClosure K}
    {G : Loops C π}
open CharacterPair

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}

open Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

open CharacterPair.CyclicCover

open BUFM.PositiveBG.Based
variable {U : Circles C π} {Z : LinePaths π m}

open LinePaths.GeometricLine.Base.GeometricPoint

open PlaceRing.DirectArtin

open Descent.ProjectiveBetti

namespace Circles
open RealOrder RealOrder.ReductionMap RealOrder.ReductionMap.Residual
open Based Nodal
variable [CharZero K]

open Meridians.ComplexPoints

namespace Reduction
variable {R : Type u} [CommRing R] {W : Type u} [Fintype W] [DecidableEq W]
    (P : Matrix W W R) (J : Ideal R) (hp : P * P = P)
    (f : Fibre P J ≃ₗ[R] Fibre P J)

def onResidue (hp : P * P = P) (f : Fibre P J ≃ₗ[R] Fibre P J) :
    Image (bar P J) ≃ₗ[R ⧸ J] Image (bar P J) := by
  let b := comparison P J hp
  let u := (b.symm.trans f).trans b
  exact
    { u.toEquiv with
      map_add' := map_add u
      map_smul' := by
        intro a x
        obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective a
        exact map_smul u r x }

theorem onResidue_apply (x : Fibre P J) :
    onResidue P J hp f (comparison P J hp x) = comparison P J hp (f x) := by
  change comparison P J hp (f ((comparison P J hp).symm _)) = _
  rw [LinearEquiv.symm_apply_apply]

variable {P J f} {Q : GL W ℤ}

theorem residue_pairing (hf : symplecticMod P J Q f) (x y : Image (bar P J)) :
    (onResidue P J hp f x).val ⬝ᵥ (formAt (R ⧸ J) Q).val *ᵥ (onResidue P J hp f y).val =
      x.val ⬝ᵥ (formAt (R ⧸ J) Q).val *ᵥ y.val := by
  obtain ⟨a,rfl⟩ := (comparison P J hp).surjective x
  obtain ⟨b,rfl⟩ := (comparison P J hp).surjective y
  rw [onResidue_apply,onResidue_apply]
  induction a using Submodule.Quotient.induction_on with
  | _ a =>
    induction b using Submodule.Quotient.induction_on with
    | _ b =>
      obtain ⟨x,hx⟩ := Submodule.Quotient.mk_surjective _ (f (Submodule.Quotient.mk a))
      obtain ⟨y,hy⟩ := Submodule.Quotient.mk_surjective _ (f (Submodule.Quotient.mk b))
      rw [← hx,← hy,compare_mk,compare_mk,compare_mk,compare_mk,← pairing,← pairing]
      exact hf _ _ _ _ hx.symm hy.symm

end Reduction
end Circles
end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

noncomputable section
namespace BUFM.PositiveBG.RealCohomology
open Matrix Module IsLocalRing Reduction Primes SinglePlace Dwork.DualPair.Integral
open Dwork.DualPair.Integral.Diagonal Dwork.Correction Coefficient Middle Mirror
open AtCoefficient Control.Adeles.Pieces Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 470000
variable {K ι Γ : Type u} [Field K] [Fintype ι] [LinearOrder ι]
    [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K}
    {p m : ℕ} [Fact p.Prime] [NeZero m] {V : Curves.Valuation.{u} p}
namespace IntegralPencil
open Completions Specialization SingleBlock OrderedFlag CutAt Reduction.Avoidance
    Dwork.Binary AuxiliaryPrime Isometries GoodPencil RelativeFrobenius
open Crystalline PlaceRing OrdinaryGrading
variable {C : Betti m K} {ω : AlgebraicClosure K}
    {G : Loops C π}
open CharacterPair

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}

open Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

open CharacterPair.CyclicCover

open BUFM.PositiveBG.Based
variable {U : Circles C π} {Z : LinePaths π m}

open LinePaths.GeometricLine.Base.GeometricPoint

open PlaceRing.DirectArtin

open Descent.ProjectiveBetti

namespace Circles
open RealOrder RealOrder.ReductionMap RealOrder.ReductionMap.Residual
open Based Nodal
variable [CharZero K]

open Meridians.ComplexPoints

namespace Reduction
variable {R : Type u} [CommRing R] {W : Type u} [Fintype W] [DecidableEq W]
    (P : Matrix W W R) (J : Ideal R) (hp : P * P = P)
    (f : Fibre P J ≃ₗ[R] Fibre P J)

def realizesAll (T : Compass.Integral m W) (Q : GL W ℤ)
    (Z : Matrix W W R) : Prop :=
  ∀ f : Image Z ≃ₗ[R] Image Z,
    (∀ x y : Image Z, (f x).val ⬝ᵥ (formAt R Q).val *ᵥ (f y).val =
        x.val ⬝ᵥ (formAt R Q).val *ᵥ y.val) →
    ∃ A, T.circuit A ∧ ∀ x : Image Z,
      (Int.castRingHom R).mapMatrix A *ᵥ x.val = (f x).val

variable {P J f} {Q : GL W ℤ}
include hp in
theorem realizesAll.onto {T : Compass.Integral m W}
    {Δ : Type u} [Group Δ] (r : Δ →* Matrix W W ℤ)
    (ht : ∀ i, ∃ g, ∀ x, T.turn i x = r g *ᵥ x)
    (s : ∀ g, Commute (bettiAt R r g) P)
    (ha : realizesAll T Q (bar P J)) :
    LatticeAction.onto J Q s := by
  intro f hf
  obtain ⟨A,hA,hfA⟩ := ha (onResidue P J hp f) (residue_pairing hp hf)
  obtain ⟨g,rfl⟩ := hA.generated r ht
  refine ⟨g,LinearEquiv.ext fun x ↦ (comparison P J hp).injective ?_⟩
  induction x using Submodule.Quotient.induction_on with
  | _ y =>
    rw [LatticeAction.act_mk,← onResidue_apply P J hp f,compare_mk,compare_mk]
    apply Subtype.ext
    exact (ReductionMap.action P J r g y (LatticeAction.restrict s g y) rfl).trans (hfA _)

end Reduction
end Circles
end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

noncomputable section
namespace BUFM.PositiveBG.RealCohomology
open Matrix Module IsLocalRing Reduction Primes SinglePlace Dwork.DualPair.Integral
open Dwork.DualPair.Integral.Diagonal Dwork.Correction Coefficient Middle Mirror
open AtCoefficient Control.Adeles.Pieces Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 470000
variable {K ι Γ : Type u} [Field K] [Fintype ι] [LinearOrder ι]
    [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K}
    {p m : ℕ} [Fact p.Prime] [NeZero m] {V : Curves.Valuation.{u} p}
namespace IntegralPencil
open Completions Specialization SingleBlock OrderedFlag CutAt Reduction.Avoidance
    Dwork.Binary AuxiliaryPrime Isometries GoodPencil RelativeFrobenius
open Crystalline PlaceRing OrdinaryGrading
variable {C : Betti m K} {ω : AlgebraicClosure K}
    {G : Loops C π}
open CharacterPair

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}

open Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

open CharacterPair.CyclicCover

open BUFM.PositiveBG.Based
variable {U : Circles C π} {Z : LinePaths π m}

open LinePaths.GeometricLine.Base.GeometricPoint

open PlaceRing.DirectArtin

open Descent.ProjectiveBetti

namespace Circles
open RealOrder RealOrder.ReductionMap RealOrder.ReductionMap.Residual
open Based Nodal
variable [CharZero K]

open Meridians.ComplexPoints

/-- Surjectivity of monodromy of the projected local system at individual
residue primes, expressed by based loops on the punctured complex line. -/
def fromLoops (hω : IsPrimitiveRoot ω m) (X : RealLabels.RankedFermat C)
    (n : ℕ) (T : Compass.Integral m C.W) : Prop :=
  ∀ J : Ideal (real m ω X.j), J.IsMaximal → J ≠ ⊥ → Finite ((real m ω X.j) ⧸ J) →
    ∀ l, Nat.Prime l → 2 < l → ¬ l ∣ m → CharP ((real m ω X.j) ⧸ J) l →
      Reduction.realizesAll T C.Q (bar (projection hω X n) J)

omit [TopologicalSpace Γ] in
theorem fromLoops.images {hω : IsPrimitiveRoot ω m} {X : RealLabels.RankedFermat C}
    {n : ℕ} {T : Compass.Integral m C.W} (h : fromLoops hω X n T)
    (hd : n + 2 < m) (hv : T.Acts (fun i ↦ (U.betti i).val)) :
    full_prime_images hω X n U := by
  intro s J hm hn hf l hl h₂ h₃ hc
  refine (h J hm hn hf l hl h₂ h₃ hc).onto (projective_idem hω X n hd) U.loops.r ?_ s
  intro i
  refine ⟨word m i,fun x ↦ ?_⟩
  rw [U.betti_at]
  exact hv i x

end Circles
end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

noncomputable section
namespace BUFM.PositiveBG.RealCohomology
open Matrix Module IsLocalRing Reduction Primes SinglePlace Dwork.DualPair.Integral
open Dwork.DualPair.Integral.Diagonal Dwork.Correction Coefficient Middle Mirror
open AtCoefficient Control.Adeles.Pieces Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 470000
variable {K ι Γ : Type u} [Field K] [Fintype ι] [LinearOrder ι]
    [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K}
    {p m : ℕ} [Fact p.Prime] [NeZero m] {V : Curves.Valuation.{u} p}
namespace IntegralPencil
open Completions Specialization SingleBlock OrderedFlag CutAt Reduction.Avoidance
    Dwork.Binary AuxiliaryPrime Isometries GoodPencil RelativeFrobenius
open Crystalline PlaceRing OrdinaryGrading
variable {C : Betti m K} {ω : AlgebraicClosure K}
    {G : Loops C π}
open CharacterPair

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}

open Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

open CharacterPair.CyclicCover

open BUFM.PositiveBG.Based
variable {U : Circles C π} {Z : LinePaths π m}

open LinePaths.GeometricLine.Base.GeometricPoint

open PlaceRing.DirectArtin

open Descent.ProjectiveBetti

open Meridians

open IntegralLine.SeparateLevels

inductive EvenLoopPaths (P : ReciprocitySystem.{u}) (M : Rational.Models)
    (m : ℕ) [NeZero m] (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m)
    (he : Even (Fintype.card ι)) : Prop
  | sheaves
    (Y : Reversal m K)
    (X : ComplexPoints.Compass.Integral m Y.betti.W)
    (s₁ : ComplexPoints.Compass.AnalyticAt Y.L.j m) (b : ZMod m → GL Y.betti.W ℤ)
    {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
    (hv : X.Acts (fun i ↦ (b i).val))
    (hr : ∃ z : rootsOfUnity m (AlgebraicClosure K), Y.L.j z.val.val = ComplexPoints.Compass.unit m ∧
      X.Rotates ((Y.ranked hω).a (Circles.middle z)))
    (hn : Circles.NodalAtOne (Y.ranked hω) (b 0))
    (s : Circles.fromLoops hω (Y.ranked hω) (Fintype.card ι) X)
    (atPrime : ∀ (p : ℕ) [Fact p.Prime], 2 < p → ¬ p ∣ m →
      ∃ (Z : EvenValues Y.betti) (T : Levels Y.L.j X p),
        EvenStalkFibre (C:=Y.betti) T (Y.entire hω) Z ∧
        EvenTraceFibre (C:=Y.betti) T hω ∧
        EvenPeriodFibre (C:=Y.betti) T P M hω (Fintype.card ι))

def EvenFromLoops (M : Rational.Models) : Prop :=
  ∀ {m : ℕ} [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    2 < m → 0 < Fintype.card ι → ∀ he : Even (Fintype.card ι), RealBase K →
    ∀ (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m),
      WithSeparateMaps fun Q ↦ EvenLoopPaths Q.family.inertiaSystem M m K ι ht dim ho he

theorem EvenFromLoops.periods {M : Rational.Models} (e : EvenFromLoops.{u} M) :
    EvenFromPeriods.{u} M := by
  intro m hp K ι _ _ _ _ hm hn he hr ht dim ho
  obtain ⟨Q,hQ,Y,X,s₁,b,hω,hv,hrot,hnod,s,t⟩ := e (ι:=ι) hm hn he hr ht dim ho
  exact ⟨Q,hQ,.sheaves Y X s₁ b hω hv hrot hnod (s.images dim hv) t⟩

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime

set_option synthInstance.maxHeartbeats 800000

open BaseChange.Satake.Cuspidal Crystalline
open Published
open Rational.Logarithm.Change.Ground.Radicals
open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent.EveryField.{u})
    (Λ : LocalDictionaries d.theorems.fields.allFields.family.weilSystem) (Z : Published.CuspidalModel.GlobalForms.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Published.CuspidalModel.Whittaker Z.realizations Z.single.models)
    (iC : Published.CuspidalModel.RestrictionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U)) (m₁ : Published.CuspidalModel.HeckeIndependence (Z.model U))
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
    (P : Tilt.Package.{u})
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)
    (hx : Tilt.Envelope.integralSeries P)

variable (hΦ : (∀ (p : ℕ) [Fact p.Prime], Tilt.fractions (P.F.crystal p)) ∧ Tilt.Division.filteredSurjective P)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.CanonicalPeriods (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.tate.envelope.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.LocalAndTransfer (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (hr : LocalWD.Polar.FinitePairs.IndependentAttachment (Tilt.base P.F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))

variable (A : Potential.CMAtGoodPrimes (Tilt.base P.F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromPeriods (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.tate.envelope.density)) hP.localData.solutions)
    (c' : Published.CuspidalModel.InductionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.LiftingOrdinaryClass (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (e : RealCohomology.IntegralPencil.EvenFromLoops.{u} (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_based_loops : Boston.Inertial.{u,u} :=
  torsion_from_independent_attachment d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ g c' a₀ r (RealCohomology.IntegralPencil.EvenFromLoops.periods e) M

theorem away_from_based_loops : Boston.FiniteImage.{u,u} :=
  away_from_independent_attachment d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ g c' a₀ r (RealCohomology.IntegralPencil.EvenFromLoops.periods e) M

theorem statements_from_based_loops : Boston.FullResults.{u} :=
  statements_from_independent_attachment d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ g c' a₀ r (RealCohomology.IntegralPencil.EvenFromLoops.periods e) M

theorem witt_from_based_loops : Deformation.FullWittCorollary.{u} :=
  witt_from_independent_attachment d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ g c' a₀ r (RealCohomology.IntegralPencil.EvenFromLoops.periods e) M
end BUFM.PositiveBG

end



end
