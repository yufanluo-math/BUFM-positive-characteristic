import CoreBatch10419
import CoreBatch10320
import CoreBatch10392
import CoreBatch10277
import CoreBatch10319
import CoreBatch10379
import CoreBatch00345
import CoreBatch10278
import CoreBatch10405
import CoreBatch10293
import CoreBatch00290
import CoreBatch00303


-- Positive.FullDimensionForEveryPositiveRankSemistableSubmodule
section




/-! # The dimension criterion on every nonzero subspace stable under both operators -/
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

namespace Monodromy
open Induced
variable {f : ℤ → Submodule L (L ⊗[K] V)}
    (C : Submodule K V)

variable {k : Type v} [Field k] [Algebra k R]
    {φ : R →ₐ[k] R} {ψ : V → V}
    {T : (R ⊗[K] V) → (R ⊗[K] V)}

variable {δ : R →ₗ[k] R} {A : V →ₗ[K] V}
    {N : (R ⊗[K] V) → (R ⊗[K] V)}
    (hA : preserved A C) (hN : ∀ x y, N (x+y) = N x + N y)
    (hm : ∀ a x, N (a ⊗ₜ[K] x) = δ a ⊗ₜ[K] x + a ⊗ₜ[K] A x)

variable [Algebra k D] {j : R →ₐ[k] D} {l : L →ₐ[K] D} {i : R →ₐ[K] D} {Λ : ℤ → Set D}
    {Y : Type u} [AddCommGroup Y] [Module k Y]
    (h : preserved ψ C) (hT : ∀ x y, T (x+y) = T x + T y)
    (he : ∀ a x, T (a ⊗ₜ[K] x) = φ a ⊗ₜ[K] ψ x)


open Canonical
attribute [local instance] Canonical.restricted Canonical.tower
variable {W : Type u} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    {e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W)} {d : (D ⊗[K] V) ≃ₗ[D] (D ⊗[k] W)}

variable [Algebra k K] [FiniteDimensional K V] [Nontrivial R]
    {v : K → ℚ} {σ : K ≃ₐ[k] K} {p : ℕ}
    (hv : ∀ a b, a ≠ 0 → b ≠ 0 → v (a*b) = v a + v b)
    (hi : ∀ a, v (σ a) = v a)
    (hj : Function.Injective ψ) (hp : ∀ x y, ψ (x+y) = ψ x + ψ y)
    (hs : ∀ a x, ψ (a • x) = σ a • ψ x) (rel : ∀ x, A (ψ x) = (p:K) • ψ (A x))
    (hf : Antitone f) (lo : ∃ a, f a = ⊤) (up : ∃ b, f b = ⊥)
    (hc : constants δ φ j Λ)
    (H : Compatible φ j i Λ T (periodStep l Λ f) e d)
    (HN : ∀ x, e (N x) = diff δ (e x))
    (cf : solutionDimension p δ φ i l Λ σ v)
include hA hN hm h hT he hv hi hj hp hs rel hf lo up hc H HN cf in
theorem positive_rank (hpos : 0 < finrank K C) :
    weak v ψ A f C ↔ ∃ U, Matched e C U := by
  obtain ⟨ha,hb,hc'⟩ := bounds C hf lo up
  rw [← weak_image C hv hi hp hs h hA hf,← part_rank e C]
  refine cf C hpos (subOp C h) (restriction C hA) (steps C f) ?_ ?_ ?_ ?_ ha hb hc'
    (onPeriods C h hT he) (onPeriods_add C h hT he) (onPeriods_pure C h hT he)
    (induced C hA hN hm) (induced_add C hA hN hm) (induced_pure C hA hN hm)
    (rationalPart e C) (all_solutions C hA hN hm h hT he hc H HN hf lo up)
    (realize e C).finiteDimensional_range
  · exact fun _ _ hxy ↦ Subtype.ext (hj (congrArg Subtype.val hxy))
  · exact fun x y ↦ Subtype.ext (hp x y)
  · exact fun a x ↦ Subtype.ext (hs a x)
  · exact fun x ↦ Subtype.ext (rel x)

end Monodromy

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.TheZeroSubspaceNeedsNoDimensionCriterion
section


/-! # The test in rank zero without the positive rank hypothesis -/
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

variable {k : Type v} [Field k] [Algebra k R] [Algebra k K]


namespace Monodromy
theorem zero_test [FiniteDimensional K V] {v : K → ℚ} (hv : v 1 = 0)
    (ψ : V → V) (hψ : ψ 0 = 0) (A : V →ₗ[K] V) (f : ℤ → Submodule L (L ⊗[K] V)) :
    weak v ψ A f ⊥ := by
  have hp : preserved (K:=K) ψ ⊥ := fun x hx ↦ by simp at hx; simp [hx,hψ]
  have hm : preserved (K:=K) A ⊥ := fun x hx ↦ by simp at hx; simp [hx]
  refine ⟨hp,hm,?_,?_⟩
  · rw [hodge_zero,newton_zero hv]
  · intro C hc h _
    obtain rfl := bot_unique hc
    rw [hodge_zero,newton_zero hv]

end Monodromy

end BUFM.Periods.Weil.RationalDescent.Trivialization

end
end


-- Positive.ARelabellingOfTheIntegralRealPencil
section


/-! # Transport from the coefficient order to the two fields of coefficients -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Completions Specialization SingleBlock OrderedFlag AtCoefficient
    CutAt Reduction.Avoidance Dwork.Binary AuxiliaryPrime Isometries SinglePlace
namespace RealCohomology
variable {p ℓ m : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {K L ι : Type u}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Fintype ι] [LinearOrder ι]
    {V : Curves.Valuation.{u} p} {W : Curves.Valuation.{u} p}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K} {Z : LinePaths π m}
    {R : RealParameters.{u}} {U : Parameters.{u}} {Q : FieldView K L}
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 3600000


open Crystalline PlaceRing OrdinaryGrading

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}
open Dwork.Correction Coefficient

namespace Untwisted
open SinglePlace.Middle Polynomial
variable {S : Untwisted π ι V m} {Y : FieldView K L}
    {x : L} {hx : x ^ m ≠ 1}

open scoped TensorProduct
open Induction AtCoefficient.Origin Periods Periods.Weil
variable [CharZero V.D] [CharZero W.D]

variable {T : Untwisted π ι W m}

structure Rebase (S : Untwisted π ι V m) (T : Untwisted π ι W m) where
  f : V.D ≃+* W.D
  constants : ∀ z, f (S.κ z) = T.κ z
  X : GL ι W.D
  equivariant : ∀ g, X * GeneralLinearGroup.map f.toRingHom (S.r g) * X⁻¹ = T.r g

def fractionVia (f : V.D ≃+* W.D) : FractionRing V.D ≃+* FractionRing W.D :=
  IsFractionRing.ringEquivOfRingEquiv f

def closureVia (f : V.D ≃+* W.D) : Closure V.D ≃+* Closure W.D :=
  IsAlgClosure.equivOfEquiv _ _ (fractionVia f)

omit [CharZero V.D] [CharZero W.D] [Fact p.Prime] in
theorem fractionVia_orders (f : V.D ≃+* W.D) (z : V.D) :
    fractionVia f (inc V z) = inc W (f z) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _

omit [CharZero V.D] [CharZero W.D] [Fact p.Prime] in
theorem closureVia_orders (f : V.D ≃+* W.D) (z : V.D) :
    closureVia f (base V (inc V z)) = base W (inc W (f z)) := by
  rw [← fractionVia_orders]
  exact IsAlgClosure.equivOfEquiv_algebraMap _ _ _ _

namespace Rebase
variable (H : Rebase S T)

omit [NumberField K] in
theorem rationals (z : ℚ_[p]) :
    fractionVia H.f (rationalScalar S.κ z) = rationalScalar T.κ z := by
  have he : (fractionVia H.f).toRingHom.comp (rationalScalar S.κ) = rationalScalar T.κ := by
    apply IsFractionRing.ringHom_ext (A:=ℤ_[p])
    intro a
    rw [RingHom.comp_apply,rationalScalar,rationalScalar,IsFractionRing.lift_algebraMap,
      IsFractionRing.lift_algebraMap]
    exact (fractionVia_orders H.f (S.κ a)).trans (congrArg (inc W) (H.constants a))
  exact DFunLike.congr_fun he z

def coefficientMap :
    letI := (rationalScalar S.κ).toAlgebra
    letI := (rationalScalar T.κ).toAlgebra
    FractionRing V.D →ₐ[ℚ_[p]] FractionRing W.D :=
  letI := (rationalScalar S.κ).toAlgebra
  letI := (rationalScalar T.κ).toAlgebra
  { (fractionVia H.f).toRingHom with commutes' := H.rationals }

end Rebase
end Untwisted
end RealCohomology
end BUFM.PositiveBG

end
end


-- Positive.TransportOfTheTateShiftOnTheProjectedLattice
section


/-! # Compatibility of the integral equivalence with the Tate shift -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Completions Specialization SingleBlock OrderedFlag AtCoefficient
    CutAt Reduction.Avoidance Dwork.Binary AuxiliaryPrime Isometries SinglePlace
namespace RealCohomology
variable {p ℓ m : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {K L ι : Type u}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Fintype ι] [LinearOrder ι]
    {V : Curves.Valuation.{u} p} {W : Curves.Valuation.{u} p}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K} {Z : LinePaths π m}
    {R : RealParameters.{u}} {U : Parameters.{u}} {Q : FieldView K L}
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 3600000


open Crystalline PlaceRing OrdinaryGrading

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}
open Dwork.Correction Coefficient

namespace Untwisted
open SinglePlace.Middle Polynomial
variable {S : Untwisted π ι V m} {Y : FieldView K L}
    {x : L} {hx : x ^ m ≠ 1}

open scoped TensorProduct
open Induction AtCoefficient.Origin Periods Periods.Weil
variable [CharZero V.D] [CharZero W.D]

variable {T : Untwisted π ι W m}

namespace Rebase
variable (H : Rebase S T)

omit [NumberField K] [CharZero V.D] [CharZero W.D] in
theorem shifted (g : Γ) :
    H.f (S.shift g).val = (T.shift g).val := by
  rw [shift_value,shift_value,Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,map_pow]
  exact congrArg (· ^ degree m (Fintype.card ι)) (H.constants _)

omit [NumberField K] [CharZero V.D] [CharZero W.D] in
theorem equivariant_twist (g : Γ) :
    H.X * GeneralLinearGroup.map H.f.toRingHom (S.twisted g) * H.X⁻¹ = T.twisted g := by
  apply Units.ext
  change H.X.val * H.f.toRingHom.mapMatrix ((S.shift g).val • (S.r g).val) *
      (H.X⁻¹).val = (T.shift g).val • (T.r g).val
  have hm : H.f.toRingHom.mapMatrix ((S.shift g).val • (S.r g).val) =
      (T.shift g).val • H.f.toRingHom.mapMatrix (S.r g).val := by
    rw [← H.shifted]
    exact Matrix.map_smul' H.f.toRingHom _ _ (map_mul _)
  rw [hm,Matrix.mul_smul,Matrix.smul_mul,← H.equivariant]
  rfl

omit [NumberField K] [CharZero V.D] [CharZero W.D] in
theorem through (g : GK L) :
    H.X * GeneralLinearGroup.map H.f.toRingHom (S.normalized Z Y x hx g) * H.X⁻¹ =
      T.normalized Z Y x hx g :=
  H.equivariant_twist (Z.path Y x hx g)

end Rebase
end Untwisted
end RealCohomology
end BUFM.PositiveBG

end
end


-- Positive.TheBoundaryAndOrdinaryTestsUnderIntegralTransport
section




/-! # The two character tests under the same integral change of coefficients -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Completions Specialization SingleBlock OrderedFlag AtCoefficient
    CutAt Reduction.Avoidance Dwork.Binary AuxiliaryPrime Isometries SinglePlace
namespace RealCohomology
variable {p ℓ m : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {K L ι : Type u}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Fintype ι] [LinearOrder ι]
    {V : Curves.Valuation.{u} p} {W : Curves.Valuation.{u} p}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K} {Z : LinePaths π m}
    {R : RealParameters.{u}} {U : Parameters.{u}} {Q : FieldView K L}
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 3600000


open Crystalline PlaceRing OrdinaryGrading

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}
open Dwork.Correction Coefficient

namespace Untwisted
open SinglePlace.Middle Polynomial
variable {S : Untwisted π ι V m} {Y : FieldView K L}
    {x : L} {hx : x ^ m ≠ 1}

open scoped TensorProduct
open Induction AtCoefficient.Origin Periods Periods.Weil
variable [CharZero V.D] [CharZero W.D]

variable {T : Untwisted π ι W m}

namespace Rebase
variable (H : Rebase S T)

omit [NumberField K] [CharZero V.D] [CharZero W.D] in
theorem over_fields {E F : Type u} [Field E] [Field F] (i : V.D →+* E) (i' : W.D →+* F)
    (j : E →+* F) (h : ∀ z, j (i z) = i' (H.f z)) (M : GL ι V.D) :
    GeneralLinearGroup.map i' H.X * GeneralLinearGroup.map j (GeneralLinearGroup.map i M) *
       (GeneralLinearGroup.map i' H.X)⁻¹ =
      GeneralLinearGroup.map i' (H.X * GeneralLinearGroup.map H.f.toRingHom M * H.X⁻¹) := by
  have he : j.comp i = i'.comp H.f.toRingHom := RingHom.ext h
  have ht : GeneralLinearGroup.map j (GeneralLinearGroup.map i M) =
      GeneralLinearGroup.map i' (GeneralLinearGroup.map H.f.toRingHom M) := by
    rw [← MonoidHom.comp_apply,← GeneralLinearGroup.map_comp,he,GeneralLinearGroup.map_comp]
    rfl
  rw [ht,map_mul,map_mul,map_inv]

include H

omit [NumberField K] [CharZero V.D] [CharZero W.D] in
theorem boundary (h : OddBoundary m p x (S.initial Z Y x hx)) :
    OddBoundary m p x (T.initial Z Y x hx) := by
  intro z h₂ hd hq hv
  obtain ⟨g,hg⟩ := h z h₂ hd hq hv
  refine ⟨g,?_⟩
  let u := Z.path Y x hx g.val
  have hm := H.over_fields (inc V) (inc W) (fractionVia H.f).toRingHom
    (fractionVia_orders H.f) (S.r u)
  rw [H.equivariant] at hm
  change minpoly _ (action (GeneralLinearGroup.map (inc W) (T.r u))) = _
  rw [← hm]
  exact transport_minimum _ _ _ hg

omit [NumberField K] in
theorem ordinary (v : PointAt L p) (h : S.ordinaryAt A (S.normalized Z Y x hx) v) :
    T.ordinaryAt A (T.normalized Z Y x hx) v := by
  let i := (base V).comp (inc V)
  let i' := (base W).comp (inc W)
  have hs (z : ℤ_[p]) : closureVia H.f (i (S.κ z)) = i' (T.κ z) :=
    (closureVia_orders H.f (S.κ z)).trans (congrArg i' (H.constants z))
  refine onSomeUnits.transport (i:=i.comp S.κ) (i':=i'.comp T.κ)
    (R:=scalarExtension (base V) (S.normalized Z Y x hx))
    (S:=scalarExtension (base W) (T.normalized Z Y x hx)) (v:=v) (A:=A)
    (closureVia H.f) h hs (GeneralLinearGroup.map i' H.X) ?_
  intro g
  have hm := H.over_fields i i' (closureVia H.f).toRingHom
    (closureVia_orders H.f) (S.normalized Z Y x hx g)
  rw [H.through] at hm
  exact hm

end Rebase
end Untwisted
end RealCohomology
end BUFM.PositiveBG

end
end


-- Positive.TheGoodReductionPeriodBasisUnderIntegralTransport
section



/-! # Transport of the invariant basis in the rational crystalline algebra -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Completions Specialization SingleBlock OrderedFlag AtCoefficient
    CutAt Reduction.Avoidance Dwork.Binary AuxiliaryPrime Isometries SinglePlace
namespace RealCohomology
variable {p ℓ m : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {K L ι : Type u}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Fintype ι] [LinearOrder ι]
    {V : Curves.Valuation.{u} p} {W : Curves.Valuation.{u} p}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K} {Z : LinePaths π m}
    {R : RealParameters.{u}} {U : Parameters.{u}} {Q : FieldView K L}
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 3600000


open Crystalline PlaceRing OrdinaryGrading

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}
open Dwork.Correction Coefficient

namespace Untwisted
open SinglePlace.Middle Polynomial
variable {S : Untwisted π ι V m} {Y : FieldView K L}
    {x : L} {hx : x ^ m ≠ 1}

open scoped TensorProduct
open Induction AtCoefficient.Origin Periods Periods.Weil
variable [CharZero V.D] [CharZero W.D]

variable {T : Untwisted π ι W m}

namespace Rebase
variable (H : Rebase S T)

open PeriodMinors
include H

omit [NumberField K] in
theorem good (v : atPrime L p) (h : S.goodAt B (S.normalized Z Y x hx) v) :
    T.goodAt B (T.normalized Z Y x hx) v := by
  letI := (rationalScalar S.κ).toAlgebra
  letI := (rationalScalar T.κ).toAlgebra
  intro w hw
  let D := B.atPlace v w hw
  let j := algebraMap (FractionRing W.D) (FractionRing W.D ⊗[ℚ_[p]] D.R)
  let C := GeneralLinearGroup.map (inc W) H.X
  obtain ⟨P,hP⟩ := h w hw
  refine ⟨GeneralLinearGroup.map j C⁻¹⁻¹ * GeneralLinearGroup.map (stepUp H.coefficientMap) P,?_⟩
  intro g
  let σ := (D.σ g).toAlgHom
  let M := S.normalized Z Y x hx g.val
  let N := T.normalized Z Y x hx g.val
  let M₀ := GeneralLinearGroup.map (inc V) M
  let N₀ := GeneralLinearGroup.map (inc W) N
  have hm : C * GeneralLinearGroup.map H.coefficientMap.toRingHom M₀ * C⁻¹ = N₀ := by
    have hh := H.over_fields (inc V) (inc W) (fractionVia H.f).toRingHom
      (fractionVia_orders H.f) (S.normalized Z Y x hx g.val)
    rw [H.through] at hh
    exact hh
  have he : N₀.val = (C⁻¹).inv * H.coefficientMap.toRingHom.mapMatrix M₀.val * (C⁻¹).val := by
    rw [← hm]
    rfl
  have hh := lift_comparison H.coefficientMap σ M₀.val P (hP g)
  have hx' := conjugate_comparison σ (H.coefficientMap.toRingHom.mapMatrix M₀.val) C⁻¹
    (GeneralLinearGroup.map (stepUp H.coefficientMap) P) hh
  rw [← he] at hx'
  exact hx'

omit [NumberField K] in
theorem localTests (h : S.placeLaws Z B A) : T.placeLaws Z B A := by
  intro F _ _ _ Q hr t ht
  obtain ⟨hb,hg,ho⟩ := h Q hr t ht
  exact ⟨H.boundary hb,fun v hv ↦ H.good v (hg v hv),fun hs v hv ↦ H.ordinary v (ho hs v hv)⟩

end Rebase
end Untwisted
end RealCohomology
end BUFM.PositiveBG

end
end


-- Positive.EqualityOfTheRealProjectorsBeforeChoosingBases
section




/-! # Equality of the integral projectors after extension of one fixed embedding -/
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

open Untwisted
variable {W : Curves.Valuation.{u} p} [CharZero V.D] [CharZero W.D]
    {hω : IsPrimitiveRoot ω m} (f : V.D ≃+* W.D) (j : AlgebraicClosure K →+* world V)

abbrev embeddingVia : AlgebraicClosure K →+* world W :=
  (closureVia f).toRingHom.comp j

omit [LinearOrder ι] [Fact p.Prime] [CharZero V.D] [CharZero W.D] in
theorem projection_via
    (P : Projected C V hω (Betti.primitiveAt j hω) ι)
    (Q : Projected C W hω (Betti.primitiveAt (embeddingVia f j) hω) ι) :
    f.toRingHom.mapMatrix P.P = Q.P := by
  have h : (toWorld W).comp f.toRingHom = (closureVia f).toRingHom.comp (toWorld V) :=
    RingHom.ext fun z ↦ (closureVia_orders f z).symm
  apply Matrix.map_injective (Etale.faithful W)
  change (toWorld W).mapMatrix (f.toRingHom.mapMatrix P.P) = (toWorld W).mapMatrix Q.P
  rw [← RingHom.comp_apply,RingHom.mapMatrix_comp,h,← RingHom.mapMatrix_comp,
    RingHom.comp_apply,P.eqn,Q.eqn,← C.projectorAt,← C.projectorAt,← RingHom.comp_apply,
    RingHom.mapMatrix_comp]

def mapRealFrame {J : Type u} [Fintype J] [DecidableEq J] {P : Matrix J J V.D}
    (F : Dwork.DualPair.Integral.Frame P ι) :
    Dwork.DualPair.Integral.Frame (f.toRingHom.mapMatrix P) ι where
  U := F.U.map f.toRingHom
  L := F.L.map f.toRingHom
  ul := by rw [← Matrix.map_mul,F.ul]; rfl
  lu := by rw [← Matrix.map_mul,F.lu]; exact map_one f.toRingHom.mapMatrix

end IntegralPencil
end BUFM.PositiveBG.RealCohomology

end
end


-- Positive.AnIntertwinerForBothIntegralImagesOfTheRealIdempotent
section


/-! # The intertwiner between the two integral bases of the real summand -/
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

open Untwisted
variable {W : Curves.Valuation.{u} p} [CharZero V.D] [CharZero W.D]
    {hω : IsPrimitiveRoot ω m} (f : V.D ≃+* W.D) (j : AlgebraicClosure K →+* world V)

variable [NumberField K]

def integralRebase (κ : ℤ_[p] →+* V.D) (κ' : ℤ_[p] →+* W.D) (hc : ∀ z, f (κ z) = κ' z)
    (T : PrimeAction G p) (ht : RootTrace m K)
    (P : Projected C V hω (Betti.primitiveAt j hω) ι)
    (Q : Projected C W hω (Betti.primitiveAt (embeddingVia f j) hω) ι) :
    Rebase (P.original (T.extend V κ) ht) (Q.original (T.extend W κ') ht) where
  f := f
  constants := hc
  X := (mapRealFrame f P.basis).changeOfBasis Q.basis (projection_via f j P Q)
  equivariant g := by
    let F := mapRealFrame f P.basis
    let e := projection_via f j P Q
    let X := F.changeOfBasis Q.basis e
    have h : F.L * κ'.mapMatrix (T.s g) * F.U =
        f.toRingHom.mapMatrix (P.basis.L * κ.mapMatrix (T.s g) * P.basis.U) := by
      have he : (f.toRingHom.comp κ) = κ' := RingHom.ext hc
      have hm : f.toRingHom.mapMatrix (κ.mapMatrix (T.s g)) = κ'.mapMatrix (T.s g) := by
        rw [← RingHom.comp_apply,RingHom.mapMatrix_comp,he]
      change P.basis.L.map f.toRingHom * κ'.mapMatrix (T.s g) * P.basis.U.map f.toRingHom = _
      rw [← hm,RingHom.mapMatrix_apply f.toRingHom (P.basis.L * _ * _),Matrix.map_mul,
        Matrix.map_mul]
      rfl
    apply Units.ext
    change X.val * f.toRingHom.mapMatrix (P.basis.L * κ.mapMatrix (T.s g) * P.basis.U) *
      (X⁻¹).val = Q.basis.L * κ'.mapMatrix (T.s g) * Q.basis.U
    rw [← h]
    exact (F.change_action Q.basis e _).symm

end IntegralPencil
end BUFM.PositiveBG.RealCohomology

end
end


-- Positive.OneCoefficientEmbeddingSufficesForTheThreeSplitTests
section


/-! # One integral realization at a split prime suffices for all three tests -/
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

open Untwisted
variable {W : Curves.Valuation.{u} p} [CharZero V.D] [CharZero W.D]
    {hω : IsPrimitiveRoot ω m} (f : V.D ≃+* W.D) (j : AlgebraicClosure K →+* world V)

variable [NumberField K]

def PrimeAction.OneSplit (T : PrimeAction G p)
    (B : RationalTheory.{u}) (A : ReciprocitySystem.{u}) (Z : LinePaths π m)
    (ht : RootTrace m K) (hω : IsPrimitiveRoot ω m) (ι : Type u) [Fintype ι] [LinearOrder ι] :
    Prop :=
  m ∣ p-1 → ∃ (V : Curves.Valuation.{u} p) (_ : CharZero V.D) (κ : ℤ_[p] ≃+* V.D)
    (j : AlgebraicClosure K →+* world V)
    (P : Projected C V hω (Betti.primitiveAt j hω) ι),
    (P.original (T.extend V κ.toRingHom) ht).placeLaws Z B A

theorem PrimeAction.OneSplit.tests {T : PrimeAction G p} {Z : LinePaths π m}
    {ht : RootTrace m K} (h : T.OneSplit B A Z ht hω ι) (hp : 2 < p)
    (X : RealLabels.ComplexFermat C) (dim : Fintype.card ι + 2 < m)
    (ho : Odd m) (he : Even (Fintype.card ι)) : T.SplitTests (ι:=ι) B A Z ht hp hω X dim ho he := by
  intro ha W _ κ'
  obtain ⟨V,hV,κ,j,P,hP⟩ := h ha
  let f := κ.symm.trans κ'
  have hc : ∀ z, f (κ z) = κ' z := fun z ↦ congrArg κ' (κ.symm_apply_apply z)
  let j' := embeddingVia f j
  let Q : Projected C W hω (Betti.primitiveAt j' hω) ι :=
    Betti.imageAt j' ((X.betti hω).count hω ho he dim) dim hp (split_ne ha) (split_trace _ ha)
  exact ⟨j',(integralRebase f j κ.toRingHom κ'.toRingHom hc T ht P Q).localTests hP⟩

end IntegralPencil
end BUFM.PositiveBG.RealCohomology

end
end


-- Positive.TheLocalAlgebrasAndGeometricDomainsInTheTensorProductLemma
section


/-! # Complete local algebras with a fixed residue field in the completed tensor product lemma -/
noncomputable section
namespace BUFM.TameGeometry.TensorCompletion
open Geometry IsLocalRing
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 350000
variable {O R K : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [CharZero O] [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)]
  [CommRing R] [Algebra O R] [CommRing K] [Algebra O K]

def SameResidue {Λ S : Type u} [CommRing Λ] [CommRing S] [IsLocalRing Λ] [IsLocalRing S]
    (l : Λ →+* S) : Prop :=
  IsNoetherianRing S ∧ IsAdicComplete (maximalIdeal S) S ∧
  ∃ _ : IsLocalHom l, Function.Bijective (ResidueField.map l)

theorem same {Λ S : Type u} [CommRing Λ] [CommRing S] [IsLocalRing Λ] [IsLocalRing S]
    {l : Λ →+* S} (h : OverRing l) : SameResidue l := by
  haveI := h.finite
  haveI := Series.toward_finite l
  refine ⟨h.noeth,h.complete,‹IsLocalHom l›,(ResidueField.map l).injective,fun x ↦ ?_⟩
  obtain ⟨y,rfl⟩ := h.onto x
  exact ⟨residue _ y, ResidueField.map_residue l y⟩

/-- The mixed-characteristic instances of parts (2) and (3)
and the instance over the finite residue field of part (4). -/
structure LemmaThree.{a} : Prop where
  dimension : ∀ {O R K : Type a} [CommRing O] [CommRing R] [CommRing K]
    [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] [IsAdicComplete (maximalIdeal O) O]
    [Finite (ResidueField O)] [PerfectField (ResidueField O)]
    [IsLocalRing R] [IsLocalRing K]
    [IsDomain R] [IsDomain K] [Algebra O R] [Algebra O K],
    SameResidue (algebraMap O R) → SameResidue (algebraMap O K) →
    Module.Flat O R → Module.Flat O K → ∀ {d e : ℕ},
    ringKrullDim R = ↑(d+1) → ringKrullDim K = ↑(e+1) →
      ringKrullDim (Completed O R K) = ↑(d+e+1)
  integral : ∀ {O R K : Type a} [CommRing O] [CommRing R] [CommRing K]
    [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] [IsAdicComplete (maximalIdeal O) O]
    [Finite (ResidueField O)] [PerfectField (ResidueField O)]
    [IsLocalRing R] [IsLocalRing K]
    [IsDomain R] [IsDomain K] [Algebra O R] [Algebra O K],
    SameResidue (algebraMap O R) → SameResidue (algebraMap O K) →
    Module.Flat O R → Module.Flat O K → AllExtensions O R → AllExtensions O K →
      Module.Flat O (Completed O R K) ∧ AllExtensions O (Completed O R K)
  special : ∀ {F R K : Type a} [Field F] [Finite F] [PerfectField F]
    [CommRing R] [CommRing K] [IsLocalRing R] [IsLocalRing K] [IsDomain R] [IsDomain K]
    [Algebra F R] [Algebra F K],
    SameResidue (algebraMap F R) → SameResidue (algebraMap F K) →
    ClosedIntegral F R → ClosedIntegral F K → ClosedIntegral F (Completed F R K)

theorem LemmaThree.stated (h : LemmaThree.{u}) : TensorStatements.{u} := by
  constructor
  · intro O R K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    intro hr hk
    exact h.dimension (same hr) (same hk)
  · intro O R K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr hk fr fk gr gk
    obtain ⟨f,g⟩ := h.integral (same hr) (same hk) fr fk (on_integers gr) (on_integers gk)
    exact ⟨f,on_models g⟩
  · intro F R K _ _ _ _ _ _ _ _ _ _ _
    intro hr hk
    exact h.special (same hr) (same hk)

end BUFM.TameGeometry.TensorCompletion

end
end


-- Positive.AvoidingAllMaximalIdealsInARationalFamilyOfPeriods
section


/-! # Units in a spanning rational family over an Artin algebra -/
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
namespace OverUnramified

open scoped TensorProduct
open Module
variable {B : Model p}

variable (k : Type v) [Field k] [Infinite k] {R : Type u} [CommRing R] [Algebra k R]
    {S : Set R}

omit [Infinite k] in
theorem finite_bad_scalars {x y : R} {I : Ideal R} (h : x ∉ I ∨ y ∉ I) :
    {t : k | x + algebraMap k R t * y ∈ I}.Finite := by
  apply Set.Subsingleton.finite
  intro a ha b hb
  by_contra hn
  have hm : x + algebraMap k R a * y - (x + algebraMap k R b * y) ∈ I := I.sub_mem ha hb
  rw [add_sub_add_left_eq_sub,← sub_mul,← map_sub,mul_comm] at hm
  have hy := (I.mul_unit_mem_iff_mem ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hn)).map
    (algebraMap k R))).mp hm
  cases h with
  | inr hy' => exact hy' hy
  | inl hx =>
    apply hx
    have h' : x + algebraMap k R a * y - algebraMap k R a * y ∈ I :=
      I.sub_mem ha (I.mul_mem_left _ hy)
    rwa [add_sub_cancel_right] at h'

theorem avoid_all (h0 : (0:R) ∈ S)
    (hm : ∀ x ∈ S, ∀ y ∈ S, ∀ t : k, x + algebraMap k R t * y ∈ S)
    (h : Ideal.span S = ⊤) (T : Set (Ideal R)) (ht : T.Finite)
    (hp : ∀ I ∈ T, I ≠ ⊤) : ∃ x ∈ S, ∀ I ∈ T, x ∉ I := by
  induction T, ht using Set.Finite.induction_on with
  | empty => exact ⟨0,h0,by simp⟩
  | @insert I T _ hT ih =>
    obtain ⟨x,hx,ex⟩ := ih (fun J hj ↦ hp J (Set.mem_insert_of_mem _ hj))
    have hw : ∃ y ∈ S, y ∉ I := by
      by_contra! hn
      have hl : Ideal.span S ≤ I := Ideal.span_le.mpr hn
      exact hp I (Set.mem_insert _ _) (top_unique (h ▸ hl))
    obtain ⟨y,hy,ey⟩ := hw
    have hb : (⋃ J ∈ insert I T, {t : k | x + algebraMap k R t * y ∈ J}).Finite := by
      refine (hT.insert I).biUnion fun J hj ↦ finite_bad_scalars k ?_
      rcases Set.mem_insert_iff.mp hj with rfl|hj
      · exact .inr ey
      · exact .inl (ex J hj)
    have choice {Q : Set k} (hq : Q.Finite) : ∃ t : k, t ∉ Q := by
      by_contra! hc
      exact Set.infinite_univ (hq.subset (fun t _ ↦ hc t))
    obtain ⟨t,ht⟩ := choice hb
    refine ⟨_,hm x hx y hy t,fun J hj e ↦ ?_⟩
    exact ht (Set.mem_iUnion₂.mpr ⟨J,hj,e⟩)

theorem unit_in_span [IsArtinianRing R] (h0 : (0:R) ∈ S)
    (hm : ∀ x ∈ S, ∀ y ∈ S, ∀ t : k, x + algebraMap k R t * y ∈ S)
    (h : Ideal.span S = ⊤) : ∃ x : Rˣ, x.val ∈ S := by
  obtain ⟨x,hx,ex⟩ := avoid_all k h0 hm h _ (IsArtinianRing.setOf_isMaximal_finite R)
    (fun _ hI ↦ Ideal.IsMaximal.ne_top hI)
  have hunit : IsUnit x := by
    rw [← Ideal.span_singleton_eq_top]
    by_contra hn
    obtain ⟨J,hJ,hle⟩ := Ideal.exists_le_maximal _ hn
    exact ex J hJ (hle (Ideal.subset_span (Set.mem_singleton x)))
  exact ⟨hunit.unit,hx⟩

end OverUnramified
end BUFM.PositiveBG.Crystalline.Rational

end
end


-- Positive.TheIntegralClosureInsideTheChosenCoefficientValuation
section




/-! # Locality of the inclusion of the integral closure in the chosen valuation ring -/
noncomputable section
namespace BUFM.PositiveBG.Coefficient
open IsLocalRing PlaceRing.DirectArtin.AlgebraicUnits
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 270000
variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)] [CharZero R]
  (D : Comparison R)

namespace Comparison

def includeIntegers : integralClosure R (Closure R) →+* D.A :=
  Subring.inclusion (S:=(integralClosure R (Closure R)).toSubring) (T:=D.A.toSubring)
    (fun x hx ↦ D.A.mem_of_valuation_le_one x (integral_le D.bounded hx))

theorem inclusion_local : IsLocalHom D.includeIntegers := by
  let C : ValuationSubring (Closure R) :=
    ⟨(integralClosure R (Closure R)).toSubring,closure_total R⟩
  haveI : IsLocalRing (integralClosure R (Closure R)) := inferInstanceAs (IsLocalRing C)
  apply ((local_hom_TFAE D.includeIntegers).out 0 4).mpr
  apply eq_maximalIdeal
  apply Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R:=R)
  rw [Ideal.comap_comap]
  change (Ideal.comap ((algebraMap R (Closure R)).codRestrict D.A.toSubring D.bounded)
    (maximalIdeal D.A)).IsMaximal
  let f : R →+* D.A := (algebraMap R (Closure R)).codRestrict D.A.toSubring D.bounded
  have hl : Ideal.comap f (maximalIdeal D.A) = maximalIdeal R :=
    ((local_hom_TFAE f).out 0 4).mp D.loc
  change (Ideal.comap f (maximalIdeal D.A)).IsMaximal
  rw [hl]
  exact inferInstance

end Comparison

end BUFM.PositiveBG.Coefficient

end
end


-- Positive.TheChosenValuationRingIsTheFullRingOfAlgebraicIntegersAtTheCoefficientPrime
section


/-! # Identification of the valuation ring with the integral closure -/
noncomputable section
namespace BUFM.PositiveBG.Coefficient
open IsLocalRing PlaceRing.DirectArtin.AlgebraicUnits
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 270000
variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)] [CharZero R]
  (D : Comparison R)

theorem Comparison.integers_iff (x : Closure R) : x ∈ D.A ↔ IsIntegral R x := by
  constructor
  · intro hx
    rcases closure_total R x with h|h
    · exact h
    by_cases hz : x = 0
    · rw [hz]
      exact isIntegral_zero
    let z : integralClosure R (Closure R) := ⟨x⁻¹,h⟩
    haveI := D.inclusion_local
    have hu : IsUnit (D.includeIntegers z) := by
      refine isUnit_iff_exists_inv.mpr ⟨⟨x,hx⟩,?_⟩
      exact Subtype.ext (inv_mul_cancel₀ hz)
    obtain ⟨y,hy⟩ := isUnit_iff_exists_inv.mp (isUnit_of_map_unit D.includeIntegers z hu)
    have hy' : x⁻¹ * y.val = 1 := congrArg Subtype.val hy
    have he : y.val = x := by
      rw [← one_mul y.val,← mul_inv_cancel₀ hz,mul_assoc,hy',mul_one]
    exact he ▸ (show IsIntegral R y.val from y.prop)
  · intro hx
    exact D.A.mem_of_valuation_le_one x (integral_le D.bounded hx)

theorem Comparison.integer_ring : D.A.toSubring = (integralClosure R (Closure R)).toSubring :=
  SetLike.ext (fun x ↦ D.integers_iff x)

end BUFM.PositiveBG.Coefficient

end
end
