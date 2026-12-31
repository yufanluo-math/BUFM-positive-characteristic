import CoreBatch10278
import CoreBatch00331
import CoreBatch10281
import CoreBatch00191
import CoreBatch10276
import CoreBatch00741
import CoreBatch10285
import CoreBatch00229
import CoreBatch00303
import Mathlib.GroupTheory.FreeGroup.Basic


-- Positive.CrystallineRationalTheory
section




/-! # The same rational crystalline algebra for all coefficient lattices -/
noncomputable section
namespace BUFM.PositiveBG.Crystalline
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 350000

open Reduction
variable {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]

open OrderedFlag Primes

structure RationalTheory.{a} where
  atPlace : ∀ {p : ℕ} [Fact p.Prime] {K : Type a} [Field K] [NumberField K],
    (v : atPrime K p) → (w : RootIdeal K) → Above w v.val →
      RationalPeriods ℚ_[p] (decomp w)

def RationalTheory.rings (B : RationalTheory.{u}) : Rings.{u} where
  atPlace {_} _ {_} _ _ {V} _ κ v w hw :=
    letI := (rationalScalar κ).toAlgebra
    (B.atPlace v w hw).coefficients (FractionRing V.D) (inc V)
      (IsFractionRing.injective V.D (FractionRing V.D))

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {K : Type u} [Field K] [NumberField K]

/-- An invariant basis over the tensor product with the fraction field. -/
def rationalComparison (B : RationalTheory.{u}) (κ : ℤ_[p] →+* V.D)
    (r : GK K → Matrix ι ι V.D) : Prop :=
  letI := (rationalScalar κ).toAlgebra
  ∀ (v : atPrime K p) (w : RootIdeal K) (hw : Above w v.val),
    let D := B.atPlace v w hw
    let C := FractionRing V.D ⊗[ℚ_[p]] D.R
    let j := (algebraMap (FractionRing V.D) C).comp (inc V)
    ∃ Y : Matrix.GeneralLinearGroup ι C, ∀ g : decomp w,
      j.mapMatrix (r g.val) *
        (ScalarExtension.extend (FractionRing V.D) (D.σ g).toAlgHom).toRingHom.mapMatrix Y.val = Y.val

theorem to_rational (B : RationalTheory.{u}) (κ : ℤ_[p] →+* V.D) (r : GK K → Matrix ι ι V.D) :
    AllPlaces B.rings κ r ↔ rationalComparison B κ r := Iff.rfl

end BUFM.PositiveBG.Crystalline

end
end


-- Positive.RationalPeriodBases
section


/-! # Extending an invariant rational period basis over the coefficient tensor product -/
noncomputable section
namespace BUFM.PositiveBG.Crystalline.RationalPeriods
open Matrix ScalarExtension
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 340000
variable {k : Type v} [Field k] {G : Type u} [Group G] (B : RationalPeriods k G)
    (E : Type u) [Field E] [Algebra k E] {W : Type u} [Fintype W] [DecidableEq W]

def invariantBasis (r : G → Matrix W W k) : Prop :=
  ∃ Y : GL W B.R, ∀ g : G, (algebraMap k B.R).mapMatrix (r g) *
    (B.σ g).toRingEquiv.toRingHom.mapMatrix Y.val = Y.val

def rightMap : B.R →+* E ⊗[k] B.R := Algebra.TensorProduct.includeRight.toRingHom

theorem right_scalar (x : k) :
    B.rightMap E (algebraMap k B.R x) = algebraMap E (E ⊗[k] B.R) (algebraMap k E x) :=
  (Algebra.TensorProduct.tmul_one_eq_one_tmul x).symm

theorem right_action (g : G) (x : B.R) :
    B.rightMap E (B.σ g x) =
      extend E (B.σ g).toAlgHom (B.rightMap E x) := by
  change (1:E) ⊗ₜ[k] B.σ g x = extend E _ (1 ⊗ₜ[k] x)
  rw [extend,Algebra.TensorProduct.map_tmul,map_one]
  rfl

theorem invariantBasis.extendTo {r : G → Matrix W W k} (h : B.invariantBasis r) :
    ∃ Y : GL W (E ⊗[k] B.R), ∀ g : G,
      ((algebraMap E (E ⊗[k] B.R)).comp (algebraMap k E)).mapMatrix (r g) *
        (extend E (B.σ g).toAlgHom).toRingHom.mapMatrix Y.val = Y.val := by
  obtain ⟨Y,hY⟩ := h
  refine ⟨Units.map (B.rightMap E).mapMatrix.toMonoidHom Y,fun g ↦ ?_⟩
  have h₁ := congrArg (B.rightMap E).mapMatrix (hY g)
  have h₂ : (B.rightMap E).mapMatrix ((algebraMap k B.R).mapMatrix (r g)) =
      ((algebraMap E (E ⊗[k] B.R)).comp (algebraMap k E)).mapMatrix (r g) :=
    Matrix.ext fun i j ↦ B.right_scalar E (r g i j)
  have h₃ : (B.rightMap E).mapMatrix ((B.σ g).toRingEquiv.toRingHom.mapMatrix Y.val) =
      (extend E (B.σ g).toAlgHom).toRingHom.mapMatrix ((B.rightMap E).mapMatrix Y.val) :=
    Matrix.ext fun i j ↦ B.right_action E g (Y.val i j)
  rw [map_mul,h₂,h₃] at h₁
  exact h₁

end BUFM.PositiveBG.Crystalline.RationalPeriods

end
end


-- Positive.IntegralMatrixPeriodChange
section


/-! # The comparison on integral matrices follows from a single rational period basis -/
noncomputable section
namespace BUFM.PositiveBG.Crystalline
open Matrix ScalarExtension Reduction Primes OrderedFlag
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 370000
variable {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {K : Type u} [Field K] [NumberField K] {W : Type u} [Fintype W] [DecidableEq W]
    (B : RationalTheory.{u}) (κ : ℤ_[p] →+* V.D)
    (v : atPrime K p) (w : RootIdeal K) (hw : Above w v.val)

theorem invariant_extension (r : decomp w → Matrix W W ℤ_[p])
    (h : (B.atPlace v w hw).invariantBasis (fun g ↦ (algebraMap ℤ_[p] ℚ_[p]).mapMatrix (r g))) :
    (B.rings.atPlace κ v w hw).trivializes (fun g ↦ κ.mapMatrix (r g)) := by
  letI := (rationalScalar κ).toAlgebra
  let D := B.atPlace v w hw
  let C := FractionRing V.D ⊗[ℚ_[p]] D.R
  let i := algebraMap (FractionRing V.D) C
  obtain ⟨Y,hY⟩ := h.extendTo D (FractionRing V.D)
  refine ⟨Y,fun g ↦ ?_⟩
  have scalar (x : ℤ_[p]) : rationalScalar κ (algebraMap ℤ_[p] ℚ_[p] x) = inc V (κ x) :=
    IsFractionRing.lift_algebraMap (g:=(algebraMap V.D (FractionRing V.D)).comp κ)
      ((IsFractionRing.injective V.D (FractionRing V.D)).comp (Coefficient.injective κ)) x
  have he : (i.comp (algebraMap ℚ_[p] (FractionRing V.D))).mapMatrix
      ((algebraMap ℤ_[p] ℚ_[p]).mapMatrix (r g)) = (i.comp (inc V)).mapMatrix (κ.mapMatrix (r g)) :=
    Matrix.ext fun a b ↦ congrArg i (scalar (r g a b))
  have eq := hY g
  rw [he] at eq
  exact eq

end BUFM.PositiveBG.Crystalline

end
end


-- Positive.TheInverseTatePeriodOnAnIntegralMatrixBasis
section



/-! # A positive Tate twist multiplies the rational period matrix by the inverse period -/
noncomputable section
namespace BUFM.PositiveBG.Crystalline.RationalPeriods
open Matrix ScalarExtension
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 340000
variable {k : Type v} [Field k] {G : Type u} [Group G] (B : RationalPeriods k G)
    (E : Type u) [Field E] [Algebra k E] {W : Type u} [Fintype W] [DecidableEq W]


variable {p : ℕ} [Fact p.Prime]
open Dwork.Correction

theorem scaleMap {A C : Type*} [CommRing A] [CommRing C] (f : A →+* C) (a : A)
    (X : Matrix W W A) : f.mapMatrix (a • X) = f a • f.mapMatrix X := by
  rw [RingHom.mapMatrix_apply,RingHom.mapMatrix_apply,Matrix.map_smul' _ _ _ (map_mul f)]

theorem invert_power {A : Type*} [CommRing A] (σ : A →+* A) (t : Aˣ) (b : A)
    (h : σ t.val = b * t.val) (d : ℕ) :
    b ^ d * σ ((t ^ d)⁻¹).val = ((t ^ d)⁻¹).val := by
  have e : σ (t ^ d).val = b^d * (t ^ d).val := by
    simp only [Units.val_pow_eq_pow_val,map_pow,h,mul_pow]
  apply (t ^ d).isUnit.mul_left_cancel
  rw [Units.mul_inv,← mul_assoc,mul_comm (t^d).val,← e,← map_mul,Units.mul_inv,map_one]

theorem integral_twist (B : RationalPeriods ℚ_[p] G) (χ : G → ℤ_[p]ˣ)
    (t : B.Rˣ) (ht : ∀ g, B.σ g t.val =
      algebraMap ℚ_[p] B.R (algebraMap ℤ_[p] ℚ_[p] (χ g).val) * t.val)
    (r : G → Matrix W W ℤ_[p])
    (h : B.invariantBasis fun g ↦ (algebraMap ℤ_[p] ℚ_[p]).mapMatrix (r g)) (d : ℕ) :
    B.invariantBasis fun g ↦
      (algebraMap ℤ_[p] ℚ_[p]).mapMatrix ((χ g).val ^ d • r g) := by
  obtain ⟨Y,hY⟩ := h
  refine ⟨scale ((t ^ d)⁻¹) Y,?_⟩
  intro g
  let σ := (B.σ g).toRingEquiv.toRingHom
  change (algebraMap ℚ_[p] B.R).mapMatrix ((algebraMap ℤ_[p] ℚ_[p]).mapMatrix
      ((χ g).val ^ d • r g)) * σ.mapMatrix (((t^d)⁻¹).val • Y.val) =
    ((t^d)⁻¹).val • Y.val
  specialize hY g
  dsimp only at hY
  rw [scaleMap,scaleMap,scaleMap,Matrix.smul_mul,Matrix.mul_smul,smul_smul,map_pow,map_pow,
    invert_power σ t _ (ht g),hY]

end BUFM.PositiveBG.Crystalline.RationalPeriods

end
end


-- Positive.FibreRestriction
section


/-! # Restriction to any further compatible square of number fields -/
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
    {ι k : Type u} [Fintype ι] [LinearOrder ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

namespace Lattice
omit [Algebra L H]
variable (T : Lattice δ pr D ι k p) (J : Path δ pr Q')
    {φ : H →+* ℂ} {x : GK H} {σ : GK K →* GK K}

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {E : Type u} [Field E] [CharZero E] [IsAlgClosed E] {b : FractionRing T.V.D →+* E}
    {Λ : CoefficientTheory.{u}} {U : Parameters.{u}} {e : ι ≃ Index D.r}

variable {A B : Type u} [Field A] [Field B] [NumberField A] [NumberField B]
    [Algebra H A] [Algebra K B] [Algebra A B]
    {X : FieldView H A} {Y : FieldView K B} {Q₂ : FieldView A B}
    {y : GK A} {ψ : A →+* ℂ}

omit [NumberField B] [NumberField K] [NumberField L] in
theorem fibre_over (hs : ∀ y, Q'.emb (Y.emb y) = X.emb (Q₂.emb y)) :
    T.fibre (J.over X Y Q₂ hs) = (T.fibre J).comp Y.emb := by
  ext g : 1
  exact congrArg T.pair.top (J.inside_over hs g)

def projection_over {Ω F : Type u} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Field F]
    [CharZero F] [TopologicalSpace E] [T2Space E] {i : F →+* Ω} {j : E →+* Ω}
    {r : GK B →* GL ι F} {τ : GK B →* GK B}
    (hs : ∀ y, Q'.emb (Y.emb y) = X.emb (Q₂.emb y)) (hy : RealLift ψ y) (he : X.emb y = x)
    (ht : ∀ g, Q₂.emb (τ g) * y = y * Q₂.emb g)
    (ha : AdicMap b) (hc : U.coefficients (b.comp ((inc T.V).comp T.κ)) j)
    (hf : FibreCounts b j i ((T.fibre J).comp Y.emb) r) :
    IntegralProjection p U i r τ (fun g ↦ T.system.mat (J.j (Q'.emb (Y.emb g))))
      (T.system.mat (J.j x)) := by
  have hm : (fun g ↦ T.system.mat (J.j (Q'.emb (Y.emb g)))) =
      (fun g ↦ T.system.mat ((J.over X Y Q₂ hs).j (Q₂.emb g))) := by
    funext g
    exact congrArg T.system.mat (J.inside_over hs g).symm
  rw [hm,← he]
  rw [← T.fibre_over J hs] at hf
  exact T.projection (J.over X Y Q₂ hs) hy ht ha hc hf

end Lattice

end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.LabelsUnderExtension
section



/-! # Pulling back the cyclotomic indices before forming the projected pair -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Dwork Dwork.Hecke Dwork.Matching SingleBlock OrderedFlag
namespace SinglePlace
variable {K B : Type u} [Field K] [Field B] [NumberField K] [NumberField B] [Algebra K B]
    {E Ω ι : Type u} [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω]
    [IsAlgClosed Ω] [Fintype ι] [LinearOrder ι] {D : Numbers} {e : ι ≃ Index D.r}
    {U : Parameters.{u}} {p : ℕ} [Fact p.Prime] {κ : ℤ_[p] →+* E} {j : E →+* Ω}
    {r : GK K →* GL ι E} {ζ : K} {ξ : Ω}
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2800000

theorem FermatGrading.over (h : FermatGrading U κ j r e ζ ξ)
    (hU : U.restricts) (hz : IsPrimitiveRoot ζ D.m) (hx : IsPrimitiveRoot ξ D.m)
    (Y : FieldView K B) :
    ∃ z : (B →ₐ[ℚ] Ω) → (ZMod D.m)ˣ, (∀ φ, φ (algebraMap K B ζ) = ξ ^ (filtrationIndex (z φ)).val.val) ∧
      U.graded κ j (r.comp Y.emb) (fermatWeights e z) := by
  obtain ⟨u,hu⟩ := embedding_filtration hz hx
  exact ⟨u ∘ downEmbedding,fun φ ↦ hu (downEmbedding φ), hU Y (h u hu)⟩

end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.FibreCoefficients
section





/-! # Shared algebraic coefficient data on a single arithmetic fibre -/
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
    {ι k : Type u} [Fintype ι] [LinearOrder ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

namespace Lattice
omit [Algebra L H]
variable (T : Lattice δ pr D ι k p) (J : Path δ pr Q')
    {φ : H →+* ℂ} {x : GK H} {σ : GK K →* GK K}

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
  RelativeFrobenius Coefficient
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    (R : Lattice δ pr D ι k₁ ℓ) {ζ : K} {e : ι ≃ Index D.r}
    {U : Parameters.{u}} {Λ : CoefficientTheory.{u}}


abbrev fieldOf := Coefficient.Closure T.V.D
abbrev iota := (base T.V).comp ((inc T.V).comp T.κ)
abbrev extended := scalarExtension (base T.V) (T.fibre J)

/-- The same comparison is used for the projected counts at every residue
degree and for the Hodge grading. All premises here refer to the base point. -/
structure MatchingData (U : Parameters.{u}) (e : ι ≃ Index D.r) (ζ : K) where
  C : Coefficient.Comparison T.V.D
  j : T.fieldOf ≃+* R.fieldOf
  ξ : R.fieldOf
  primitive : IsPrimitiveRoot ξ D.m
  coefficients : letI := Valued.mk' C.A.valuation
    U.coefficients T.iota j.toRingHom
  weights : FermatGrading U R.iota (RingHom.id R.fieldOf) (R.extended J) e ζ ξ
  counts : Counts (base T.V) j.toRingHom (base R.V) (RingHom.id R.fieldOf)
    (T.fibre J) (R.fibre J)

end Lattice

end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.ProjectorsFromPoint
section



/-! # All projected realizations over a point from its two coefficient lattices -/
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
    {ι k : Type u} [Fintype ι] [LinearOrder ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

namespace Lattice
omit [Algebra L H]
variable (T : Lattice δ pr D ι k p) (J : Path δ pr Q')
    {φ : H →+* ℂ} {x : GK H} {σ : GK K →* GK K}

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
  RelativeFrobenius Coefficient
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    (R : Lattice δ pr D ι k₁ ℓ) {ζ : K} {e : ι ≃ Index D.r}
    {U : Parameters.{u}} {Λ : CoefficientTheory.{u}}


variable {A B : Type u} [Field A] [Field B] [NumberField A] [NumberField B]
    [Algebra H A] [Algebra K B] [Algebra A B]
    {X : FieldView H A} {Y : FieldView K B} {Q₂ : FieldView A B}
    {y : GK A} {ψ : A →+* ℂ}

variable {T J R}
omit [NumberField L] in
theorem MatchingData.projectors (m : MatchingData T J R U e ζ)
    (hU : U.restricts) (hz : IsPrimitiveRoot ζ D.m)
    (hs : ∀ y, Q'.emb (Y.emb y) = X.emb (Q₂.emb y)) (hy : RealLift ψ y) (he : X.emb y = x) :
    PairedProjectors p U Q₂ y (fun g ↦ T.system.mat (J.j (Q'.emb (Y.emb g))))
      (T.system.mat (J.j x)) e (algebraMap K B ζ) R.κ (base R.V) ((R.fibre J).comp Y.emb) := by
  obtain ⟨z,hz',hw⟩ := m.weights.over hU hz m.primitive Y
  refine .pair (RingHom.id R.fieldOf) m.ξ m.primitive z hz' hw ?_
  intro τ ht
  letI := Valued.mk' m.C.A.valuation
  refine ⟨T.projection_over J hs hy he ht (Coefficient.adic m.C) m.coefficients ?_⟩
  exact m.counts.extend Y

end Lattice

end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.DeckGenerators
section




/-! # Integral geometric monodromy on the cover of the three-punctured line -/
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

open OrderedFlag Coefficient
variable {e : ι ≃ Index D.r} {T : Lattice δ pr D ι k p}

structure Generators (pr : Γ →* GK L) where
  Δ : Type u
  [group : Group Δ]
  Z : Type u
  [deck : Group Z]
  a : Δ
  b : Δ
  w : Δ →* Z
  winding : w a = w b
  loops : Subgroup.closure {a,b} = ⊤
  j : w.ker →* Γ
  trivial : ∀ t, pr (j t) = 1
  dense : (pr.ker : Set Γ) ⊆ closure (j.range : Set Γ)

attribute [instance] Generators.group Generators.deck

/-- Here b is the inverse of a loop at zero. The root for b is the
inverse of the one used to define the character. -/
structure Monodromy (A : Generators pr) (T : Lattice δ pr D ι k p) (e : ι ≃ Index D.r) where
  ξ : T.V.Dˣ
  primitive : IsPrimitiveRoot ξ D.m
  r : A.Δ →* GL ι T.V.D
  transport : ∀ t : A.w.ker, T.pair.top (A.j t) = r t.val
  local_data : D.LocalMonodromy e (algebraMap T.V.D (Closure T.V.D)) ξ⁻¹ (r A.a) (r A.b)

end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.MonodromyFibre
section


/-! # Reduction of monodromy and the coefficient orientation at the three punctures -/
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

open OrderedFlag Coefficient
variable {e : ι ≃ Index D.r} {T : Lattice δ pr D ι k p}

variable {A : Generators pr} (W : Monodromy A T e) {ℓ : ℕ} [Fact ℓ.Prime]
    {k₁ : Type u} [Field k₁] {R : Lattice δ pr D ι k₁ ℓ} (W' : Monodromy A R e)

namespace Monodromy

def root := inc T.V W.ξ.val

omit [NumberField L] in
theorem primitive_root : IsPrimitiveRoot W.root D.m :=
  (IsPrimitiveRoot.coe_units_iff.mpr W.primitive).map_of_injective
    (IsFractionRing.injective T.V.D (FractionRing T.V.D))

def geometric (h : (D.m : k) ≠ 0) : GeometricFibre D ι k A.a A.b where
  e := e
  R := T.V.D
  L := Closure T.V.D
  f := algebraMap T.V.D _
  inj := closure_injective T.V.D
  q := T.red
  prime := h
  ζ := W.ξ⁻¹
  primitive := W.primitive.inv
  system := W.r
  local_data := W.local_data

omit [NumberField L] in
theorem comparison (h : (D.m : k) ≠ 0) (t : A.w.ker) :
    T.system.mat (A.j t) = (W.geometric h).r t.val :=
  congrArg (GeneralLinearGroup.map T.red) (W.transport t)

end Monodromy

end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.PunctureComparison
section


/-! # Two integral actions reduce on exactly the same geometric loops -/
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

open OrderedFlag Coefficient
variable {e : ι ≃ Index D.r} {T : Lattice δ pr D ι k p}

variable {A : Generators pr} (W : Monodromy A T e) {ℓ : ℕ} [Fact ℓ.Prime]
    {k₁ : Type u} [Field k₁] {R : Lattice δ pr D ι k₁ ℓ} (W' : Monodromy A R e)

def punctures (h : (D.m : k) ≠ 0) (h' : (D.m : k₁) ≠ 0) :
    Comparison.Punctures D pr T.system R.system where
  Δ := A.Δ
  Z := A.Z
  a := A.a
  b := A.b
  w := A.w
  winding := A.winding
  loops := A.loops
  j := A.j
  trivial := A.trivial
  dense := A.dense
  F := W.geometric h
  E := W'.geometric h'
  comparison t := ⟨W.comparison h t,W'.comparison h' t⟩

theorem unit_at_two (D : Numbers) (k : Type u) [Field k] [CharP k 2] :
    (D.m : k) ≠ 0 := by
  rw [Ne,CharP.cast_eq_zero_iff k 2]
  obtain ⟨j,hj⟩ := D.odd
  omega

theorem unit_at_auxiliary [CharP k ℓ] (h : D.m ∣ ℓ-1) : (D.m : k) ≠ 0 := by
  rw [Ne,CharP.cast_eq_zero_iff k ℓ]
  have hl := (Fact.out : ℓ.Prime).two_le
  intro hd
  have hn := Nat.le_of_dvd (show 0 < ℓ-1 by omega) (hd.trans h)
  omega

end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.GeneratorCharacterRoot
section



/-! # The projector uses the same root as the character at the Fermat point -/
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

open Coefficient OrderedFlag
variable {A : Generators pr} {e : ι ≃ Index D.r} {T : Lattice δ pr D ι k p}
    (M : Monodromy A T e)

namespace Monodromy

def characterRoot : (Closure T.V.D)ˣ :=
  Units.map ((base T.V).comp (inc T.V)).toMonoidHom M.ξ

omit [NumberField L] in
theorem characterRoot_primitive : IsPrimitiveRoot M.characterRoot D.m :=
  IsPrimitiveRoot.coe_units_iff.mp
    (M.primitive_root.map_of_injective (base T.V).injective)

end Monodromy

end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.LoopsOfTheThreePuncturedLine
section



/-! # Loops around zero, one and infinity on the line -/
noncomputable section
namespace BUFM.PositiveBG.CharacterPair.CyclicCover
open Matrix Module
universe u v
set_option maxHeartbeats 2400000
variable {m : ℕ} {G : Type u} [Group G]

abbrev Words := FreeGroup (ULift.{u} Bool)

def inverseZero : Words.{u} := FreeGroup.of ⟨false⟩
def atOne : Words.{u} := FreeGroup.of ⟨true⟩
def infinity : Words.{u} := atOne⁻¹ * inverseZero

def read (B C : G) : Words.{u} →* G :=
  FreeGroup.lift fun x ↦ if x.down then C else B

@[simp] theorem read_zero (B C : G) : read B C inverseZero = B := by
  unfold read inverseZero
  rw [FreeGroup.lift.of]
  rfl

@[simp] theorem read_one (B C : G) : read B C atOne = C := by
  unfold read atOne
  rw [FreeGroup.lift.of]
  rfl

theorem oriented : (inverseZero.{u})⁻¹ * atOne * infinity = 1 := by
  simp [infinity,mul_assoc]

theorem loop : inverseZero.{u} * infinity⁻¹ = atOne := by
  simp [infinity]

theorem generate : Subgroup.closure {infinity.{u},inverseZero} = ⊤ := by
  apply top_unique
  rw [← FreeGroup.closure_range_of (ULift.{u} Bool)]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨⟨b⟩,rfl⟩
  have h₀ : inverseZero.{u} ∈ Subgroup.closure {infinity,inverseZero} :=
    Subgroup.subset_closure (by simp)
  have hi : infinity.{u} ∈ Subgroup.closure {infinity,inverseZero} :=
    Subgroup.subset_closure (by simp)
  cases b
  · exact h₀
  · change atOne ∈ _
    rw [← loop]
    exact Subgroup.mul_mem _ h₀ (Subgroup.inv_mem _ hi)

abbrev Residue (m : ℕ) := Multiplicative (ULift.{u} (ZMod m))

def winding (m : ℕ) : Words.{u} →* Residue.{u} m :=
  read (.ofAdd ⟨1⟩) 1

@[simp] theorem at_infinity : winding.{u} m infinity = winding m inverseZero := by
  simp [winding,infinity]

theorem closed_after (m : ℕ) : winding.{u} m (infinity ^ m) = 1 := by
  rw [map_pow,at_infinity,winding,read_zero]
  apply Multiplicative.toAdd.injective
  apply ULift.ext
  change m • (1 : ZMod m) = 0
  simp
end BUFM.PositiveBG.CharacterPair.CyclicCover

end
end


-- Positive.LiftingAWordThroughThePowerMap
section


/-! # Lifting a word through the power map -/
noncomputable section
namespace BUFM.PositiveBG.CharacterPair.CyclicCover
open Matrix Module
universe u v
set_option maxHeartbeats 2400000
variable {m : ℕ} {G : Type u} [Group G]

variable (v : ZMod m → G)

def turn (m : ℕ) (G : Type u) : Equiv.Perm (ZMod m × G) where
  toFun x := (x.1 - 1,x.2)
  invFun x := (x.1 + 1,x.2)
  left_inv x := by simp
  right_inv x := by simp

def circle : Equiv.Perm (ZMod m × G) where
  toFun x := (x.1,v x.1 * x.2)
  invFun x := (x.1,(v x.1)⁻¹ * x.2)
  left_inv x := by simp
  right_inv x := by simp

def lift : Words.{u} →* Equiv.Perm (ZMod m × G) :=
  read (turn m G) (circle v)

theorem word_induction {P : Words.{u} → Prop}
    (h1 : P 1) (hb : P inverseZero) (hc : P atOne)
    (hi : ∀ x, P x → P x⁻¹)
    (hm : ∀ x y, P x → P y → P (x*y)) (x : Words.{u}) : P x := by
  refine FreeGroup.induction_on (C:=P) x h1 ?_ (fun _ ↦ hi _) hm
  rintro ⟨b⟩
  cases b
  · exact hb
  · exact hc

def offset (m : ℕ) (x : Words.{u}) : ZMod m := (winding m x).toAdd.down

theorem offset_mul (x y : Words.{u}) : offset m (x*y) = offset m x + offset m y := by
  unfold offset
  rw [map_mul]
  rfl

theorem offset_inv (x : Words.{u}) : offset m x⁻¹ = -offset m x := by
  unfold offset
  rw [map_inv]
  rfl

theorem sheet (x : Words.{u}) (y : ZMod m × G) :
    (lift v x y).1 = y.1 - offset m x := by
  induction x using word_induction generalizing y with
  | h1 => simp [offset]
  | hb => rw [lift,read_zero,offset,winding,read_zero]; rfl
  | hc => rw [lift,read_one,offset,winding,read_one];exact (sub_zero _).symm
  | hi x ih =>
    have h := ih (lift v x⁻¹ y)
    rw [map_inv,Equiv.Perm.apply_inv_self] at h
    rw [offset_inv,sub_neg_eq_add,map_inv]
    exact (eq_sub_iff_add_eq.mp h).symm
  | hm x z hx hy =>
    rw [map_mul,Equiv.Perm.mul_apply,hx,hy,offset_mul,sub_sub,add_comm (offset m z)]
end BUFM.PositiveBG.CharacterPair.CyclicCover

end
end


-- Positive.ReadingTheLiftOfAClosedWord
section


/-! # The lifted action on the fibre at zero -/
noncomputable section
namespace BUFM.PositiveBG.CharacterPair.CyclicCover
open Matrix Module
universe u v
set_option maxHeartbeats 2400000
variable {m : ℕ} {G : Type u} [Group G]

variable (v : ZMod m → G)

def right (g : G) (y : ZMod m × G) := (y.1,y.2*g)

theorem right_action (x : Words.{u}) (y : ZMod m × G) (g : G) :
    lift v x (right g y) = right g (lift v x y) := by
  induction x using word_induction generalizing y with
  | h1 => simp
  | hb => rw [lift,read_zero];rfl
  | hc => rw [lift,read_one];exact Prod.ext rfl (mul_assoc _ _ _).symm
  | hi x ih =>
    rw [map_inv]
    apply (lift v x).injective
    rw [Equiv.Perm.apply_inv_self,ih,Equiv.Perm.apply_inv_self]
  | hm x z hx hz =>
    rw [map_mul,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,hz,hx]

abbrev Cover (m : ℕ) := (winding.{u} m).ker

theorem closed_lift (x : Cover.{u} m) (g : G) :
    lift v x.val (0,g) = (0,(lift v x.val (0,1)).2 * g) := by
  have h := right_action v x.val (0,1) g
  have he : winding m x.val = 1 := x.property
  rw [right,right,sheet,offset,he] at h
  change lift v x.val (0,1 * g) = ((0:ZMod m) - 0,_) at h
  rwa [sub_zero,one_mul] at h

def transport : Cover.{u} m →* G where
  toFun x := (lift v x.val (0,1)).2
  map_one' := by simp
  map_mul' x y := by
    rw [Subgroup.coe_mul,map_mul,Equiv.Perm.mul_apply,closed_lift v y,closed_lift v x,mul_one]
end BUFM.PositiveBG.CharacterPair.CyclicCover

end
end


-- Positive.TheCirclesAboveTheBranchValueOne
section


/-! # The lifted circles about the roots of unity -/
noncomputable section
namespace BUFM.PositiveBG.CharacterPair.CyclicCover
open Matrix Module
universe u v
set_option maxHeartbeats 2400000
variable {m : ℕ} {G : Type u} [Group G]

variable (v : ZMod m → G)

def small (m n : ℕ) : Cover.{u} m :=
  ⟨inverseZero ^ n * atOne * (inverseZero ^ n)⁻¹,by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv]
    have hh : winding.{u} m atOne = 1 := read_one _ _
    rw [hh,mul_one,mul_inv_cancel]⟩

theorem shift (n : ℕ) (i : ZMod m) (g : G) :
    lift v (inverseZero ^ n) (i,g) = (i - n,g) := by
  induction n with
  | zero => simp
  | succ n h =>
    rw [pow_succ',map_mul,Equiv.Perm.mul_apply,h,lift,read_zero,Nat.cast_succ,← sub_sub]
    rfl

theorem shift_back (n : ℕ) (i : ZMod m) (g : G) :
    lift v (inverseZero ^ n)⁻¹ (i,g) = (i + n,g) := by
  rw [map_inv]
  apply (lift v (inverseZero ^ n)).injective
  rw [Equiv.Perm.apply_inv_self,shift,add_sub_cancel_right]

theorem around_root (n : ℕ) : transport v (small m n) = v (n : ZMod m) := by
  change (lift v (inverseZero ^ n * atOne * (inverseZero ^ n)⁻¹) (0,1)).2 = _
  rw [map_mul,map_mul,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,shift_back,zero_add]
  have hc : lift v atOne = circle v := read_one _ _
  rw [hc]
  change (lift v (inverseZero ^ n) ((n : ZMod m),v n * 1)).2 = _
  rw [shift,mul_one]

theorem generators [NeZero m] : Set.range v ⊆ ((transport v).range : Set G) := by
  rintro _ ⟨i,rfl⟩
  exact ⟨small m i.val,by rw [around_root,ZMod.natCast_zmod_val]⟩

def aboutZero (m : ℕ) : Cover.{u} m :=
  ⟨inverseZero ^ m,by
    rw [MonoidHom.mem_ker, map_pow,← at_infinity,← map_pow,closed_after]⟩

theorem filled : transport v (aboutZero m) = 1 := by
  change (lift v (inverseZero ^ m) (0,1)).2 = 1
  rw [shift]
end BUFM.PositiveBG.CharacterPair.CyclicCover

end
end
