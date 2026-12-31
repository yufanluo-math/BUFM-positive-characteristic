import CoreBatch10430
import CoreBatch10391
import CoreBatch10396
import CoreBatch10401
import CoreBatch10409
import CoreBatch10048
import CoreBatch10341
import CoreBatch10387
import CoreBatch10375
import CoreBatch10272
import CoreBatch00297


-- Positive.TheIntegralGradingForEverySection
section



/-! # The complete integer grading on all smooth sections -/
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

def integerFibrePeriods (Φ : RationalTheory.{u}) (hn : Nonreal N) (P : LinePaths pr D.m)
    (T : IntegralStalk X (quadraticSign Q d) p) : Prop :=
  ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [IsGalois L H] [Algebra N K] [Algebra H K] [Algebra L K]
    [IsScalarTower L H K] [IsScalarTower L N K]
    (w : FieldView L H) (Q' : FieldView H K),
    RealBase H → finrank H K = 2 →
    ∀ hs : FieldView.Rigidity.Constants Q w Q',
    ∀ (t : H) (ht : t ^ D.m ≠ 1),
      letI := matrixOrder ι
      let J := sectionAt P Q d hn w (FieldView.Rigidity.vertical hs) Q' hs.restriction t ht
      T.rationalSmooth J Φ (algebraMap H K t) ∧
        ∀ {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
          {ξ : V.Dˣ} (hx : IsPrimitiveRoot ξ D.m),
        T.rationalHodge J (algebraMap N K ζ) κ hx ∧
        T.integerSubspaces J Φ κ hx (algebraMap H K t)

omit [NumberField N] in
theorem integerFibrePeriods.fields {T : IntegralStalk X (quadraticSign Q d) p}
    (h : T.integerFibrePeriods Φ hn P) : T.fieldFibrePeriods Φ hn P := by
  intro H K _ _ _ _ _ _ _ _ _ _ _ w Q' hr hd hs t ht
  obtain ⟨ha,hb⟩ := h w Q' hr hd hs t ht
  refine ⟨ha,?_⟩
  intro V _ κ ξ hx
  obtain ⟨hu,hv⟩ := hb κ hx
  exact ⟨hu,hv.fields⟩

end IntegralStalk
end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.FunctorialRationalMapsAfterConstantExtensions
section



/-! # Rational comparison and the maps on subobjects -/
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

def functorialFibrePeriods (Φ : RationalTheory.{u}) (hn : Nonreal N) (P : LinePaths pr D.m)
    (T : IntegralStalk X (quadraticSign Q d) p) : Prop :=
  ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [IsGalois L H] [Algebra N K] [Algebra H K] [Algebra L K]
    [IsScalarTower L H K] [IsScalarTower L N K]
    (w : FieldView L H) (Q' : FieldView H K),
    RealBase H → finrank H K = 2 →
    ∀ hs : FieldView.Rigidity.Constants Q w Q',
    ∀ (t : H) (ht : t ^ D.m ≠ 1),
      letI := matrixOrder ι
      let J := sectionAt P Q d hn w (FieldView.Rigidity.vertical hs) Q' hs.restriction t ht
      T.rationalSmooth J Φ (algebraMap H K t) ∧
        ∀ {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] ≃+* V.D)
          {ξ : V.Dˣ} (hx : IsPrimitiveRoot ξ D.m),
        T.rationalHodge J (algebraMap N K ζ) κ hx ∧
        T.functorialSubspaces J Φ κ hx (algebraMap H K t)

omit [NumberField N] in
theorem functorialFibrePeriods.integer {T : IntegralStalk X (quadraticSign Q d) p}
    (h : T.functorialFibrePeriods Φ hn P) : T.integerFibrePeriods Φ hn P := by
  intro H K _ _ _ _ _ _ _ _ _ _ _ w Q' hr hd hs t ht
  obtain ⟨ha,hb⟩ := h w Q' hr hd hs t ht
  refine ⟨ha,?_⟩
  intro V _ κ ξ hx
  obtain ⟨hu,hv⟩ := hb κ hx
  exact ⟨hu,hv.integer⟩

end IntegralStalk
end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.TheSameComparisonForEveryPairOfFermatFrames
section


/-! # The comparison for arbitrary frames from one over a finite extension -/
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
namespace CommonFibre
variable (X : CommonFibre p e E)
    {W : Type u} [Fintype W] [DecidableEq W]
    {r : G → Matrix W W E} {u : symmetry (labels D e) E →* Matrix W W E}
    {ε : G →* Eˣ}

open Weil.Splitting
variable [IsAlgClosed E]

open Weil.Splitting.CrystalInput


open Coefficients

theorem finiteComparison.all [Algebra ℚ_[p] E] [IsAlgClosure ℚ_[p] E]
    {Z : Crystalline.RationalPeriods ℚ_[p] G}
    (h : X.finiteComparison Z u r ε)
    (hr : ∀ (B : IntermediateField ℚ_[p] E) g, entries (r g) ⊆ B)
    (hε : ∀ (B : IntermediateField ℚ_[p] E) g, (ε g).val ∈ B) :
    X.functorialAtFermat Z u r ε := by
  intro c l J _ _ P F V hV d k a ha W hd
  obtain ⟨B,hf,hg,hB⟩ := one_field X P F a (K := ℚ_[p])
  obtain ⟨A,hA,ht⟩ := DefinedOver.restrict X P F a hB (hr B) (hε B) V hV k
  obtain ⟨C,Y,hq,hy⟩ := h c l P F d k a ha hd B hB A hA
  exact ⟨C,Y,hq,ResidueData.byExtension.maps Y hy ht⟩

end CommonFibre
end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.TheCoordinateAtOneEmbeddingOfTheUnramifiedField
section


/-! # The distinguished embedding and the two scalar actions -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput
open Matrix Module
open scoped TensorProduct Classical
open BUFM.Dwork.DualPair.Integral
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 410000
namespace Projected
variable {F E W J G : Type u} [Field F] [Field E] 
    [Fintype W] [DecidableEq W]
    {A : Matrix W W F} {I H S : Type u} [Fintype I] [DecidableEq I]
    [CommGroup H] [Fintype H] {r : H →* Matrix W W F} {b : I → (H →* Fˣ)}
open BUFM.Dwork.DualPair.Integral.Bundle BUFM.PositiveBG.AtCoefficient

open BUFM.Jacquet Unramified CyclicCoordinates BUFM.PositiveBG.Crystalline
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.ComparisonMaps
variable {p q n : ℕ} [Fact p.Prime] [Algebra ℚ_[p] F]
    {ν : Slope F q} {Ψ : Matrix W W F} {k : ℤ}
    {D₀ : S → ℤ → Submodule F (space F A)}



open Evaluation
variable {R : Matrix W W ℚ_[p]} {a : S → ℕ}

namespace TensorFibre
variable (M : TensorFibre p ν A R a D₀ k)

def z : M.V →+ (W → M.E) where
  toFun x := atPair M.ι (AlgHom.id ℚ_[p] M.E) ∘ M.coord x
  map_zero' := by ext i; simp only [map_zero,Pi.zero_apply,Function.comp_apply]
  map_add' x y := by ext i; simp only [map_add,Pi.add_apply,Function.comp_apply]

theorem scalar (t : M.K) (u : M.E) (x : M.V) :
    M.z ((t ⊗ₜ[ℚ_[p]] u) • x) = (u * M.ι t) • M.z x := by
  change atPair M.ι (AlgHom.id _ _) ∘ M.coord _ = _ • (atPair M.ι (AlgHom.id _ _) ∘ M.coord _)
  rw [map_smul]
  ext i
  simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul,map_mul,tensor,AlgHom.id_apply]
  rw [mul_comm u]

theorem conjugate (γ : M.E →ₐ[ℚ_[p]] F) (x : M.V) :
    γ ∘ M.z x = atPair (γ.comp M.ι) γ ∘ M.coord x :=
  funext fun i ↦ composed γ M.ι (M.coord x i)

theorem fixed_rationals (i : S × M.J) (x : ℚ_[p]) :
    M.τ i (algebraMap ℚ_[p] F x) = algebraMap ℚ_[p] F x := by
  rw [IsScalarTower.algebraMap_apply ℚ_[p] M.E F,← M.extend,(M.σ i).commutes]
  exact IsScalarTower.algebraMap_apply ℚ_[p] M.E F x

end TensorFibre
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.TheLinearPeriodOfTheSemilinearCrystal
section


/-! # Linearity of the residue-degree iterate from semilinearity alone -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput
open Matrix Module
open scoped TensorProduct Classical
open BUFM.Dwork.DualPair.Integral
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 410000
namespace Projected
variable {F E W J G : Type u} [Field F] [Field E] 
    [Fintype W] [DecidableEq W]
    {A : Matrix W W F} {I H S : Type u} [Fintype I] [DecidableEq I]
    [CommGroup H] [Fintype H] {r : H →* Matrix W W F} {b : I → (H →* Fˣ)}
open BUFM.Dwork.DualPair.Integral.Bundle BUFM.PositiveBG.AtCoefficient

open BUFM.Jacquet Unramified CyclicCoordinates BUFM.PositiveBG.Crystalline
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.ComparisonMaps
variable {p q n : ℕ} [Fact p.Prime] [Algebra ℚ_[p] F]
    {ν : Slope F q} {Ψ : Matrix W W F} {k : ℤ}
    {D₀ : S → ℤ → Submodule F (space F A)}



open Evaluation
variable {R : Matrix W W ℚ_[p]} {a : S → ℕ}

namespace TensorFibre
variable (M : TensorFibre p ν A R a D₀ k)

theorem multiply (t : M.K) (x : M.V) : M.φ (t • x) = M.φ₀ t • M.φ x := by
  have h (t : M.K) (x : M.V) : (t ⊗ₜ[ℚ_[p]] (1:M.E)) • x = t • x := by
    change (algebraMap M.K (M.K ⊗[ℚ_[p]] M.E) t) • x = t • x
    rw [algebraMap_smul]
  rw [← h,M.semilinear,h]

theorem power_smul (n : ℕ) (t : M.K) (x : M.V) :
    M.φ^[n] (t • x) = (M.φ₀ ^ n) t • M.φ^[n] x := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ',Function.iterate_succ_apply',ih,M.multiply,Function.iterate_succ_apply']
    rfl

theorem order_pow : M.φ₀ ^ M.f = 1 := M.order ▸ pow_orderOf_eq_one M.φ₀

def linear : M.V →ₗ[M.K] M.V where
  toFun := M.φ^[M.f]
  map_add' x y := by
    generalize M.f = m
    induction m with
    | zero => rfl
    | succ m ih => simp only [Function.iterate_succ_apply',ih,M.plus]
  map_smul' t x := by rw [M.power_smul,M.order_pow]; rfl

end TensorFibre
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.TheResidueOperatorAndEveryOtherComponentFromOneStep
section



/-! # The twisted residue operator and every intermediate coordinate -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput
open Matrix Module
open scoped TensorProduct Classical
open BUFM.Dwork.DualPair.Integral
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 410000
namespace Projected
variable {F E W J G : Type u} [Field F] [Field E] 
    [Fintype W] [DecidableEq W]
    {A : Matrix W W F} {I H S : Type u} [Fintype I] [DecidableEq I]
    [CommGroup H] [Fintype H] {r : H →* Matrix W W F} {b : I → (H →* Fˣ)}
open BUFM.Dwork.DualPair.Integral.Bundle BUFM.PositiveBG.AtCoefficient

open BUFM.Jacquet Unramified CyclicCoordinates BUFM.PositiveBG.Crystalline
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.ComparisonMaps
variable {p q n : ℕ} [Fact p.Prime] [Algebra ℚ_[p] F]
    {ν : Slope F q} {Ψ : Matrix W W F} {k : ℤ}
    {D₀ : S → ℤ → Submodule F (space F A)}



open Evaluation
variable {R : Matrix W W ℚ_[p]} {a : S → ℕ}

namespace TensorFibre
variable (M : TensorFibre p ν A R a D₀ k)

theorem period (hq : q = p ^ M.f) (x : M.V) :
    algebraMap M.E F ∘ M.z (M.φ^[M.f] x) =
      (((q:F)^k) • ((algebraMap ℚ_[p] F).mapMatrix R ^ M.f)) *ᵥ
        (algebraMap M.E F ∘ M.z x) := by
  let γ := IsScalarTower.toAlgHom ℚ_[p] M.E F
  change γ ∘ M.z _ = _ *ᵥ (γ ∘ M.z x)
  rw [M.conjugate,M.conjugate,smul_mulVec_assoc,congrArg (fun n : ℕ ↦ (n:F)) hq]
  exact Evaluation.period _ _ _ _ M.nextCoord _ M.order_pow x

theorem at_selected (i : S × M.J) (b : Fin M.f)
    (h : ∀ t, M.σ i (M.ι ((M.φ₀ ^ b.val) t)) = algebraMap M.K F t) :
    b.val = a i.1 := by
  apply pow_injOn_Iio_orderOf (x:=M.φ₀)
  · rw [M.order]; exact b.isLt
  · rw [M.order]; exact (M.select i).1
  · ext t
    apply M.ι.injective
    apply (M.σ i).injective
    exact (h t).trans ((M.select i).2 t).symm

theorem conjugate_iterate (x : M.V) (i : S × M.J) (b : Fin M.f)
    (h : ∀ t, M.σ i (M.ι ((M.φ₀ ^ b.val) t)) = algebraMap M.K F t) :
    M.σ i ∘ M.z (M.φ^[b.val] x) =
      ((p:F)^k)^(a i.1) • (((algebraMap ℚ_[p] F).mapMatrix R)^(a i.1) *ᵥ
        (M.split (1 ⊗ₜ[M.L] (1 ⊗ₜ[M.K] x)) i).val) := by
  have e : ((M.σ i).comp M.ι).comp (M.φ₀ ^ b.val).toAlgHom =
      IsScalarTower.toAlgHom ℚ_[p] M.K F := AlgHom.ext h
  rw [M.conjugate,Evaluation.iterate _ _ _ _ M.nextCoord,e,
    M.at_selected i b h,M.components]

end TensorFibre
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.TheTransformedSplittingInTheFilteredTensorProduct
section



/-! # The transported splitting with every integer filtration index -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput
open Matrix Module
open scoped TensorProduct Classical
open BUFM.Dwork.DualPair.Integral
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 410000
namespace Projected
variable {F E W J G : Type u} [Field F] [Field E] 
    [Fintype W] [DecidableEq W]
    {A : Matrix W W F} {I H S : Type u} [Fintype I] [DecidableEq I]
    [CommGroup H] [Fintype H] {r : H →* Matrix W W F} {b : I → (H →* Fˣ)}
open BUFM.Dwork.DualPair.Integral.Bundle BUFM.PositiveBG.AtCoefficient

open BUFM.Jacquet Unramified CyclicCoordinates BUFM.PositiveBG.Crystalline
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.ComparisonMaps
variable {p q n : ℕ} [Fact p.Prime] [Algebra ℚ_[p] F]
    {ν : Slope F q} {Ψ : Matrix W W F} {k : ℤ}
    {D₀ : S → ℤ → Submodule F (space F A)}



open Evaluation
variable {R : Matrix W W ℚ_[p]} {a : S → ℕ}

namespace TensorFibre
variable (M : TensorFibre p ν A R a D₀ k)

open Rotation
variable [CharZero F] {U : Matrix W W F} (hR : (algebraMap ℚ_[p] F).mapMatrix R = U)
    (hu : IsUnit U) (hc : Commute U A) (hτ : ∀ i, U.map (M.τ i) = U)
    {D₁ : S → ℤ → Submodule F (space F A)}
    (hD : ∀ s j (x y : space F A), y.val = U^(a s) *ᵥ x.val → (y ∈ D₁ s j ↔ x ∈ D₀ s j))
    (hq : q = p ^ M.f) (hΨ : Ψ = U ^ M.f)

omit [Algebra ℚ_[p] F] in
theorem twist_unit (k : ℤ) : (p : F)^k ≠ 0 :=
  zpow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

def changed := M.split.trans (moveAll hu hc M.τ hτ (twist_unit (F:=F) (p:=p) k) a)

include hD in
theorem levels_iff' (j : ℤ) (x : F ⊗[M.L] (M.L ⊗[M.K] M.V)) :
    x ∈ (M.fil j).baseChange F ↔ levels A M.τ D₁ (j-k) (M.changed hu hc hτ x) :=
  (M.filtration j x).trans
    (membership hu hc M.τ hτ (twist_unit (F:=F) k) a hD (j-k) (M.split x)).symm

include hR in
theorem coordinate (x : M.V) (i : S × M.J) (b : Fin M.f)
    (h : ∀ t : M.K, M.σ i (M.ι ((M.φ₀ ^ b.val) t)) = algebraMap M.K F t) :
    (M.changed hu hc hτ (1 ⊗ₜ[M.L] (1 ⊗ₜ[M.K] x)) i).val =
      M.σ i ∘ M.z (M.φ^[b.val] x) := by
  rw [M.conjugate_iterate x i b h,hR]
  exact moveAll_apply hu hc M.τ hτ (twist_unit (F:=F) (p:=p) k) a (M.split _) i

end TensorFibre
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.ReconstructingTheProjectedFibreFromTheTensorCrystal
section



/-! # The residue operator, embeddings and full filtration of the projected comparison -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput
open Matrix Module
open scoped TensorProduct Classical
open BUFM.Dwork.DualPair.Integral
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 410000
namespace Projected
variable {F E W J G : Type u} [Field F] [Field E] 
    [Fintype W] [DecidableEq W]
    {A : Matrix W W F} {I H S : Type u} [Fintype I] [DecidableEq I]
    [CommGroup H] [Fintype H] {r : H →* Matrix W W F} {b : I → (H →* Fˣ)}
open BUFM.Dwork.DualPair.Integral.Bundle BUFM.PositiveBG.AtCoefficient

open BUFM.Jacquet Unramified CyclicCoordinates BUFM.PositiveBG.Crystalline
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.ComparisonMaps
variable {p q n : ℕ} [Fact p.Prime] [Algebra ℚ_[p] F]
    {ν : Slope F q} {Ψ : Matrix W W F} {k : ℤ}
    {D₀ : S → ℤ → Submodule F (space F A)}



open Evaluation
variable {R : Matrix W W ℚ_[p]} {a : S → ℕ}

namespace TensorFibre
variable (M : TensorFibre p ν A R a D₀ k)

open Rotation
variable [CharZero F] {U : Matrix W W F} (hR : (algebraMap ℚ_[p] F).mapMatrix R = U)
    (hu : IsUnit U) (hc : Commute U A) (hτ : ∀ i, U.map (M.τ i) = U)
    {D₁ : S → ℤ → Submodule F (space F A)}
    (hD : ∀ s j (x y : space F A), y.val = U^(a s) *ᵥ x.val → (y ∈ D₁ s j ↔ x ∈ D₀ s j))
    (hq : q = p ^ M.f) (hΨ : Ψ = U ^ M.f)

def based : Fibre p ν A (((q:F) ^ k) • Ψ) D₁ k where
  labels := M.labels
  K := M.K
  L := M.L
  E := M.E
  ι := M.ι
  f := M.f
  residue := M.residue
  degree := M.degree
  φ₀ := M.φ₀
  order := M.order
  V := M.V
  φ := M.φ
  inj := M.inj
  plus := M.plus
  semilinear := M.semilinear
  t := M.linear
  power _ := rfl
  z := M.z
  image := M.image
  scalar := M.scalar
  frobenius x := by
    rw [hΨ,← hR]
    exact M.period hq x
  J := M.J
  τ := M.τ
  isometric := M.isometric
  σ := M.σ
  extend := M.extend
  fil j := M.fil j
  split := M.changed hu hc hτ
  filtration j := M.levels_iff' hu hc hτ hD j
  components := M.coordinate hR hu hc hτ

def steps : (M.based hR hu hc hτ hD hq hΨ).IntegralSteps where
  step := M.fil
  atNat _ := rfl
  comparison := M.levels_iff' hu hc hτ hD

end TensorFibre
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.ComparisonWithTheProjectedCrystalInTheNewCoordinates
section



/-! # Passage to Frobenius coordinates without changing either rational comparison map -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting.CrystalInput
open Matrix Module
open scoped TensorProduct Classical
open BUFM.Dwork.DualPair.Integral
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 410000
namespace Projected
variable {F E W J G : Type u} [Field F] [Field E] 
    [Fintype W] [DecidableEq W]
    {A : Matrix W W F} {I H S : Type u} [Fintype I] [DecidableEq I]
    [CommGroup H] [Fintype H] {r : H →* Matrix W W F} {b : I → (H →* Fˣ)}
open BUFM.Dwork.DualPair.Integral.Bundle BUFM.PositiveBG.AtCoefficient

open BUFM.Jacquet Unramified CyclicCoordinates BUFM.PositiveBG.Crystalline
open BUFM.Periods.Weil.RationalDescent BUFM.Periods.Weil.RationalDescent.ComparisonMaps
variable {p q n : ℕ} [Fact p.Prime] [Algebra ℚ_[p] F]
    {ν : Slope F q} {Ψ : Matrix W W F} {k : ℤ}
    {D₀ : S → ℤ → Submodule F (space F A)}



open Evaluation
variable {R : Matrix W W ℚ_[p]} {a : S → ℕ}

namespace TensorFibre
variable (M : TensorFibre p ν A R a D₀ k)

open Rotation
variable [CharZero F] {U : Matrix W W F} (hR : (algebraMap ℚ_[p] F).mapMatrix R = U)
    (hu : IsUnit U) (hc : Commute U A) (hτ : ∀ i, U.map (M.τ i) = U)
    {D₁ : S → ℤ → Submodule F (space F A)}
    (hD : ∀ s j (x y : space F A), y.val = U^(a s) *ᵥ x.val → (y ∈ D₁ s j ↔ x ∈ D₀ s j))
    (hq : q = p ^ M.f) (hΨ : Ψ = U ^ M.f)

variable [Group G] {W' : Type u} [Fintype W']

theorem projection (Z : RationalPeriods ℚ_[p] G) (B : IntermediateField ℚ_[p] F)
    (N : Matrix W' W' F) (s : G → Matrix W' W' F) (χ : G → F)
    (h : M.comparison Z B N s χ) :
    (M.based hR hu hc hτ hD hq hΨ).fullProjection Z B N s χ := by
  obtain ⟨ι₀,j,hj,h⟩ := h
  refine ⟨ι₀,j,hj,?_⟩
  letI := (Z.j.comp ι₀.toAlgHom).toRingHom.toAlgebra
  obtain ⟨T,hT,⟨P⟩⟩ := h
  letI : Algebra (M.based hR hu hc hτ hD hq hΨ).K Z.R :=
    (Z.j.comp ι₀.toAlgHom).toRingHom.toAlgebra
  exact ⟨T,hT,M.steps hR hu hc hτ hD hq hΨ,
    ⟨⟨P.e,P.coefficients,P.galois,P.admissible,P.subrepresentation⟩⟩⟩

end TensorFibre
end Projected
end BUFM.Periods.Weil.Splitting.CrystalInput

end
end


-- Positive.TransportOfTheCanonicalFamilyAtEmptyLevel
section



/-! # The canonical definite group away from its marked set -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Primes Reduction NumberField
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {p : ℕ}

open scoped Multiplicative
open IsDedekindDomain Topology Filter
set_option synthInstance.maxHeartbeats 260000

open Completions Hermitian
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {c : L ≃ₐ[K] L} {J : FieldView K L}
set_option maxHeartbeats 3200000

open Control DescentPrime
namespace Definite
variable {T : Type u} {S : Set (Place K)} {C : Catalogue S T} {ℓ : ℕ}
    {E : Arithmetic.{u}} {A : Admissible J S ℓ} [IsGalois K L]


open ChangeBasis
variable {κ : Type u} [Fintype κ] [LinearOrder κ]

def changeAway (E : Arithmetic.{u}) (C : Catalogue S T) (A : Admissible J S ℓ) (e : ι ≃ κ)
    (v : Place K) (hv : v ∉ S) :
    Reindex e (canonical E C A ι v) (canonical E C A κ v) := by
  classical
  unfold canonical factors
  rw [dif_neg hv,dif_neg hv]
  by_cases h : SplitAt J v
  · rw [dif_pos h,dif_pos h]
    exact changeSplit e (nontrivial A) hv h
  · rw [dif_neg h,dif_neg h]
    exact changeInert e (nontrivial A) h

end Definite

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.TheChangeOfPresentationOnAdelicPointsAndRationalPoints
section




/-! # The adelic isomorphism identifies the diagonally embedded rational groups -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Primes Reduction NumberField
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {p : ℕ}

open scoped Multiplicative
open IsDedekindDomain Topology Filter
set_option synthInstance.maxHeartbeats 260000

open Completions Hermitian
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {c : L ≃ₐ[K] L} {J : FieldView K L}
set_option maxHeartbeats 3200000

open Control DescentPrime
namespace Definite
variable {T : Type u} {S : Set (Place K)} {C : Catalogue S T} {ℓ : ℕ}
    {E : Arithmetic.{u}} {A : Admissible J S ℓ} [IsGalois K L]


open ChangeBasis
variable {κ : Type u} [Fintype κ] [LinearOrder κ]

open Adeles
variable (E) (C₀ : Catalogue (∅ : Set (Place K)) T) (A₀ : Admissible J ∅ ℓ) (e : ι ≃ κ)

def renameFactors : Bundle.Transition (canonical E C₀ A₀ ι).bundle
    (canonical E C₀ A₀ κ).bundle where
  e v :=
    let U := changeAway E C₀ A₀ e v (by simp)
    { toMulEquiv := U.toMul
      continuous_toFun := U.cont
      continuous_invFun := U.back }
  good := Eventually.of_forall fun v ↦ (changeAway E C₀ A₀ e v (by simp)).compact

theorem rename_diagonal (g) :
    (renameFactors E C₀ A₀ e).change ((canonical E C₀ A₀ ι).diagonal g) =
      (canonical E C₀ A₀ κ).diagonal (unitary e (involution A₀).toRingEquiv g) :=
  (canonical E C₀ A₀ κ).bundle.eq fun v ↦ (changeAway E C₀ A₀ e v (by simp)).rational g

theorem rename_rational (g : (canonical E C₀ A₀ ι).bundle.H) :
    (renameFactors E C₀ A₀ e).change g ∈ (canonical E C₀ A₀ κ).Γ ↔
      g ∈ (canonical E C₀ A₀ ι).Γ := by
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨b,rfl⟩ := (unitary e (involution A₀).toRingEquiv).surjective a
    exact ⟨b,(renameFactors E C₀ A₀ e).change.injective
      ((rename_diagonal E C₀ A₀ e b).trans ha)⟩
  · rintro ⟨a,rfl⟩
    exact ⟨_,(rename_diagonal E C₀ A₀ e a).symm⟩

end Definite

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.PeriodicElementsOfACharacteristicPRingUnderFrobenius
section



/-! # A common Frobenius period for finite sums and products -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 280000
namespace UnramifiedTower
variable {k A : Type u} [Field k] [CommRing A] {p : ℕ} [Fact p.Prime]
    [CharP A p] {x y : A}

def FrobPeriodic (p : ℕ) [Fact p.Prime] {A : Type u} [CommRing A] [CharP A p] (x : A) : Prop :=
  ∃ n : ℕ, 0 < n ∧ Function.IsPeriodicPt (frobenius A p) n x

theorem FrobPeriodic.same (hx : FrobPeriodic p x) (hy : FrobPeriodic p y) :
    ∃ n : ℕ, 0 < n ∧ iterateFrobenius A p n x = x ∧ iterateFrobenius A p n y = y := by
  obtain ⟨i,hi,hx⟩ := hx
  obtain ⟨j,hj,hy⟩ := hy
  refine ⟨i*j,Nat.mul_pos hi hj,?_,?_⟩
  · rw [coe_iterateFrobenius]
    exact hx.mul_const j
  · rw [coe_iterateFrobenius]
    exact hy.const_mul i

theorem FrobPeriodic.add (hx : FrobPeriodic p x) (hy : FrobPeriodic p y) : FrobPeriodic p (x+y) := by
  obtain ⟨n,hn,u,v⟩ := hx.same hy
  refine ⟨n,hn,?_⟩
  change (frobenius A p)^[n] (x+y) = _
  rw [← coe_iterateFrobenius,map_add,u,v]

theorem FrobPeriodic.mul (hx : FrobPeriodic p x) (hy : FrobPeriodic p y) : FrobPeriodic p (x*y) := by
  obtain ⟨n,hn,u,v⟩ := hx.same hy
  refine ⟨n,hn,?_⟩
  change (frobenius A p)^[n] (x*y) = _
  rw [← coe_iterateFrobenius,map_mul,u,v]


end UnramifiedTower
end BUFM.PositiveBG

end
end


-- Positive.FiniteConstantsAndPrimeToPUnityRootsAreFrobeniusPeriodic
section


/-! # Frobenius periods of residue constants and roots of unity -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 280000
namespace UnramifiedTower
variable {k A : Type u} [Field k] [CommRing A] {p : ℕ} [Fact p.Prime]
    [CharP A p] {x y : A}

theorem periodic_root {d : ℕ} (hd : ¬p ∣ d) (hx : x ^ d = 1) : FrobPeriodic p x := by
  have co : p.Coprime d := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hd
  have h₀ : 0 < d := Nat.pos_of_ne_zero (by intro he; simp [he] at hd)
  refine ⟨d.totient,Nat.totient_pos.mpr h₀,?_⟩
  change (frobenius A p)^[d.totient] x = x
  rw [iterate_frobenius,pow_eq_pow_mod _ hx,show p ^ d.totient % d = 1 % d from
    Nat.ModEq.pow_totient co,← pow_eq_pow_mod _ hx,pow_one]

theorem periodic_constant [Finite k] [CharP k p] (φ : k →+* A) (a : k) :
    FrobPeriodic p (φ a) := by
  letI := Fintype.ofFinite k
  obtain ⟨n,_,hn⟩ := FiniteField.card k p
  refine ⟨n,n.prop,?_⟩
  change (frobenius A p)^[n.val] (φ a) = _
  rw [iterate_frobenius,← map_pow,← hn,FiniteField.pow_card]


end UnramifiedTower
end BUFM.PositiveBG

end
end


-- Positive.VanishingOfAnElementInTheMaximalIdealWithPeriodicReduction
section


/-! # A Frobenius periodic class of a nonunit in a local ring -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 280000
namespace UnramifiedTower
variable {k A : Type u} [Field k] [CommRing A] {p : ℕ} [Fact p.Prime]
    [CharP A p] {x y : A}

theorem vanishes_in_radical {R : Type u} [CommRing R] [IsLocalRing R] (f : R →+* A)
    {a : R} (ha : a ∈ maximalIdeal R) (h : FrobPeriodic p (f a)) : f a = 0 := by
  obtain ⟨n,hn,he⟩ := h
  change (frobenius A p)^[n] (f a) = f a at he
  rw [iterate_frobenius] at he
  have hl : 1 < p ^ n := one_lt_pow₀ (Fact.out : p.Prime).one_lt hn.ne'
  obtain ⟨m,hm⟩ : ∃ m : ℕ, p ^ n = (m + 1) + 1 :=
    ⟨p ^ n - 2,by omega⟩
  have hu : IsUnit (1-a^(m+1)) := by
    rw [← residue_ne_zero_iff_isUnit,map_sub,map_one,map_pow,
      (residue_eq_zero_iff _).mpr ha,zero_pow (by omega),sub_zero]
    exact one_ne_zero
  apply (hu.map f).mul_right_inj.mp
  rw [map_sub,map_one,map_pow,mul_zero,sub_mul,one_mul,← pow_succ,← hm,he,sub_self]


end UnramifiedTower
end BUFM.PositiveBG

end
end


-- Positive.PeriodsOnTheSubalgebraGeneratedByAllPrimeToPUnityRoots
section


/-! # Periodic reduction throughout the cyclotomic integral algebra -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 280000
namespace UnramifiedTower
variable {R S A : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {p : ℕ} [Fact p.Prime]

def primeRoots (S : Type u) [CommRing S] (p : ℕ) : Set S :=
  {x | ∃ n : ℕ, ¬ p ∣ n ∧ x ^ n = 1}

abbrev cyclotomic (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] (p : ℕ) :=
  Algebra.adjoin R (primeRoots S p)

theorem periodic_of_generated [CommRing A] [CharP A p]
    (f : cyclotomic R S p →+* A)
    (h : ∀ x, FrobPeriodic p (f (algebraMap R (cyclotomic R S p) x)))
    (b : cyclotomic R S p) : FrobPeriodic p (f b) := by
  refine Algebra.adjoin_induction (R:=R) (s:=primeRoots S p)
    (p:=fun x hx ↦ FrobPeriodic p (f ⟨x,hx⟩)) ?_ h ?_ ?_ b.property
  · intro x hx
    obtain ⟨n,hn,he⟩ := hx
    apply periodic_root hn
    rw [← map_pow,← map_one f]
    exact congrArg f (Subtype.ext he)
  · intro x y hx hy u v
    change FrobPeriodic p (f (⟨x,hx⟩ + ⟨y,hy⟩))
    rw [map_add]
    exact u.add v
  · intro x y hx hy u v
    change FrobPeriodic p (f (⟨x,hx⟩ * ⟨y,hy⟩))
    rw [map_mul]
    exact u.mul v


end UnramifiedTower
end BUFM.PositiveBG

end
end


-- Positive.TheExtendedIdealIsAlreadyMaximalInTheEntireTower
section


/-! # The reduction of the cyclotomic integral algebra is a field -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 280000
namespace UnramifiedTower
variable {R S A : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {p : ℕ} [Fact p.Prime]

variable [IsLocalRing R] [Finite (ResidueField R)] [CharP (ResidueField R) p]

theorem generated_maximal [IsLocalRing (cyclotomic R S p)]
    (h : (maximalIdeal R).map (algebraMap R (cyclotomic R S p)) ≤
      maximalIdeal (cyclotomic R S p)) :
    (maximalIdeal R).map (algebraMap R (cyclotomic R S p)) =
      maximalIdeal (cyclotomic R S p) := by
  let B := cyclotomic R S p
  let J := (maximalIdeal R).map (algebraMap R B)
  have hn : J ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal B).ne_top h
  letI := Ideal.Quotient.nontrivial hn
  let f := Ideal.Quotient.mk J
  let φ : ResidueField R →+* B ⧸ J := Ideal.Quotient.lift _
    (f.comp (algebraMap R B)) (fun _ hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_map_of_mem _ hx))
  letI : CharP (B ⧸ J) p := by
    constructor
    intro n
    rw [← map_natCast φ,map_eq_zero_iff φ φ.injective,CharP.cast_eq_zero_iff _ p]
  have hx (x : R) : FrobPeriodic p (f (algebraMap R B x)) :=
    periodic_constant φ (residue R x)
  exact le_antisymm h (fun x hx' ↦ Ideal.Quotient.eq_zero_iff_mem.mp
    (vanishes_in_radical f hx' (periodic_of_generated f hx x)))


end UnramifiedTower
end BUFM.PositiveBG

end
end
