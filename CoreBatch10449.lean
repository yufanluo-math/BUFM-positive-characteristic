import CoreBatch10416
import CoreBatch10442
import CoreBatch10424
import CoreBatch10399
import CoreBatch10429
import CoreBatch00303
import CoreBatch10434
import CoreBatch10400


-- Positive.OneDeRhamEmbeddingAndTheCriterionOnAllTateTwists
section



/-! # A common de Rham field and the rational subobject criterion for each twist -/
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


namespace PrimeFieldFermat
variable (Y : PrimeFieldFermat p e E)


open CommonFibre Weil.Splitting.CrystalInput Projected
variable [Algebra ℚ_[p] E] {W : Type u} [Fintype W] [DecidableEq W]
open IntermediateField

namespace LocalExtension
variable {Y} (U : Y.LocalExtension) [IsAlgClosed E] [IsAlgClosure ℚ_[p] E]
    {A : Matrix Y.full.W Y.full.W E} {C : IntermediateField ℚ_[p] E}
    [FiniteDimensional ℚ_[p] C] [IsGalois ℚ_[p] C]

def periodEmbedding (Z : Crystalline.RationalPeriods ℚ_[p] G)
    (ι₀ : Y.origin.K ≃ₐ[ℚ_[p]] Z.F) :=
  letI := U.scalars
  letI := U.t.toRingHom.toAlgebra
  RationalDescent.Integral.embedding Z ι₀ Y.L

def viaSubobjects (Z : Crystalline.RationalPeriods ℚ_[p] G)
    (u : symmetry (labels D e) E →* Matrix W W E)
    (V : G →* Matrix W W ℚ_[p]) (χ : G →* ℚ_[p]ˣ)
    (hv : ∀ g z, Commute ((algebraMap ℚ_[p] E).mapMatrix (V g)) (u z)) : Prop :=
  ∃ ι₀ : Y.origin.K ≃ₐ[ℚ_[p]] Z.F, Nonempty (U.periodEmbedding Z ι₀) ∧
  ∀ (c : E) (l : symmetry (labels D e) E → E),
    IsIdempotentElem (combination u c l) →
    ∀ ha : IsIdempotentElem (combination Y.filtered.action c l),
    let A := combination Y.filtered.action c l
    let D₀ := Y.filtered.piece A
    ∀ k : ℤ,
    ∀ (C : IntermediateField ℚ_[p] E) [FiniteDimensional ℚ_[p] C] [IsGalois ℚ_[p] C],
      ∀ he : U.normal ≤ C, DefinedOver.data D₀ ⊆ C →
      ∀ (hc : c ∈ C) (hl : ∀ z, l z ∈ C),
      (∀ z, Coefficients.entries (u z) ⊆ C) →
      ∀ hu : ∀ z, Coefficients.entries (Y.filtered.action z) ⊆ C,
      (U.fields he (combination_entries _ hc hl hu)).onCompared
        ha (Y.rational_combo U.based c l) D₀ k Z ι₀ (combination u c l) V χ
          (commute_combination hv c l)

end LocalExtension


end PrimeFieldFermat

end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.TheNaturalStalkComparisonFromTheSubobjectCriterion
section


/-! # The rational subobject criterion gives the two comparisons along inclusions -/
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


namespace PrimeFieldFermat
variable (Y : PrimeFieldFermat p e E)


open CommonFibre Weil.Splitting.CrystalInput Projected
variable [Algebra ℚ_[p] E] {W : Type u} [Fintype W] [DecidableEq W]
open IntermediateField

namespace LocalExtension
variable {Y} (U : Y.LocalExtension) [IsAlgClosed E] [IsAlgClosure ℚ_[p] E]
    {A : Matrix Y.full.W Y.full.W E} {C : IntermediateField ℚ_[p] E}
    [FiniteDimensional ℚ_[p] C] [IsGalois ℚ_[p] C]

theorem viaSubobjects.withStalk (Z : Crystalline.RationalPeriods ℚ_[p] G)
    (u : symmetry (labels D e) E →* Matrix W W E)
    (V : G →* Matrix W W ℚ_[p]) (χ : G →* ℚ_[p]ˣ)
    (hv : ∀ g z, Commute ((algebraMap ℚ_[p] E).mapMatrix (V g)) (u z))
    (ht : U.viaSubobjects Z u V χ hv) : U.withStalk Z u V χ hv := by
  obtain ⟨ι₀,⟨B⟩,ht⟩ := ht
  refine ⟨ι₀,?_⟩
  intro c l hp ha
  dsimp only
  intro k X hX hG he hm hc hl hu hY
  let M := U.fields he (combination_entries Y.filtered.action hc hl hY)
  exact CoefficientFields.onCompared.onAction M ha (Y.rational_combo U.based c l) _ k Z ι₀
    (combination u c l) V χ (commute_combination hv c l) B
    (ht c l hp ha k X he hm hc hl hu hY)

end LocalExtension


end PrimeFieldFermat

end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.TheProjectedGradedComparisonHasBothFiltrationBounds
section


/-! # Uniform lower and upper endpoints from the moving eigenframes -/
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


namespace PrimeFieldFermat
variable (Y : PrimeFieldFermat p e E)


open CommonFibre Weil.Splitting.CrystalInput Projected
variable [Algebra ℚ_[p] E] {W : Type u} [Fintype W] [DecidableEq W]
open IntermediateField

namespace LocalExtension
variable {Y} (U : Y.LocalExtension) [IsAlgClosed E] [IsAlgClosure ℚ_[p] E]
    {A : Matrix Y.full.W Y.full.W E} {C : IntermediateField ℚ_[p] E}
    [FiniteDimensional ℚ_[p] C] [IsGalois ℚ_[p] C]

omit [Algebra ℚ_[p] E] [IsAlgClosed E] [IsAlgClosure ℚ_[p] E] [DecidableEq ι] in
theorem piece_bounds (Y : PrimeFieldFermat p e E) [CharZero E]
    (A : Matrix Y.full.W Y.full.W E) :
    ∃ a b : ℤ, ∀ s : Y.S, Y.filtered.piece A s a = ⊤ ∧ Y.filtered.piece A s b = ⊥ := by
  let T := Y.filtered
  let w := fun s : T.S ↦ (T.variation s).w
  have h := Set.finite_range (fun z : T.S × _ ↦ w z.1 z.2)
  obtain ⟨a,ha⟩ := h.bddBelow
  obtain ⟨b,hb⟩ := h.bddAbove
  refine ⟨a,b+1,?_⟩
  intro s
  obtain ⟨X,hX⟩ := T.lift s
  constructor
  · apply eq_top_iff.mpr
    intro v _
    change v.val ∈ (T.deRham s).fil a
    rw [← hX]
    intro i hi
    exact (not_lt.mpr (ha ⟨(s,i),rfl⟩) hi).elim
  · apply eq_bot_iff.mpr
    intro v hv
    change v.val ∈ (T.deRham s).fil (b+1) at hv
    rw [← hX] at hv
    have hz : X.L *ᵥ v.val = 0 := funext fun i ↦
      hv i (lt_of_le_of_lt (hb ⟨(s,i),rfl⟩) (lt_add_one b))
    apply Subtype.ext
    change v.val = 0
    rw [← one_mulVec v.val,← X.ul,← mulVec_mulVec,hz,mulVec_zero]

end LocalExtension


end PrimeFieldFermat

end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.TheTwoPeriodComparisonsBeforeTheSubobjectCriterion
section




/-! # Crystalline and de Rham comparison with one local theory before varying projectors -/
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


namespace PrimeFieldFermat
variable (Y : PrimeFieldFermat p e E)


open CommonFibre Weil.Splitting.CrystalInput Projected
variable [Algebra ℚ_[p] E] {W : Type u} [Fintype W] [DecidableEq W]
open IntermediateField

namespace LocalExtension
variable {Y} (U : Y.LocalExtension) [IsAlgClosed E] [IsAlgClosure ℚ_[p] E]
    {A : Matrix Y.full.W Y.full.W E} {C : IntermediateField ℚ_[p] E}
    [FiniteDimensional ℚ_[p] C] [IsGalois ℚ_[p] C]

def localValue (x : Y.origin.K) : ℚ :=
  letI := U.scalars
  (Y.origin.f:ℚ) * Y.ν.val (U.d Y.base (U.t x))

def periods (Z : Crystalline.RationalPeriods ℚ_[p] G) (ι₀ : Y.origin.K ≃ₐ[ℚ_[p]] Z.F) :=
  letI := U.scalars
  letI := U.t.toRingHom.toAlgebra
  letI := (Z.j.comp ι₀.toAlgHom).toRingHom.toAlgebra
  RationalDescent.Trivialization.Arithmetic Y.L (RationalDescent.Integral.overFixed Z ι₀)
    Y.origin.σ U.localValue

def periods.embedding (Z : Crystalline.RationalPeriods ℚ_[p] G) (ι₀ : Y.origin.K ≃ₐ[ℚ_[p]] Z.F)
    (P : U.periods Z ι₀) : U.periodEmbedding Z ι₀ := by
  letI := U.scalars
  letI := U.t.toRingHom.toAlgebra
  letI := (Z.j.comp ι₀.toAlgHom).toRingHom.toAlgebra
  exact P.B

def onSummands (Z : Crystalline.RationalPeriods ℚ_[p] G)
    (u : symmetry (labels D e) E →* Matrix W W E)
    (V : G →* Matrix W W ℚ_[p]) (χ : G →* ℚ_[p]ˣ)
    (hv : ∀ g z, Commute ((algebraMap ℚ_[p] E).mapMatrix (V g)) (u z)) : Prop :=
  ∃ ι₀ : Y.origin.K ≃ₐ[ℚ_[p]] Z.F, ∃ P : U.periods Z ι₀,
  ∀ (c : E) (l : symmetry (labels D e) E → E),
    IsIdempotentElem (combination u c l) →
    ∀ ha : IsIdempotentElem (combination Y.filtered.action c l),
    let A := combination Y.filtered.action c l
    let D₀ := Y.filtered.piece A
    ∀ k : ℤ,
    ∀ (C : IntermediateField ℚ_[p] E) [FiniteDimensional ℚ_[p] C] [IsGalois ℚ_[p] C],
      ∀ he : U.normal ≤ C, DefinedOver.data D₀ ⊆ C →
      ∀ (hc : c ∈ C) (hl : ∀ z, l z ∈ C),
      (∀ z, Coefficients.entries (u z) ⊆ C) →
      ∀ hu : ∀ z, Coefficients.entries (Y.filtered.action z) ⊆ C,
      (U.fields he (combination_entries _ hc hl hu)).measured
        ha (Y.rational_combo U.based c l) D₀ k Z ι₀ (combination u c l) V χ
          (commute_combination hv c l) P

end LocalExtension


end PrimeFieldFermat

end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.TheNumericalCriterionForEachTwistFromTheSameLocalComparison
section


/-! # The numerical criterion on all projected twists by the same period comparison -/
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


namespace PrimeFieldFermat
variable (Y : PrimeFieldFermat p e E)


open CommonFibre Weil.Splitting.CrystalInput Projected
variable [Algebra ℚ_[p] E] {W : Type u} [Fintype W] [DecidableEq W]
open IntermediateField

namespace LocalExtension
variable {Y} (U : Y.LocalExtension) [IsAlgClosed E] [IsAlgClosure ℚ_[p] E]
    {A : Matrix Y.full.W Y.full.W E} {C : IntermediateField ℚ_[p] E}
    [FiniteDimensional ℚ_[p] C] [IsGalois ℚ_[p] C]

theorem onSummands.viaSubobjects (Z : Crystalline.RationalPeriods ℚ_[p] G)
    (u : symmetry (labels D e) E →* Matrix W W E)
    (V : G →* Matrix W W ℚ_[p]) (χ : G →* ℚ_[p]ˣ)
    (hv : ∀ g z, Commute ((algebraMap ℚ_[p] E).mapMatrix (V g)) (u z))
    (ht : U.onSummands Z u V χ hv) : U.viaSubobjects Z u V χ hv := by
  letI : CharZero E := by
    refine ⟨fun x y h ↦ ?_⟩
    apply Nat.cast_injective (R:=ℚ_[p])
    apply (algebraMap ℚ_[p] E).injective
    rwa [map_natCast,map_natCast]
  obtain ⟨ι₀,P,ht⟩ := ht
  refine ⟨ι₀,⟨periods.embedding U Z ι₀ P⟩,?_⟩
  intro c l hp ha
  dsimp only
  intro k X hX hG he hm hc hl hu hY
  let M := U.fields he (combination_entries Y.filtered.action hc hl hY)
  let A := combination Y.filtered.action c l
  have hd (s : Y.S) : Antitone (Y.filtered.piece A s) :=
    fun _ _ h ↦ Submodule.comap_mono ((Y.deRham s).decreasing h)
  exact CoefficientFields.measured.onCompared M ha (Y.rational_combo U.based c l) _ k Z ι₀
    (combination u c l) V χ (commute_combination hv c l)
    (Y.rational_unit U.based) hd (piece_bounds Y A) P
    (ht c l hp ha k X he hm hc hl hu hY)

end LocalExtension


end PrimeFieldFermat

end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.InvarianceOfTheActualLocalValuationUnderArithmeticFrobenius
section


/-! # Valuation on the unramified coefficient field and its Frobenius -/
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


namespace PrimeFieldFermat
variable (Y : PrimeFieldFermat p e E)


open CommonFibre Weil.Splitting.CrystalInput Projected
variable [Algebra ℚ_[p] E] {W : Type u} [Fintype W] [DecidableEq W]
open IntermediateField

namespace LocalExtension
variable {Y} (U : Y.LocalExtension) [IsAlgClosed E] [IsAlgClosure ℚ_[p] E]
    {A : Matrix Y.full.W Y.full.W E} {C : IntermediateField ℚ_[p] E}
    [FiniteDimensional ℚ_[p] C] [IsGalois ℚ_[p] C]

omit [DecidableEq ι] [IsAlgClosed E] [IsAlgClosure ℚ_[p] E] in
theorem localValue_mul (x y : Y.origin.K) (hx : x ≠ 0) (hy : y ≠ 0) :
    U.localValue (x*y) = U.localValue x + U.localValue y := by
  letI := U.scalars
  let a := (U.d Y.base).comp U.t
  change (Y.origin.f:ℚ) * Y.ν.val (a (x*y)) =
    (Y.origin.f:ℚ) * Y.ν.val (a x) + (Y.origin.f:ℚ) * Y.ν.val (a y)
  rw [map_mul,Y.ν.product _ _ ((map_ne_zero_iff a a.injective).mpr hx)
    ((map_ne_zero_iff a a.injective).mpr hy),mul_add]

omit [DecidableEq ι] [IsAlgClosed E] in
theorem localValue_invariant (x : Y.origin.K) :
    U.localValue (Y.origin.σ x) = U.localValue x := by
  letI := U.scalars
  let a := (U.d Y.base).comp U.t
  obtain ⟨τ,hτ⟩ := LocalEmbeddings.conjugate a (a.comp Y.origin.σ.toAlgHom)
  change (Y.origin.f:ℚ) * Y.ν.val ((a.comp Y.origin.σ.toAlgHom) x) =
    (Y.origin.f:ℚ) * Y.ν.val (a x)
  rw [← hτ,U.metric]

end LocalExtension


end PrimeFieldFermat

end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.TheWeakAdmissibilityTheoremAppliedOverTheLocalBase
section




/-! # The theorem for a full filtered isocrystal at a chosen local embedding -/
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


namespace PrimeFieldFermat
variable (Y : PrimeFieldFermat p e E)


open CommonFibre Weil.Splitting.CrystalInput Projected
variable [Algebra ℚ_[p] E] {W : Type u} [Fintype W] [DecidableEq W]
open IntermediateField

namespace LocalExtension
variable {Y} (U : Y.LocalExtension) [IsAlgClosed E] [IsAlgClosure ℚ_[p] E]
    {A : Matrix Y.full.W Y.full.W E} {C : IntermediateField ℚ_[p] E}
    [FiniteDimensional ℚ_[p] C] [IsGalois ℚ_[p] C]

def wholePeriods (Z : Crystalline.RationalPeriods ℚ_[p] G) (ι₀ : Y.origin.K ≃ₐ[ℚ_[p]] Z.F) :=
  letI := U.scalars
  letI := U.t.toRingHom.toAlgebra
  letI := (Z.j.comp ι₀.toAlgHom).toRingHom.toAlgebra
  RationalDescent.Trivialization.FullTest Y.L (RationalDescent.Integral.overFixed Z ι₀)
    Y.origin.σ U.localValue

def fullComparison (Z : Crystalline.RationalPeriods ℚ_[p] G) (ι₀ : Y.origin.K ≃ₐ[ℚ_[p]] Z.F)
    (P : U.wholePeriods Z ι₀) : U.periods Z ι₀ := by
  letI := U.scalars
  letI := U.t.toRingHom.toAlgebra
  letI := (Z.j.comp ι₀.toAlgHom).toRingHom.toAlgebra
  exact P.comparison U.localValue_mul U.localValue_invariant

def byWhole (Z : Crystalline.RationalPeriods ℚ_[p] G)
    (u : symmetry (labels D e) E →* Matrix W W E)
    (V : G →* Matrix W W ℚ_[p]) (χ : G →* ℚ_[p]ˣ)
    (hv : ∀ g z, Commute ((algebraMap ℚ_[p] E).mapMatrix (V g)) (u z)) : Prop :=
  ∃ ι₀ : Y.origin.K ≃ₐ[ℚ_[p]] Z.F, ∃ P : U.wholePeriods Z ι₀,
  ∀ (c : E) (l : symmetry (labels D e) E → E),
    IsIdempotentElem (combination u c l) →
    ∀ ha : IsIdempotentElem (combination Y.filtered.action c l),
    let A := combination Y.filtered.action c l
    let D₀ := Y.filtered.piece A
    ∀ k : ℤ,
    ∀ (C : IntermediateField ℚ_[p] E) [FiniteDimensional ℚ_[p] C] [IsGalois ℚ_[p] C],
      ∀ he : U.normal ≤ C, DefinedOver.data D₀ ⊆ C →
      ∀ (hc : c ∈ C) (hl : ∀ z, l z ∈ C),
      (∀ z, Coefficients.entries (u z) ⊆ C) →
      ∀ hu : ∀ z, Coefficients.entries (Y.filtered.action z) ⊆ C,
      (U.fields he (combination_entries _ hc hl hu)).measured
        ha (Y.rational_combo U.based c l) D₀ k Z ι₀ (combination u c l) V χ
          (commute_combination hv c l) (U.fullComparison Z ι₀ P)

theorem byWhole.onSummands (Z : Crystalline.RationalPeriods ℚ_[p] G)
    (u : symmetry (labels D e) E →* Matrix W W E)
    (V : G →* Matrix W W ℚ_[p]) (χ : G →* ℚ_[p]ˣ)
    (hv : ∀ g z, Commute ((algebraMap ℚ_[p] E).mapMatrix (V g)) (u z))
    (H : U.byWhole Z u V χ hv) : U.onSummands Z u V χ hv := by
  obtain ⟨ι₀,P,h⟩ := H
  exact ⟨ι₀,U.fullComparison Z ι₀ P,h⟩

end LocalExtension


end PrimeFieldFermat

end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.AutomorphismsOfTheCoefficientClosurePreserveAllValuationComparisons
section



/-! # Preservation of valuation inequalities by automorphisms over the base -/
noncomputable section
namespace BUFM.PositiveBG.Coefficient
open Matrix Module IsLocalRing Reduction
open RationalOrder Jacquet
universe u
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 420000
variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)] [CharZero R]
    (C : Comparison R) {q : ℕ} (hx : (q:R) ≠ 0) (hu : ¬IsUnit (q:R))

theorem Comparison.order_preserved (C' : Comparison R) (σ : Closure R ≃ₐ[R] Closure R) {x y : Closure R}
    (h : C.A.valuation x ≤ C.A.valuation y) :
    C'.A.valuation (σ x) ≤ C'.A.valuation (σ y) := by
  by_cases hy : y = 0
  · have hx : x = 0 := C.A.valuation.zero_iff.mp (by
      rw [hy,map_zero] at h
      exact le_antisymm h zero_le')
    rw [hx,hy]
  rw [← div_le_one₀ (C'.A.valuation.pos_iff.mpr (by simpa using hy : σ y ≠ 0)),
    ← map_div₀,← map_div₀,C'.A.valuation_le_one_iff,C'.integers_iff,
    isIntegral_algEquiv σ,← C.integers_iff,← C.A.valuation_le_one_iff,
    map_div₀,div_le_one₀ (C.A.valuation.pos_iff.mpr hy)]
  exact h

end BUFM.PositiveBG.Coefficient

end
end


-- Positive.TheNormalizedOrderIsIndependentOfTheChosenValuationRing
section


/-! # The rational order is invariant under all comparison choices and all base automorphisms -/
noncomputable section
namespace BUFM.PositiveBG.Coefficient
open Matrix Module IsLocalRing Reduction
open RationalOrder Jacquet
universe u
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 420000
variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)] [CharZero R]
    (C : Comparison R) {q : ℕ} (hx : (q:R) ≠ 0) (hu : ¬IsUnit (q:R))

theorem Comparison.reading_preserved (C' : Comparison R) (σ : Closure R ≃ₐ[R] Closure R)
    (x : Closure R) :
    C'.reading hx hu (σ x) = C.reading hx hu x := by
  by_cases hz : x = 0
  · simp [hz, Comparison.reading]
  apply HasOrder.unique (C'.qpos hx) (C'.qlt hu)
    (C'.reading_spec hx hu (by simpa using hz))
  obtain ⟨m,n,hn,e,es⟩ := C.reading_spec hx hu hz
  refine ⟨m,n,hn,?_,es⟩
  rw [← map_pow,← map_zpow₀] at e
  have eq := le_antisymm (C.order_preserved C' σ e.le) (C.order_preserved C' σ e.ge)
  rw [map_pow,map_zpow₀,map_natCast,map_pow,map_zpow₀] at eq
  exact eq

omit [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)] [CharZero R] in
theorem Comparison.normalized_base_unit {x : Closure R}
    (h : x ∈ C.A) (h' : x⁻¹ ∈ C.A) (hz : x ≠ 0) :
    C.reading hx hu x = 0 := by
  apply HasOrder.unique (C.qpos hx) (C.qlt hu) (C.reading_spec hx hu hz)
  refine ⟨0,1,by decide,?_,by simp⟩
  rw [pow_one,zpow_zero]
  have hi := (C.A.valuation_le_one_iff _).mpr h'
  rw [map_inv₀,inv_le_one₀ (C.A.valuation.pos_iff.mpr hz)] at hi
  exact le_antisymm ((C.A.valuation_le_one_iff _).mpr h) hi

end BUFM.PositiveBG.Coefficient

end
end


-- Positive.TheMovingFermatLiftWithOnlyThePrimeFieldOperator
section



/-! # The moving Fermat lift with only the rational prime field operator -/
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

structure RationalLift (p : ℕ) [Fact p.Prime] (e : ι ≃ Dwork.Index D.r)
    (E : Type u) [Field E] where
  L : Type u
  [field : Field L]
  S : Type u
  [fin : Fintype S]
  base : S
  κ : ℤ_[p] →+* L
  inj : Function.Injective κ
  f : S → L →+* E
  over : ∀ s t, (f s).comp κ = (f t).comp κ
  ζ : L
  ξ : Eˣ
  hz : IsPrimitiveRoot ζ D.m
  hx : IsPrimitiveRoot ξ D.m
  q : ℕ
  ν : Slope E q
  hodge : ∀ x, Reference (labels D e) (RingHom.id E) (f x ζ) ξ.val
  origin : SpecialCrystal p ν (labels D e) (hodge base).origin
  deRham : ∀ x, Filtered.Comparison (origin.action.comp (symmetry (labels D e) E).subtype)
    (hodge x).B (hodge x).point

attribute [instance] RationalLift.field RationalLift.fin


namespace RationalLift
variable (Y : RationalLift p e E)

omit [DecidableEq ι] in
theorem bound (i : Characters (Slots (labels D e)) D.m) :
    0 ≤ (Y.hodge Y.base).origin i ∧ (Y.hodge Y.base).origin i ≤ (D.m:ℤ)-2 :=
  degree_bounds (Dwork.Matching.admissible D e).injective
    (Y.hz.map_of_injective (Y.f Y.base).injective)
    (IsPrimitiveRoot.coe_units_iff.mpr Y.hx) ((Y.hodge Y.base).degree i)

def comparison : PrimeFieldFermat p e E where
  L := Y.L
  S := Y.S
  base := Y.base
  κ := Y.κ
  inj := Y.inj
  f := Y.f
  over := Y.over
  ζ := Y.ζ
  ξ := Y.ξ
  hz := Y.hz
  hx := Y.hx
  q := Y.q
  ν := Y.ν
  full := Y.origin.full Y.bound
  hodge := Y.hodge
  origin := Y.origin.origin Y.bound
  deRham := Y.deRham

end RationalLift

end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.ACommonFieldForTheProjectorFiltrationAndLocalLabels
section


/-! # A cofinal system of finite fields containing the local labels and the Hodge data -/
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


namespace PrimeFieldFermat
variable (Y : PrimeFieldFermat p e E)


open CommonFibre Weil.Splitting.CrystalInput Projected
variable [Algebra ℚ_[p] E] {W : Type u} [Fintype W] [DecidableEq W]
open IntermediateField

namespace LocalExtension
variable {Y} (U : Y.LocalExtension) [IsAlgClosed E] [IsAlgClosure ℚ_[p] E]
    {A : Matrix Y.full.W Y.full.W E} {C : IntermediateField ℚ_[p] E}
    [FiniteDimensional ℚ_[p] C] [IsGalois ℚ_[p] C]

omit [DecidableEq ι] [IsAlgClosed E] in
theorem sufficiently_large (D₀ : Y.S → ℤ → Submodule E (space E A)) (hd : ∀ s, Antitone (D₀ s))
    (B : IntermediateField ℚ_[p] E) [FiniteDimensional ℚ_[p] B] [IsGalois ℚ_[p] B] :
    ∃ X : IntermediateField ℚ_[p] E, FiniteDimensional ℚ_[p] X ∧
      IsGalois ℚ_[p] X ∧ B ≤ X ∧ U.normal ≤ X ∧ DefinedOver.data D₀ ⊆ X := by
  haveI : FiniteDimensional ℚ_[p] (B ⊔ U.normal : IntermediateField ℚ_[p] E) :=
    IntermediateField.finiteDimensional_sup _ _
  haveI : IsGalois ℚ_[p] (B ⊔ U.normal : IntermediateField ℚ_[p] E) := IsGalois.mk
  obtain ⟨X,hX,hg,hb,hd⟩ := DefinedOver.larger (B ⊔ U.normal) hd
  exact ⟨X,hX,hg,le_trans le_sup_left hb,le_trans le_sup_right hb,hd⟩

end LocalExtension


end PrimeFieldFermat

end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.TheIntrinsicComparisonSuppliesAllTheIndexedComparisons
section


/-! # Recovering the embeddingwise comparison over every prescribed coefficient field -/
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


namespace PrimeFieldFermat
variable (Y : PrimeFieldFermat p e E)


open CommonFibre Weil.Splitting.CrystalInput Projected
variable [Algebra ℚ_[p] E] {W : Type u} [Fintype W] [DecidableEq W]
open IntermediateField

namespace LocalExtension
variable {Y} (U : Y.LocalExtension) [IsAlgClosed E] [IsAlgClosure ℚ_[p] E]
    {A : Matrix Y.full.W Y.full.W E} {C : IntermediateField ℚ_[p] E}
    [FiniteDimensional ℚ_[p] C] [IsGalois ℚ_[p] C]

theorem onExtension.byEmbedding (Z : Crystalline.RationalPeriods ℚ_[p] G)
    (u : symmetry (labels D e) E →* Matrix W W E) (r : G → Matrix W W E) (ε : G →* Eˣ)
    (ht : U.onExtension Z u r ε) : Y.byEmbedding U.powers U.based Z u r ε := by
  intro c l hp ha
  dsimp only
  intro k B hB hG hc hl hu hv _
  let P := combination Y.filtered.action c l
  have hd (s : Y.S) : Antitone (Y.filtered.piece P s) :=
    fun _ _ h ↦ Submodule.comap_mono ((Y.deRham s).decreasing h)
  obtain ⟨X,hX,hg,hb,he,hm⟩ := U.sufficiently_large (Y.filtered.piece P) hd B
  letI := hX
  letI := hg
  have hx := combination_entries Y.filtered.action (hb hc) (l:=l) (fun z ↦ hb (hl z))
    (fun z _ hz ↦ hb (hv z hz))
  let M := U.fields he hx
  refine ⟨M,Y.origin.residue,U.indexed he hx,?_⟩
  have hm' := ht c l hp ha k X he hm (hb hc) (fun z ↦ hb (hl z))
    (fun z _ hz ↦ hb (hu z hz)) (fun z _ hz ↦ hb (hv z hz))
  exact M.restrictTo ha (Y.rational_combo U.based c l) (Y.filtered.piece P) k
    (IntermediateField.inclusion hb) (fun _ ↦ rfl) hm'

end LocalExtension


end PrimeFieldFermat

end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.TheTwoIntrinsicImagesGiveTheFramedFermatComparison
section


/-! # Choosing both sets of comparison coordinates after projection -/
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



open Projected

theorem intrinsic.present [Algebra ℚ_[p] E] {Z : Crystalline.RationalPeriods ℚ_[p] G}
    (h : X.intrinsic Z u r ε) : X.projectorComparison Z u r ε := by
  intro c l hi J _ _ F d k a hφ W hf B _ _ hb
  have hk := ranks_of_consecutive (I₀ := fun s ↦ (X.hodge s).I)
    (r := X.full.a.comp (symmetry (labels D e) E).subtype)
    (b₀ := fun s ↦ (X.hodge s).b) (k := k) X.lift (fun s ↦ (X.hodge s).w) F d hf
  obtain ⟨M,hq,hM⟩ := h c l hi (Projected.Lift.idem F) k (Fintype.card J) hk B
    hb.coefficient hb.character hb.betti hb.crystalline hb.frobenius
  have hT : Fibre.Compatible F d (fun s ↦ step (combination X.onCrystal c l) (X.lift s).L (X.hodge s).w) k
      (normalized W k hf) :=
    fun τ j x ↦ levels_normalized (I₀ := fun s ↦ (X.hodge s).I)
    (r := X.full.a.comp (symmetry (labels D e) E).subtype)
    (b₀ := fun s ↦ (X.hodge s).b) (k := k) X.lift (fun s ↦ (X.hodge s).w) F d τ hf j x
  obtain ⟨Y,hY⟩ := M.presentation (T:=normalized W k hf) (a:=a) hM F d hT hφ hb.columns hb.retraction hb.values
  exact ⟨M.asPeriod F d hT,Y,hq,hY⟩
end CommonFibre
end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.PassageToTheIteratedCoordinatesOnAllProjectedCrystals
section


/-! # Recovery of the shifted comparison for all idempotents and all twists -/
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


namespace PrimeFieldFermat
variable (Y : PrimeFieldFermat p e E)


open CommonFibre Weil.Splitting.CrystalInput Projected
variable (a : Y.S → ℕ) [Algebra ℚ_[p] E]
    {W : Type u} [Fintype W] [DecidableEq W]

theorem assemble [CharZero E] (h : Y.basedOver) (Z : Crystalline.RationalPeriods ℚ_[p] G)
    (u : symmetry (labels D e) E →* Matrix W W E) (r : G → Matrix W W E) (ε : G →* Eˣ)
    (hT : Y.tensorComparison a Z u r ε) : (Y.rotated a).filtered.filtered Z u r ε := by
  intro c l hp ha
  dsimp only
  intro k B hB hG hc hl hu hv hΦ
  obtain ⟨M,hq,hM⟩ := hT c l hp ha k B hc hl hu hv hΦ
  let hτ := fun i ↦ Y.fixed h (M.τ i) (M.fixed_rationals i)
  let hf := Y.fil_iff a (combination Y.filtered.action c l)
  let C := M.based (Y.rational_step h) Y.origin.unit_step (Y.combo c l) hτ hf hq (Y.computed hq)
  exact ⟨C,hq,M.projection (Y.rational_step h) Y.origin.unit_step (Y.combo c l)
    hτ hf hq (Y.computed hq) Z B _ _ _ hM⟩


end PrimeFieldFermat

end AtCoefficient
end BUFM.PositiveBG

end
end
