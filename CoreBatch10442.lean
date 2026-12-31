import CoreBatch00496
import CoreBatch10435
import CoreBatch10434
import CoreBatch10409
import CoreBatch00351
import CoreBatch10436
import CoreBatch10408
import CoreBatch10391
import CoreBatch10416


-- Positive.TheMovingFiltrationInTheCrystallineFibre
section




/-! # A common Fermat isocrystal and equivariant comparisons of successive quotients -/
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


structure FilteredFermat (p : ℕ) [Fact p.Prime] (e : ι ≃ Dwork.Index D.r)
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
  full : FullFrobenius (labels D e) E
  hodge : ∀ x, Reference (labels D e) (RingHom.id E) (f x ζ) ξ.val
  origin : PrimeSpace p ν full (hodge base).origin
  deRham : ∀ x, Filtered.Comparison (full.a.comp (symmetry (labels D e) E).subtype)
    (hodge x).B (hodge x).point

attribute [instance] FilteredFermat.field FilteredFermat.fin

namespace FilteredFermat
variable (T : FilteredFermat p e E) [CharZero E]

def variation (x : T.S) :=
  (T.hodge x).variation (Function.injective_id) (isUnit_iff_ne_zero.mpr (by
    exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'))

theorem lift (x : T.S) : ∃ Y : Eigenframe
    (T.full.a.comp (symmetry (labels D e) E).subtype) (RingHom.id E) (T.variation x).b,
    ∀ j, Graded.slice Y.L (T.variation x).w j = (T.deRham x).fil j := by
  have hu : IsUnit (Fintype.card (symmetry (labels D e) E) : E) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  exact (T.deRham x).splitting (T.variation x).fibre T.full.X.U T.full.X.L T.full.X.ul hu.val_inv_mul

end FilteredFermat

end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.ACommonCrystallineFibreFromTheFilteredQuotients
section



/-! # Identifying the filtered subspaces at all embeddings at once -/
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


namespace FilteredFermat
variable (T : FilteredFermat p e E) [CharZero E]

def whole : WholeFermat p e E where
  L := T.L
  S := T.S
  base := T.base
  κ := T.κ
  inj := T.inj
  f := T.f
  over := T.over
  ζ := T.ζ
  ξ := T.ξ
  hz := T.hz
  hx := T.hx
  q := T.q
  ν := T.ν
  full := T.full
  hodge := T.variation
  origin := T.origin
  lift x := (T.lift x).choose

abbrev action := T.full.a.comp (symmetry (labels D e) E).subtype

open Weil.Splitting.CrystalInput Projected

def piece (A : Matrix T.full.W T.full.W E) (x : T.S) (j : ℤ) :=
  ((T.deRham x).fil j).comap (space E A).subtype

theorem levels (A : Matrix T.full.W T.full.W E) (hd : D.m ∣ p-1) :
    let Y := T.whole.lines.common hd
    (fun x ↦ step A (Y.lift x).L (Y.hodge x).w) = T.piece A := by
  funext x j
  change (Graded.slice (T.lift x).choose.L (T.variation x).w j).comap (space E A).subtype =
    ((T.deRham x).fil j).comap (space E A).subtype
  rw [(T.lift x).choose_spec j]

end FilteredFermat

end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.TheProjectedCrystalWithNoChoiceOfFiltrationBasis
section


/-! # Using the actual intersection filtration before the choice of lifted eigenvectors -/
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


namespace FilteredFermat
variable (X : FilteredFermat p e E)
    {W : Type u} [Fintype W] [DecidableEq W]
    {r : G → Matrix W W E} {u : symmetry (labels D e) E →* Matrix W W E}
    {ε : G →* Eˣ}

open Weil.Splitting
variable [IsAlgClosed E]

open Weil.Splitting.CrystalInput



open Projected CommonFibre

def filtered [Algebra ℚ_[p] E] (Z : Crystalline.RationalPeriods ℚ_[p] G)
    (u : symmetry (labels D e) E →* Matrix W W E)
    (r : G → Matrix W W E) (ε : G →* Eˣ) : Prop :=
  ∀ (c : E) (l : symmetry (labels D e) E → E),
    IsIdempotentElem (combination u c l) →
    IsIdempotentElem (combination X.action c l) →
    let A := combination X.action c l
    let D₀ := X.piece A
    ∀ k : ℤ,
    ∀ (B : IntermediateField ℚ_[p] E) [FiniteDimensional ℚ_[p] B] [IsGalois ℚ_[p] B],
      c ∈ B → (∀ z, l z ∈ B) →
      (∀ z, Coefficients.entries (u z) ⊆ B) →
      (∀ z, Coefficients.entries (X.action z) ⊆ B) →
      Coefficients.entries X.full.Φ.val ⊆ B →
      ∃ M : Fibre p X.ν A (((X.q : E) ^ k) • X.full.Φ.val) D₀ k,
        X.q = p ^ M.f ∧ M.fullProjection Z B (combination u c l) r (fun g ↦ (ε g).val ^ (-k))

variable {X} [CharZero E] [Algebra ℚ_[p] E] {Z : Crystalline.RationalPeriods ℚ_[p] G}


theorem filtered.unbounded {hd : D.m ∣ p-1} (h : X.filtered Z u r ε) :
    (X.whole.lines.common hd).unbounded Z u r ε := by
  intro c l hp ha
  dsimp only
  have he := X.levels (combination (X.whole.lines.common hd).onCrystal c l) hd
  erw [he]
  exact h c l hp ha

end FilteredFermat

end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.AFilteredFermatLiftWithRationalSpecialFibre
section



/-! # The prime field at zero and the de Rham comparison of the chosen lift -/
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

structure PrimeFieldFermat (p : ℕ) [Fact p.Prime] (e : ι ≃ Dwork.Index D.r)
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
  full : FullFrobenius (labels D e) E
  hodge : ∀ x, Reference (labels D e) (RingHom.id E) (f x ζ) ξ.val
  origin : RationalOrigin p ν full (hodge base).origin
  deRham : ∀ x, Filtered.Comparison (full.a.comp (symmetry (labels D e) E).subtype)
    (hodge x).B (hodge x).point

attribute [instance] PrimeFieldFermat.field PrimeFieldFermat.fin


namespace PrimeFieldFermat
variable (Z : PrimeFieldFermat p e E)

def filtered : FilteredFermat p e E where
  L := Z.L
  S := Z.S
  base := Z.base
  κ := Z.κ
  inj := Z.inj
  f := Z.f
  over := Z.over
  ζ := Z.ζ
  ξ := Z.ξ
  hz := Z.hz
  hx := Z.hx
  q := Z.q
  ν := Z.ν
  full := Z.full
  hodge := Z.hodge
  origin := Z.origin.prime Z.hx
  deRham := Z.deRham

end PrimeFieldFermat

end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.TheMovingFiltrationInIteratedFrobeniusCoordinates
section




/-! # Changing the moving comparison while preserving the reference fibre -/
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
variable (Z : PrimeFieldFermat p e E)


open CommonFibre Weil.Splitting.CrystalInput Projected
variable (a : Z.S → ℕ)

def rotated : PrimeFieldFermat p e E where
  __ := Z
  deRham s := (Z.deRham s).pull (Z.origin.shift (a s)).symm fun h ↦
    Z.origin.shift_symm_comm (a s) h.val

omit [DecidableEq ι] in
theorem fil_iff (A : Matrix Z.full.W Z.full.W E) (s : Z.S) (j : ℤ)
    (x y : space E A) (h : y.val = Z.origin.step ^ a s *ᵥ x.val) :
    y ∈ (Z.rotated a).filtered.piece A s j ↔ x ∈ Z.filtered.piece A s j := by
  change (Z.origin.shift (a s)).symm y.val ∈ (Z.deRham s).fil j ↔ x.val ∈ (Z.deRham s).fil j
  rw [h,← Z.origin.shift_apply,LinearEquiv.symm_apply_apply]

theorem combo (c : E) (l : symmetry (labels D e) E → E) :
    Commute Z.origin.step (combination Z.filtered.action c l) := by
  unfold combination
  apply Commute.smul_right
  unfold Commute SemiconjBy
  rw [Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun z _ ↦ ((Z.origin.comm_step z.val).smul_right (l z)).eq

omit [DecidableEq ι] in
theorem fixed [Algebra ℚ_[p] E] (hi : ∀ x, Z.origin.i (algebraMap ℚ_[p] Z.origin.K x) =
      algebraMap ℚ_[p] E x) (τ : E ≃+* E)
    (hτ : ∀ x, τ (algebraMap ℚ_[p] E x) = algebraMap ℚ_[p] E x) :
    Z.origin.step.map τ = Z.origin.step := by
  ext i j
  change τ (Z.origin.i (algebraMap ℚ_[p] Z.origin.K _)) =
    Z.origin.i (algebraMap ℚ_[p] Z.origin.K _)
  rw [hi,hτ]


end PrimeFieldFermat

end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.ThePrimeFieldComparisonWithOnlyOrdinaryTensorCoordinates
section



/-! # Only the prime-field matrix and the ordinary tensor evaluation are prescribed -/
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

def rationalStep := Y.origin.τ.toRingHom.mapMatrix Y.origin.φ
def basedOver := ∀ x, Y.origin.i (algebraMap ℚ_[p] Y.origin.K x) = algebraMap ℚ_[p] E x

omit [DecidableEq ι] in
theorem rational_step (h : Y.basedOver) :
    (algebraMap ℚ_[p] E).mapMatrix Y.rationalStep = Y.origin.step := by
  ext i j
  exact (h _).symm

def tensorComparison (Z : Crystalline.RationalPeriods ℚ_[p] G)
    (u : symmetry (labels D e) E →* Matrix W W E)
    (r : G → Matrix W W E) (ε : G →* Eˣ) : Prop :=
  ∀ (c : E) (l : symmetry (labels D e) E → E),
    IsIdempotentElem (combination u c l) →
    IsIdempotentElem (combination Y.filtered.action c l) →
    let A := combination Y.filtered.action c l
    let D₀ := Y.filtered.piece A
    ∀ k : ℤ,
    ∀ (B : IntermediateField ℚ_[p] E) [FiniteDimensional ℚ_[p] B] [IsGalois ℚ_[p] B],
      c ∈ B → (∀ z, l z ∈ B) →
      (∀ z, Coefficients.entries (u z) ⊆ B) →
      (∀ z, Coefficients.entries (Y.filtered.action z) ⊆ B) →
      Coefficients.entries Y.filtered.full.Φ.val ⊆ B →
      ∃ M : TensorFibre p Y.ν A Y.rationalStep a D₀ k,
        Y.q = p ^ M.f ∧ M.comparison Z B (combination u c l) r (fun g ↦ (ε g).val ^ (-k))

omit [DecidableEq ι] [Algebra ℚ_[p] E] in
theorem computed {f : ℕ} (hq : Y.q = p ^ f) :
    Y.full.Φ.val = Y.origin.step ^ f := by
  have h : Y.origin.f = f := Nat.pow_right_injective (Fact.out : p.Prime).one_lt
    (Y.origin.residue.symm.trans hq)
  rw [← h]
  exact Y.origin.power


end PrimeFieldFermat

end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.TheCrystallineComparisonOnTheConcreteSubmodule
section




/-! # The comparison on the concrete submodule with its induced operator -/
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

variable [IsAlgClosed E] 

open scoped TensorProduct

omit [DecidableEq ι] [IsAlgClosed E] in
theorem rational_unit (h : Y.basedOver) :
    IsUnit ((algebraMap ℚ_[p] E).mapMatrix Y.rationalStep) := by
  rw [Y.rational_step h]
  exact Y.origin.unit_step

omit [IsAlgClosed E] in
theorem rational_combo (h : Y.basedOver) (c : E) (l : symmetry (labels D e) E → E) :
    Commute ((algebraMap ℚ_[p] E).mapMatrix Y.rationalStep) (combination Y.filtered.action c l) := by
  rw [Y.rational_step h]
  exact Y.combo c l

def concrete (h : Y.basedOver) (Z : Crystalline.RationalPeriods ℚ_[p] G)
    (u : symmetry (labels D e) E →* Matrix W W E)
    (r : G → Matrix W W E) (ε : G →* Eˣ) : Prop :=
  ∀ (c : E) (l : symmetry (labels D e) E → E),
    IsIdempotentElem (combination u c l) →
    ∀ ha : IsIdempotentElem (combination Y.filtered.action c l),
    let A := combination Y.filtered.action c l
    let D₀ := Y.filtered.piece A
    ∀ k : ℤ,
    ∀ (B : IntermediateField ℚ_[p] E) [FiniteDimensional ℚ_[p] B] [IsGalois ℚ_[p] B],
      c ∈ B → (∀ z, l z ∈ B) →
      (∀ z, Coefficients.entries (u z) ⊆ B) →
      (∀ z, Coefficients.entries (Y.filtered.action z) ⊆ B) →
      Coefficients.entries Y.filtered.full.Φ.val ⊆ B →
      ∃ M : CoefficientFields p Y.ν A a,
        Y.q = p ^ M.f ∧
        ∃ (fil : ℤ → Submodule M.L (M.L ⊗[M.K] M.V))
          (hf : M.agrees ha D₀ k fil),
        (M.crystal ha (Y.rational_unit h) (Y.rational_combo h c l) fil hf).comparison Z B (combination u c l) r (fun g ↦ (ε g).val ^ (-k))


end PrimeFieldFermat

end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.TheEntriesOfACommonGroupAlgebraOperator
section



/-! # Fields of definition of the group algebra operators -/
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

theorem combination_entries {H : Type u} [CommGroup H] [Fintype H]
    (u : H →* Matrix W W E) {c : E} {l : H → E}
    {C : IntermediateField ℚ_[p] E} (hc : c ∈ C)
    (hl : ∀ z, l z ∈ C) (hu : ∀ z, Coefficients.entries (u z) ⊆ C) :
    ∀ i j, combination u c l i j ∈ C := by
  intro i j
  unfold combination
  rw [Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply]
  exact C.mul_mem hc (C.sum_mem fun z _ ↦ C.mul_mem (hl z) (hu z (Coefficients.in_entries _ i j)))


end PrimeFieldFermat

end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.OneLocalExtensionForTheEntireMovingLift
section




/-! # One unramified field and one extension for every coefficient projector -/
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

structure LocalExtension where
  [scalars : Algebra ℚ_[p] Y.L]
  [finite : FiniteDimensional ℚ_[p] Y.L]
  t : Y.origin.K →ₐ[ℚ_[p]] Y.L
  d : Y.S ≃ (Y.L →ₐ[ℚ_[p]] E)
  identify : ∀ s x, d s x = Y.f s x
  fixed : ∀ x, Y.f Y.base (t x) = Y.origin.i x
  order : orderOf Y.origin.σ = Y.origin.f
  metric : ∀ (σ : E ≃ₐ[ℚ_[p]] E) (x : E), Y.ν.val (σ x) = Y.ν.val x

namespace LocalExtension
variable {Y} (U : Y.LocalExtension) [IsAlgClosed E]

omit [DecidableEq ι] [IsAlgClosed E] in
theorem based (U : Y.LocalExtension) : Y.basedOver := by
  letI := U.scalars
  intro x
  rw [← U.fixed,← U.identify]
  exact ((U.d Y.base).comp U.t).commutes x

def powers (s : Y.S) : ℕ :=
  letI := U.scalars
  (LocalEmbeddings.exponents U.d Y.base U.t Y.origin.σ Y.origin.dimension U.order s).val

end LocalExtension


end PrimeFieldFermat

end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.CrystallineComparisonFromAllTheEmbeddedFiltrations
section



/-! # Recovering the projected filtered comparison at every finite coefficient field -/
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

variable [IsAlgClosed E] 
def byEmbedding (h : Y.basedOver) (Z : Crystalline.RationalPeriods ℚ_[p] G)
    (u : symmetry (labels D e) E →* Matrix W W E)
    (r : G → Matrix W W E) (ε : G →* Eˣ) : Prop :=
  ∀ (c : E) (l : symmetry (labels D e) E → E),
    IsIdempotentElem (combination u c l) →
    ∀ ha : IsIdempotentElem (combination Y.filtered.action c l),
    let A := combination Y.filtered.action c l
    let D₀ := Y.filtered.piece A
    ∀ k : ℤ,
    ∀ (B : IntermediateField ℚ_[p] E) [FiniteDimensional ℚ_[p] B] [IsGalois ℚ_[p] B],
      c ∈ B → (∀ z, l z ∈ B) →
      (∀ z, Coefficients.entries (u z) ⊆ B) →
      (∀ z, Coefficients.entries (Y.filtered.action z) ⊆ B) →
      Coefficients.entries Y.filtered.full.Φ.val ⊆ B →
      ∃ M : CoefficientFields p Y.ν A a,
        Y.q = p ^ M.f ∧
        M.indexed ∧ M.comparison ha (Y.rational_combo h c l) D₀ k Z B (combination u c l) r (fun g ↦ (ε g).val ^ (-k))



theorem byEmbedding.concrete [IsAlgClosure ℚ_[p] E] (h : Y.basedOver) (Z : Crystalline.RationalPeriods ℚ_[p] G)
    (u : symmetry (labels D e) E →* Matrix W W E) (r : G → Matrix W W E) (ε : G →* Eˣ)
    (ht : Y.byEmbedding a h Z u r ε) : Y.concrete a h Z u r ε := by
  intro c l hp ha
  dsimp only
  intro k B hB hG hc hl hu hv hΦ
  let P := combination Y.filtered.action c l
  have hd (s : Y.S) : Antitone (Y.filtered.piece P s) :=
    fun _ _ h ↦ Submodule.comap_mono ((Y.deRham s).decreasing h)
  obtain ⟨C,hC,hg,hBC,hm⟩ := Projected.DefinedOver.larger B hd
  letI := hC
  letI := hg
  obtain ⟨M,hq,hi,hM⟩ := ht c l hp ha k C (hBC hc) (fun z ↦ hBC (hl z)) 
    (fun z _ x ↦ hBC (hu z x)) (fun z _ x ↦ hBC (hv z x)) (fun _ x ↦ hBC (hΦ x))
  exact ⟨M,hq,M.realize ha (Y.rational_combo h c l) (Y.rational_unit h) Z B C hBC hm hi _ _ _ hM⟩


end PrimeFieldFermat

end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.TheCanonicalCoefficientFieldsOfTheMovingFermatComparison
section


/-! # The indexed fields of the projected realization for every finite Galois coefficient field -/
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

def normal : IntermediateField ℚ_[p] E :=
  letI := U.scalars
  normalClosure ℚ_[p] Y.L E

instance finiteNormal : FiniteDimensional ℚ_[p] U.normal := by
  letI := U.scalars
  letI := U.finite
  exact inferInstanceAs (FiniteDimensional ℚ_[p] (normalClosure ℚ_[p] Y.L E))

instance galoisNormal : IsGalois ℚ_[p] U.normal := by
  letI := U.scalars
  exact inferInstanceAs (IsGalois ℚ_[p] (normalClosure ℚ_[p] Y.L E))

def fields (h : U.normal ≤ C) (ha : ∀ i j, A i j ∈ C) :
    CoefficientFields p Y.ν A U.powers :=
  letI := U.scalars
  LocalEmbeddings.assembled U.d Y.base U.t Y.origin.σ Y.origin.dimension U.order
    Y.origin.positive U.metric h ha

omit [DecidableEq ι] in
theorem indexed (h : U.normal ≤ C) (ha : ∀ i j, A i j ∈ C) :
    (U.fields h ha).indexed := by
  letI := U.scalars
  exact LocalEmbeddings.respects U.d Y.base U.t Y.origin.σ Y.origin.dimension U.order
    Y.origin.positive U.metric h ha

end LocalExtension


end PrimeFieldFermat

end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.TheMovingComparisonAtTheCanonicalCoefficientExtension
section



/-! # The period statement for the local extension with all fields and labels fixed -/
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
def onExtension (Z : Crystalline.RationalPeriods ℚ_[p] G)
    (u : symmetry (labels D e) E →* Matrix W W E)
    (r : G → Matrix W W E) (ε : G →* Eˣ) : Prop :=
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
      (U.fields he (combination_entries _ hc hl hu)).overCoefficients
        ha (Y.rational_combo U.based c l) D₀ k Z (combination u c l) r (fun g ↦ (ε g).val ^ (-k))

end LocalExtension


end PrimeFieldFermat

end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.CommutationWithEveryOperatorInTheRationalStalkComparison
section



/-! # The restricted representation is defined for every group algebra projector -/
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

omit [IsAlgClosed E] [IsAlgClosure ℚ_[p] E] in
theorem commute_combination {H : Type u} [CommGroup H] [Fintype H]
    {u : H →* Matrix W W E} {V : G →* Matrix W W ℚ_[p]}
    (hv : ∀ g z, Commute ((algebraMap ℚ_[p] E).mapMatrix (V g)) (u z))
    (c : E) (l : H → E) (g : G) :
    Commute ((algebraMap ℚ_[p] E).mapMatrix (V g)) (combination u c l) := by
  unfold combination
  exact (Commute.sum_right _ _ _ (fun z _ ↦ (hv g z).smul_right (l z))).smul_right c

end LocalExtension


end PrimeFieldFermat

end AtCoefficient
end BUFM.PositiveBG

end
end


-- Positive.TheSameUnramifiedComparisonOnEveryTwistedSummand
section


/-! # Twisted summands with the same local field and its single period identification -/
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
def withStalk (Z : Crystalline.RationalPeriods ℚ_[p] G)
    (u : symmetry (labels D e) E →* Matrix W W E)
    (V : G →* Matrix W W ℚ_[p]) (χ : G →* ℚ_[p]ˣ)
    (hv : ∀ g z, Commute ((algebraMap ℚ_[p] E).mapMatrix (V g)) (u z)) : Prop :=
  ∃ ι₀ : Y.origin.K ≃ₐ[ℚ_[p]] Z.F,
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
      (U.fields he (combination_entries _ hc hl hu)).onAction
        ha (Y.rational_combo U.based c l) D₀ k Z ι₀ (combination u c l) V χ
          (commute_combination hv c l)

end LocalExtension


end PrimeFieldFermat

end AtCoefficient
end BUFM.PositiveBG

end
end
