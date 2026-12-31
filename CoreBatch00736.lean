import CoreBatch00726
import CoreBatch00329
import CoreBatch00342
import CoreBatch00345
import CoreBatch00134
import CoreBatch00332
import CoreBatch00313
import CoreBatch00344
import CoreBatch00348
import CoreBatch00358
import CoreBatch00359
import CoreBatch00486
import CoreBatch00339


-- Positive.BasicArithmetic
section



/-! # Arithmetic inputs independent of flag incidence conditions -/
noncomputable section
namespace BUFM.Primes.Marking
open PadicInt Polar Induction CompactSupport Relative Marked PrimeBase
open Pattern IsLocalRing Ordinary Matrix TameGeometry Series Curves
open Catalogue Catalogue.FullSpace Flags Geometry Conormal Incidence Incidence.FlagFamily
universe u

structure ChartInputs.{w} (p : ℕ) [Fact p.Prime] : Prop where
  depth : DepthCriteria.{w}
  series : CommutativeAlgebra.{w}
  burnside : Patch.RestrictedBurnside.{w}
  dimensions : LocalDimensions.{w}
  quasi : QuasiFinite.{w}
  etale : EtaleLifts.{w}
  connected : Connectedness.{w}
  finite : Normalizations.{w}
  jordan : Arc.NilpotentForm.{w}
  tame : OldInputs.{w} p
  products : DomainProducts.{w}
  borel : SingleBlock.BorelLaws.{w}

theorem ChartInputs.derive {p : ℕ} [Fact p.Prime] (H : ChartInputs.{u} p)
    (h : ProjectiveFlags.{u}) : ChartLaws.{u} p :=
  ⟨H.depth,H.series,H.burnside,H.dimensions,H.quasi,H.etale,h,H.connected,H.finite,
    H.jordan,H.tame,H.products,H.borel⟩

end BUFM.Primes.Marking

namespace BUFM.PositiveBG
open Primes Primes.Marking SingleBlock Incidence Incidence.FlagFamily
universe u

structure BasicArithmetic.{a} : Prop where
  theorems : FieldTheorems.{a}
  localGen : ∀ (K : Type a) [Field K] [NumberField K], LocalGeneration K
  dual : ∀ (K : Type a) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime], DualityWithUnits K p
  charts : ∀ (p : ℕ) [Fact p.Prime], ChartInputs.{a} p

theorem BasicArithmetic.derive (E : BasicArithmetic.{u}) (G : FlagSpace.FullFlags.{u})
    (C : Completion.AtMaximal.{u}) : Arithmetic.{u} :=
  ⟨E.theorems,E.localGen,E.dual,fun p _ ↦ (E.charts p).derive (FlagSpace.incidence G C)⟩

end BUFM.PositiveBG

end
end


-- Positive.LocalInputs
section





/-! # Local inputs after finite fibre and coefficient extension arguments -/
noncomputable section
namespace BUFM.Primes.Marking
open PadicInt Polar Induction CompactSupport Relative Marked PrimeBase
open Pattern IsLocalRing Ordinary Matrix TameGeometry Series Curves
open Catalogue Catalogue.FullSpace Flags Geometry Conormal Incidence Incidence.FlagFamily
universe u

structure LocalInputs.{w} (p : ℕ) [Fact p.Prime] : Prop where
  depth : DepthCriteria.{w}
  series : CommutativeAlgebra.{w}
  burnside : Patch.RestrictedBurnside.{w}
  dimensions : LocalDimensions.{w}
  connected : Connectedness.{w}
  finite : Normalizations.{w}
  jordan : Arc.NilpotentForm.{w}
  tame : OldInputs.{w} p
  products : DomainProducts.{w}
  borel : SingleBlock.BorelLaws.{w}

theorem LocalInputs.derive {p : ℕ} [Fact p.Prime] (H : LocalInputs.{u} p)
    : ChartInputs.{u} p :=
  ⟨H.depth,H.series,H.burnside,H.dimensions,FiniteFibre.quasi,Geometry.EtaleConstruction.etale_lifts,
    H.connected,H.finite,
    H.jordan,H.tame,H.products,H.borel⟩

end BUFM.Primes.Marking

namespace BUFM.PositiveBG
open Primes Primes.Marking SingleBlock Incidence Incidence.FlagFamily
universe u

structure ArithmeticInputs.{a} : Prop where
  theorems : FieldTheorems.{a}
  localGen : ∀ (K : Type a) [Field K] [NumberField K], LocalGeneration K
  dual : ∀ (K : Type a) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime], DualityWithUnits K p
  charts : ∀ (p : ℕ) [Fact p.Prime], LocalInputs.{a} p

theorem ArithmeticInputs.basic (E : ArithmeticInputs.{u}) : BasicArithmetic.{u} :=
  ⟨E.theorems,E.localGen,E.dual,fun p _ ↦ (E.charts p).derive⟩

theorem ArithmeticInputs.derive (E : ArithmeticInputs.{u}) (G : FlagSpace.Affine.Projectivity.{u})
    (C : Completion.AtMaximal.{u}) : Arithmetic.{u} := E.basic.derive G.flags C

end BUFM.PositiveBG

end
end


-- Positive.ArithmeticCriteria
section




/-! # Arithmetic inputs with the local Jacobian and finite heights proved -/
noncomputable section
namespace BUFM.Primes.Marking
open PadicInt Polar Induction CompactSupport Relative Marked PrimeBase
open Pattern IsLocalRing Ordinary Matrix TameGeometry Series Curves
open Catalogue Catalogue.FullSpace Flags Geometry Conormal Incidence Incidence.FlagFamily
universe u

structure LocalCriteria.{w} (p : ℕ) [Fact p.Prime] : Prop where
  depth : DepthCriteria.{w}
  series : PowerSeriesTheory.{w}
  burnside : Patch.RestrictedBurnside.{w}
  dimensions : DimensionFormulas.{w}
  connected : Connectedness.{w}
  finite : Normalizations.{w}
  jordan : Arc.NilpotentForm.{w}
  tame : OldInputs.{w} p
  products : DomainProducts.{w}
  borel : SingleBlock.BorelLaws.{w}

theorem LocalCriteria.derive {p : ℕ} [Fact p.Prime] (H : LocalCriteria.{u} p)
    : LocalInputs.{u} p :=
  ⟨H.depth,H.series.derive H.depth,H.burnside,H.dimensions.derive,H.connected,H.finite,
    H.jordan,H.tame,H.products,H.borel⟩

end BUFM.Primes.Marking

namespace BUFM.PositiveBG
open Primes Primes.Marking SingleBlock Incidence Incidence.FlagFamily
universe u

structure ArithmeticCriteria.{a} : Prop where
  theorems : FieldTheorems.{a}
  localGen : ∀ (K : Type a) [Field K] [NumberField K], LocalGeneration K
  dual : ∀ (K : Type a) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime], DualityWithUnits K p
  charts : ∀ (p : ℕ) [Fact p.Prime], LocalCriteria.{a} p

theorem ArithmeticCriteria.inputs (E : ArithmeticCriteria.{u}) : ArithmeticInputs.{u} :=
  ⟨E.theorems,E.localGen,E.dual,fun p _ ↦ (E.charts p).derive⟩

end BUFM.PositiveBG

end
end


-- Positive.ArithmeticBounds
section



/-! # Arithmetic hypotheses after the Noetherian completion argument -/
noncomputable section
namespace BUFM.Primes.Marking
open PadicInt Polar Induction CompactSupport Relative Marked PrimeBase
open Pattern IsLocalRing Ordinary Matrix TameGeometry Series Curves
open Catalogue Catalogue.FullSpace Flags Geometry Conormal Incidence Incidence.FlagFamily
universe u

structure LocalBounds.{w} (p : ℕ) [Fact p.Prime] : Prop where
  depth : DepthCriteria.{w}
  series : SeriesBounds.{w}
  burnside : Patch.RestrictedBurnside.{w}
  dimensions : DimensionFormulas.{w}
  connected : Connectedness.{w}
  finite : Normalizations.{w}
  jordan : Arc.NilpotentForm.{w}
  tame : OldInputs.{w} p
  products : DomainProducts.{w}
  borel : SingleBlock.BorelLaws.{w}

theorem LocalBounds.derive {p : ℕ} [Fact p.Prime] (H : LocalBounds.{u} p)
    : LocalCriteria.{u} p :=
  ⟨H.depth,H.series.theory,H.burnside,H.dimensions,H.connected,H.finite,
    H.jordan,H.tame,H.products,H.borel⟩

end BUFM.Primes.Marking

namespace BUFM.PositiveBG
open Primes Primes.Marking SingleBlock Incidence Incidence.FlagFamily
universe u

structure ArithmeticBounds.{a} : Prop where
  theorems : FieldTheorems.{a}
  localGen : ∀ (K : Type a) [Field K] [NumberField K], LocalGeneration K
  dual : ∀ (K : Type a) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime], DualityWithUnits K p
  charts : ∀ (p : ℕ) [Fact p.Prime], LocalBounds.{a} p

theorem ArithmeticBounds.criteria (E : ArithmeticBounds.{u}) : ArithmeticCriteria.{u} :=
  ⟨E.theorems,E.localGen,E.dual,fun p _ ↦ (E.charts p).derive⟩

end BUFM.PositiveBG

end
end


-- Positive.ArithmeticRegularity
section



/-! # Arithmetic hypotheses after verifying the formal power series calculations -/
noncomputable section
namespace BUFM.Primes.Marking
open PadicInt Polar Induction CompactSupport Relative Marked PrimeBase
open Pattern IsLocalRing Ordinary Matrix TameGeometry Series Curves
open Catalogue Catalogue.FullSpace Flags Geometry Conormal Incidence Incidence.FlagFamily
universe u

structure LocalRegularity.{w} (p : ℕ) [Fact p.Prime] : Prop where
  depth : RegularTheory.{w}
  series : SeriesRegularity.{w}
  burnside : Patch.RestrictedBurnside.{w}
  dimensions : DimensionFormulas.{w}
  connected : Connectedness.{w}
  finite : Normalizations.{w}
  jordan : Arc.NilpotentForm.{w}
  tame : OldInputs.{w} p
  products : DomainProducts.{w}
  borel : SingleBlock.BorelLaws.{w}

theorem LocalRegularity.bounds {p : ℕ} [Fact p.Prime] (H : LocalRegularity.{u} p)
    : LocalBounds.{u} p :=
  ⟨Series.Variables.on_constants H.depth,H.series.bounds_of H.depth,H.burnside,H.dimensions,H.connected,H.finite,
    H.jordan,H.tame,H.products,H.borel⟩

end BUFM.Primes.Marking

namespace BUFM.PositiveBG
open Primes Primes.Marking SingleBlock Incidence Incidence.FlagFamily
universe u

structure ArithmeticRegularity.{a} : Prop where
  theorems : FieldTheorems.{a}
  localGen : ∀ (K : Type a) [Field K] [NumberField K], LocalGeneration K
  dual : ∀ (K : Type a) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime], DualityWithUnits K p
  charts : ∀ (p : ℕ) [Fact p.Prime], LocalRegularity.{a} p

theorem ArithmeticRegularity.bounds (E : ArithmeticRegularity.{u}) : ArithmeticBounds.{u} :=
  ⟨E.theorems,E.localGen,E.dual,fun p _ ↦ (E.charts p).bounds⟩

end BUFM.PositiveBG

end
end


-- Positive.ArithmeticGeometryInputs
section









/-! # Arithmetic and local geometry inputs after the nilpotent and tame reductions -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Primes.Marking TameGeometry Geometry Incidence Series

structure ClassicalInputs.{a} : Prop where
  hilbert : ∀ (K : Type a) [Field K] [NumberField K], Classes.HilbertClass K
  ray : ∀ (F : Type a) [Field F] [NumberField F], RayClass F
  split : ∀ (F : Type a) [Field F] [NumberField F], Chebotarev F
  tame : ∀ (K : Type a) [Field K] [NumberField K] (p : ℕ), p.Prime → SemidirectTame K p
  localGen : ∀ (K : Type a) [Field K] [NumberField K], LocalGeneration K
  dual : ∀ (K : Type a) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime], Primes.Catalogue.ClassicalDuality K p
  powers : Patch.OpenPowers.{a}
  borel : SingleBlock.BorelLaws.{a}
  regular : RegularTheory.{a}
  series : SeriesRegularity.{a}
  dimension : DimensionFormulas.{a}
  cohomology : Geometry.Parameters.Punctured.LocalCohomology.{a}
  normalize : Normalizations.{a}
  old : ∀ (p : ℕ) [Fact p.Prime], MatrixTheorem.Thorne.{a} p
  products : DomainProducts.{a}

theorem ClassicalInputs.connected (E : ClassicalInputs.{u}) : Connectedness.{u} :=
  Geometry.Parameters.Punctured.intersection_bound E.series.bounds E.cohomology

theorem ClassicalInputs.arithmetic (E : ClassicalInputs.{u}) : ArithmeticRegularity.{u} where
  theorems :=
    let h := Classes.both E.hilbert E.localGen E.tame
    ⟨h.1,h.2,E.ray,E.split,fun K _ _ p hp ↦ (E.tame K p hp).presentation⟩
  localGen := E.localGen
  dual K _ _ p _ := Primes.Catalogue.units_of_duality (E.dual K p) (E.hilbert K) (E.localGen K)
  charts p _ := ⟨E.regular,E.series,Patch.OpenPowers.bounded E.powers,E.dimension,E.connected,E.normalize,
    Arc.Nilpotent.form,MatrixTheorem.Thorne.old (E.old p),E.products,E.borel⟩

end BUFM.PositiveBG

end
end


-- Positive.StandardProductInputs
section



/-! # Arithmetic inputs with the explicit adic tensor product lemma -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Primes.Marking TameGeometry Geometry Incidence Series

structure StandardInputs.{a} : Prop where
  hilbert : ∀ (K : Type a) [Field K] [NumberField K], Classes.HilbertClass K
  ray : ∀ (F : Type a) [Field F] [NumberField F], RayClass F
  split : ∀ (F : Type a) [Field F] [NumberField F], Chebotarev F
  tame : ∀ (K : Type a) [Field K] [NumberField K] (p : ℕ), p.Prime → SemidirectTame K p
  localGen : ∀ (K : Type a) [Field K] [NumberField K], LocalGeneration K
  dual : ∀ (K : Type a) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime], Primes.Catalogue.ClassicalDuality K p
  powers : Patch.OpenPowers.{a}
  borel : SingleBlock.BorelLaws.{a}
  regular : RegularTheory.{a}
  series : SeriesRegularity.{a}
  dimension : DimensionFormulas.{a}
  cohomology : Geometry.Parameters.Punctured.LocalCohomology.{a}
  normalize : Normalizations.{a}
  old : ∀ (p : ℕ) [Fact p.Prime], MatrixTheorem.Thorne.{a} p
  products : TensorCompletion.BLGHT.{a}

def StandardInputs.classical (E : StandardInputs.{u}) : ClassicalInputs.{u} :=
  ⟨E.hilbert,E.ray,E.split,E.tame,E.localGen,E.dual,E.powers,E.borel,E.regular,E.series,
    E.dimension,E.cohomology,E.normalize,E.old,E.products.products⟩

end BUFM.PositiveBG

end
end


-- Positive.GeometryWithFlatCuts
section





/-! # Arithmetic inputs after the canonical normalization and the flat cutting criterion -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Primes.Marking TameGeometry Geometry Incidence Series

structure GeometricInputs.{a} : Prop where
  hilbert : ∀ (K : Type a) [Field K] [NumberField K], Classes.HilbertClass K
  ray : ∀ (F : Type a) [Field F] [NumberField F], RayClass F
  split : ∀ (F : Type a) [Field F] [NumberField F], Chebotarev F
  tame : ∀ (K : Type a) [Field K] [NumberField K] (p : ℕ), p.Prime → SemidirectTame K p
  localGen : ∀ (K : Type a) [Field K] [NumberField K], LocalGeneration K
  dual : ∀ (K : Type a) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime], Primes.Catalogue.ClassicalDuality K p
  powers : Patch.OpenPowers.{a}
  borel : SingleBlock.BorelLaws.{a}
  regular : RegularResults.{a}
  series : SeriesInputs.{a}
  dimension : DimensionFormulas.{a}
  cohomology : Geometry.Parameters.Punctured.LocalCohomology.{a}
  normalize : Geometry.Canonical.Nagata.{a}
  old : ∀ (p : ℕ) [Fact p.Prime], MatrixTheorem.Thorne.{a} p
  products : TensorCompletion.BLGHT.{a}

theorem GeometricInputs.standard (E : GeometricInputs.{u}) : StandardInputs.{u} :=
  ⟨E.hilbert,E.ray,E.split,E.tame,E.localGen,E.dual,E.powers,E.borel,
    E.regular.theory,E.series.theory,E.dimension,E.cohomology,
    E.normalize.normalizations,E.old,E.products⟩

end BUFM.PositiveBG

end
end


-- Positive.GeometryWithDepth
section



/-! # Arithmetic inputs after proving depth and dimension drop -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Primes.Marking TameGeometry Geometry Incidence Series

structure LocalInputs.{a} : Prop where
  hilbert : ∀ (K : Type a) [Field K] [NumberField K], Classes.HilbertClass K
  ray : ∀ (F : Type a) [Field F] [NumberField F], RayClass F
  split : ∀ (F : Type a) [Field F] [NumberField F], Chebotarev F
  tame : ∀ (K : Type a) [Field K] [NumberField K] (p : ℕ), p.Prime → SemidirectTame K p
  localGen : ∀ (K : Type a) [Field K] [NumberField K], LocalGeneration K
  dual : ∀ (K : Type a) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime], Primes.Catalogue.ClassicalDuality K p
  powers : Patch.OpenPowers.{a}
  borel : SingleBlock.BorelLaws.{a}
  regular : RegularFacts.{a}
  series : SeriesInputs.{a}
  dimension : DimensionFormulas.{a}
  cohomology : Geometry.Parameters.Punctured.LocalCohomology.{a}
  normalize : Geometry.Canonical.Nagata.{a}
  old : ∀ (p : ℕ) [Fact p.Prime], MatrixTheorem.Thorne.{a} p
  products : TensorCompletion.BLGHT.{a}

theorem LocalInputs.geometric (E : LocalInputs.{u}) : GeometricInputs.{u} :=
  ⟨E.hilbert,E.ray,E.split,E.tame,E.localGen,E.dual,E.powers,E.borel,
    E.regular.results E.series.bounds,E.series,E.dimension,E.cohomology,
    E.normalize,E.old,E.products⟩

end BUFM.PositiveBG

end
end


-- Positive.GeometryWithLocalization
section



/-! # Arithmetic inputs after the regular local ring and ordered cut theorems -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Primes.Marking TameGeometry Geometry Incidence Series

structure LocalizationInputs.{a} : Prop where
  hilbert : ∀ (K : Type a) [Field K] [NumberField K], Classes.HilbertClass K
  ray : ∀ (F : Type a) [Field F] [NumberField F], RayClass F
  split : ∀ (F : Type a) [Field F] [NumberField F], Chebotarev F
  tame : ∀ (K : Type a) [Field K] [NumberField K] (p : ℕ), p.Prime → SemidirectTame K p
  localGen : ∀ (K : Type a) [Field K] [NumberField K], LocalGeneration K
  dual : ∀ (K : Type a) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime], Primes.Catalogue.ClassicalDuality K p
  powers : Patch.OpenPowers.{a}
  borel : SingleBlock.BorelLaws.{a}
  regular : RegularLocalization.{a}
  series : SeriesInputs.{a}
  dimension : DimensionFormulas.{a}
  cohomology : Geometry.Parameters.Punctured.LocalCohomology.{a}
  normalize : Geometry.Canonical.Nagata.{a}
  old : ∀ (p : ℕ) [Fact p.Prime], MatrixTheorem.Thorne.{a} p
  products : TensorCompletion.BLGHT.{a}

theorem LocalizationInputs.localData (E : LocalizationInputs.{u}) : LocalInputs.{u} :=
  ⟨E.hilbert,E.ray,E.split,E.tame,E.localGen,E.dual,E.powers,E.borel,
    E.regular.facts E.series.bounds,E.series,E.dimension,E.cohomology,
    E.normalize,E.old,E.products⟩

end BUFM.PositiveBG

end
end


-- Positive.GeometryAfterSerre
section



/-! # Arithmetic inputs after the proof of the local normality criterion -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Primes.Marking TameGeometry Geometry Incidence Series

structure SerreInputs.{a} : Prop where
  hilbert : ∀ (K : Type a) [Field K] [NumberField K], Classes.HilbertClass K
  ray : ∀ (F : Type a) [Field F] [NumberField F], RayClass F
  split : ∀ (F : Type a) [Field F] [NumberField F], Chebotarev F
  tame : ∀ (K : Type a) [Field K] [NumberField K] (p : ℕ), p.Prime → SemidirectTame K p
  localGen : ∀ (K : Type a) [Field K] [NumberField K], LocalGeneration K
  dual : ∀ (K : Type a) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime], Primes.Catalogue.ClassicalDuality K p
  powers : Patch.OpenPowers.{a}
  borel : SingleBlock.BorelLaws.{a}
  regular : FlatCut.LocalizationRegular.{a}
  series : SeriesInputs.{a}
  dimension : DimensionFormulas.{a}
  cohomology : Geometry.Parameters.Punctured.LocalCohomology.{a}
  normalize : Geometry.Canonical.Nagata.{a}
  old : ∀ (p : ℕ) [Fact p.Prime], MatrixTheorem.Thorne.{a} p
  products : TensorCompletion.BLGHT.{a}

theorem SerreInputs.localization (E : SerreInputs.{u}) : LocalizationInputs.{u} :=
  ⟨E.hilbert,E.ray,E.split,E.tame,E.localGen,E.dual,E.powers,E.borel,
    ⟨E.regular,FlatCut.serre⟩,E.series,E.dimension,E.cohomology,
    E.normalize,E.old,E.products⟩

end BUFM.PositiveBG

end
end


-- Positive.IndependentDualityInputs
section



/-! # Independent Euler characteristics and the compact duality pairing -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Primes.Marking TameGeometry Geometry Incidence Series

structure DualityInputs.{a} : Prop where
  hilbert : ∀ (K : Type a) [Field K] [NumberField K], Classes.HilbertClass K
  ray : ∀ (F : Type a) [Field F] [NumberField F], RayClass F
  split : ∀ (F : Type a) [Field F] [NumberField F], Chebotarev F
  tame : ∀ (K : Type a) [Field K] [NumberField K] (p : ℕ), p.Prime → SemidirectTame K p
  localGen : ∀ (K : Type a) [Field K] [NumberField K], LocalGeneration K
  dual : ∀ (K : Type a) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime], Primes.Catalogue.ArithmeticDuality K p
  powers : Patch.OpenPowers.{a}
  borel : SingleBlock.BorelLaws.{a}
  regular : FlatCut.LocalizationRegular.{a}
  series : SeriesInputs.{a}
  dimension : DimensionFormulas.{a}
  cohomology : Geometry.Parameters.Punctured.LocalCohomology.{a}
  normalize : Geometry.Canonical.Nagata.{a}
  old : ∀ (p : ℕ) [Fact p.Prime], MatrixTheorem.Thorne.{a} p
  products : TensorCompletion.BLGHT.{a}

theorem DualityInputs.serre (E : DualityInputs.{u}) : SerreInputs.{u} :=
  ⟨E.hilbert,E.ray,E.split,E.tame,E.localGen,fun K _ _ p _ ↦ (E.dual K p).classical,
    E.powers,E.borel,E.regular,E.series,E.dimension,E.cohomology,E.normalize,E.old,E.products⟩

end BUFM.PositiveBG

end
end
