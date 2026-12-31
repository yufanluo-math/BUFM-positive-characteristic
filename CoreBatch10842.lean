import CoreBatch10786
import CoreBatch10840
import Packed743.B0084
import CoreBatch00559
import CoreBatch10775
import Extended755.E056
import Packed743.B0061


-- Extended755.E050
section




/-! # Character twisting of smooth factors and the test on discrete parameters -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime


set_option synthInstance.maxHeartbeats 800000

open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus


open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module

open LocalType.Logarithm



open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors

open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalWD.Infinity.LocalType.Logarithm
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ} (W : CuspidalData.{u})

structure CharacterTensor : Prop where
  central : ∀ {K : Type u} [Field K] [NumberField K] (n : ℕ)
    (π : (W.packets.classes K n).Rep), ∃ C : ClassChar K,
    (∀ s w, twistAt C s w = ∏ i, ((W.packets.classes K n).arch π s i).χ w) ∧
    SmoothCentre W π C
  twist : ∀ {K : Type u} [Field K] [NumberField K] (n : ℕ) (π : (W.packets.classes K n).Rep)
    (C : ClassChar K), ∃ τ : (W.packets.classes K n).Rep,
      (∀ s w, total ((W.packets.classes K n).arch τ s) w =
        twistAt C s w * total ((W.packets.classes K n).arch π s) w) ∧
      ∀ v, smoothTwist (b:=v) C.fin ((W.factors.all K n).space π v)
        ((W.factors.all K n).space τ v)
  line : ∀ {K : Type u} [Field K] [NumberField K], Nonreal K → Nonempty (W.packets.classes K 1).Rep
end Published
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
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus


open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module

open LocalType.Logarithm



open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors

open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalWD.Infinity.LocalType.Logarithm
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ} (W : CuspidalData.{u})

namespace CuspidalData
def withDiscreteTwists (W : CuspidalData.{u}) : Prop :=
  W.symbols.FiniteNorm ∧ W.factors.Equivariant W.correspondence ∧
    ∃ b : UnshiftedInduction.{u},
      (∀ {N : Type u} [Field N] [NumberField N] (v : Place N),
        ∃ O : LocalSupport.OrderedClassification
          (W.correspondence.inverse.all (inductionFromParameters W b)).models v,
          ∀ χ : ClassChar N, Nonempty (DiscreteTwists W.correspondence O χ.fin)) ∧
      ∀ (E : Arithmetic.{u}) (H : Definite.BorelTheorem E),
        baseChangeAllWeights W.system H W.correspondence

theorem withDiscreteTwists.ordered {W : CuspidalData.{u}} (h : W.withDiscreteTwists) :
    W.withOrderedInductions := by
  obtain ⟨ha,hb,b,hj,hc⟩ := h
  refine ⟨ha,hb,b,?_,hc⟩
  intro N _ _ v
  obtain ⟨O,_⟩ := hj v
  exact ⟨O⟩

end CuspidalData
end Published
end BUFM.PositiveBG
end
end


-- Extended755.E058
section


/-! # Choose the blocks before the inducing data -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u v w
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 400000
open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
open LocalWeil Periods Periods.LocalComparison AtCoefficient Jacquet
open Dwork.Hecke SinglePlace.Induction SinglePlace.Induction.CMOrientation
open scoped SinglePlace.Induction.QuadraticData
open Patch.Monodromy Patch.Monodromy.Expansion
open SinglePlace.BaseChange SinglePlace.BaseChange.Satake.Cuspidal
namespace LocalIndices.Roster.CMFactors
open CuspidalList Isobaric SinglePlace.BaseChange.LocalComparison.Common
variable {K K' F ι T : Type u} [Field K] [NumberField K] [Field K'] [NumberField K']
    [Algebra K K'] [Field F] [Fintype ι] {J : FieldView K K'}
    {S : Set (Place K)} {L : Catalogue S T} {p n q : ℕ} [Fact p.Prime]
    {C₀ : CMOrientation.Coordinates K K'} {H : Slots J C₀}
    {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {Y : Classes.{u}} {W₀ : Y.WeilTable}
    {A : Comparison K' F L p} {j : ℂ ≃+* F}
    {V₀ : Set (Place K)} {v : Place K} {w : RootIdeal K}
    {i₀ : (Y.classes K' n).Rep} {b : (K' →ₐ[ℚ] ℂ) → ℤ} {χ : Ideles K' →* ℂˣ}



open CMNorm
variable [LinearOrder ι] {D' : Definite J (Fintype.card ι)}
    {M : SplitComponents ι D'} {A' : SplitModels ι D' F}
    {τ : D'.linear} {D : Angular.ComplexAction W₀ K'}

open CuspidalBlocks

open Jacquet.Parabolic

variable {M₁ : HypModels (ι:=ι) Y D'} {B : CuspidalBlocks ι K' Y}

namespace FullComponents
open Jacquet.FieldChange Jacquet.UnitaryForm CuspidalBlocks
attribute [local instance] RingHomInvPair.of_ringEquiv

open LocalWD
variable {X₀ : LocalWD.Catalogue.{u}} {E₀ : ArtinInputs.{u}}
    {E : Arithmetic.{u}} {B₀ : SplitPair.Source J (Fintype.card ι)}


open Jacquet.Support
open Parameter.LocalClass
set_option maxHeartbeats 8700000
set_option synthInstance.maxHeartbeats 600000

namespace LocalFactors
variable {y : Place K'} {A₁ : Parameter (reference y) n}


open LocalWeil
variable {p₁ p₂ : ClassAt y ι} {Z : LocalSpace (panel y) ι}


namespace LocalSupport
variable {N : Type u} [Field N] [NumberField N] {z : Frobenius N}
    {l : ℕ} {ρ : group z →* GL (Fin n) ℂ}

variable {y₀ : Place N} {p₀ : Parameter.LocalClass (reference y₀) n}
    {U₀ : Listing (panel y₀).Fˣ n}



open LocalSpace

variable {b : Place N} (R : LocalWeil.Reciprocity R₁) (α : ℂˣ)
    (D : Parameter (reference b) n)

variable (T' : UnramifiedModels R₂) (B' : LocalTheorems.{u}) (r : ℤ)

open LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
open Constituents
variable {M₀ : Models.{u}}


open SinglePlace.Induction SinglePlace.Induction.FiniteUnits Jacquet.Parabolic
open DefiniteCatalogue.Intrinsic.Spherical
variable {χ₀ : Ideles N →* ℂˣ} {A₀ : Type u} [Fintype A₀]
    {d₀ : A₀ → ℕ}

def hasSeries [LinearOrder A₀]
    (D : Blocks ι (blockAt d₀))
    (M : Models.{u}) (C : ∀ i, Parameter (reference b) (d₀ i))
    (s : FactorsAt b) : Prop :=
  letI := (placeTopology b).top
  letI := (placeTopology b).ring
  ∃ (k : ℕ) (U : Fin k → Parameter (reference b) (Fintype.card ι))
    (Z : StableSeries (translate (productAction M 0 C D)) k),
    (∀ i, (U i).FrobeniusSemisimple) ∧
    (∀ i, Z.layer i (M.space (ι:=ι) b (U i).label).r) ∧
    s = Finset.univ.val.map (fun i ↦ parameterCode (U i))

/-- Fix the ordered parabolic before choosing the inducing representations. -/
def commonParabolic (M : Models.{u}) (b : Place N)
    (H : Ordered (genuine b)) : Prop :=
  ∀ {ι A : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι] [Fintype A]
      (d : A → ℕ), (∀ i, 0 < d i) → (∑ i, d i) = Fintype.card ι →
    ∃ l : LinearOrder A,
      letI := l
      ∃ D : Blocks ι (blockAt d),
        ∀ C : ∀ i, Parameter (reference b) (d i), (∀ i, (C i).FrobeniusSemisimple) →
          hasSeries D M C (H.row ((Finset.univ.sort (· ≤ ·)).map fun i ↦ parameterCode (C i)))

theorem commonParabolic.layers {H : Ordered (genuine b)} (h : commonParabolic M₀ b H) :
    orderedLayers M₀ b H := by
  intro ι A _ _ _ _ d hd he C hC
  obtain ⟨l,D,hD⟩ := h d hd he
  exact ⟨l,D,hD C hC⟩
end LocalSupport
end LocalFactors
end FullComponents
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u v w
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 400000
open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
open LocalWeil Periods Periods.LocalComparison AtCoefficient Jacquet
open Dwork.Hecke SinglePlace.Induction SinglePlace.Induction.CMOrientation
open scoped SinglePlace.Induction.QuadraticData
open Patch.Monodromy Patch.Monodromy.Expansion
open SinglePlace.BaseChange SinglePlace.BaseChange.Satake.Cuspidal
namespace LocalIndices.Roster.CMFactors
open CuspidalList Isobaric SinglePlace.BaseChange.LocalComparison.Common
variable {K K' F ι T : Type u} [Field K] [NumberField K] [Field K'] [NumberField K']
    [Algebra K K'] [Field F] [Fintype ι] {J : FieldView K K'}
    {S : Set (Place K)} {L : Catalogue S T} {p n q : ℕ} [Fact p.Prime]
    {C₀ : CMOrientation.Coordinates K K'} {H : Slots J C₀}
    {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {Y : Classes.{u}} {W₀ : Y.WeilTable}
    {A : Comparison K' F L p} {j : ℂ ≃+* F}
    {V₀ : Set (Place K)} {v : Place K} {w : RootIdeal K}
    {i₀ : (Y.classes K' n).Rep} {b : (K' →ₐ[ℚ] ℂ) → ℤ} {χ : Ideles K' →* ℂˣ}



open CMNorm
variable [LinearOrder ι] {D' : Definite J (Fintype.card ι)}
    {M : SplitComponents ι D'} {A' : SplitModels ι D' F}
    {τ : D'.linear} {D : Angular.ComplexAction W₀ K'}

open CuspidalBlocks

open Jacquet.Parabolic

variable {M₁ : HypModels (ι:=ι) Y D'} {B : CuspidalBlocks ι K' Y}

namespace FullComponents
open Jacquet.FieldChange Jacquet.UnitaryForm CuspidalBlocks
attribute [local instance] RingHomInvPair.of_ringEquiv

open LocalWD
variable {X₀ : LocalWD.Catalogue.{u}} {E₀ : ArtinInputs.{u}}
    {E : Arithmetic.{u}} {B₀ : SplitPair.Source J (Fintype.card ι)}


open Jacquet.Support
open Parameter.LocalClass
set_option maxHeartbeats 8700000
set_option synthInstance.maxHeartbeats 600000

namespace LocalFactors
variable {y : Place K'} {A₁ : Parameter (reference y) n}


open LocalWeil
variable {p₁ p₂ : ClassAt y ι} {Z : LocalSpace (panel y) ι}


namespace LocalSupport
variable {N : Type u} [Field N] [NumberField N] {z : Frobenius N}
    {l : ℕ} {ρ : group z →* GL (Fin n) ℂ}

variable {y₀ : Place N} {p₀ : Parameter.LocalClass (reference y₀) n}
    {U₀ : Listing (panel y₀).Fˣ n}



open LocalSpace

variable {b : Place N} (R : LocalWeil.Reciprocity R₁) (α : ℂˣ)
    (D : Parameter (reference b) n)

variable (T' : UnramifiedModels R₂) (B' : LocalTheorems.{u}) (r : ℤ)

open LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
open Constituents
variable {M₀ : Models.{u}}


open SinglePlace.Induction SinglePlace.Induction.FiniteUnits Jacquet.Parabolic
open DefiniteCatalogue.Intrinsic.Spherical
variable {χ₀ : Ideles N →* ℂˣ} {A₀ : Type u} [Fintype A₀]
    {d₀ : A₀ → ℕ}

theorem hasSeries.sole [LinearOrder A₀]
    {D : Blocks ι (blockAt d₀)}
    {C : ∀ i, Parameter (reference b) (d₀ i)}
    {A : Parameter (reference b) (Fintype.card ι)}
    (h : hasSeries D M₀ C {parameterCode A}) :
    letI := (placeTopology b).top
    letI := (placeTopology b).ring
    ∃ Z : StableSeries (translate (productAction M₀ 0 C D)) 1,
      Z.layer 0 (M₀.space (ι:=ι) b A.label).r := by
  letI := (placeTopology b).top
  letI := (placeTopology b).ring
  obtain ⟨k,U,Z,_,hu,he⟩ := h
  have hk : k = 1 := by simpa using congrArg Multiset.card he.symm
  subst k
  have h₀ : parameterCode (U 0) = parameterCode A := by
    apply Multiset.mem_singleton.mp
    rw [he]
    exact Multiset.mem_map.mpr ⟨0,Finset.mem_univ _,rfl⟩
  have hh := hu 0
  rw [label_of_parameterCode h₀] at hh
  exact ⟨Z,hh⟩
end LocalSupport
end LocalFactors
end FullComponents
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u v w
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 400000
open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
open LocalWeil Periods Periods.LocalComparison AtCoefficient Jacquet
open Dwork.Hecke SinglePlace.Induction SinglePlace.Induction.CMOrientation
open scoped SinglePlace.Induction.QuadraticData
open Patch.Monodromy Patch.Monodromy.Expansion
open SinglePlace.BaseChange SinglePlace.BaseChange.Satake.Cuspidal
namespace LocalIndices.Roster.CMFactors
open CuspidalList Isobaric SinglePlace.BaseChange.LocalComparison.Common
variable {K K' F ι T : Type u} [Field K] [NumberField K] [Field K'] [NumberField K']
    [Algebra K K'] [Field F] [Fintype ι] {J : FieldView K K'}
    {S : Set (Place K)} {L : Catalogue S T} {p n q : ℕ} [Fact p.Prime]
    {C₀ : CMOrientation.Coordinates K K'} {H : Slots J C₀}
    {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {Y : Classes.{u}} {W₀ : Y.WeilTable}
    {A : Comparison K' F L p} {j : ℂ ≃+* F}
    {V₀ : Set (Place K)} {v : Place K} {w : RootIdeal K}
    {i₀ : (Y.classes K' n).Rep} {b : (K' →ₐ[ℚ] ℂ) → ℤ} {χ : Ideles K' →* ℂˣ}



open CMNorm
variable [LinearOrder ι] {D' : Definite J (Fintype.card ι)}
    {M : SplitComponents ι D'} {A' : SplitModels ι D' F}
    {τ : D'.linear} {D : Angular.ComplexAction W₀ K'}

open CuspidalBlocks

open Jacquet.Parabolic

variable {M₁ : HypModels (ι:=ι) Y D'} {B : CuspidalBlocks ι K' Y}

namespace FullComponents
open Jacquet.FieldChange Jacquet.UnitaryForm CuspidalBlocks
attribute [local instance] RingHomInvPair.of_ringEquiv

open LocalWD
variable {X₀ : LocalWD.Catalogue.{u}} {E₀ : ArtinInputs.{u}}
    {E : Arithmetic.{u}} {B₀ : SplitPair.Source J (Fintype.card ι)}


open Jacquet.Support
open Parameter.LocalClass
set_option maxHeartbeats 8700000
set_option synthInstance.maxHeartbeats 600000

namespace LocalFactors
variable {y : Place K'} {A₁ : Parameter (reference y) n}


open LocalWeil
variable {p₁ p₂ : ClassAt y ι} {Z : LocalSpace (panel y) ι}


namespace LocalSupport
variable {N : Type u} [Field N] [NumberField N] {z : Frobenius N}
    {l : ℕ} {ρ : group z →* GL (Fin n) ℂ}

variable {y₀ : Place N} {p₀ : Parameter.LocalClass (reference y₀) n}
    {U₀ : Listing (panel y₀).Fˣ n}



open LocalSpace

variable {b : Place N} (R : LocalWeil.Reciprocity R₁) (α : ℂˣ)
    (D : Parameter (reference b) n)

variable (T' : UnramifiedModels R₂) (B' : LocalTheorems.{u}) (r : ℤ)

open LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
open Constituents
variable {M₀ : Models.{u}}


open SinglePlace.Induction SinglePlace.Induction.FiniteUnits Jacquet.Parabolic
open DefiniteCatalogue.Intrinsic.Spherical
variable {χ₀ : Ideles N →* ℂˣ} {A₀ : Type u} [Fintype A₀]
    {d₀ : A₀ → ℕ}

theorem commonParabolic.all_at_once
    {O : OrderedClassification M₀ b} [Nonempty ι]
    (h : commonParabolic M₀ b O.H) (hd : ∀ i, 0 < d₀ i)
    (he : (∑ i, d₀ i) = Fintype.card ι) :
    ∃ l : LinearOrder A₀,
      letI := l
      ∃ D : Blocks ι (blockAt d₀),
        ∀ C : ∀ i, Parameter (reference b) (d₀ i), (∀ i, (C i).FrobeniusSemisimple) →
          hasSeries D M₀ C (O.composition.J (Finset.univ.val.map (fun i ↦ parameterCode (C i)))) := by
  obtain ⟨l,D,hD⟩ := h d₀ hd he
  letI := l
  refine ⟨l,D,?_⟩
  intro C hC
  have hs := hD C hC
  rw [ordered_read O.H (genuine_positive b) _ (fun i ↦ ⟨_,hd i,C i,hC i,rfl⟩)
    _ d₀ Fintype.card_pos he] at hs
  exact hs
end LocalSupport
end LocalFactors
end FullComponents
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u v w
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 400000
open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
open LocalWeil Periods Periods.LocalComparison AtCoefficient Jacquet
open Dwork.Hecke SinglePlace.Induction SinglePlace.Induction.CMOrientation
open scoped SinglePlace.Induction.QuadraticData
open Patch.Monodromy Patch.Monodromy.Expansion
open SinglePlace.BaseChange SinglePlace.BaseChange.Satake.Cuspidal
namespace LocalIndices.Roster.CMFactors
open CuspidalList Isobaric SinglePlace.BaseChange.LocalComparison.Common
variable {K K' F ι T : Type u} [Field K] [NumberField K] [Field K'] [NumberField K']
    [Algebra K K'] [Field F] [Fintype ι] {J : FieldView K K'}
    {S : Set (Place K)} {L : Catalogue S T} {p n q : ℕ} [Fact p.Prime]
    {C₀ : CMOrientation.Coordinates K K'} {H : Slots J C₀}
    {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {Y : Classes.{u}} {W₀ : Y.WeilTable}
    {A : Comparison K' F L p} {j : ℂ ≃+* F}
    {V₀ : Set (Place K)} {v : Place K} {w : RootIdeal K}
    {i₀ : (Y.classes K' n).Rep} {b : (K' →ₐ[ℚ] ℂ) → ℤ} {χ : Ideles K' →* ℂˣ}



open CMNorm
variable [LinearOrder ι] {D' : Definite J (Fintype.card ι)}
    {M : SplitComponents ι D'} {A' : SplitModels ι D' F}
    {τ : D'.linear} {D : Angular.ComplexAction W₀ K'}

open CuspidalBlocks

open Jacquet.Parabolic

variable {M₁ : HypModels (ι:=ι) Y D'} {B : CuspidalBlocks ι K' Y}

namespace FullComponents
open Jacquet.FieldChange Jacquet.UnitaryForm CuspidalBlocks
attribute [local instance] RingHomInvPair.of_ringEquiv

open LocalWD
variable {X₀ : LocalWD.Catalogue.{u}} {E₀ : ArtinInputs.{u}}
    {E : Arithmetic.{u}} {B₀ : SplitPair.Source J (Fintype.card ι)}


open Jacquet.Support
open Parameter.LocalClass
set_option maxHeartbeats 8700000
set_option synthInstance.maxHeartbeats 600000

namespace LocalFactors
variable {y : Place K'} {A₁ : Parameter (reference y) n}


open LocalWeil
variable {p₁ p₂ : ClassAt y ι} {Z : LocalSpace (panel y) ι}


namespace LocalSupport
variable {N : Type u} [Field N] [NumberField N] {z : Frobenius N}
    {l : ℕ} {ρ : group z →* GL (Fin n) ℂ}

variable {y₀ : Place N} {p₀ : Parameter.LocalClass (reference y₀) n}
    {U₀ : Listing (panel y₀).Fˣ n}



open LocalSpace

variable {b : Place N} (R : LocalWeil.Reciprocity R₁) (α : ℂˣ)
    (D : Parameter (reference b) n)

variable (T' : UnramifiedModels R₂) (B' : LocalTheorems.{u}) (r : ℤ)

open LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
open Constituents
variable {M₀ : Models.{u}}


open SinglePlace.Induction SinglePlace.Induction.FiniteUnits Jacquet.Parabolic
open DefiniteCatalogue.Intrinsic.Spherical
variable {χ₀ : Ideles N →* ℂˣ} {A₀ : Type u} [Fintype A₀]
    {d₀ : A₀ → ℕ}

structure FixedParabolicClassification (M : Models.{u}) (b : Place N) where
  H : Ordered (genuine b)
  layers : commonParabolic M b H
  quotient : ∀ s : FactorsAt b, s ≠ 0 → Products.discrete (genuine b) s →
    ∃ l : List _, (l : FactorsAt b) = s ∧ s.sum ∈ H.row l
  irreducible : ∀ {n : ℕ}, 0 < n → ∀ D : Parameter (reference b) n, D.FrobeniusSemisimple →
    hasWhittaker (b:=b) (onFin M D) →
    ∃ l : List _, l ≠ [] ∧ Products.discrete (genuine b) (l : FactorsAt b) ∧
      H.row l = {parameterCode D}

def FixedParabolicClassification.ordered (O : FixedParabolicClassification M₀ b) :
    OrderedClassification M₀ b :=
  ⟨O.H,commonParabolic.layers O.layers,O.quotient,O.irreducible⟩
end LocalSupport
end LocalFactors
end FullComponents
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end
end


-- Extended755.E057
section



/-! # The character of a class on the full induction of its local twists -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u v w
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 400000
open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
open LocalWeil Periods Periods.LocalComparison AtCoefficient Jacquet
open Dwork.Hecke SinglePlace.Induction SinglePlace.Induction.CMOrientation
open scoped SinglePlace.Induction.QuadraticData
open Patch.Monodromy Patch.Monodromy.Expansion
open SinglePlace.BaseChange SinglePlace.BaseChange.Satake.Cuspidal
namespace LocalIndices.Roster.CMFactors
open CuspidalList Isobaric SinglePlace.BaseChange.LocalComparison.Common
variable {K K' F ι T : Type u} [Field K] [NumberField K] [Field K'] [NumberField K']
    [Algebra K K'] [Field F] [Fintype ι] {J : FieldView K K'}
    {S : Set (Place K)} {L : Catalogue S T} {p n q : ℕ} [Fact p.Prime]
    {C₀ : CMOrientation.Coordinates K K'} {H : Slots J C₀}
    {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {Y : Classes.{u}} {W₀ : Y.WeilTable}
    {A : Comparison K' F L p} {j : ℂ ≃+* F}
    {V₀ : Set (Place K)} {v : Place K} {w : RootIdeal K}
    {i₀ : (Y.classes K' n).Rep} {b : (K' →ₐ[ℚ] ℂ) → ℤ} {χ : Ideles K' →* ℂˣ}



open CMNorm
variable [LinearOrder ι] {D' : Definite J (Fintype.card ι)}
    {M : SplitComponents ι D'} {A' : SplitModels ι D' F}
    {τ : D'.linear} {D : Angular.ComplexAction W₀ K'}

open CuspidalBlocks

open Jacquet.Parabolic

variable {M₁ : HypModels (ι:=ι) Y D'} {B : CuspidalBlocks ι K' Y}

namespace FullComponents
open Jacquet.FieldChange Jacquet.UnitaryForm CuspidalBlocks
attribute [local instance] RingHomInvPair.of_ringEquiv

open LocalWD
variable {X₀ : LocalWD.Catalogue.{u}} {E₀ : ArtinInputs.{u}}
    {E : Arithmetic.{u}} {B₀ : SplitPair.Source J (Fintype.card ι)}


open Jacquet.Support
open Parameter.LocalClass
set_option maxHeartbeats 8700000
set_option synthInstance.maxHeartbeats 600000

namespace LocalFactors
variable {y : Place K'} {A₁ : Parameter (reference y) n}


open LocalWeil
variable {p₁ p₂ : ClassAt y ι} {Z : LocalSpace (panel y) ι}


namespace LocalSupport
variable {N : Type u} [Field N] [NumberField N] {z : Frobenius N}
    {l : ℕ} {ρ : group z →* GL (Fin n) ℂ}

variable {y₀ : Place N} {p₀ : Parameter.LocalClass (reference y₀) n}
    {U₀ : Listing (panel y₀).Fˣ n}



open LocalSpace

variable {b : Place N} (R : LocalWeil.Reciprocity R₁) (α : ℂˣ)
    (D : Parameter (reference b) n)

variable (T' : UnramifiedModels R₂) (B' : LocalTheorems.{u}) (r : ℤ)

open LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
open Constituents
variable {M₀ : Models.{u}}


open SinglePlace.Induction SinglePlace.Induction.FiniteUnits Jacquet.Parabolic
open DefiniteCatalogue.Intrinsic.Spherical
variable {χ₀ : Ideles N →* ℂˣ} {A₀ : Type u} [Fintype A₀]
    {d₀ : A₀ → ℕ}

def onLocalUnits (χ : Ideles N →* ℂˣ) (b : Place N) :
    (panel b).Fˣ →* (ULift.{u} ℂ)ˣ :=
  (Units.map ULift.ringEquiv.symm.toMonoidHom).comp (χ.comp (slot b))

theorem smoothTwist.induction [LinearOrder A₀] [Nonempty ι]
    {X Y : LocalSpace (panel b) ι} (hX : X.simple) (hY : Y.simple)
    (h : smoothTwist χ₀ X Y)
    (hd : ∀ i, 0 < d₀ i)
    {C E : ∀ i, Parameter (reference b) (d₀ i)}
    (hc : ∀ i, smoothTwist χ₀ (onFin M₀ (C i)) (onFin M₀ (E i)))
    (D : Blocks ι (blockAt d₀)) :
    letI := (placeTopology b).top
    letI := (placeTopology b).ring
    ∃ f : smoothVectors (productAction M₀ 0 C D) ≃ₗ[ULift.{u} ℂ]
      smoothVectors (productAction M₀ 0 E D), ∀ g x,
        translate (productAction M₀ 0 E D) g (f x) =
          ((onLocalUnits χ₀ b) (GeneralLinearGroup.det g)).val •
            f (translate (productAction M₀ 0 C D) g x) := by
  letI := (placeTopology b).top
  letI := (placeTopology b).ring
  letI : Nontrivial X.space := hX.nonzero
  obtain ⟨w,hw⟩ := h
  have ho := open_kernel_of_smooth_twist
    ((onLocalUnits χ₀ b).comp GeneralLinearGroup.det) X.r Y.r hX.smooth hY.smooth w hw
  letI : ∀ i, Nonempty (blockAt d₀ i) := fun i ↦ ⟨⟨⟨0,hd i⟩⟩⟩
  unfold smoothTwist at hc
  choose e he using hc
  exact D.induction_by_character (P:=panel b) (C:=fun i ↦ (onFin M₀ (C i)).compact)
    (T:=fun i ↦ (onFin M₀ (E i)).compact) (normScale b) (onLocalUnits χ₀ b) ho
    (fun i ↦ (onFin M₀ (C i)).r) (fun i ↦ (onFin M₀ (E i)).r) e he
    (D.normalize (panel b) (panelVal b) 0)
end LocalSupport
end LocalFactors
end FullComponents
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end
end


-- Extended755.E061
section



/-! # Presenting a discrete sum and identifying the transformed Langlands constituent -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u v w
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 400000
open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
open LocalWeil Periods Periods.LocalComparison AtCoefficient Jacquet
open Dwork.Hecke SinglePlace.Induction SinglePlace.Induction.CMOrientation
open scoped SinglePlace.Induction.QuadraticData
open Patch.Monodromy Patch.Monodromy.Expansion
open SinglePlace.BaseChange SinglePlace.BaseChange.Satake.Cuspidal
namespace LocalIndices.Roster.CMFactors
open CuspidalList Isobaric SinglePlace.BaseChange.LocalComparison.Common
variable {K K' F ι T : Type u} [Field K] [NumberField K] [Field K'] [NumberField K']
    [Algebra K K'] [Field F] [Fintype ι] {J : FieldView K K'}
    {S : Set (Place K)} {L : Catalogue S T} {p n q : ℕ} [Fact p.Prime]
    {C₀ : CMOrientation.Coordinates K K'} {H : Slots J C₀}
    {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {Y : Classes.{u}} {W₀ : Y.WeilTable}
    {A : Comparison K' F L p} {j : ℂ ≃+* F}
    {V₀ : Set (Place K)} {v : Place K} {w : RootIdeal K}
    {i₀ : (Y.classes K' n).Rep} {b : (K' →ₐ[ℚ] ℂ) → ℤ} {χ : Ideles K' →* ℂˣ}



open CMNorm
variable [LinearOrder ι] {D' : Definite J (Fintype.card ι)}
    {M : SplitComponents ι D'} {A' : SplitModels ι D' F}
    {τ : D'.linear} {D : Angular.ComplexAction W₀ K'}

open CuspidalBlocks

open Jacquet.Parabolic

variable {M₁ : HypModels (ι:=ι) Y D'} {B : CuspidalBlocks ι K' Y}

namespace FullComponents
open Jacquet.FieldChange Jacquet.UnitaryForm CuspidalBlocks
attribute [local instance] RingHomInvPair.of_ringEquiv

open LocalWD
variable {X₀ : LocalWD.Catalogue.{u}} {E₀ : ArtinInputs.{u}}
    {E : Arithmetic.{u}} {B₀ : SplitPair.Source J (Fintype.card ι)}


open Jacquet.Support
open Parameter.LocalClass
set_option maxHeartbeats 8700000
set_option synthInstance.maxHeartbeats 600000

namespace LocalFactors
variable {y : Place K'} {A₁ : Parameter (reference y) n}


open LocalWeil
variable {p₁ p₂ : ClassAt y ι} {Z : LocalSpace (panel y) ι}


namespace LocalSupport
variable {N : Type u} [Field N] [NumberField N] {z : Frobenius N}
    {l : ℕ} {ρ : group z →* GL (Fin n) ℂ}

variable {y₀ : Place N} {p₀ : Parameter.LocalClass (reference y₀) n}
    {U₀ : Listing (panel y₀).Fˣ n}



open LocalSpace

variable {b : Place N} (R : LocalWeil.Reciprocity R₁) (α : ℂˣ)
    (D : Parameter (reference b) n)

variable (T' : UnramifiedModels R₂) (B' : LocalTheorems.{u}) (r : ℤ)

open LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
open Constituents
variable {M₀ : Models.{u}}


open SinglePlace.Induction SinglePlace.Induction.FiniteUnits Jacquet.Parabolic
open DefiniteCatalogue.Intrinsic.Spherical
variable {χ₀ : Ideles N →* ℂˣ} {A₀ : Type u} [Fintype A₀]
    {d₀ : A₀ → ℕ}

theorem discrete_presentation (s : FactorsAt b)
    (hs : Products.discrete (genuine b) s) (B : Parameter (reference b) n)
    (h : s.sum = parameterCode B) :
    ∃ (d : ULift.{u} (Fin s.toList.length) → ℕ)
      (C : ∀ i, Parameter (reference b) (d i)),
      (∀ i, 0 < d i) ∧ (∑ i, d i) = n ∧
      (∀ i, (C i).FrobeniusSemisimple) ∧
      (∀ i, indecomposable (parameterCode (C i))) ∧
      Finset.univ.val.map (fun i ↦ parameterCode (C i)) = s := by
  let J := ULift.{u} (Fin s.toList.length)
  let f : J → CodeAt b := fun i ↦ s.toList.get i.down
  have hm (i : J) : f i ∈ s := Multiset.mem_toList.mp (s.toList.get_mem i.down)
  have hg (i : J) : genuine b (f i) := (hs _ (hm i)).1
  unfold genuine at hg
  choose d hd hg using hg
  choose C hc he using hg
  have ha : Finset.univ.val.map (fun i ↦ parameterCode (C i)) = s := by
    simp only [he]
    let e : Fin s.toList.length ≃ J := Equiv.ulift.symm
    rw [← Finset.map_univ_equiv e,Finset.map_val,Multiset.map_map]
    change Finset.univ.val.map s.toList.get = s
    rw [Fin.univ_val_map,List.ofFn_get,Multiset.coe_toList]
  refine ⟨d,C,hd,?_,hc,fun i ↦ ?_,ha⟩
  · rw [← ha] at h
    have hd' := congrArg (operatorDimension _) h
    rw [map_multiset_sum,Multiset.map_map] at hd'
    rw [Finset.sum_eq_multiset_sum]
    exact hd'
  · rw [he]
    exact (hs _ (hm i)).2
end LocalSupport
end LocalFactors
end FullComponents
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u v w
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 400000
open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
open LocalWeil Periods Periods.LocalComparison AtCoefficient Jacquet
open Dwork.Hecke SinglePlace.Induction SinglePlace.Induction.CMOrientation
open scoped SinglePlace.Induction.QuadraticData
open Patch.Monodromy Patch.Monodromy.Expansion
open SinglePlace.BaseChange SinglePlace.BaseChange.Satake.Cuspidal
namespace LocalIndices.Roster.CMFactors
open CuspidalList Isobaric SinglePlace.BaseChange.LocalComparison.Common
variable {K K' F ι T : Type u} [Field K] [NumberField K] [Field K'] [NumberField K']
    [Algebra K K'] [Field F] [Fintype ι] {J : FieldView K K'}
    {S : Set (Place K)} {L : Catalogue S T} {p n q : ℕ} [Fact p.Prime]
    {C₀ : CMOrientation.Coordinates K K'} {H : Slots J C₀}
    {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {Y : Classes.{u}} {W₀ : Y.WeilTable}
    {A : Comparison K' F L p} {j : ℂ ≃+* F}
    {V₀ : Set (Place K)} {v : Place K} {w : RootIdeal K}
    {i₀ : (Y.classes K' n).Rep} {b : (K' →ₐ[ℚ] ℂ) → ℤ} {χ : Ideles K' →* ℂˣ}



open CMNorm
variable [LinearOrder ι] {D' : Definite J (Fintype.card ι)}
    {M : SplitComponents ι D'} {A' : SplitModels ι D' F}
    {τ : D'.linear} {D : Angular.ComplexAction W₀ K'}

open CuspidalBlocks

open Jacquet.Parabolic

variable {M₁ : HypModels (ι:=ι) Y D'} {B : CuspidalBlocks ι K' Y}

namespace FullComponents
open Jacquet.FieldChange Jacquet.UnitaryForm CuspidalBlocks
attribute [local instance] RingHomInvPair.of_ringEquiv

open LocalWD
variable {X₀ : LocalWD.Catalogue.{u}} {E₀ : ArtinInputs.{u}}
    {E : Arithmetic.{u}} {B₀ : SplitPair.Source J (Fintype.card ι)}


open Jacquet.Support
open Parameter.LocalClass
set_option maxHeartbeats 8700000
set_option synthInstance.maxHeartbeats 600000

namespace LocalFactors
variable {y : Place K'} {A₁ : Parameter (reference y) n}


open LocalWeil
variable {p₁ p₂ : ClassAt y ι} {Z : LocalSpace (panel y) ι}


namespace LocalSupport
variable {N : Type u} [Field N] [NumberField N] {z : Frobenius N}
    {l : ℕ} {ρ : group z →* GL (Fin n) ℂ}

variable {y₀ : Place N} {p₀ : Parameter.LocalClass (reference y₀) n}
    {U₀ : Listing (panel y₀).Fˣ n}



open LocalSpace

variable {b : Place N} (R : LocalWeil.Reciprocity R₁) (α : ℂˣ)
    (D : Parameter (reference b) n)

variable (T' : UnramifiedModels R₂) (B' : LocalTheorems.{u}) (r : ℤ)

open LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
open Constituents
variable {M₀ : Models.{u}}


open SinglePlace.Induction SinglePlace.Induction.FiniteUnits Jacquet.Parabolic
open DefiniteCatalogue.Intrinsic.Spherical
variable {χ₀ : Ideles N →* ℂˣ} {A₀ : Type u} [Fintype A₀]
    {d₀ : A₀ → ℕ}

/-- Compatibility for a single essentially square-integrable factor.
The character is restricted to the specified completion. -/
def discreteCharacter (M : Models.{u}) (R : LocalWeil.Reciprocity R₁)
    (b : Place N) (χ : Ideles N →* ℂˣ) : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ C : Parameter (reference b) n, C.FrobeniusSemisimple →
    indecomposable (parameterCode C) →
      ∃ E : Parameter (reference b) n, E.FrobeniusSemisimple ∧
        smoothTwist χ (onFin M C) (onFin M E) ∧
        parameterCode E = Scaling.automorphism (operatorCharacter R χ b) (parameterCode C)

theorem discreteCharacter.blocks
    (H : discreteCharacter M₀ R₂ b χ₀)
    (O : OrderedClassification M₀ b)
    {C : ∀ i, Parameter (reference b) (d₀ i)}
    (hd : ∀ i, 0 < d₀ i) (hn : 0 < ∑ i, d₀ i)
    (hc : ∀ i, (C i).FrobeniusSemisimple)
    (hi : ∀ i, indecomposable (parameterCode (C i))) :
    ∃ E : ∀ i, Parameter (reference b) (d₀ i),
      (∀ i, (E i).FrobeniusSemisimple) ∧
      (∀ i, smoothTwist χ₀ (onFin M₀ (C i)) (onFin M₀ (E i))) ∧
      Scaling.automorphism (operatorCharacter R₂ χ₀ b)
        (Finset.univ.val.map (fun i ↦ parameterCode (C i))).sum ∈
        O.composition.J (Finset.univ.val.map (fun i ↦ parameterCode (E i))) := by
  let f := Scaling.automorphism (operatorCharacter R₂ χ₀ b)
  choose E hE he hf using fun i ↦ H (hd i) (C i) (hc i) (hi i)
  refine ⟨E,hE,he,?_⟩
  have eq : f (Finset.univ.val.map (fun i ↦ parameterCode (C i))).sum =
      (Finset.univ.val.map (fun i ↦ parameterCode (E i))).sum := by
    rw [map_multiset_sum,Multiset.map_map]
    exact congrArg Multiset.sum (Multiset.map_congr rfl (fun i _ ↦ (hf i).symm))
  rw [show Scaling.automorphism (operatorCharacter R₂ χ₀ b) = f from rfl,eq]
  apply O.composition.langlands
  · have ht : Nonempty A₀ := by
      rcases isEmpty_or_nonempty A₀ with h|h
      · rw [Fintype.sum_empty] at hn
        omega
      · exact h
    obtain ⟨i⟩ := ht
    intro hz
    have hm : parameterCode (E i) ∈ Finset.univ.val.map (fun j ↦ parameterCode (E j)) :=
      Multiset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
    rw [hz] at hm
    simp at hm
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hx
    refine ⟨⟨_,hd i,E i,hE i,rfl⟩,?_⟩
    rw [hf]
    exact Scaling.indecomposable_image _ _ (hi i)
end LocalSupport
end LocalFactors
end FullComponents
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end
end


-- Extended755.E059
section





/-! # Recognizing a simple constituent in the transformed series -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u v w
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 400000
open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
open LocalWeil Periods Periods.LocalComparison AtCoefficient Jacquet
open Dwork.Hecke SinglePlace.Induction SinglePlace.Induction.CMOrientation
open scoped SinglePlace.Induction.QuadraticData
open Patch.Monodromy Patch.Monodromy.Expansion
open SinglePlace.BaseChange SinglePlace.BaseChange.Satake.Cuspidal
namespace LocalIndices.Roster.CMFactors
open CuspidalList Isobaric SinglePlace.BaseChange.LocalComparison.Common
variable {K K' F ι T : Type u} [Field K] [NumberField K] [Field K'] [NumberField K']
    [Algebra K K'] [Field F] [Fintype ι] {J : FieldView K K'}
    {S : Set (Place K)} {L : Catalogue S T} {p n q : ℕ} [Fact p.Prime]
    {C₀ : CMOrientation.Coordinates K K'} {H : Slots J C₀}
    {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {Y : Classes.{u}} {W₀ : Y.WeilTable}
    {A : Comparison K' F L p} {j : ℂ ≃+* F}
    {V₀ : Set (Place K)} {v : Place K} {w : RootIdeal K}
    {i₀ : (Y.classes K' n).Rep} {b : (K' →ₐ[ℚ] ℂ) → ℤ} {χ : Ideles K' →* ℂˣ}



open CMNorm
variable [LinearOrder ι] {D' : Definite J (Fintype.card ι)}
    {M : SplitComponents ι D'} {A' : SplitModels ι D' F}
    {τ : D'.linear} {D : Angular.ComplexAction W₀ K'}

open CuspidalBlocks

open Jacquet.Parabolic

variable {M₁ : HypModels (ι:=ι) Y D'} {B : CuspidalBlocks ι K' Y}

namespace FullComponents
open Jacquet.FieldChange Jacquet.UnitaryForm CuspidalBlocks
attribute [local instance] RingHomInvPair.of_ringEquiv

open LocalWD
variable {X₀ : LocalWD.Catalogue.{u}} {E₀ : ArtinInputs.{u}}
    {E : Arithmetic.{u}} {B₀ : SplitPair.Source J (Fintype.card ι)}


open Jacquet.Support
open Parameter.LocalClass
set_option maxHeartbeats 8700000
set_option synthInstance.maxHeartbeats 600000

namespace LocalFactors
variable {y : Place K'} {A₁ : Parameter (reference y) n}


open LocalWeil
variable {p₁ p₂ : ClassAt y ι} {Z : LocalSpace (panel y) ι}


namespace LocalSupport
variable {N : Type u} [Field N] [NumberField N] {z : Frobenius N}
    {l : ℕ} {ρ : group z →* GL (Fin n) ℂ}

variable {y₀ : Place N} {p₀ : Parameter.LocalClass (reference y₀) n}
    {U₀ : Listing (panel y₀).Fˣ n}



open LocalSpace

variable {b : Place N} (R : LocalWeil.Reciprocity R₁) (α : ℂˣ)
    (D : Parameter (reference b) n)

variable (T' : UnramifiedModels R₂) (B' : LocalTheorems.{u}) (r : ℤ)

open LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
open Constituents
variable {M₀ : Models.{u}}


open SinglePlace.Induction SinglePlace.Induction.FiniteUnits Jacquet.Parabolic
open DefiniteCatalogue.Intrinsic.Spherical
variable {χ₀ : Ideles N →* ℂˣ} {A₀ : Type u} [Fintype A₀]
    {d₀ : A₀ → ℕ}

theorem hasSeries.unique_twisted_member [LinearOrder A₀] [Nonempty ι]
    {D : Blocks ι (blockAt d₀)}
    {C E : ∀ i, Parameter (reference b) (d₀ i)}
    {A : Parameter (reference b) (Fintype.card ι)}
    {Y : LocalSpace (panel b) ι} {s : FactorsAt b} {x : CodeAt b}
    (h : hasSeries D M₀ C {parameterCode A})
    (ht : hasSeries D M₀ E s) (hx : x ∈ s)
    (hY : Y.simple) (hχ : smoothTwist χ₀ (M₀.space (ι:=ι) b A.label) Y)
    (hd : ∀ i, 0 < d₀ i)
    (hc : ∀ i, smoothTwist χ₀ (onFin M₀ (C i)) (onFin M₀ (E i))) :
    ∃ B : Parameter (reference b) (Fintype.card ι), B.FrobeniusSemisimple ∧ parameterCode B = x ∧
      linkedSpaces (v:=b) Y (M₀.space (ι:=ι) b B.label) := by
  letI := (placeTopology b).top
  letI := (placeTopology b).ring
  obtain ⟨f,hf⟩ := smoothTwist.induction (M₀.simple b _) hY hχ hd hc D
  obtain ⟨Z,hZ⟩ := h.sole
  obtain ⟨m,U,T,hn,hu,he⟩ := ht
  rw [he] at hx
  obtain ⟨i,_,hi⟩ := Multiset.mem_map.mp hx
  refine ⟨U i,hn i,hi,?_⟩
  letI := (M₀.simple (ι:=ι) b (U i).label).nonzero
  obtain ⟨u,hw⟩ := hχ
  exact StableSeries.layer_after_twisting
    ((onLocalUnits χ₀ b).comp GeneralLinearGroup.det) Z hZ
    (s:=Y.r) hY.simple f hf u hw T (hu i)
end LocalSupport
end LocalFactors
end FullComponents
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
universe u v w
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 400000
open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
open LocalWeil Periods Periods.LocalComparison AtCoefficient Jacquet
open Dwork.Hecke SinglePlace.Induction SinglePlace.Induction.CMOrientation
open scoped SinglePlace.Induction.QuadraticData
open Patch.Monodromy Patch.Monodromy.Expansion
open SinglePlace.BaseChange SinglePlace.BaseChange.Satake.Cuspidal
namespace LocalIndices.Roster.CMFactors
open CuspidalList Isobaric SinglePlace.BaseChange.LocalComparison.Common
variable {K K' F ι T : Type u} [Field K] [NumberField K] [Field K'] [NumberField K']
    [Algebra K K'] [Field F] [Fintype ι] {J : FieldView K K'}
    {S : Set (Place K)} {L : Catalogue S T} {p n q : ℕ} [Fact p.Prime]
    {C₀ : CMOrientation.Coordinates K K'} {H : Slots J C₀}
    {R₁ : ReciprocitySystem.{u}} {R₂ : LocalWeil.Reciprocity R₁}
    {Y : Classes.{u}} {W₀ : Y.WeilTable}
    {A : Comparison K' F L p} {j : ℂ ≃+* F}
    {V₀ : Set (Place K)} {v : Place K} {w : RootIdeal K}
    {i₀ : (Y.classes K' n).Rep} {b : (K' →ₐ[ℚ] ℂ) → ℤ} {χ : Ideles K' →* ℂˣ}



open CMNorm
variable [LinearOrder ι] {D' : Definite J (Fintype.card ι)}
    {M : SplitComponents ι D'} {A' : SplitModels ι D' F}
    {τ : D'.linear} {D : Angular.ComplexAction W₀ K'}

open CuspidalBlocks

open Jacquet.Parabolic

variable {M₁ : HypModels (ι:=ι) Y D'} {B : CuspidalBlocks ι K' Y}

namespace FullComponents
open Jacquet.FieldChange Jacquet.UnitaryForm CuspidalBlocks
attribute [local instance] RingHomInvPair.of_ringEquiv

open LocalWD
variable {X₀ : LocalWD.Catalogue.{u}} {E₀ : ArtinInputs.{u}}
    {E : Arithmetic.{u}} {B₀ : SplitPair.Source J (Fintype.card ι)}


open Jacquet.Support
open Parameter.LocalClass
set_option maxHeartbeats 8700000
set_option synthInstance.maxHeartbeats 600000

namespace LocalFactors
variable {y : Place K'} {A₁ : Parameter (reference y) n}


open LocalWeil
variable {p₁ p₂ : ClassAt y ι} {Z : LocalSpace (panel y) ι}


namespace LocalSupport
variable {N : Type u} [Field N] [NumberField N] {z : Frobenius N}
    {l : ℕ} {ρ : group z →* GL (Fin n) ℂ}

variable {y₀ : Place N} {p₀ : Parameter.LocalClass (reference y₀) n}
    {U₀ : Listing (panel y₀).Fˣ n}



open LocalSpace

variable {b : Place N} (R : LocalWeil.Reciprocity R₁) (α : ℂˣ)
    (D : Parameter (reference b) n)

variable (T' : UnramifiedModels R₂) (B' : LocalTheorems.{u}) (r : ℤ)

open LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
open Constituents
variable {M₀ : Models.{u}}


open SinglePlace.Induction SinglePlace.Induction.FiniteUnits Jacquet.Parabolic
open DefiniteCatalogue.Intrinsic.Spherical
variable {χ₀ : Ideles N →* ℂˣ} {A₀ : Type u} [Fintype A₀]
    {d₀ : A₀ → ℕ}

theorem code_of_label {n : ℕ} {A B : Parameter (reference b) n}
    (h : A.label = B.label) : parameterCode A = parameterCode B := by
  obtain ⟨S,hS,hN⟩ := Parameter.same_label.mp h
  apply equal.mpr
  refine EquiAction.iff_matrix.mpr ⟨S,?_⟩
  rintro (_|g)
  · exact hN
  · exact congrArg Units.val (hS g)

theorem linked_code [Nonempty ι] (T : Bijections R₂) (B : LocalTheorems.{u})
    (ht : respectsIsomorphisms T)
    (Y : LocalSpace (panel b) ι) (hY : Y.simple)
    (A : Parameter (reference b) (Fintype.card ι)) (hA : A.FrobeniusSemisimple)
    (he : linkedSpaces (v:=b) Y ((T.inverse.all B).models.space (ι:=ι) b A.label)) :
    parameterCode ((T.atPlace b).param Y hY) = parameterCode A := by
  have ha : normal A.label := ⟨_,rfl,hA⟩
  obtain ⟨h,hq⟩ := (T.atPlace b).rep_spec (ι:=ι) (Parameter.LocalClass.normalized R₂ A.label)
  exact code_of_label ((ht hY h he).trans (hq.trans (remains R₂ A.label ha)))
end LocalSupport
end LocalFactors
end FullComponents
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end
end
