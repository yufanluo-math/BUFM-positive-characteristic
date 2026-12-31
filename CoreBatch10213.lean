import CoreBatch10183
import CoreBatch10174
import CoreBatch10156
import Positive.RawFromSpectrum
import CoreBatch10178


-- Positive.ContinuousIntegralModel
section



/-! # A continuous CM packet supplies all integral models -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical
universe u v w
set_option maxHeartbeats 1200000

variable {K : Type u} [Field K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [DecidableEq ι]
    {ρ : GK K →* Point d ν} {O : Type u} [CommRing O] [IsLocalRing O]
    [IsDomain O] [IsDiscreteValuationRing O] {Q : ι → ι → Prop} {e : Symmetry Q Z}
    {χ : Z →* Oˣ} {s : GK K →* Point e χ} {f₀ : R →+* ResidueField O}

variable {p : ℕ} [Fact p.Prime]
    {F : Type u} [Field F] [Algebra O F] {r : cmGroup ρ →* Matrix ι ι F}
    {D : Type u} [CommRing D] [IsLocalRing D]

open Scaling
variable [CharZero K] [CharZero O] [CharP (ResidueField O) p] [Finite (ResidueField O)]
    [TopologicalSpace O] [CompactSpace O]
    [IsAlgClosed F] [Algebra.IsAlgebraic O F]
    [TopologicalSpace F] [T2Space F] [IsTopologicalRing F]
    {T : Type u} {L : Catalogue S T} {V₀ : Set (Place K)}
    (B : Primes.Ground L p ρ) (hf : Function.Injective (algebraMap O F))
    (hc : Continuous (algebraMap O F))
set_option synthInstance.maxHeartbeats 310000
set_option maxHeartbeats 3600000

include B hf hc
omit [CharP (ResidueField O) p] in
theorem integral_of_continuous (hr : ∀ a b, Continuous fun g ↦ r g a b) :
    Nonempty (SingleModel O r) := by
  haveI := Reduction.top_group (K := K)
  haveI := Reduction.compact_galois (K := K)
  haveI : CompactSpace (cmGroup ρ) := isCompact_iff_compactSpace.mp
    ((B.lc.comp fun z ↦ d.δ z.tag).isClosed_fiber 1).isCompact
  obtain ⟨W,A,hA⟩ := finite_definition hf hc hr
  haveI : Infinite A.D :=
    ⟨fun h ↦ IsDiscreteValuationRing.not_isField A.D (Finite.isField_of_domain A.D)⟩
  obtain ⟨u,hu,hm⟩ := scale A.cont r hr hA
  obtain ⟨t,U,he⟩ := integral A.i r A.injective hu hm
  have ht := integral_continuous A.injective A.cont hr he
  exact ⟨{ ring := A.D
           i := A.i
           compatible := A.compatible
           t := t
           adic := precision ht
           U := U
           conjugate := he }⟩

theorem RealizedPacket.models (a : RealizedPacket L χ V₀ r) :
    CoefficientModels p O r := by
  obtain ⟨X⟩ := integral_of_continuous B hf hc a.continuous
  exact X.models hf

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.ResolveInitial
section





/-! # Resolving the initial hyperspecial space by its full automorphic spectrum -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {F : FixedBase d p} {f : GK K →* F.Γ}
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {H₀ : Subgroup F.Γ}
variable {R : Type u} [Field R] {ν : Z →* Rˣ}

open Pattern IsLocalRing

variable [Fintype ι] [DecidableEq ι] {L : Catalogue S T}
    {ρ : GK K →* Point d ν}
variable [NumberField K] [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {s : ι → ℤ}

open Ordinary Matrix TameGeometry Series Curves
variable {N : Marking L p ρ C hS A} {b a : ℕ}
open Catalogue Catalogue.FullSpace Flags Geometry Conormal
variable {O Λ : Type u} [CommRing O] [IsLocalRing O] [CommRing Λ] [IsLocalRing Λ]
    [IsNoetherianRing Λ] [Finite (ResidueField Λ)] [IsAdicComplete (maximalIdeal Λ) Λ]
    {π : O} {X : FullSpace L p b ι O} {V : X.ProductAt π} {I₀ : Ideal V.R}
    {m δ gap : ℕ} {U : X.Mixed V I₀ m} {B : Family.Bases X.F U.old.S} {c : Choice}
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {Y : Entries U Q}
    {μ : Z →* (ChartRing U)ˣ} {ω : Z →* Λˣ}

variable {G : T → Chart ι (ResidueField O)} {χ : Z →* Oˣ}
namespace Marking
variable {i : T} {t : N.words.B.U →* Point e ω} {W₀ : T → Point e ω} {g₀ : N.J → Polynomial Λ}
    {r : Reps L ι Λ} {a₀ : U.old.S →+* Λ} {z₀ : X.Coord → Λ}
    {f₀ : ChartRing U →+* Λ}
open Presentation

variable {j : ResidueField R →+* ResidueField O} {u₀ : N.coords → O}

variable [IsNoetherianRing (MvPowerSeries N.coords O)]

namespace Ambient
variable {H : N.FullHypotheses X e χ G gap} {D : N.Ambient e χ H.j i}
    {q : MvPowerSeries N.coords O →+* Λ}

variable {W : D.Projection V} {S₀ : X.Directions} {D₁ : Type u} [Field D₁]
    {u₁ : Space N X →+* D₁} {P₀ : Ideal (Space N X)}
open Incidence
set_option maxHeartbeats 1500000

open Patch.RawRing
namespace Projection

open Control Spherical
variable [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] [Finite (ResidueField O)]
    [IsAdicComplete (maximalIdeal O) O] [CharP (ResidueField O) p]
    {s : GK K →* Point e χ} {v : N.M.G →* Point e χ}
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 170000

open Adeles
variable {E A₁ X₁ : Type u} [Field E] [Algebra O E] [Fintype X₁] [DecidableEq X₁]
    {R₀ : Representatives A₁ (FixedPlace N)} {P₁ : Adeles.Level A₁ X₁}
    {H₁ : RawHecke (FixedPlace N) O (X₁ → O)} {u : FixedPlace N → Oˣ}
set_option maxHeartbeats 5000000

variable [TopologicalSpace E] [IsTopologicalRing E] [T2Space E] [CharZero E]
    {I₁ : Type u} {T₁ : I₁ → Type u}
    {V₁ : ∀ i, (X₁ → O) →ₗ[O] (T₁ i → E)} {α : FixedPlace N → I₁ → ℕ → E}
    {r : I₁ → cmGroup ρ →* Matrix ι ι E}

omit [IsNoetherianRing (MvPowerSeries N.coords O)] [CharZero O] [CharP (ResidueField O) p]
    [Fintype X₁] [DecidableEq X₁] [IsDomain O] [IsDiscreteValuationRing O]
    [Finite (ResidueField O)] [IsAdicComplete (maximalIdeal O) O] in
theorem resolve_initial [Nonempty ι] (B : Primes.Ground L p ρ) (hc : Chebotarev K)
    (hd : ∀ x, (∀ i, V₁ i x = 0) → x = 0)
    (ht : ∀ z i j x, V₁ i (H₁.T z j x) = α z i j • V₁ i x)
    (ha : ∀ i, Nonempty (RealizedPacket L χ S (r i)))
    (hm : ∀ i, CoefficientModels p O (r i))
    (hs : ∀ z i, Parameter (Primes.norm z.z.v) (r i z.element)
      (α z i) (algebraMap O E (u z).val)) : FullResolution H₁.T u E := by
  intro x hx
  obtain ⟨i,hi⟩ := not_forall.mp (fun h ↦ hx (hd x h))
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hi
  obtain ⟨a⟩ := ha i
  refine ⟨⟨(LinearMap.proj k).comp (V₁ i),r i,fun z ↦ α z i,hm i,a.unramified B hc,
    a.continuous,?_,fun z ↦ hs z i⟩,hk⟩
  intro z j y
  exact congrFun (ht z i j y) k


end Projection
end Ambient
end Marking
end BUFM.Primes

end
end
