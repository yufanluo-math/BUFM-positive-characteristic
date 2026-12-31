import CoreBatch00277
import Positive.UniformTranslates
import CoreBatch10156
import CoreBatch00284
import CoreBatch00283
import CoreBatch00281
import BUFM.DiscriminantChange


-- Positive.SurvivingColumn
section




/-! # The unprojected initial eigenform supplies the fixed trace after both cuts -/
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

structure InitialEigen (R₀ : Representatives A₁ (FixedPlace N)) (P₁ : Adeles.Level A₁ X₁)
    (u : FixedPlace N → Oˣ) (s : GK K →* Point e χ) (E : Type u)
    [Field E] [Algebra O E] where
  x : X₁ → E
  ne : x ≠ 0
  d : E
  unit : IntegralUnit O d
  ordinary : Eigen P₁ R₀.positive x d
  β : FixedPlace N → ℕ → E
  eigen : ∀ i j, Eigen P₁ (R₀.good i j) x (β i j)
  satake : ∀ i : FixedPlace N, Parameter (Primes.norm i.z.v)
    ((algebraMap O E).mapMatrix (s i.z.φ⁻¹).mat.val) (β i)
    (algebraMap O E (u i).val)

omit [IsNoetherianRing (MvPowerSeries N.coords O)] [CharZero O] [CharP (ResidueField O) p]
    [DecidableEq X₁] in
theorem InitialEigen.survives [Nonempty ι] (h : InitialEigen R₀ P₁ u s E)
    (hf : Function.Injective (algebraMap O E)) (hF : Formulas R₀ P₁ H₁)
    {J₀ : Type u} [Fintype J₀] [DecidableEq J₀] {B : Basis J₀ O (X₁ → O)}
    {c : Module.End O (X₁ → O)}
    (hc : Retained (maximalIdeal O) B H₁.D (coeffAt (Set.Subset.refl S) H₁.T u) (seedLabel s S) c) :
    ∃ y : X₁ → O, y ≠ 0 ∧ c y = y ∧ ∀ i : FixedPlace N,
      (u i).val • H₁.T i 1 y = (s i.z.φ⁻¹).mat.val.trace • y := by
  obtain ⟨P₂,E₂,hP,hE,rfl⟩ := hc.witness
  obtain ⟨y,hy,h₁,h₂⟩ := h.ordinary.descend h.ne hf h.unit.1 h.unit.2.2 hF.ordinary hE
  have hs (i : FixedPlace N) : ScaledHecke (H₁.T i) (h.β i) y :=
    fun j t r ↦ h₂ _ _ _ t r (hF.spherical i j) (h.eigen i j)
  refine ⟨y,hy,?_,fun i ↦ (hs i).trace (h.satake i)⟩
  rw [LinearMap.comp_apply,h₁]
  apply hP.column (α := seedLabel (ρ := ρ) s S) (IsNoetherian.noetherian _) _ (fun _ ↦ rfl)
  intro z
  let i := toFixed N (Set.Subset.refl S) z
  rw [seedLabel,← z.lift]
  exact (hs i).charpoly hf (h.satake i) z.i


end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- Positive.SteinbergDescent
section





/-! # Initial eigenvector from descent at the prescribed level -/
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

variable {C₀ : Grid.{u}} [MulAction C₀.GroupAt A₁] {W₀ : C₀.Shape}
    [Fintype C₀.V] [Nonempty C₀.ι] {T₀ : CompactPoints A₁}
    {U₀ : Subgroup T₀.H} {c₀ : T₀.Part C₀.GroupAt}

open Isobaric.Chamber
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 330000

/-- At the coefficient prime use an embedded copy of the smooth
Steinberg quotient. Away from that prime it suffices to know the local
components at split places and the level of a fixed vector elsewhere. -/
def HasDescent (c₀ : T₀.Part C₀.GroupAt) (W₀ : C₀.Shape)
    (R₀ : Representatives A₁ (FixedPlace N)) (P₁ : Adeles.Level A₁ X₁)
    (U₀ : Subgroup T₀.H) (u : FixedPlace N → Oˣ) (s : GK K →* Point e χ)
    (E : Type u) [Field E] [Algebra O E] : Prop :=
  letI := T₀.act
  ∃ (_ : TopologicalSpace C₀.GroupAt) (_ : IsTopologicalGroup C₀.GroupAt)
    (V : Subgroup T₀.H) (_ : CompactPoints.Box c₀ U₀ (allFactors W₀.K) V)
    (D : Grid.Copy E W₀ A₁ V),
    ∀ z : FixedPlace N, Nonempty (Match P₁ (R₀.good z) (D.space P₁) (Primes.norm z.z.v)
      ((algebraMap O E).mapMatrix (s z.z.φ⁻¹).mat.val) (Units.map (algebraMap O E).toMonoidHom (u z)))

omit [IsNoetherianRing (MvPowerSeries N.coords O)] [CharZero O]
    [CharP (ResidueField O) p] [IsLocalRing O]
    [Finite (ResidueField O)] [IsAdicComplete (maximalIdeal O) O] [DecidableEq X₁]
    [TopologicalSpace E] [IsTopologicalRing E] [T2Space E] in
theorem HasDescent.initial (h : HasDescent c₀ W₀ R₀ P₁ U₀ u s E)
    (ha : T₀.At P₁ U₀) (hp : Lists (allFactors C₀.N) C₀.s R₀.positive) :
    Nonempty (InitialEigen R₀ P₁ u s E) := by
  letI := T₀.act
  obtain ⟨τ,gi,V,hV,D,hD⟩ := h
  obtain ⟨y,d,hy,hn,hd,he⟩ := D.packet O (hV.cosets ha) hp
  exact ⟨⟨y,hn,d,hd,he,fun z ↦ (hD z).some.values,fun z j ↦ (hD z).some.eigen hy j,
    fun z ↦ (hD z).some.parameter⟩⟩

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- Positive.SteinbergSeed
section




/-! # The initial ordinary vector from the untwisted level and Galois descent -/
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

variable {C₀ : Grid.{u}} [MulAction C₀.GroupAt A₁] {W₀ : C₀.Shape}
    [Fintype C₀.V] [Nonempty C₀.ι] [DecidableEq I₁]
    {V₂ : FiniteSpectrum X₁ I₁ T₁ E}

/-- One factor of the descent is the determinant twist of the product
of the Steinberg quotients. The same factor realizes the given CM
representation after the fixed scalar twist and a change of basis. -/
def SteinbergSeed (W₀ : C₀.Shape) (P₁ : Adeles.Level A₁ X₁)
    (V₂ : FiniteSpectrum X₁ I₁ T₁ E) (r : I₁ → cmGroup ρ →* Matrix ι ι E)
    (s : GK K →* Point e χ) : Prop :=
  ∃ (i : I₁) (B : GL ι E),
    Nonempty (Grid.SteinbergSummand W₀ P₁ (Set.range (V₂.inc i))) ∧
    ∀ g : cmGroup ρ, r i g =
      B.val * (algebraMap O E).mapMatrix (s g.val).mat.val * B.inv

omit [IsNoetherianRing (MvPowerSeries N.coords O)] [CharZero O]
    [CharP (ResidueField O) p] [IsLocalRing O]
    [Finite (ResidueField O)] [IsAdicComplete (maximalIdeal O) O] [DecidableEq X₁]
    [TopologicalSpace E] [IsTopologicalRing E] [T2Space E] in
theorem SteinbergSeed.initial (h : SteinbergSeed W₀ P₁ V₂ r s)
    (hp : Lists (allFactors C₀.N) C₀.s R₀.positive)
    (ht : V₂.Good P₁ R₀ α)
    (hs : ∀ z i, Parameter (Primes.norm z.z.v) (r i z.element)
      (α z i) (algebraMap O E (u z).val)) :
    Nonempty (InitialEigen R₀ P₁ u s E) := by
  obtain ⟨i,B,⟨v⟩,hB⟩ := h
  obtain ⟨y,d,hn,hd,he,hg⟩ := v.eigen O ht hp
  refine ⟨⟨y,hn,d,hd,he,fun z ↦ α z i,hg,?_⟩⟩
  intro z
  obtain ⟨w,x,hw,hq,hm,hx⟩ := hs z i
  rw [hB,Discriminant.poly_conj] at hm
  exact ⟨w,x,hw,hq,hm,hx⟩

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end
