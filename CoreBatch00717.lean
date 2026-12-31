import CoreBatch00704
import CoreBatch00446
import CoreBatch00648
import CoreBatch00325
import CoreBatch00264
import BUFM.AllInitialData
import CoreBatch00276
import CoreBatch00136
import CoreBatch00134
import CoreBatch00118
import CoreBatch00272
import CoreBatch00112


-- Positive.PairedTowers
section



/-! # Two towers with arbitrary residual multiplicities -/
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
variable (H : N.FullHypotheses X e χ G gap) {D : N.Ambient e χ H.j i}
    {q : MvPowerSeries N.coords O →+* Λ}

variable {W : D.Projection V} {S₀ : X.Directions} {D₁ : Type u} [Field D₁]
    {u₁ : Space N X →+* D₁} {P₀ : Ideal (Space N X)}
open Incidence
set_option maxHeartbeats 1500000

open Patch.RawRing
namespace Projection
variable {κ : Type u} [Fintype κ] [DecidableEq κ]
    {I₂ : ℕ → Ideal (N.WeightAlgebra X)}
    {T₂ T₃ : Patch.System (D.Symbols X) κ I₂}
    {d₂ : ℕ → ℕ} [Nonempty ι] [Fintype (Polar.Cells Q)]

variable [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    (CA : CommutativeAlgebra.{u}) (CF : Patch.CompleteFinite.{u})
    (RB : Patch.RestrictedBurnside.{u}) (hp : Irreducible π)
    (M : WeightMap W)

variable [Finite Z] {u' : Space N X →+* O} {Ξ : Type u}
    (Δ₀ : FlagFamily.System p (W.family S₀) W.old)
    (DP : DepthCriteria.{u}) (norm : Normalize.{u} p)
    (QF : QuasiFinite.{u}) (EL : EtaleLifts.{u})
    (LD : LocalDimensions.{u})
    (D₀ : N.FullSystem e χ G V i H.j)
open Incidence.FlagFamily

variable {l : O →+* Λ}
    {B₀ : X.Frames Λ} {u : Space N X →+* Λ}
    {t₁ : N.words.B.U →* Point d ω} {Y₁ : T → Point d ω}
    [Fintype (Polar.Cells P)] [CharP Λ p] [CharP (ResidueField Λ) p] [IsDomain Λ] [IsDiscreteValuationRing Λ]
    {σ : Equiv.Perm ι} (M₂ : TwoFlags d X χ σ G gap)

variable {t₀ : N.words.B.U →* Point e χ} {Y₀ : T → Point e χ}
    {r₀ : Reps L ι O} {U₀ : X.Frames O}
    (PF : ProjectiveFlags.{u}) (E : EtaleConstants.{u}) (NN : Normalizations.{u})
    (conn : Connectedness.{u}) (JN : Arc.NilpotentForm.{u})
    (Th : OldInputs.{u} p) (Prod : DomainProducts.{u})

include CA CF RB hp DP norm QF EL LD PF conn

set_option maxHeartbeats 5200000 in
theorem paired_towers (hO : Coefficient p O)
    (hD : FullSystem.Admits N X e χ G π i H.j)
    (hd : Diagonal N.run.seq.kernels d₂)
    (ht : Layers S₀ .trivial d₂ T₂) (hz : Layers S₀ .distinct d₂ T₃)
    (cong : ∀ g, Patch.AgreeAt (Ideal.span {weightC N X π}) T₂.act T₃.act (symbol g))
    (B : ∀ (V : X.ProductAt π) (W : D.Projection V), InitialData H W S₀ t₀ Y₀ r₀ U₀)
    (F : FixedForm H S₀ T₂ t₀ r₀ U₀)
    (heq : Global N.words.m N.run.seq.kernels i t₁ Y₁ 0)
    (hn : N.Near χ D.M.c l t₁ Y₁ 0) (hr : N.fitted t₁ Y₁ r) (hs : X.Special r B₀)
    (hsig : d.π N.involution = σ) (hc : N.CloseBlock M₂.coarse t₁ r) (hu : l π = 0)
    (hw : ∀ k, FullSpace.prescribed S₀ r B₀ k = 1)
    (hU : ∀ k : X.t, On P (B₀ k).val) :
    (Set.range t₁).Finite := by
  refine finite_from_towers H CA CF RB hp DP norm QF EL LD PF
    hO hD hd ht hz cong B F heq hn hr hs H.refines hc hu hw
    (blockRepresentative M₂.same) (same_representative M₂.same) ?_
  intro V W u hv z
  exact both_flags M₂ hsig hc z hp.maximalIdeal_eq (by rw [hv]; exact hu) hU H rfl
    DP CA norm conn LD hO

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- Positive.IntegralContradiction
section





/-! # The positive-characteristic integral model contradicts the two trace systems -/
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
variable (H : N.FullHypotheses X e χ G gap) {D : N.Ambient e χ H.j i}
    {q : MvPowerSeries N.coords O →+* Λ}

variable {W : D.Projection V} {S₀ : X.Directions} {D₁ : Type u} [Field D₁]
    {u₁ : Space N X →+* D₁} {P₀ : Ideal (Space N X)}
open Incidence
set_option maxHeartbeats 1500000

open Patch.RawRing
namespace Projection
variable {κ : Type u} [Fintype κ] [DecidableEq κ]
    {I₂ : ℕ → Ideal (N.WeightAlgebra X)}
    {T₂ T₃ : Patch.System (D.Symbols X) κ I₂}
    {d₂ : ℕ → ℕ} [Nonempty ι] [Fintype (Polar.Cells Q)]

variable [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    (CA : CommutativeAlgebra.{u}) (CF : Patch.CompleteFinite.{u})
    (RB : Patch.RestrictedBurnside.{u}) (hp : Irreducible π)
    (M : WeightMap W)

variable [Finite Z] {u' : Space N X →+* O} {Ξ : Type u}
    (Δ₀ : FlagFamily.System p (W.family S₀) W.old)
    (DP : DepthCriteria.{u}) (norm : Normalize.{u} p)
    (QF : QuasiFinite.{u}) (EL : EtaleLifts.{u})
    (LD : LocalDimensions.{u})
    (D₀ : N.FullSystem e χ G V i H.j)
open Incidence.FlagFamily

variable {l : O →+* Λ}
    {B₀ : X.Frames Λ} {u : Space N X →+* Λ}
    {t₁ : N.words.B.U →* Point d ω} {Y₁ : T → Point d ω}
    [Fintype (Polar.Cells P)] [CharP Λ p] [CharP (ResidueField Λ) p] [IsDomain Λ] [IsDiscreteValuationRing Λ]
    {σ : Equiv.Perm ι} (M₂ : TwoFlags d X χ σ G gap)

variable {t₀ : N.words.B.U →* Point e χ} {Y₀ : T → Point e χ}
    {r₀ : Reps L ι O} {U₀ : X.Frames O}
    (PF : ProjectiveFlags.{u}) (E : EtaleConstants.{u}) (NN : Normalizations.{u})
    (conn : Connectedness.{u}) (JN : Arc.NilpotentForm.{u})
    (Th : OldInputs.{u} p) (Prod : DomainProducts.{u})


variable {s₁ : GK K →* Point d ω} {f₁ : R →+* ResidueField Λ} [IsLocalHom l]
    {s₀ : GK K →* Point e χ} {f₀' : R →+* ResidueField O}

include CA CF RB hp DP norm QF EL LD PF conn M₂
set_option maxHeartbeats 3200000

theorem exclude_integral (hO : Coefficient p O)
    (hD : FullSystem.Admits N X e χ G π i H.j)
    (F : TraceInputs (H := H) π D S₀ d₂ I₂ κ t₀ r₀ U₀)
    (B : ∀ (V : X.ProductAt π) (W : D.Projection V), InitialData H W S₀ t₀ Y₀ r₀ U₀)
    (hsig : d.π (ρ (arch L)).tag = σ)
    (pos : InfiniteModel p L ρ s₁ f₁ r)
    (hj : ∀ x, ResidueField.map l (H.j (residue R x)) = f₁ x)
    (hl : ∀ z, l (χ z).val = (ω z).val)
    (hu : l π = 0) (hs : X.Special r B₀)
    (hw : ∀ k, FullSpace.prescribed S₀ r B₀ k = 1)
    (hU : ∀ k : X.t, On P (B₀ k).val) : False := by
  obtain ⟨v,_,_,heq,hn,hr,hc,hf⟩ :=
    N.word_witness i D.centers pos.agreement hj hl pos.places pos.bound
  apply pos.infinite
  apply hf
  have hσ : d.π N.involution = σ := by rw [show N.involution = _ from N.real,hsig]
  exact paired_towers H CA CF RB hp DP norm QF EL LD M₂ PF conn hO hD
    F.diagonal F.first F.second F.same B F.fixed heq hn hr hs hσ (hc M₂.coarse) hu hw hU

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- Positive.TraceContradiction
section





/-! # Comparison of two actual Galois representations -/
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
variable (H : N.FullHypotheses X e χ G gap) {D : N.Ambient e χ H.j i}
    {q : MvPowerSeries N.coords O →+* Λ}

variable {W : D.Projection V} {S₀ : X.Directions} {D₁ : Type u} [Field D₁]
    {u₁ : Space N X →+* D₁} {P₀ : Ideal (Space N X)}
open Incidence
set_option maxHeartbeats 1500000

open Patch.RawRing
namespace Projection
variable {κ : Type u} [Fintype κ] [DecidableEq κ]
    {I₂ : ℕ → Ideal (N.WeightAlgebra X)}
    {T₂ T₃ : Patch.System (D.Symbols X) κ I₂}
    {d₂ : ℕ → ℕ} [Nonempty ι] [Fintype (Polar.Cells Q)]

variable [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    (CA : CommutativeAlgebra.{u}) (CF : Patch.CompleteFinite.{u})
    (RB : Patch.RestrictedBurnside.{u}) (hp : Irreducible π)
    (M : WeightMap W)

variable [Finite Z] {u' : Space N X →+* O} {Ξ : Type u}
    (Δ₀ : FlagFamily.System p (W.family S₀) W.old)
    (DP : DepthCriteria.{u}) (norm : Normalize.{u} p)
    (QF : QuasiFinite.{u}) (EL : EtaleLifts.{u})
    (LD : LocalDimensions.{u})
    (D₀ : N.FullSystem e χ G V i H.j)
open Incidence.FlagFamily

variable {l : O →+* Λ}
    {B₀ : X.Frames Λ} {u : Space N X →+* Λ}
    {t₁ : N.words.B.U →* Point d ω} {Y₁ : T → Point d ω}
    [Fintype (Polar.Cells P)] [CharP Λ p] [CharP (ResidueField Λ) p] [IsDomain Λ] [IsDiscreteValuationRing Λ]
    {σ : Equiv.Perm ι} (M₂ : TwoFlags d X χ σ G gap)

variable {t₀ : N.words.B.U →* Point e χ} {Y₀ : T → Point e χ}
    {r₀ : Reps L ι O} {U₀ : X.Frames O}
    (PF : ProjectiveFlags.{u}) (E : EtaleConstants.{u}) (NN : Normalizations.{u})
    (conn : Connectedness.{u}) (JN : Arc.NilpotentForm.{u})
    (Th : OldInputs.{u} p) (Prod : DomainProducts.{u})


def HasTraces (H : N.FullHypotheses X e χ G gap)
    (π : O) (D : N.Ambient e χ H.j i) (S₀ : X.Directions)
    (s₀ : GK K →* Point e χ) (r₀ : Reps L ι O) (U₀ : X.Frames O) : Prop :=
  ∀ (v : N.M.G →* Point e χ), AdicPoints v → v.comp N.M.π = s₀ →
    ∃ (κ : Type u) (_ : Fintype κ) (_ : DecidableEq κ) (d₂ : ℕ → ℕ),
      Nonempty (TraceInputs (H := H) π D S₀ d₂ (targetIdeal N X) κ (N.pullWords v) r₀ U₀)

variable {s₁ : GK K →* Point d ω} {f₁ : R →+* ResidueField Λ} [IsLocalHom l]
    {s₀ : GK K →* Point e χ} {f₀' : R →+* ResidueField O}

include CA CF RB hp DP norm QF EL LD PF conn M₂
set_option maxHeartbeats 3200000

theorem exclude_model (hO : Coefficient p O)
    (hD : FullSystem.Admits N X e χ G π i H.j)
    (traces : HasTraces H π D S₀ s₀ r₀ U₀)
    (hy : N.GoodTargets {x | Discriminant.value (s₀ x.val).mat.val ≠ 0})
    (h : ExactLift ρ S s₀ f₀') (hi : ∀ x, H.j (residue R x) = f₀' x)
    (hr : ∀ k (x : L.oldGroup k), r₀ k x = (s₀ x.val).mat)
    (hb : MinorBound p L s₀ r₀)
    (hd : X.OrdinaryBasis r₀ U₀)
    (ha : X.distinctWeights (FullSpace.prescribed S₀ r₀ U₀))
    (hsig : d.π (ρ (arch L)).tag = σ)
    (pos : InfiniteModel p L ρ s₁ f₁ r)
    (hj : ∀ x, ResidueField.map l (H.j (residue R x)) = f₁ x)
    (hl : ∀ z, l (χ z).val = (ω z).val)
    (hu : l π = 0) (hs : X.Special r B₀)
    (hw : ∀ k, FullSpace.prescribed S₀ r B₀ k = 1)
    (hU : ∀ k : X.t, On P (B₀ k).val) : False := by
  haveI := hO.residue
  haveI := hO.prime
  obtain ⟨v,hv,he,B⟩ := initial_at_all_products (π := π) H hp D h hi hr hb hy hd ha
  obtain ⟨κ,hκ,δ,d₂,⟨F⟩⟩ := traces v hv he
  exact exclude_integral H CA CF RB hp DP norm QF EL LD M₂ PF conn hO hD F B
    hsig pos hj hl hu hs hw hU

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- Positive.BeforeMarking
section





/-! # The data that precede the choice of auxiliary primes -/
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

open Incidence Incidence.FlagFamily
universe v
set_option maxHeartbeats 1800000

/-- Commutative algebra, representation theory and local geometry used in
the analysis of deformation spaces. Each field is a separate external
hypothesis. There is no hypothesis on the support of a Hecke module. -/
structure ChartLaws.{w} (p : ℕ) [Fact p.Prime] : Prop where
  depth : DepthCriteria.{w}
  series : CommutativeAlgebra.{w}
  burnside : Patch.RestrictedBurnside.{w}
  dimensions : LocalDimensions.{w}
  quasi : QuasiFinite.{w}
  etale : EtaleLifts.{w}
  flags : ProjectiveFlags.{w}
  connected : Connectedness.{w}
  finite : Normalizations.{w}
  jordan : Arc.NilpotentForm.{w}
  tame : OldInputs.{w} p
  products : DomainProducts.{w}
  borel : SingleBlock.BorelLaws.{w}

theorem ChartLaws.complete (_H : ChartLaws.{u} p) : Patch.CompleteFinite.{u} :=
  Patch.CompleteAlgebra.complete_finite

theorem ChartLaws.constants (H : ChartLaws.{u} p) : EtaleConstants.{u} :=
  Geometry.EtaleConstruction.constants H.complete

theorem ChartLaws.normalize (H : ChartLaws.{u} p) : Normalize.{u} p :=
  Reduction.FiniteDVR.normalize H.finite p

structure BeforeMarking (ρ : GK K →* Point d ν) (X : FullSpace L p b ι O)
    (e : Symmetry Q Z) (χ : Z →* Oˣ) (f₀ : R →+* ResidueField O)
    (G : T → Chart ι (ResidueField O)) (gap : ℕ) : Prop where
  point : Primes.Ground L p ρ
  tags : Function.Surjective (tag ρ)
  refines : Refines d e
  full : ∀ i j, Q i j
  bound : CyclotomicWitness ρ p b
  odd : p ≠ 2 → ∃ x, cyclotomic K p x = -1 ∧ d.δ (tag ρ x) = 1
  center : p = 2 → ∃ o, d.π (ρ (arch L)).tag o = o
  dyadic : p = 2 → ∀ z, χ z = 1
  real : χ (ρ (arch L)).tag = 1
  scalars : ∀ z, f₀ (ν z).val = residue O (χ z).val
  large : 2 * Fintype.card ι + 1 < Nat.card (ResidueField O)
  degrees : (∑ i, X.deg i) = Fintype.card L.real.W
  flags : ∀ i : X.t, X.idx i = (G i).idx
  estimate : SectionTen.UniversalGap Q (d.π (ρ (arch L)).tag) G X.deg
    (Fintype.card L.real.W) (2*(Fintype.card L.real.W * Fintype.card ι)) gap
  gap_bound : SectionTen.Large ι T gap

variable {f₀ : R →+* ResidueField O}

def prepare (H : BeforeMarking ρ X e χ f₀ G gap) (N : Marking L p ρ C hS A)
    (hon : N.G.dual.OnUnits) : N.FullHypotheses X e χ G gap :=
  ⟨H.point,H.tags,H.refines,H.full,hon,H.bound,H.odd,H.center,H.dyadic,H.real,
    ⟨embeddingOf f₀,fun z ↦ (embedding_residue f₀ _).trans (H.scalars z)⟩,H.large,
    H.degrees,H.flags,by
      rw [← H.refines.permutation,show N.involution = _ from N.real]
      exact H.estimate,H.gap_bound⟩

end Marking
end BUFM.Primes

end
end


-- Positive.ChooseMarks
section



/-! # Choosing both auxiliary lists independently of the Hecke spaces -/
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

open Incidence Incidence.FlagFamily
universe v
set_option maxHeartbeats 1800000

variable [Finite Z] [Nonempty ι] [Fintype (Polar.Cells Q)]
    [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [IsAdicComplete (maximalIdeal O) O]
    {f₀ : R →+* ResidueField O} {S₀ : X.Directions} {i : T}
    {s₀ : GK K →* Point e χ} {r₀ : Reps L ι O} {U₀ : X.Frames O}
    {W₀ : Set (paired p (tag ρ)).ker}
open Ambient.Projection

theorem BeforeMarking.choose (E : ChartLaws.{u} p) (B : BeforeMarking ρ X e χ f₀ G gap)
    (hO : Coefficient p O) (hp : Irreducible π)
    (C : ClassicalPrimes K p) (hS : S.Finite) (hs : ContainsP S p) (hA : A.Finite)
    (M : L.FieldDuality p) (hu : M.OnUnits)
    (a : X.t)
    (hr : Dense W₀) (i : T) :
    ∃ (N : Marking L p ρ C hS A) (H : N.FullHypotheses X e χ G gap),
      (∀ x, H.j (residue R x) = f₀ x) ∧
      N.GoodTargets W₀ ∧ FullSystem.Admits N X e χ G π i H.j := by
  haveI := hO.prime
  haveI := hO.residue
  obtain ⟨N,hN,_,h₁⟩ := first B.point C hS hs hA M hr 1
  let H := prepare B N (hN ▸ hu)
  obtain ⟨J',hJ,D₂,W₂,_,hg,had⟩ := FullSystem.enlarge H E.depth E.series E.constants
    E.finite E.normalize E.connected hp E.dimensions E.jordan E.tame E.products E.borel
    Reduction.Density.image_spanning a hr h₁ i 1
  exact ⟨_,H.enlarged D₂ W₂,embedding_residue f₀,hg,had⟩

end Marking
end BUFM.Primes

end
end


-- Positive.ExcludeAtZero
section


/-! # Eliminating the positive-characteristic model after the arithmetic choices -/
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

open Incidence Incidence.FlagFamily
universe v
set_option maxHeartbeats 1800000

variable [Finite Z] [Nonempty ι] [Fintype (Polar.Cells Q)]
    [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [IsAdicComplete (maximalIdeal O) O]
    {f₀ : R →+* ResidueField O} {S₀ : X.Directions} {i : T}
    {s₀ : GK K →* Point e χ} {r₀ : Reps L ι O} {U₀ : X.Frames O}
    {W₀ : Set (paired p (tag ρ)).ker}
open Ambient.Projection

def TraceFamily (ρ : GK K →* Point d ν) (C : ClassicalPrimes K p) (hS : S.Finite)
    (A : Set ℕ) (e : Symmetry Q Z) (χ : Z →* Oˣ) (f₀ : R →+* ResidueField O)
    (π : O) (G : T → Chart ι (ResidueField O)) (gap : ℕ)
    (S₀ : X.Directions) (s₀ : GK K →* Point e χ) (r₀ : Reps L ι O) (U₀ : X.Frames O) : Prop :=
  ∀ (N : Marking L p ρ C hS A) [IsNoetherianRing (MvPowerSeries N.coords O)]
    (H : N.FullHypotheses X e χ G gap), (∀ x, H.j (residue R x) = f₀ x) →
    ∀ (i : T) (D : N.Ambient e χ H.j i), HasTraces H π D S₀ s₀ r₀ U₀

variable {f₁ : R →+* ResidueField Λ} {l : O →+* Λ} [IsLocalHom l]
    [CharP Λ p] [CharP (ResidueField Λ) p] [IsDomain Λ] [IsDiscreteValuationRing Λ]
    {s₁ : GK K →* Point d ω} {r : Reps L ι Λ} {B₀ : X.Frames Λ}
    [Fintype (Polar.Cells P)] {σ : Equiv.Perm ι}

set_option maxHeartbeats 4700000
theorem BeforeMarking.exclude (E : ChartLaws.{u} p) (B : BeforeMarking ρ X e χ f₀ G gap)
    (hO : Coefficient p O) (hp : Irreducible π)
    (C : ClassicalPrimes K p) (hS : S.Finite) (hs : ContainsP S p) (hA : A.Finite)
    (M : L.FieldDuality p) (hu : M.OnUnits)
    (a : X.t)
    (F : TwoFlags d X χ σ G gap)
    (traces : TraceFamily ρ C hS A e χ f₀ π G gap S₀ s₀ r₀ U₀)
    (hy : Dense {x : (paired p (tag ρ)).ker | Discriminant.value (s₀ x.val).mat.val ≠ 0})
    (h : ExactLift ρ S s₀ f₀)
    (hr : ∀ k (x : L.oldGroup k), r₀ k x = (s₀ x.val).mat)
    (hb : MinorBound p L s₀ r₀)
    (hd : X.OrdinaryBasis r₀ U₀)
    (ha : X.distinctWeights (FullSpace.prescribed S₀ r₀ U₀))
    (hsig : d.π (ρ (arch L)).tag = σ)
    (pos : InfiniteModel p L ρ s₁ f₁ r)
    (hj : ∀ x, ResidueField.map l (f₀ x) = f₁ x)
    (hl : ∀ z, l (χ z).val = (ω z).val)
    (hπ : l π = 0) (hB : X.Special r B₀)
    (hw : ∀ k, FullSpace.prescribed S₀ r B₀ k = 1)
    (hU : ∀ k : X.t, On P (B₀ k).val) : False := by
  obtain ⟨N,H,hi,hg,hD⟩ := B.choose E hO hp C hS hs hA M hu a hy a.val
  haveI := hO.residue
  haveI := hO.prime
  letI : Fintype N.letters := Fintype.ofFinite _
  haveI := (E.series.complete O N.coords).1
  obtain ⟨D⟩ := H.ambient E.series a.val
  exact exclude_model H E.series E.complete E.burnside hp E.depth E.normalize E.quasi E.etale
    E.dimensions F E.flags E.connected hO hD (traces N H hi a.val D) hg h hi hr hb hd ha
    hsig pos (fun x ↦ by rw [hi,hj]) hl hπ hB hw hU

end Marking
end BUFM.Primes

end
end


-- Positive.BeforeFlags
section




/-! # Arithmetic data independent of the flag order -/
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

open Incidence Incidence.FlagFamily
universe v
set_option maxHeartbeats 1800000
structure BeforeFlags (ρ : GK K →* Point d ν) (X : FullSpace L p b ι O)
    (e : Symmetry Q Z) (χ : Z →* Oˣ) (f₀ : R →+* ResidueField O) : Prop where
  point : Primes.Ground L p ρ
  tags : Function.Surjective (tag ρ)
  refines : Refines d e
  full : ∀ i j, Q i j
  bound : CyclotomicWitness ρ p b
  odd : p ≠ 2 → ∃ x, cyclotomic K p x = -1 ∧ d.δ (tag ρ x) = 1
  center : p = 2 → ∃ o, d.π (ρ (arch L)).tag o = o
  dyadic : p = 2 → ∀ z, χ z = 1
  real : χ (ρ (arch L)).tag = 1
  scalars : ∀ z, f₀ (ν z).val = residue O (χ z).val
  large : 2 * Fintype.card ι + 1 < Nat.card (ResidueField O)
  degrees : (∑ i, X.deg i) = Fintype.card L.real.W

variable {f₀ : R →+* ResidueField O}
open Reduction
omit [NumberField K] in
theorem BeforeFlags.placed (D : BeforeFlags ρ X e χ f₀) (G : T → Chart ι (ResidueField O))
    (h : SectionTen.UniversalGap Q (d.π (ρ (arch L)).tag) G X.deg
      (Fintype.card L.real.W) (2*(Fintype.card L.real.W * Fintype.card ι)) gap)
    (hl : SectionTen.Large ι T gap) :
    BeforeMarking ρ (withOrders X (fun i ↦ (G i).idx)) e χ f₀ G gap :=
  ⟨D.point,D.tags,D.refines,D.full,D.bound,D.odd,D.center,D.dyadic,D.real,D.scalars,
    D.large,D.degrees,fun _ ↦ rfl,h,hl⟩


end Marking
end BUFM.Primes

end
end


-- Positive.ExcludeIntegral
section




/-! # Eliminating an integral lattice with the original positive-characteristic coefficients -/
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
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {ν : Z →* (IsLocalRing.ResidueField Λ)ˣ}

open Pattern IsLocalRing

variable [Fintype ι] [DecidableEq ι] {L : Catalogue S T}
    {ρ : GK K →* Point d ν}
variable [NumberField K] [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {s : ι → ℤ}

open Ordinary Matrix TameGeometry Series Curves
variable {N : Marking L p ρ C hS A} {b a : ℕ}
open Catalogue Catalogue.FullSpace Flags Geometry Conormal
variable {O : Type u} [CommRing O] [IsLocalRing O]
    [IsNoetherianRing Λ] [Finite (ResidueField Λ)] [IsAdicComplete (maximalIdeal Λ) Λ]
    {π : O} {X : FullSpace L p b ι O} {V : X.ProductAt π} {I₀ : Ideal V.R}
    {m δ gap : ℕ} {U : X.Mixed V I₀ m} {B : Family.Bases X.F U.old.S} {c : Choice}
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {Y : Entries U Q}
    {μ : Z →* (ChartRing U)ˣ} {ω : Z →* Λˣ}

variable {G : T → Chart ι (ResidueField O)} {χ : Z →* Oˣ}
namespace Marking

open Incidence Incidence.FlagFamily
universe v
set_option maxHeartbeats 1800000

variable [Finite Z] [Nonempty ι] [Fintype (Polar.Cells Q)]
    [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [IsAdicComplete (maximalIdeal O) O]
    {f₀ : ResidueField Λ →+* ResidueField O} {S₀ : X.Directions} {i : T}
    {s₀ : GK K →* Point e χ} {r₀ : Reps L ι O} {U₀ : X.Frames O}
    {W₀ : Set (paired p (tag ρ)).ker}
open Ambient.Projection

variable {η : Z →* Λˣ}
    [CharP Λ p] [CharP (ResidueField Λ) p] [IsDomain Λ] [IsDiscreteValuationRing Λ]
    {s₁ : GK K →* Point d ω} {r : Reps L ι Λ} 
    [Fintype (Polar.Cells P)] {σ : Equiv.Perm ι}
set_option maxHeartbeats 4700000
theorem BeforeMarking.exclude_integral (E : ChartLaws.{u} p) (B : BeforeMarking ρ X e χ f₀ G gap)
    (hO : Coefficient p O) (hp : Irreducible π)
    (C : ClassicalPrimes K p) (hS : S.Finite) (hs : ContainsP S p) (hA : A.Finite)
    (M : L.FieldDuality p) (hu : M.OnUnits)
    (a : X.t)
    (F : TwoFlags d X χ σ G gap)
    (traces : TraceFamily ρ C hS A e χ f₀ π G gap S₀ s₀ r₀ U₀)
    (hy : Dense {x : (paired p (tag ρ)).ker | Discriminant.value (s₀ x.val).mat.val ≠ 0})
    (h : ExactLift ρ S s₀ f₀)
    (hr : ∀ k (x : L.oldGroup k), r₀ k x = (s₀ x.val).mat)
    (hb : MinorBound p L s₀ r₀)
    (hd : X.OrdinaryBasis r₀ U₀)
    (ha : X.distinctWeights (FullSpace.prescribed S₀ r₀ U₀))
    (hsig : d.π (ρ (arch L)).tag = σ)
    (Et : PositiveBG.EqualEtale.{u} p) (pos : InfiniteModel p L ρ s₁ (RingHom.id _) r)
    (hν : ∀ z, residue Λ (ω z).val = (ν z).val)
    (plan : Reduction.MobilePlan X P r) : False := by
  haveI := hO.residue
  haveI := hO.prime
  obtain ⟨U⟩ := Et f₀
  obtain ⟨l,hl,hj,hc,hπ⟩ := PositiveBG.compared_scalars (p := p) E.constants U
    (η := ω) (χ := χ) (fun z ↦ by rw [hν,B.scalars])
  let g := algebraMap Λ U.A
  have hi : Function.Injective g := FaithfulSMul.algebraMap_injective _ _
  haveI := charP_of_injective_ringHom hi p
  haveI := charP_of_injective_ringHom (ResidueField.map g).injective p
  have pos' := pos.extend (μ := induced g ω) hi (fun _ ↦ rfl)
  obtain ⟨hB,hw,hU⟩ := plan.extend g S₀
  exact B.exclude E hO hp C hS hs hA M hu a F traces hy h hr hb hd ha hsig
    pos' hj hc (hπ π hp) hB hw hU


end Marking
end BUFM.Primes

end
end


-- Positive.PairedFlags
section



/-! # Choosing both charts after fixing the arithmetic datum -/
noncomputable section
namespace BUFM.SectionTen
open Matrix Module IsLocalRing Polar GeneralBUFM GeneralBUFM.Node
open BUFM.Flags (Chart)
universe u v w
set_option maxHeartbeats 1200000

variable {ι ω κ k L T : Type u} [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω]
    [DecidableEq κ] [Field k] [Field L]

variable [Subsingleton ω] (o : Order ι) (β : ι → κ) (full : Bool)

open Reduction Reduction.PairedModel Lattice

open Primes Primes.Catalogue
variable {K : Type u} [Field K] {p b : ℕ} [Fact p.Prime] {S : Set (Place K)}
    {O : Type u} [CommRing O] {U : Catalogue S T} [Fintype T]
    {X : FullSpace U p b (Rows ι ω) O} (t : T → Option (Tag ι ω))
    {gap deg : ℕ}

open Primes.Catalogue.FullSpace
variable {P : ι → ι → Prop} {Z : Type u} [Group Z]
    {d : Symmetry (parts (O := ω) P) Z} {χ : Z →* Oˣ}
    [IsLocalRing O] [Finite (ResidueField O)]
    {Q : Rows ι ω → Rows ι ω → Prop} {e : Symmetry Q Z} 
    {ν : Z →* kˣ} {f₀ : k →+* ResidueField O} {ρ : GK K →* Point d ν}

open Primes.Marking

include o in
theorem paired_flags (B : BeforeFlags ρ X e χ f₀) (hp : ∀ i j, P i j ↔ β i = β j)
    (hs : Sides d χ Whole.direction) (ht : Thick β) (hm : Mass t X.deg)
    (hg : (gap : ℤ) ≤ 2 * weight t X.deg none) (hl : Large (Rows ι ω) T gap)
    (hsig : d.π (ρ (arch U)).tag = PairedModel.flip) :
    ∃ G : T → Chart (Rows ι ω) (ResidueField O),
      BeforeMarking ρ (withOrders X (fun i ↦ (G i).idx)) e χ f₀ G gap ∧
      Nonempty (TwoFlags d (withOrders X (fun i ↦ (G i).idx)) χ PairedModel.flip G gap) := by
  let G := fun i ↦ rowChart o β true (ResidueField O) (t i)
  refine ⟨G, B.placed G ?_ hl, ⟨row_flags o β t hp hs ht hm hg B.degrees (fun _ ↦ rfl)⟩⟩
  rw [hsig]
  exact row_full o β t X.deg ht hm hg B.degrees B.full

end BUFM.SectionTen

end
end
