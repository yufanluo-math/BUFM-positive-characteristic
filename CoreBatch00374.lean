import CoreBatch00325
import BUFM.TransferLine
import BUFM.ReachCenter
import CoreBatch00324
import CoreBatch00263
import BUFM.ConstantGraded
import CoreBatch00105
import CoreBatch00107
import BUFM.ResidueChart


-- BUFM.SubchartCenter
section






/-! # The rational basis reached at the far end of a line -/
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} 
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {z : J → Frobenius K} 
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
    [Finite (ResidueField Λ)]
    {π : O} {X : FullSpace L p b ι O} {V : X.ProductAt π} {I₀ : Ideal V.R}
    {m δ gap : ℕ} {U : X.Mixed V I₀ m} {B : Family.Bases X.F U.old.S} {c : Choice}
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {Y : Entries U Q}
    {μ : Z →* (ChartRing U)ˣ} {ω : Z →* Λˣ}

variable {G : T → Chart ι (ResidueField O)} {χ : Z →* Oˣ}
namespace Marking
variable {i : T}  {g₀ : N.J → Polynomial Λ}
    {r : Reps L ι Λ} {a₀ : U.old.S →+* Λ} {z₀ : X.Coord → Λ}
    {f₀ : ChartRing U →+* Λ}
open Presentation

variable {j : ResidueField R →+* ResidueField O} {u₀ : N.coords → O}

variable [IsNoetherianRing (MvPowerSeries N.coords O)]
    [IsNoetherianRing (MvPowerSeries N.coords Λ)]
    {P₀ : ι → ι → Prop} {e₀ : Symmetry P₀ Z} {l : O →+* Λ}
    {M : Presentation N.words.B.w e₀ ω N.run.seq.kernels N.words.m i}
    {B₀ : X.Frames Λ}
namespace Ambient
variable {D : N.Ambient e χ j i} {S₀ : X.Directions} {W : D.Projection V}
local notation "𝔸" => MvPowerSeries N.coords Λ
local notation "j₀" => MvPowerSeries.C N.coords Λ

namespace Projection
open Incidence

namespace Subchart
variable (F : W.Subchart S₀ M l r B₀)
    {Γ : Type u} [CommRing Γ] [IsNoetherianRing Γ] {q : MvPowerSeries N.coords Λ →+* Γ}

open BasisSpace
variable {J₀ : Ideal (MvPowerSeries N.coords Λ)}
    {G₀ : X.Frames (ResidueField V.R)} {w₁ : Ideal (Space N X)}

variable {Δ : Type u} [CommRing Δ] [IsLocalRing Δ] [Finite (ResidueField Δ)]
    [IsAdicComplete (maximalIdeal Δ) Δ] {g : MvPowerSeries N.coords Λ →+* Δ}
    {B₁ : X.Frames Δ} {b₁ : Λ →+* disk Δ}


open FlagFamily FlagFamily.Display

def Target (X : FullSpace L p b ι O) (l : O →+* Δ) (B₁ : X.Frames Δ)
    (G : T → Chart ι (ResidueField O)) : Prop :=
  ∀ j : X.t, ∃ U : GL ι O, GeneralLinearGroup.map (residue O) U = (G j).U ∧
    GeneralLinearGroup.map (residue Δ) (B₁ j) = GeneralLinearGroup.map ((residue Δ).comp l) U

omit [Finite (ResidueField Λ)] [IsAdicComplete (maximalIdeal Δ) Δ] in
set_option maxHeartbeats 1300000 in
theorem center (hO : Coefficient p O) (CA : CommutativeAlgebra.{u})
    (h : Target X ((g.comp j₀).comp l) B₁ G)
    (t : Space N X →+* ResidueField V.R) (ht : t.comp W.old = residue V.R) :
    RingHom.ker (encode ((residue Δ).comp (g.comp F.pull))
      (Incidence.change (residue Δ) B₁)) = RingHom.ker (encode t (selectedBasis V G)) := by
  let u := g.comp F.pull
  haveI := toward_finite (u.comp W.old)
  let e' := ResidueField.map (u.comp W.old)
  have hu : (residue Δ).comp u = e'.comp t := by
    apply field_ext (W.old_onto hO CA) (finite_ker _) (finite_ker _)
    rw [RingHom.comp_assoc W.old u _,RingHom.comp_assoc W.old t e',ht]
    exact RingHom.ext fun x ↦ (ResidueField.map_residue _ _).symm
  have hv : ((residue Δ).comp ((g.comp j₀).comp l)) =
      (e'.comp (residue V.R)).comp V.l := by
    rw [← ht,← RingHom.comp_assoc W.old t e',← hu,RingHom.comp_assoc W.old u _,
      RingHom.comp_assoc V.l _ (residue Δ),W.origin]
    change _ = (residue Δ).comp ((g.comp F.pull).comp W.base)
    rw [RingHom.comp_assoc W.base F.pull g,F.coeff]
    rfl
  have hb : Incidence.change (residue Δ) B₁ = Incidence.change e' (selectedBasis V G) := by
    haveI := V.over.finite
    haveI := toward_finite V.l
    funext k
    obtain ⟨U,hU,hB⟩ := h k
    rw [Incidence.change,hB,Incidence.change,selectedBasis,← hU]
    apply Units.ext
    apply Matrix.ext
    intro i j
    exact (RingHom.congr_fun hv (U.val i j)).trans
      (congrArg e' (ResidueField.map_residue V.l _)).symm
  rw [hb,hu,← encoding,RingHom.ker_comp_of_injective _ e'.injective]


end Subchart
end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.SubchartLine
section



/-! # A polynomial line of bases in a formal subproblem -/
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} 
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {z : J → Frobenius K} 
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
    [Finite (ResidueField Λ)]
    {π : O} {X : FullSpace L p b ι O} {V : X.ProductAt π} {I₀ : Ideal V.R}
    {m δ gap : ℕ} {U : X.Mixed V I₀ m} {B : Family.Bases X.F U.old.S} {c : Choice}
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {Y : Entries U Q}
    {μ : Z →* (ChartRing U)ˣ} {ω : Z →* Λˣ}

variable {G : T → Chart ι (ResidueField O)} {χ : Z →* Oˣ}
namespace Marking
variable {i : T}  {g₀ : N.J → Polynomial Λ}
    {r : Reps L ι Λ} {a₀ : U.old.S →+* Λ} {z₀ : X.Coord → Λ}
    {f₀ : ChartRing U →+* Λ}
open Presentation

variable {j : ResidueField R →+* ResidueField O} {u₀ : N.coords → O}

variable [IsNoetherianRing (MvPowerSeries N.coords O)]
    [IsNoetherianRing (MvPowerSeries N.coords Λ)]
    {P₀ : ι → ι → Prop} {e₀ : Symmetry P₀ Z} {l : O →+* Λ}
    {M : Presentation N.words.B.w e₀ ω N.run.seq.kernels N.words.m i}
    {B₀ : X.Frames Λ}
namespace Ambient
variable {D : N.Ambient e χ j i} {S₀ : X.Directions} {W : D.Projection V}
local notation "𝔸" => MvPowerSeries N.coords Λ
local notation "j₀" => MvPowerSeries.C N.coords Λ

namespace Projection
open Incidence

namespace Subchart
variable (F : W.Subchart S₀ M l r B₀)
    {Γ : Type u} [CommRing Γ] [IsNoetherianRing Γ] {q : MvPowerSeries N.coords Λ →+* Γ}

open BasisSpace
variable {J₀ : Ideal (MvPowerSeries N.coords Λ)}
    {G₀ : X.Frames (ResidueField V.R)} {w₁ : Ideal (Space N X)}

variable {Δ : Type u} [CommRing Δ] [IsLocalRing Δ] [IsNoetherianRing Δ] [Finite (ResidueField Δ)]
    [IsAdicComplete (maximalIdeal Δ) Δ] {g : MvPowerSeries N.coords Λ →+* Δ}
    {B₁ : X.Frames Δ} {b₁ : Λ →+* disk Δ}

variable {β : Λ →+* Δ}


structure Line (l : O →+* Λ) (r : Reps L ι Λ) (B₀ : X.Frames Λ) (β : Λ →+* Δ)
    (b₁ : Λ →+* disk Δ) (B₁ : X.Frames Δ) : Prop where
  zero : (MvPowerSeries.constantCoeff (ULift.{u} Unit) Δ).comp b₁ = β
  coeff : b₁.comp l = (scalar Δ).comp (β.comp l)
  locals : ∀ k x, b₁.mapMatrix (r k x).val = ((scalar Δ).comp β).mapMatrix (r k x).val
  fixed : ∀ j : X.t, GeneralLinearGroup.map b₁ (B₀ j) =
    GeneralLinearGroup.map ((scalar Δ).comp β) (B₀ j) ∨
      ∀ x, ((scalar Δ).comp β).mapMatrix (r j x).val = 1
  linear : ∀ k, BasisSpace.entries (Incidence.change b₁ B₀) k =
    BasisSpace.linear (BasisSpace.entries (Incidence.change β B₀) k) (BasisSpace.entries B₁ k)

omit [Finite (ResidueField Λ)] in
set_option maxHeartbeats 1500000 in
theorem vary_line (CA : CommutativeAlgebra.{u}) (hi : M.ideal ≤ RingHom.ker g)
    (h : Line l r B₀ (g.comp j₀) b₁ B₁) :
    ∃ q : 𝔸 →+* disk Δ, M.ideal ≤ RingHom.ker q ∧
      (MvPowerSeries.constantCoeff (ULift.{u} Unit) Δ).comp q = g ∧
      q.comp F.polynomial = formal (g.comp F.pull)
        (BasisSpace.entries (Incidence.change (g.comp j₀) B₀)) (BasisSpace.entries B₁) := by
  haveI := (CA.complete Δ (ULift.{u} Unit)).1
  haveI := (CA.complete Δ (ULift.{u} Unit)).2
  haveI := residue_series (τ := (ULift.{u} Unit)) (Λ := Δ)
  obtain ⟨q,hq,hb,hg,he⟩ := F.vary hi
    (s₁ := scalar Δ) (s₂ := MvPowerSeries.constantCoeff (ULift.{u} Unit) Δ)
    (RingHom.ext fun x ↦ by
      change MvPowerSeries.constantCoeff (ULift.{u} Unit) Δ (MvPowerSeries.C (ULift.{u} Unit) Δ x) = x
      rw [MvPowerSeries.constantCoeff_C]) h.zero h.coeff h.locals
    (prescribed_fixed S₀ h.locals h.fixed)
  refine ⟨q,hq,hg,?_⟩
  rw [F.polynomial_map,hb,he,encode,formal]
  exact congrArg (MvPolynomial.eval₂Hom _) (funext h.linear)


end Subchart
end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.SubchartEndpoint
section


/-! # A component with the required two specializations -/
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} 
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {z : J → Frobenius K} 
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
    [Finite (ResidueField Λ)]
    {π : O} {X : FullSpace L p b ι O} {V : X.ProductAt π} {I₀ : Ideal V.R}
    {m δ gap : ℕ} {U : X.Mixed V I₀ m} {B : Family.Bases X.F U.old.S} {c : Choice}
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {Y : Entries U Q}
    {μ : Z →* (ChartRing U)ˣ} {ω : Z →* Λˣ}

variable {G : T → Chart ι (ResidueField O)} {χ : Z →* Oˣ}
namespace Marking
variable {i : T}  {g₀ : N.J → Polynomial Λ}
    {r : Reps L ι Λ} {a₀ : U.old.S →+* Λ} {z₀ : X.Coord → Λ}
    {f₀ : ChartRing U →+* Λ}
open Presentation

variable {j : ResidueField R →+* ResidueField O} {u₀ : N.coords → O}

variable [IsNoetherianRing (MvPowerSeries N.coords O)]
    [IsNoetherianRing (MvPowerSeries N.coords Λ)]
    {P₀ : ι → ι → Prop} {e₀ : Symmetry P₀ Z} {l : O →+* Λ}
    {M : Presentation N.words.B.w e₀ ω N.run.seq.kernels N.words.m i}
    {B₀ : X.Frames Λ}
namespace Ambient
variable {D : N.Ambient e χ j i} {S₀ : X.Directions} {W : D.Projection V}
local notation "𝔸" => MvPowerSeries N.coords Λ
local notation "j₀" => MvPowerSeries.C N.coords Λ

namespace Projection
open Incidence

namespace Subchart
variable (F : W.Subchart S₀ M l r B₀)
    {Γ : Type u} [CommRing Γ] [IsNoetherianRing Γ] {q : MvPowerSeries N.coords Λ →+* Γ}

open BasisSpace
variable {J₀ : Ideal (MvPowerSeries N.coords Λ)}
    {G₀ : X.Frames (ResidueField V.R)} {w₁ : Ideal (Space N X)}

variable {Δ : Type u} [CommRing Δ] [IsLocalRing Δ] [IsNoetherianRing Δ] [Finite (ResidueField Δ)]
    [IsAdicComplete (maximalIdeal Δ) Δ] {g : MvPowerSeries N.coords Λ →+* Δ}
    {B₁ : X.Frames Δ} {b₁ : Λ →+* disk Δ}

variable {β : Λ →+* Δ}

variable [IsDomain Δ]

def Centered (F : W.Subchart S₀ M l r B₀) (J₀ : Ideal 𝔸)
    (G : T → Chart ι (ResidueField O)) : Prop :=
  ∀ t : Space N X →+* ResidueField V.R, t.comp W.old = residue V.R →
    J₀.comap F.polynomial ≤ RingHom.ker (encode t (selectedBasis V G))

omit [Finite (ResidueField Λ)] in
set_option maxHeartbeats 1700000 in
theorem endpoint (CA : CommutativeAlgebra.{u}) (hO : Coefficient p O)
    (hi : M.ideal ≤ RingHom.ker g)
    (h : Line l r B₀ (g.comp j₀) b₁ B₁)
    (ht : Target X ((g.comp j₀).comp l) B₁ G)
    (hu : ∀ P : Ideal 𝔸, P.IsPrime → M.ideal ≤ P → P ≤ RingHom.ker g → J₀ ≤ P) :
    F.Centered J₀ G := by
  letI : IsDomain (disk Δ) := NoZeroDivisors.to_isDomain _
  obtain ⟨q,hq,hg,he⟩ := F.vary_line CA hi h
  have hh : RingHom.ker q ≤ RingHom.ker g := by
    intro x hx
    rw [← hg,RingHom.mem_ker,RingHom.comp_apply,RingHom.mem_ker.mp hx,map_zero]
  intro t h₀
  rw [← F.center hO CA ht t h₀]
  exact line_center q (hu _ (RingHom.ker_isPrime q) hq hh) he (residue Δ)
    (encoding (g.comp F.pull) B₁ (residue Δ))


end Subchart
end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.ModelLine
section



/-! # The line of adapted bases with the correct starting homomorphism -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Matrix Ordinary Ordinary.Family TameGeometry Geometry Curves Series Polar IsLocalRing
universe u
variable {K : Type u} [Field K] {p b : ℕ} [Fact p.Prime] {S : Set (Place K)}
    {T ι O Λ : Type u} [Fintype ι] [DecidableEq ι] [CommRing O] [CommRing Λ]
    {L : Catalogue S T} {Q : ι → ι → Prop} {π : O}
namespace FullSpace
variable {X : FullSpace L p b ι O}
variable {S₀ : X.Directions}


open Pattern
variable {J A B : Type u} [Fintype J] [DecidableEq J] [CommRing A] [CommRing B]
    {d : ℕ}

namespace Division
variable {D : X.Division Q J}
    {U : X.Frames A} {π₀ : A →+* Λ} {x : T × Polar.Cells Q → Λ}
    {P : D.Chart A d}


open Incidence.BasisSpace
variable {V : X.Frames B} {f : D.Ring P →+* B} {g : D.Ring P →+* disk B}
variable {Y : Data P} {R : Reps L ι A}
local notation "base₀" => Incidence.BasisSpace.scalar B

open Marking.Ambient.Projection.Subchart
variable [IsLocalRing B] [IsNoetherianRing B] [Finite (ResidueField B)] [CharP (ResidueField B) p]
    [IsAdicComplete (maximalIdeal B) B] [Fintype T] [Fintype (Polar.Cells Q)]


theorem Model.line (M : Model P U R Y) (CA : CommutativeAlgebra.{u}) (l : O →+* A)
    (ht : ∀ k j, push P f k j = 1) (hv : D.supported V)
    (he : ∀ k : X.t, k ∉ D.mov → V k = GeneralLinearGroup.map f (frames P U k)) :
    ∃ g, Line (X := X) ((D.base P).comp l) (repr Y) (frames P U) f g V := by
  obtain ⟨g,m⟩ := motion P CA U V ht
  refine ⟨g,m.start,?_,m.constant CA M ht,fun k ↦ ?_,m.entries M.bases hv he⟩
  · exact congrArg (fun q ↦ RingHom.comp q l) m.base
  by_cases h : k ∈ D.mov
  · exact Or.inr (Motion.trivial_at M ht ⟨k,h⟩)
  exact Or.inl (m.fixed h)

end Division
end FullSpace
end BUFM.Primes.Catalogue

end
end


-- Positive.SliceModelLine
section



/-! # The line of adapted bases with the correct starting homomorphism -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Matrix Ordinary Ordinary.Sparse.Family TameGeometry Geometry Curves Series Polar IsLocalRing
universe u
variable {K : Type u} [Field K] {p b : ℕ} [Fact p.Prime] {S : Set (Place K)}
    {T ι O Λ : Type u} [Fintype ι] [DecidableEq ι] [CommRing O] [CommRing Λ]
    {L : Catalogue S T} {Q : ι → ι → Prop} {π : O}
namespace FullSpace
variable {X : FullSpace L p b ι O}
variable {S₀ : X.Directions}


open Pattern
variable {A B : Type u} [CommRing A] [CommRing B]
    {d : ℕ}

namespace Slice
variable {D : X.Slice Q}
    {U : X.Frames A} {π₀ : A →+* Λ} {x : T × Polar.Cells Q → Λ}
    {P : D.Chart A d}


open Incidence.BasisSpace
variable {V : X.Frames B} {f : D.Ring P →+* B} {g : D.Ring P →+* disk B}
variable {Y : Data P} {R : Reps L ι A}

open Marking.Ambient.Projection.Subchart
variable [IsLocalRing B] [IsNoetherianRing B] [Finite (ResidueField B)] [CharP (ResidueField B) p]
    [IsAdicComplete (maximalIdeal B) B] [Fintype T] [Fintype (Polar.Cells Q)]


theorem Model.line (M : Model P U R Y) (CA : CommutativeAlgebra.{u}) (l : O →+* A)
    (ht : ∀ k, push P f k = 1) (hv : D.supported V)
    (he : ∀ k : X.t, k ∉ D.mov → V k = GeneralLinearGroup.map f (frames P U k)) :
    ∃ g, Line (X := X) ((D.base P).comp l) (repr Y) (frames P U) f g V := by
  obtain ⟨g,m⟩ := motion P CA U V ht
  refine ⟨g,m.start,?_,m.constant CA M ht,fun k ↦ ?_,m.entries M.bases hv he⟩
  · exact congrArg (fun q ↦ RingHom.comp q l) m.base
  by_cases h : k ∈ D.mov
  · exact Or.inr (Motion.trivial_at M ht ⟨k,h⟩)
  exact Or.inl (m.fixed h)

end Slice
end FullSpace
end BUFM.Primes.Catalogue

end
end


-- BUFM.CoarseCenter
section




/-! # The coarse component specializes to the chosen residual bases -/
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J W I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} {F : FixedBase d p} {f : GK K →* F.Γ}
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {z : J → Frobenius K} {H₀ : Subgroup F.Γ}
variable {R : Type u} [Field R] {ν : Z →* Rˣ}

open Pattern IsLocalRing

variable [Fintype ι] [DecidableEq ι] {L : Catalogue S T}
    {ρ : GK K →* Point d ν}
variable [NumberField K] [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {s : ι → ℤ}

open Ordinary Matrix TameGeometry Series Curves
variable {N : Marking L p ρ C hS A} {b a : ℕ}

open Catalogue Catalogue.FullSpace Flags Geometry Conormal
variable {O Λ : Type u} [CommRing O] {X : FullSpace L p b ι O}
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {i : T}
    [Fintype J] [DecidableEq J] {D : X.Division Q J}
    [Fintype (Polar.Cells Q)] [Finite Z]
namespace Marking

open Incidence Path
variable [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ]
    [Finite (ResidueField Λ)] [CharP (ResidueField Λ) p]
    [IsAdicComplete (maximalIdeal Λ) Λ] [CharP Λ p]
    {ω : Z →* Λˣ} {U : X.Frames Λ} {H : Reps L ι Λ} {r₀ : ℕ} {V : D.Chart Λ r₀}
    {Y : Division.Data V} [IsNoetherianRing (D.Ring V)]
    [IsNoetherianRing (MvPowerSeries N.coords (D.Ring V))]
    {M : Presentation N.words.B.w e (Polar.induced (D.base V) ω) N.run.seq.kernels N.words.m i}
    {q : MvPowerSeries N.coords (D.Ring V) →+* Λ}
    {E : N.Compatible (LocalDatum.old Y e (Polar.induced (D.base V) ω))}
local notation "𝔸" => MvPowerSeries N.coords (D.Ring V)
local notation "j₀" => MvPowerSeries.C N.coords (D.Ring V)

open Presentation
variable {t : N.words.B.U →* Point e ω} {Y₀ : T → Point e ω} {g₀ : N.J → Polynomial Λ}
    [IsLocalRing O] {u₀ : N.coords → O} {j : ResidueField R →+* ResidueField O}
    {a₁ : O →+* Λ} {χ : Z →* Oˣ}

open Ambient Ambient.Projection Ambient.Projection.Subchart
variable {π : O} {V₀ : X.ProductAt π} {S₀ : X.Directions}
    {P₀ : ι → ι → Prop} {e₀ : Symmetry P₀ Z} [IsNoetherianRing (MvPowerSeries N.coords O)]
    {A₀ : N.Ambient e₀ χ j i} {W : A₀.Projection V₀}
    {G : T → Flags.Chart ι (ResidueField O)} {U₁ : X.Frames Λ}


set_option maxHeartbeats 2600000 in
theorem NearBlock.through (h : N.NearBlock U M q)
    (hi : M.ideal ≤ RingHom.ker q)
    (hq : (q.comp j₀).comp (D.base V) = RingHom.id Λ)
    (hM : M.AtResidual (LocalDatum.old Y e (Polar.induced (D.base V) ω)).values
      (E.bar.comp N.run.v))
    (W₀ : Primes.Ground L p ρ) (ht : Function.Surjective (tag ρ))
    (hH : N.G.dual.OnUnits) (hs : BlockSides e (Polar.induced (D.base V) ω) s)
    (DP : DepthCriteria.{u}) (CA : CommutativeAlgebra.{u}) (norm : Normalize.{u} p)
    (hO : Coefficient p O) (B : Division.Model V U H Y)
    (F : W.Subchart S₀ M ((D.base V).comp a₁) (Division.repr Y) (Division.frames V U))
    (hv : D.supported U₁) (hf : ∀ k : X.t, k ∉ D.mov → U₁ k = U k)
    (htarget : Target X a₁ U₁ G) :
    ∃ J₀ ∈ M.ideal.minimalPrimes, J₀ ≤ RingHom.ker q ∧ F.Centered J₀ G := by
  obtain ⟨J₀,hJ,hJq,f,hf₁,he,hp,hu⟩ := h.route hi hM W₀ ht hH hs DP CA norm
  rw [hq] at he
  have hfix (k : X.t) (hk : k ∉ D.mov) :
      U₁ k = GeneralLinearGroup.map (f.comp j₀) (Division.frames V U k) := by
    rw [hf k hk,Division.frame_fixed _ _ hk]
    change _ = GeneralLinearGroup.map ((f.comp j₀).comp (D.base V)) (U k)
    rw [he]
    rfl
  obtain ⟨g,hg⟩ := B.line CA a₁ hp hv hfix
  refine ⟨J₀,hJ,hJq,F.endpoint CA hO hf₁ hg ?_ hu⟩
  rw [← RingHom.comp_assoc,he,RingHom.id_comp]
  exact htarget

end Marking
end BUFM.Primes

end
end


-- Positive.SliceResidualMotion
section


/-! # A line above the closed global point, with arbitrary supported target bases -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Matrix Ordinary Ordinary.Sparse.Family TameGeometry Geometry Curves Series Polar IsLocalRing
universe u
variable {K : Type u} [Field K] {p b : ℕ} [Fact p.Prime] {S : Set (Place K)}
    {T ι O Λ : Type u} [Fintype ι] [DecidableEq ι] [CommRing O] [CommRing Λ]
    {L : Catalogue S T} {Q : ι → ι → Prop} {π : O}
namespace FullSpace
variable {X : FullSpace L p b ι O}
variable {S₀ : X.Directions}


open Pattern
variable {A B : Type u} [Field A] [CommRing B]
    {d : ℕ}

namespace Slice
variable {D : X.Slice Q}
    {U : X.Frames A} {π₀ : A →+* Λ} {x : T × Polar.Cells Q → Λ}
    {P : D.Chart A d}



variable {R : Reps L ι A}

variable {Y : Data P} {f g : D.Ring P →+* B}

variable [Finite A] [CharP A p] [Fintype T] [Fintype (Polar.Cells Q)]

open Marking.Ambient.Projection.Subchart

theorem Model.residue_line (M : Model P U R Y) (CA : CommutativeAlgebra.{u}) (l : O →+* A)
    (hm : ∀ k : X.t, k ∈ D.mov) {V : X.Frames A} (hv : D.supported V) :
    ∃ β : D.Ring P →+* A, β.comp (D.base P) = RingHom.id A ∧
      ∃ g, Line (X := X) ((D.base P).comp l) (repr Y) (frames P U) β g V := by
  haveI := field_complete A
  haveI : Finite (ResidueField A) := Finite.of_surjective _ residue_surjective
  haveI := charP_of_injective_ringHom (residue A).injective p
  obtain ⟨f,⟨hf,ht,_⟩,_⟩ := P.universal (RingHom.id A) (fun _ ↦ 1)
    (fun i _ ↦ (D.parts i).identity) (fun _ : T × Polar.Cells Q ↦ 0)
    (fun _ ↦ Ideal.zero_mem _)
  exact ⟨f,hf,M.line CA l (fun k ↦ ht k (Finset.mem_univ _)) hv
    (fun k hk ↦ (hk (hm k)).elim)⟩

end Slice
end FullSpace
end BUFM.Primes.Catalogue

end
end


-- BUFM.MatchingTarget
section



/-! # Lifting prescribed bases while retaining the data at fixed places -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Matrix Ordinary Ordinary.Family TameGeometry Geometry Curves Series Polar IsLocalRing
universe u
variable {K : Type u} [Field K] {p b : ℕ} [Fact p.Prime] {S : Set (Place K)}
    {T ι O Λ : Type u} [Fintype ι] [DecidableEq ι] [CommRing O] [CommRing Λ]
    {L : Catalogue S T} {Q : ι → ι → Prop} {π : O}
namespace FullSpace
open Flags Pattern Marking.Ambient.Projection.Subchart
variable {X : FullSpace L p b ι O} [IsLocalRing O] [IsLocalRing Λ]
    {J : Type u} {D : X.Division Q J} {G : T → Chart ι (ResidueField O)}
    {U : X.Frames Λ} {l : O →+* Λ}

def FixedTarget (D : X.Division Q J) (l : O →+* Λ) (U : X.Frames Λ)
    (G : T → Chart ι (ResidueField O)) :=
  ∀ j : X.t, j ∉ D.mov → ∃ V : GL ι O, GeneralLinearGroup.map (residue O) V = (G j).U ∧
    GeneralLinearGroup.map (residue Λ) (U j) = GeneralLinearGroup.map ((residue Λ).comp l) V

theorem target_exists (hπ : maximalIdeal O = Ideal.span {π}) (hl : l π = 0)
    (hf : FixedTarget D l U G) (hm : D.supported (fun j : X.t ↦ (G j).U)) :
    ∃ U₁ : X.Frames Λ, D.supported U₁ ∧ (∀ j : X.t, j ∉ D.mov → U₁ j = U j) ∧
      Target X l U₁ G := by
  classical
  have hk : maximalIdeal O ≤ RingHom.ker l := by
    rw [hπ,Ideal.span_singleton_le_iff_mem,RingHom.mem_ker,hl]
  let a := Ideal.Quotient.lift (maximalIdeal O) l (fun _ hx ↦ RingHom.mem_ker.mp (hk hx))
  have ha : a.comp (residue O) = l := rfl
  let U₁ : X.Frames Λ := fun j ↦ if j ∈ D.mov then GeneralLinearGroup.map a (G j).U else U j
  refine ⟨U₁,?_,fun j hj ↦ if_neg hj,?_⟩
  · intro j i k hn
    dsimp only [U₁]
    rw [if_pos j.property]
    exact (congrArg a (hm j i k hn)).trans (map_zero _)
  intro j
  dsimp only [U₁]
  split_ifs with hj
  · obtain ⟨V,hV⟩ := lift_matrix (G j).U
    exact ⟨V,hV,by rw [← hV,← ha]; rfl⟩
  exact hf j hj


end FullSpace
end BUFM.Primes.Catalogue

end
end


-- BUFM.ResidualMotion
section


/-! # A line above the closed global point, with arbitrary supported target bases -/
noncomputable section
namespace BUFM.Primes.Catalogue
open Matrix Ordinary Ordinary.Family TameGeometry Geometry Curves Series Polar IsLocalRing
universe u
variable {K : Type u} [Field K] {p b : ℕ} [Fact p.Prime] {S : Set (Place K)}
    {T ι O Λ : Type u} [Fintype ι] [DecidableEq ι] [CommRing O] [CommRing Λ]
    {L : Catalogue S T} {Q : ι → ι → Prop} {π : O}
namespace FullSpace
variable {X : FullSpace L p b ι O}
variable {S₀ : X.Directions}


open Pattern
variable {J A B : Type u} [Fintype J] [DecidableEq J] [Field A] [CommRing B]
    {d : ℕ}

namespace Division
variable {D : X.Division Q J}
    {U : X.Frames A} {π₀ : A →+* Λ} {x : T × Polar.Cells Q → Λ}
    {P : D.Chart A d}



variable {R : Reps L ι A}

variable {Y : Data P} {f g : D.Ring P →+* B}

variable [Finite A] [CharP A p] [Fintype T] [Fintype (Polar.Cells Q)]

open Marking.Ambient.Projection.Subchart

theorem Model.residue_line (M : Model P U R Y) (CA : CommutativeAlgebra.{u}) (l : O →+* A)
    (hm : ∀ k : X.t, k ∈ D.mov) {V : X.Frames A} (hv : D.supported V) :
    ∃ β : D.Ring P →+* A, β.comp (D.base P) = RingHom.id A ∧
      ∃ g, Line (X := X) ((D.base P).comp l) (repr Y) (frames P U) β g V := by
  haveI := field_complete A
  haveI : Finite (ResidueField A) := Finite.of_surjective _ residue_surjective
  haveI := charP_of_injective_ringHom (residue A).injective p
  obtain ⟨f,⟨hf,ht,_⟩,_⟩ := P.universal (RingHom.id A) (fun _ ↦ 1)
    (fun i _ ↦ (D.parts i).identity) (fun _ : T × Polar.Cells Q ↦ 0)
    (fun _ ↦ Ideal.zero_mem _)
  exact ⟨f,hf,M.line CA l (fun k j ↦ ht (k,j) (Finset.mem_univ _)) hv
    (fun k hk ↦ (hk (hm k)).elim)⟩

end Division
end FullSpace
end BUFM.Primes.Catalogue

end
end


-- BUFM.PatternSupport
section



/-! # Equations cutting out the block support in the basis coordinates -/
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
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {z : J → Frobenius K} {H₀ : Subgroup F.Γ}
variable {R : Type u} [Field R] {ν : Z →* Rˣ}

open Pattern IsLocalRing

variable [Fintype ι] [DecidableEq ι] {L : Catalogue S T}
    {ρ : GK K →* Point d ν}
variable [NumberField K] [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {s : ι → ℤ}

open Ordinary Matrix TameGeometry Series Curves
variable {N : Marking L p ρ C hS A} {b a : ℕ}
open Catalogue Catalogue.FullSpace Flags Geometry Conormal
variable {O Λ : Type u} [CommRing O] [IsLocalRing O] [CommRing Λ]
    {π : O} {X : FullSpace L p b ι O} {V : X.ProductAt π} {I₀ : Ideal V.R}
    {m δ gap : ℕ} {U : X.Mixed V I₀ m} {B : Family.Bases X.F U.old.S} {c : Choice}
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {Y : Entries U Q}
    {μ : Z →* (ChartRing U)ˣ} {ω : Z →* Λˣ}

variable {G : T → Chart ι (ResidueField O)} {χ : Z →* Oˣ}
namespace Marking
variable {i : T}
    {r : Reps L ι Λ} {a₀ : U.old.S →+* Λ} {z₀ : X.Coord → Λ}
    {f₀ : ChartRing U →+* Λ}
open Presentation

variable {j : ResidueField R →+* ResidueField O} {u₀ : N.coords → O}

variable [IsNoetherianRing (MvPowerSeries N.coords O)]

    {P₀ : ι → ι → Prop} {e₀ : Symmetry P₀ Z} {l : O →+* Λ}
    {B₀ : X.Frames Λ}
namespace Ambient
variable {D : N.Ambient e χ j i} {S₀ : X.Directions} {W : D.Projection V}
local notation "𝔸" => MvPowerSeries N.coords Λ
local notation "j₀" => MvPowerSeries.C N.coords Λ

namespace Projection
open Incidence

open BasisSpace
variable {u : Space N X →+* Λ} {Γ : Type u} [CommRing Γ] {v₀ : Space N X →+* Γ}
    {B₁ : X.Frames Γ}


structure Supported (W : D.Projection V) (P₀ : ι → ι → Prop)
    (u : Space N X →+* Λ) (B₀ : X.Frames Λ) : Prop where
  words : ∀ g, On (fun a b ↦ P₀ a (e.π (D.M.raw.t g).tag b))
    (u.mapMatrix (W.ambientMatrix g))
  frames : ∀ i, On P₀ ((u.comp W.incl).mapMatrix (D.M.raw.Y i).mat.val)
  locals : ∀ k x, On P₀ ((u.comp W.incl).mapMatrix (D.M.framedAt k x).mat.val)
  bases : ∀ k, On P₀ (B₀ k).val

theorem Supported.transfer (h : W.Supported P₀ u B₀)
    (hh : RingHom.ker (encode u B₀) ≤ RingHom.ker (encode v₀ B₁)) :
    W.Supported P₀ v₀ B₁ := by
  have hc : RingHom.ker u ≤ RingHom.ker v₀ := by
    have he := Ideal.comap_mono (f := MvPolynomial.C) hh
    rwa [RingHom.comap_ker,RingHom.comap_ker,encode_C,encode_C] at he
  refine ⟨fun g i j he ↦ ?_,fun k i j he ↦ ?_,fun k x i j he ↦ ?_,fun k i j he ↦ ?_⟩
  · exact RingHom.mem_ker.mp (hc (RingHom.mem_ker.mpr (h.words g i j he)))
  · exact RingHom.mem_ker.mp (hc (RingHom.mem_ker.mpr (h.frames k i j he)))
  · exact RingHom.mem_ker.mp (hc (RingHom.mem_ker.mpr (h.locals k x i j he)))
  have hx : MvPolynomial.X (k,i,j) ∈ RingHom.ker (encode u B₀) := by
    rw [RingHom.mem_ker,encode,MvPolynomial.eval₂Hom_X']
    exact h.bases k i j he
  have hv := RingHom.mem_ker.mp (hh hx)
  rw [encode,MvPolynomial.eval₂Hom_X'] at hv
  exact hv

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.SubchartSupport
section



/-! # Vanishing of the forbidden entries on the entire solution locus -/
noncomputable section
namespace BUFM.Primes
open PadicInt
universe u
variable {K : Type u} [Field K] {p : ℕ}  {v : Place K}
    {w : Ideal (OK (AlgebraicClosure K))} {g : GK K}
open Topology
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
variable [Fact p.Prime] {ι Z T J I : Type u} [Group Z] {P : ι → ι → Prop}
    {d : Symmetry P Z} 
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {z : J → Frobenius K} 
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
    [Finite (ResidueField Λ)]
    {π : O} {X : FullSpace L p b ι O} {V : X.ProductAt π} {I₀ : Ideal V.R}
    {m δ gap : ℕ} {U : X.Mixed V I₀ m} {B : Family.Bases X.F U.old.S} {c : Choice}
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {Y : Entries U Q}
    {μ : Z →* (ChartRing U)ˣ} {ω : Z →* Λˣ}

variable {G : T → Chart ι (ResidueField O)} {χ : Z →* Oˣ}
namespace Marking
variable {i : T}  {g₀ : N.J → Polynomial Λ}
    {r : Reps L ι Λ} {a₀ : U.old.S →+* Λ} {z₀ : X.Coord → Λ}
    {f₀ : ChartRing U →+* Λ}
open Presentation

variable {j : ResidueField R →+* ResidueField O} {u₀ : N.coords → O}

variable [IsNoetherianRing (MvPowerSeries N.coords O)]
    [IsNoetherianRing (MvPowerSeries N.coords Λ)]
    {P₀ : ι → ι → Prop} {e₀ : Symmetry P₀ Z} {l : O →+* Λ}
    {M : Presentation N.words.B.w e₀ ω N.run.seq.kernels N.words.m i}
    {B₀ : X.Frames Λ}
namespace Ambient
variable {D : N.Ambient e χ j i} {S₀ : X.Directions} {W : D.Projection V}
local notation "𝔸" => MvPowerSeries N.coords Λ
local notation "j₀" => MvPowerSeries.C N.coords Λ

namespace Projection
open Incidence

namespace Subchart
variable (F : W.Subchart S₀ M l r B₀)
    {Γ : Type u} [CommRing Γ] [IsNoetherianRing Γ] {q : MvPowerSeries N.coords Λ →+* Γ}


set_option maxHeartbeats 1300000 in
theorem support (hi : M.ideal ≤ RingHom.ker q)
    (hr : ∀ i x, On P₀ (r i x).val) (hb : ∀ k, On P₀ (B₀ k).val) :
    W.Supported P₀ (q.comp F.pull) (Incidence.change (q.comp j₀) B₀) := by
  refine ⟨fun g a b hn ↦ ?_,fun k a b hn ↦ ?_,fun k x a b hn ↦ ?_,fun k a b hn ↦ ?_⟩
  · have hh := F.restrict.image F.refines F.tags F.scalars g
    change q (((F.pull.comp W.incl).mapMatrix (D.M.raw.t g).mat.val) a b) = 0
    rw [hh]
    suffices (M.raw.t g).mat.val a b = 0 by rw [this,map_zero]
    exact of_not_not fun h ↦ hn (by rw [F.tags,F.refines.permutation.symm]; exact (M.raw.t g).ok a b h)
  · have hh := congrArg (fun z ↦ z.mat.val)
      (congrFun (F.restrict.words F.refines F.tags F.scalars).2.1 k)
    have he : (F.pull.comp W.incl).mapMatrix (D.M.raw.Y k).mat.val = (M.raw.Y k).mat.val := hh
    change q (((F.pull.comp W.incl).mapMatrix (D.M.raw.Y k).mat.val) a b) = 0
    rw [he]
    suffices (M.raw.Y k).mat.val a b = 0 by rw [this,map_zero]
    exact of_not_not fun h ↦ hn (by simpa only [M.raw.tag,map_one,Equiv.Perm.one_apply] using ((M.raw.Y k).ok a b h))
  · rw [F.local_value hi]
    exact (congrArg (q.comp j₀) (hr k x a b hn)).trans (map_zero _)
  exact (congrArg (q.comp j₀) (hb k a b hn)).trans (map_zero _)

end Subchart
end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.CenteredSupport
section




/-! # A complete test ring retaining both the specified blocks and the closed bases -/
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
    {S : Set (Place K)} {A : Set ℕ} {n : ℕ} {z : J → Frobenius K} {H₀ : Subgroup F.Γ}
variable {R : Type u} [Field R] {ν : Z →* Rˣ}

open Pattern IsLocalRing

variable [Fintype ι] [DecidableEq ι] {L : Catalogue S T}
    {ρ : GK K →* Point d ν}
variable [NumberField K] [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {s : ι → ℤ}

open Ordinary Matrix TameGeometry Series Curves
variable {N : Marking L p ρ C hS A} {b a : ℕ}
open Catalogue Catalogue.FullSpace Flags Geometry Conormal
variable {O Λ : Type u} [CommRing O] [IsLocalRing O] [CommRing Λ]
    {π : O} {X : FullSpace L p b ι O} {V : X.ProductAt π} {I₀ : Ideal V.R}
    {m δ gap : ℕ} {U : X.Mixed V I₀ m} {B : Family.Bases X.F U.old.S} {c : Choice}
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {Y : Entries U Q}
    {μ : Z →* (ChartRing U)ˣ} {ω : Z →* Λˣ}

variable {G : T → Chart ι (ResidueField O)} {χ : Z →* Oˣ}
namespace Marking
variable {i : T}
    {r : Reps L ι Λ} {a₀ : U.old.S →+* Λ} {z₀ : X.Coord → Λ}
    {f₀ : ChartRing U →+* Λ}
open Presentation

variable {j : ResidueField R →+* ResidueField O} {u₀ : N.coords → O}

variable [IsNoetherianRing (MvPowerSeries N.coords O)]

    {P₀ : ι → ι → Prop} {e₀ : Symmetry P₀ Z} {l : O →+* Λ}
    {B₀ : X.Frames Λ}
namespace Ambient
variable {D : N.Ambient e χ j i} {S₀ : X.Directions} {W : D.Projection V}
local notation "𝔸" => MvPowerSeries N.coords Λ
local notation "j₀" => MvPowerSeries.C N.coords Λ

namespace Projection
open Incidence

open BasisSpace
variable {u : Space N X →+* Λ} {Γ : Type u} [CommRing Γ] {v₀ : Space N X →+* Γ}
    {B₁ : X.Frames Γ}

open FlagFamily FlagFamily.Display
variable {w₁ : Ideal (Space N X)}


structure TestPoint (W : D.Projection V) (S₀ : X.Directions) (P₀ : ι → ι → Prop)
    (w₁ : Ideal (Space N X)) (G : T → Flags.Chart ι (ResidueField O)) where
  B : Type u
  [ring : CommRing B]
  [loc : IsLocalRing B]
  [domain : IsDomain B]
  coeff : Coefficient p B
  map : Space N X →+* B
  frames : X.Frames B
  size : RingHom.ker map ≤ w₁
  flags : BasisSpace.Over (W.family S₀) W.old V.first.val map frames
  support : W.Supported P₀ map frames
  target : Subchart.Target X (map.comp W.base) frames G

attribute [instance] TestPoint.ring TestPoint.loc TestPoint.domain

set_option maxHeartbeats 1450000 in
theorem target_residue [IsLocalRing Γ]
    (t : Space N X →+* ResidueField V.R) (ht : t.comp W.old = residue V.R)
    (e' : ResidueField V.R →+* ResidueField Γ)
    (he : (residue Γ).comp v₀ = e'.comp t)
    (hb : Incidence.change (residue Γ) B₁ = Incidence.change e' (selectedBasis V G)) :
    Subchart.Target X (v₀.comp W.base) B₁ G := by
  haveI := V.over.finite
  haveI := toward_finite V.l
  have h : (residue Γ).comp (v₀.comp W.base) =
      (e'.comp (residue V.R)).comp V.l := by
    rw [← ht,← RingHom.comp_assoc W.old t e',← he,RingHom.comp_assoc W.old v₀ _,
      RingHom.comp_assoc V.l _ (residue Γ),W.origin]
  intro k
  obtain ⟨A,hA⟩ := lift_matrix (G k).U
  refine ⟨A,hA,?_⟩
  have hh := congrFun hb k
  rw [Incidence.change,Incidence.change,selectedBasis,← hA] at hh
  rw [hh]
  apply Units.ext
  apply Matrix.ext
  intro i j
  exact (congrArg e' (ResidueField.map_residue V.l _)).trans
    (RingHom.congr_fun h (A.val i j)).symm

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end
