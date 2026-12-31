import CoreBatch00261
import BUFM.FramedAtValue
import CoreBatch00262
import BUFM.SpecialFlags
import BUFM.FrameDescent
import BUFM.BasisRoute
import BUFM.VaryResidual
import BUFM.LocalRootTest
import CoreBatch00245
import BUFM.FrameAgreement
import CoreBatch00273
import CoreBatch00109
import CoreBatch00105
import CoreBatch00116
import CoreBatch00264
import BUFM.PulledCenter


-- BUFM.PatternChart
section





/-! # Special-fibre maps out of the simultaneous matrix and weight space -/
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


structure Subchart (W : D.Projection V) (S₀ : X.Directions)
    (M : Presentation N.words.B.w e₀ ω N.run.seq.kernels N.words.m i)
    (l : O →+* Λ) (r : Reps L ι Λ) (B₀ : X.Frames Λ) where
  full : ∀ k a, Q k a
  refines : Refines e₀ e
  tags : ∀ g, (D.M.raw.t g).tag = (M.raw.t g).tag
  scalars : ∀ z, l (χ z).val = (ω z).val
  special : l π = 0
  data : X.Special r B₀
  old : ∀ k x, (M.old k x).mat.val = (j₀).mapMatrix (r k x).val
  pull : Space N X →+* 𝔸
  restrict : D.M.NarrowMap M l (pull.comp W.incl)
  weights : ∀ w, pull (W.weight w) = j₀ (FullSpace.prescribed S₀ r B₀ w)

variable [IsAdicComplete (maximalIdeal (MvPowerSeries N.coords Λ))
    (MvPowerSeries N.coords Λ)]

omit [IsNoetherianRing Λ] [Finite (ResidueField Λ)] [IsAdicComplete (maximalIdeal Λ) Λ] in
set_option maxHeartbeats 1200000 in
theorem subchart (W : D.Projection V) (S₀ : X.Directions)
    (full : ∀ k a, Q k a) (refines : Refines e₀ e)
    (tags : ∀ g, (D.M.raw.t g).tag = (M.raw.t g).tag)
    (scalars : ∀ z, l (χ z).val = (ω z).val)
    (special : l π = 0) (data : X.Special r B₀)
    (old : ∀ k x, (M.old k x).mat.val = (j₀).mapMatrix (r k x).val)
    (center : ∀ s, residue Λ (M.c s) = residue Λ (l (D.M.c s))) :
    Nonempty (W.Subchart S₀ M l r B₀) := by
  letI : Fintype N.letters := Fintype.ofFinite _
  obtain ⟨φ,hφ⟩ := narrow_map center
  haveI := base_local (σ := N.coords) (R := Λ)
  obtain ⟨f,hf,hx⟩ := at_complete (maximalIdeal 𝔸) φ _
    (fun w ↦ map_nonunit j₀ _ (data.small S₀ w))
  refine ⟨full,refines,tags,scalars,special,data,old,f,?_,?_⟩
  · rwa [show f.comp W.incl = φ from RingHom.ext hf]
  intro w
  rw [weight,map_add,map_one,hx,map_sub,map_one,add_comm,sub_add_cancel]


end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.SubchartMap
section



/-! # Flag and unramified equations after restriction of the pattern -/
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

omit [Finite (ResidueField Λ)] in
theorem coeff : F.pull.comp W.base = (j₀).comp l := F.restrict.1

theorem local_value (hi : M.ideal ≤ RingHom.ker q) (k : T) (x : L.oldGroup k) :
    ((q.comp F.pull).comp W.incl).mapMatrix (D.M.framedAt k x).mat.val =
      (q.comp j₀).mapMatrix (r k x).val := by
  change q.mapMatrix ((F.pull.comp W.incl).mapMatrix (D.M.framedAt k x).mat.val) = _
  rw [F.restrict.local_mem F.refines F.tags F.scalars,at_framed hi,F.old]
  rfl

theorem first (hi : M.ideal ≤ RingHom.ker q) :
    V.first.val ≤ RingHom.ker ((q.comp F.pull).comp W.old) := by
  apply (V.at_first _).mpr
  constructor
  · intro k _
    rw [Projection.old,← RingHom.comp_assoc,RingHom.comp_assoc,← value_map,W.entries,
      F.local_value hi]
    rw [show oldElement X k true = (X.away k).τ from rfl,F.data.unram,Units.val_one,map_one]
  have he := W.origin (q.comp F.pull)
  rw [← RingHom.comp_apply,he,RingHom.comp_assoc,F.coeff,RingHom.comp_apply,
    RingHom.comp_apply,F.special,map_zero,map_zero]

omit [IsNoetherianRing Γ] in
theorem full_ideal (hi : M.ideal ≤ RingHom.ker q) :
    W.ideal true ≤ RingHom.ker (q.comp F.pull) :=
  (W.equation _ _).mpr (F.restrict.pulls_global F.refines F.tags F.scalars F.full hi)

theorem point (hi : M.ideal ≤ RingHom.ker q) :
    W.point S₀ (q.comp F.pull) (Incidence.change (q.comp j₀) B₀) := by
  have he (k : X.t) (x : L.oldGroup k) : (q.comp F.pull).mapMatrix (W.mat k x) =
      (q.comp j₀).mapMatrix (r k x).val := F.local_value hi k x
  have hw : (q.comp F.pull) ∘ W.weight = (q.comp j₀) ∘ FullSpace.prescribed S₀ r B₀ :=
    funext fun w ↦ congrArg q (F.weights w)
  unfold Projection.point
  simp_rw [he,hw]
  exact (F.data.flag S₀).map _

theorem over (hi : M.ideal ≤ RingHom.ker q) :
    BasisSpace.Over (W.family S₀) W.old V.first.val (q.comp F.pull)
      (Incidence.change (q.comp j₀) B₀) :=
  ⟨Ideal.Quotient.lift _ _ (fun _ hx ↦ RingHom.mem_ker.mp (F.first hi hx)),
    lies.mpr ⟨F.full_ideal hi,rfl,F.point hi⟩⟩


end Subchart
end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.SubchartLead
section



/-! # Reading a prime of a smaller formal presentation in polynomial flag coordinates -/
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


abbrev polynomial : Poly X.t ι (Space N X) →+* 𝔸 :=
  encode F.pull (Incidence.change j₀ B₀)

omit [Finite (ResidueField Λ)] [IsNoetherianRing Γ] in
theorem polynomial_map (q : 𝔸 →+* Γ) :
    q.comp F.polynomial = encode (q.comp F.pull) (Incidence.change (q.comp j₀) B₀) := by
  rw [polynomial,encoding]
  rfl

theorem leads (hj : J₀.IsPrime) (hi : M.ideal ≤ J₀)
    (hw : J₀.comap F.pull ≤ w₁)
    (h : ∀ t : Space N X →+* ResidueField V.R, t.comp W.old = residue V.R →
      J₀.comap F.polynomial ≤ RingHom.ker (encode t G₀)) :
    (W.family S₀).Leads W.old V.first.val G₀ w₁ := by
  let q := Ideal.Quotient.mk J₀
  have hq : RingHom.ker q = J₀ := Ideal.mk_ker
  have h₁ := F.over (q := q) (by rwa [hq])
  refine ⟨_,inferInstance,inferInstance,_,_,h₁,?_,fun t ht ↦ ?_⟩
  · rwa [← RingHom.comap_ker,hq]
  rw [← F.polynomial_map,← RingHom.comap_ker,hq]
  exact h t ht


end Subchart
end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.SubchartTransfer
section



/-! # The global coordinates stay constant along the terminal change of flags -/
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

variable [IsLocalRing Γ] [Finite (ResidueField Γ)] [IsAdicComplete (maximalIdeal Γ) Γ]
    {Δ : Type u} [CommRing Δ] [IsLocalRing Δ] [Finite (ResidueField Δ)]
    [IsAdicComplete (maximalIdeal Δ) Δ] {g : MvPowerSeries N.coords Λ →+* Δ}
    {b₀ : Λ →+* Γ} {s₁ : Δ →+* Γ} {s₂ : Γ →+* Δ}


omit [Finite (ResidueField Λ)] [IsNoetherianRing Γ] [IsAdicComplete (maximalIdeal Γ) Γ]
    [IsLocalRing Γ] [Finite (ResidueField Γ)] in
theorem global_coordinate (hi : M.ideal ≤ RingHom.ker q) (x : N.coords) :
    (q.comp F.pull).comp W.incl (translated D.M.c x) = q (translated M.c x) := by
  have hc := ((M.raw.kill_ideal q _ _ _ M.old).mp hi).1
  exact (congrArg q (F.restrict.2 x)).trans (hc x).symm

omit [Finite (ResidueField Λ)] [IsNoetherianRing Γ] in
set_option maxHeartbeats 1200000 in
theorem coordinates (hi : M.ideal ≤ RingHom.ker q) {u : Space N X →+* Γ}
    (hl : (q.comp j₀).comp l = u.comp W.base)
    (he : ∀ x, q (translated M.c x) = (u.comp W.incl) (translated D.M.c x))
    (hw : ∀ w, q (j₀ (FullSpace.prescribed S₀ r B₀ w)) = u (W.weight w)) :
    q.comp F.pull = u := by
  letI : Fintype N.letters := Fintype.ofFinite _
  have hc : (q.comp F.pull).comp W.base = u.comp W.base := by
    rw [RingHom.comp_assoc,F.coeff,← RingHom.comp_assoc,hl]
  refine weights_ext (translated_ext (c := D.M.c) hc ?_) ?_
  · exact fun x ↦ (F.global_coordinate hi x).trans (he x)
  exact fun w ↦ (congrArg q (F.weights w)).trans (hw w)

omit [Finite (ResidueField Λ)] in
set_option maxHeartbeats 1600000 in
theorem vary (hi : M.ideal ≤ RingHom.ker g)
    (hs : s₂.comp s₁ = RingHom.id Δ) (hb : s₂.comp b₀ = g.comp j₀)
    (hl : b₀.comp l = s₁.comp ((g.comp j₀).comp l))
    (hr : ∀ k x, b₀.mapMatrix (r k x).val = (s₁.comp (g.comp j₀)).mapMatrix (r k x).val)
    (hw : ∀ w, b₀ (FullSpace.prescribed S₀ r B₀ w) =
      s₁ (g (j₀ (FullSpace.prescribed S₀ r B₀ w)))) :
    ∃ q : 𝔸 →+* Γ, M.ideal ≤ RingHom.ker q ∧ q.comp j₀ = b₀ ∧ s₂.comp q = g ∧
      q.comp F.pull = s₁.comp (g.comp F.pull) := by
  letI : Fintype N.letters := Fintype.ofFinite _
  have hv (z) : b₀ (ω z).val = s₁ (g (j₀ (ω z).val)) := by
    rw [← F.scalars]
    exact RingHom.congr_fun hl _
  have hm (q : 𝔸 →+* Γ) (h : q.comp j₀ = b₀) (k) (x) :
      q.mapMatrix (M.old k x).mat.val = (s₁.comp g).mapMatrix (M.old k x).mat.val := by
    rw [F.old]
    have hy := hr k x
    rw [← h] at hy
    exact hy
  obtain ⟨q,hq,hc,hh,he⟩ := vary_point hi hs hb hv hm
  refine ⟨q,hq,hc,hh,F.coordinates hq ?_ ?_ ?_⟩
  · rw [hc,hl,RingHom.comp_assoc _ _ s₁, RingHom.comp_assoc W.base F.pull g,F.coeff]
    rfl
  · intro x
    exact (he x).trans (congrArg s₁ (F.global_coordinate hi x)).symm
  intro w
  exact ((RingHom.congr_fun hc _).trans (hw w)).trans (congrArg (s₁.comp g) (F.weights w)).symm


end Subchart
end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.SmallerData
section



/-! # Compatibility of the smaller chart with the full residual point -/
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
variable {O Λ : Type u} [CommRing O] [IsLocalRing O] [CommRing Λ] [IsLocalRing Λ]
    [IsNoetherianRing Λ] [Finite (ResidueField Λ)] [IsAdicComplete (maximalIdeal Λ) Λ]
    {π : O} {X : FullSpace L p b ι O} {V : X.ProductAt π} {I₀ : Ideal V.R}
    {m δ gap : ℕ} {U : X.Mixed V I₀ m} {B : Family.Bases X.F U.old.S} {c : Choice}
    {Q : ι → ι → Prop} {e : Symmetry Q Z} 
    {μ : Z →* (ChartRing U)ˣ} {ω : Z →* Λˣ}

variable {G : T → Chart ι (ResidueField O)} {χ : Z →* Oˣ}
namespace Marking
variable {i : T} {t : N.words.B.U →* Point e ω} {W₀ : T → Point e ω} {g₀ : N.J → Polynomial Λ}
    {r : Reps L ι Λ} {a₀ : U.old.S →+* Λ} {z₀ : X.Coord → Λ}
    {f₀ : ChartRing U →+* Λ}
open Presentation

variable {j : ResidueField R →+* ResidueField O} {u₀ : N.coords → O}

variable [IsNoetherianRing (MvPowerSeries N.coords O)]
    [IsNoetherianRing (MvPowerSeries N.coords Λ)]
    {P₀ : ι → ι → Prop} {e₀ : Symmetry P₀ Z} {l : O →+* Λ}
    {M : Presentation N.words.B.w e₀ ω N.run.seq.kernels N.words.m i}
    {B₀ : X.Frames Λ}

variable {Y : ∀ i, LocalDatum (L.oldGroup i) P₀ Λ}
    {E : N.Compatible (LocalDatum.old Y e₀ ω)}


def Compatible.Over (E : N.Compatible (LocalDatum.old Y e₀ ω)) (l : O →+* Λ)
    (j : ResidueField R →+* ResidueField O) : Prop :=
  ∀ x o, residue O o = j x → E.j x = residue Λ (l o)

omit [IsNoetherianRing (MvPowerSeries N.coords O)] [IsNoetherianRing (MvPowerSeries N.coords Λ)]
  [IsAdicComplete (maximalIdeal Λ) Λ] in
theorem FullHypotheses.smaller (H : N.FullHypotheses X e χ G gap)
    (Y : ∀ i, LocalDatum (L.oldGroup i) P₀ Λ) (hr : Refines d e₀)
    (hs : ∀ z, l (χ z).val = (ω z).val) :
    ∃ E : N.Compatible (LocalDatum.old Y e₀ ω), E.Over l H.j := by
  haveI := toward_finite l
  let f := ResidueField.map l
  refine ⟨N.chartData Y e₀ ω hr (f.comp H.j) ?_ ?_,?_⟩
  · intro z
    rw [RingHom.comp_apply,FullHypotheses.j,H.matches_residue.property,← hs]
    exact ResidueField.map_residue l _
  · apply Units.ext
    rw [← hs,show N.involution = _ from N.real,H.real,Units.val_one,map_one,Units.val_one]
  intro x o he
  change f (H.j x) = _
  rw [← he]
  exact ResidueField.map_residue l _

omit [IsNoetherianRing (MvPowerSeries N.coords O)] [IsNoetherianRing (MvPowerSeries N.coords Λ)]
  [Finite (ResidueField Λ)] [IsAdicComplete (maximalIdeal Λ) Λ] in
theorem Compatible.Over.initial (h : E.Over l j) (hc : N.Centers j u₀) (s : N.coords) :
    seed N.words.B.w (E.bar.comp N.run.v) s = residue Λ (l (u₀ s)) := by
  refine Eq.trans ?_ (h _ _ (hc s))
  rcases s with ⟨k,i,l⟩|(⟨k,i,l⟩|⟨k,i⟩)
  · rfl
  · change (1 : Matrix ι ι (ResidueField Λ)) i l =
      (E.j.comp (residue R)).mapMatrix (1 : Matrix ι ι R) i l
    rw [map_one]
  change (0 : Polynomial _).coeff _ = E.j (residue R ((0 : Polynomial R).coeff _))
  rw [Polynomial.coeff_zero,Polynomial.coeff_zero,map_zero,map_zero]

end Marking
end BUFM.Primes

end
end


-- BUFM.SmallerEntry
section




/-! # Reading an actual point with a smaller matrix pattern -/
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
variable {O Λ : Type u} [CommRing O] [IsLocalRing O] [CommRing Λ] [IsLocalRing Λ]
    [IsNoetherianRing Λ] [Finite (ResidueField Λ)] [IsAdicComplete (maximalIdeal Λ) Λ]
    {π : O} {X : FullSpace L p b ι O} {V : X.ProductAt π} {I₀ : Ideal V.R}
    {m δ gap : ℕ} {U : X.Mixed V I₀ m} {B : Family.Bases X.F U.old.S} {c : Choice}
    {Q : ι → ι → Prop} {e : Symmetry Q Z} 
    {μ : Z →* (ChartRing U)ˣ} {ω : Z →* Λˣ}

variable {G : T → Chart ι (ResidueField O)} {χ : Z →* Oˣ}
namespace Marking
variable {i : T} {t : N.words.B.U →* Point e ω} {W₀ : T → Point e ω} {g₀ : N.J → Polynomial Λ}
    {r : Reps L ι Λ} {a₀ : U.old.S →+* Λ} {z₀ : X.Coord → Λ}
    {f₀ : ChartRing U →+* Λ}
open Presentation

variable {j : ResidueField R →+* ResidueField O} {u₀ : N.coords → O}

variable [IsNoetherianRing (MvPowerSeries N.coords O)]
    [IsNoetherianRing (MvPowerSeries N.coords Λ)]
    {P₀ : ι → ι → Prop} {e₀ : Symmetry P₀ Z} {l : O →+* Λ}
    {M : Presentation N.words.B.w e₀ ω N.run.seq.kernels N.words.m i}
    {B₀ : X.Frames Λ}

variable {Y : ∀ i, LocalDatum (L.oldGroup i) P₀ Λ}
    {E : N.Compatible (LocalDatum.old Y e₀ ω)}

variable {Δ : Type u} [CommRing Δ] [IsNoetherianRing Δ] [IsLocalRing Δ]
    [Finite (ResidueField Δ)] [IsAdicComplete (maximalIdeal Δ) Δ]
    {ψ : Z →* Δˣ} {t₁ : N.words.B.U →* Point e₀ ψ} {W₁ : T → Point e₀ ψ}
    {g₁ : N.J → Polynomial Δ} {f : Λ →+* Δ} {a₁ : O →+* Δ}
    {v₁ : Reps L ι Δ}


omit [Finite (ResidueField Λ)] [IsAdicComplete (maximalIdeal Λ) Λ]
    [IsNoetherianRing (MvPowerSeries N.coords O)] in
set_option maxHeartbeats 1400000 in
theorem Compatible.Over.evaluate (h : E.Over l j) (hc : N.Centers j u₀)
    (hm : M.AtResidual (LocalDatum.old Y e₀ ω).values (E.bar.comp N.run.v))
    (h₀ : ∀ s, residue Λ (M.c s) = seed N.words.B.w (E.bar.comp N.run.v) s)
    (ht : Global N.words.m N.run.seq.kernels i t₁ W₁ g₁)
    (hn : N.Near χ u₀ a₁ t₁ W₁ g₁)
    (hs : ∀ z, l (χ z).val = (ω z).val)
    (hv : N.fitted t₁ W₁ v₁) (hf : f.comp l = a₁)
    (he : ∀ k, (GeneralLinearGroup.map f).comp (Y k).rep = v₁ k) :
    ∃ q, M.Evaluates f t₁ W₁ g₁ q := by
  letI : Fintype N.letters := Fintype.ofFinite _
  haveI := toward_finite f
  have hu (z) : f (ω z).val = (ψ z).val := by
    rw [← hs,← RingHom.comp_apply,hf,hn.1]
  have hy (s) : record N.words.B.w t₁ W₁ g₁ s - f (M.c s) ∈ maximalIdeal Δ := by
    have hz : M.c s - l (u₀ s) ∈ maximalIdeal Λ := by
      rw [← residue_eq_zero_iff,map_sub,sub_eq_zero,h₀,h.initial hc]
    have hh := map_nonunit f _ hz
    rw [map_sub,← RingHom.comp_apply,hf] at hh
    simpa only [sub_sub_sub_cancel_right] using (maximalIdeal Δ).sub_mem (hn.2.2 s) hh
  apply ExistsUnique.exists
  refine (fibre (hf := hu) hm ht hn.2.1 hy).mp ?_
  intro k x
  let Z₁ := changeValues f hu (LocalDatum.old Y e₀ ω).values
  have htag : (t₁ (N.words.m.localWord k x)).tag = 1 := by
    rw [← hn.2.1]
    exact (hm.2 _).1.symm.trans ((M.tags.prescribed k x).trans (by rw [hm.1]; rfl))
  have hh : (W₁ k)⁻¹ * t₁ (N.words.m.localWord k x) * W₁ k = Z₁ k x := by
    refine Point.ext ?_ ((hv _ _).trans (DFunLike.congr_fun (he k).symm x))
    simp only [Point.tag_mul,Point.tag_inv,ht.tag,htag,inv_one,one_mul]
    rfl
  change _ = W₁ k * Z₁ k x * (W₁ k)⁻¹
  rw [← hh]
  group

end Marking
end BUFM.Primes

end
end


-- BUFM.CoarseEntry
section





/-! # A positive-characteristic point on the coarse formal chart -/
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


def CloseBlock (N : Marking L p ρ C hS A) (D : X.Division Q J)
    (t : N.words.B.U →* Point e ω) (H : Reps L ι Λ) : Prop :=
  ∃ ys : Polar.Cells Q → N.words.B.U, (∀ z, N.base.q (N.run.v (ys z)) = 1) ∧
    basisDet Q (fun j ↦ (t (ys j)).mat.val) ≠ 0 ∧
    ∀ (k : D.mov) (x : L.oldGroup k.val) (a b : ι), ∃ w ∈ maximalIdeal Λ,
      ((H k.val x).val - 1) a b = basisDet Q (fun j ↦ (t (ys j)).mat.val) ^ 8 * w

omit [CharP Λ p] [Finite Z] in
set_option maxHeartbeats 1700000 in
theorem CloseBlock.enter (h : N.CloseBlock D t H)
    (B : Division.Model V U H Y) (he : E.Over ((D.base V).comp a₁) j)
    (hc : N.Centers j u₀)
    (hM : M.AtResidual (LocalDatum.old Y e (Polar.induced (D.base V) ω)).values
      (E.bar.comp N.run.v))
    (h₀ : ∀ s, residue _ (M.c s) = seed N.words.B.w (E.bar.comp N.run.v) s)
    (ht : Global N.words.m N.run.seq.kernels i t Y₀ g₀)
    (hn : N.Near χ u₀ a₁ t Y₀ g₀) (hv : N.fitted t Y₀ H)
    (hI : D.Input U (RingHom.id Λ) H U) :
    ∃ q : 𝔸 →+* Λ, M.Evaluates (q.comp j₀) t Y₀ g₀ q ∧
      (q.comp j₀).comp (D.base V) = RingHom.id Λ ∧
      Incidence.change (q.comp j₀) (Division.frames V U) = U ∧
      (∀ k, (GeneralLinearGroup.map (q.comp j₀)).comp (Y k).rep = H k) ∧ N.NearBlock U M q := by
  obtain ⟨f,hf,hb,hy⟩ := B.realize hI (fun _ _ ↦ rfl)
  have hs (z) : ((D.base V).comp a₁) (χ z).val = (Polar.induced (D.base V) ω z).val := by
    rw [RingHom.comp_apply,hn.1]; rfl
  have h₁ : f.comp ((D.base V).comp a₁) = a₁ := by
    rw [← RingHom.comp_assoc,hf,RingHom.id_comp]
  obtain ⟨q,hq⟩ := he.evaluate hc hM h₀ ht hn hs hv h₁ hy
  refine ⟨q,by rw [hq.1]; exact hq,by rw [hq.1]; exact hf,by rw [hq.1]; exact hb,?_⟩
  have hu (z) : f (Polar.induced (D.base V) ω z).val = (ω z).val := RingHom.congr_fun hf _
  obtain ⟨ys,hys,hnz,hs₀⟩ := h
  refine ⟨by rw [hq.1]; exact hy,ys,hys,?_⟩
  rw [hq.minor hM hu ht hn.2.1,hq.1]
  refine ⟨hnz,fun k x ↦ ?_⟩
  have hh := hy k.val
  rw [B.variable_p k] at hh
  rw [show f.mapMatrix (Division.action V U k x).val = (H k.val x).val from
    congrArg Units.val (DFunLike.congr_fun hh x)]
  exact hs₀ k x

end Marking
end BUFM.Primes

end
end


-- BUFM.SmallerProject
section


/-! # The comparison map for locally prescribed smaller charts -/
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
variable {O Λ : Type u} [CommRing O] [IsLocalRing O] [CommRing Λ] [IsLocalRing Λ]
    [IsNoetherianRing Λ] [Finite (ResidueField Λ)] [IsAdicComplete (maximalIdeal Λ) Λ]
    {π : O} {X : FullSpace L p b ι O} {V : X.ProductAt π} {I₀ : Ideal V.R}
    {m δ gap : ℕ} {U : X.Mixed V I₀ m} {B : Family.Bases X.F U.old.S} {c : Choice}
    {Q : ι → ι → Prop} {e : Symmetry Q Z} 
    {μ : Z →* (ChartRing U)ˣ} {ω : Z →* Λˣ}

variable {G : T → Chart ι (ResidueField O)} {χ : Z →* Oˣ}
namespace Marking
variable {i : T} {t : N.words.B.U →* Point e ω} {W₀ : T → Point e ω} {g₀ : N.J → Polynomial Λ}
    {r : Reps L ι Λ} {a₀ : U.old.S →+* Λ} {z₀ : X.Coord → Λ}
    {f₀ : ChartRing U →+* Λ}
open Presentation

variable {j : ResidueField R →+* ResidueField O} {u₀ : N.coords → O}

variable [IsNoetherianRing (MvPowerSeries N.coords O)]
    [IsNoetherianRing (MvPowerSeries N.coords Λ)]
    {P₀ : ι → ι → Prop} {e₀ : Symmetry P₀ Z} {l : O →+* Λ}
    {M : Presentation N.words.B.w e₀ ω N.run.seq.kernels N.words.m i}
    {B₀ : X.Frames Λ}

variable {Y : ∀ i, LocalDatum (L.oldGroup i) P₀ Λ}
    {E : N.Compatible (LocalDatum.old Y e₀ ω)}
namespace Ambient
variable {D : N.Ambient e χ j i} {S₀ : X.Directions} {W : D.Projection V}
local notation "𝔸" => MvPowerSeries N.coords Λ
local notation "j₀" => MvPowerSeries.C N.coords Λ

namespace Projection
open Incidence


variable [IsAdicComplete (maximalIdeal (MvPowerSeries N.coords Λ))
    (MvPowerSeries N.coords Λ)]

omit [Finite (ResidueField Λ)] [IsAdicComplete (maximalIdeal Λ) Λ] in
set_option maxHeartbeats 1500000 in
theorem smaller_chart (W : D.Projection V) (S₀ : X.Directions)
    (full : ∀ k a, Q k a) (refines : Refines e₀ e)
    (hs : ∀ z, l (χ z).val = (ω z).val) (hp : l π = 0)
    (data : X.Special (fun i ↦ (Y i).rep) B₀) (h : E.Over l j)
    (hm : M.AtResidual (LocalDatum.old Y e₀ ω).values (E.bar.comp N.run.v))
    (hc : ∀ s, residue Λ (M.c s) = seed N.words.B.w (E.bar.comp N.run.v) s) :
    Nonempty (W.Subchart S₀ M l (fun i ↦ (Y i).rep) B₀) := by
  refine W.subchart S₀ full refines (fun g ↦ (D.tags g).trans (hm.2 g).1.symm)
    hs hp data ?_ (fun s ↦ (hc s).trans (h.initial D.centers s))
  intro k x
  rw [hm.1]
  rfl

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.PulledMinor
section



set_option autoImplicit false
noncomputable section
namespace BUFM.Primes
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
open Pattern IsLocalRing Matrix Topology
universe u
variable {K : Type u} [Field K] {p : ℕ} [Fact p.Prime] {ι Z T : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)} {A : Set ℕ}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [DecidableEq ι]
    {L : Catalogue S T} {ρ : GK K →* Point d ν}
    [NumberField K] [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ]
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {ω : Z →* Λˣ}
open Catalogue Catalogue.FullSpace Presentation
namespace Marking
variable (N : Marking L p ρ C hS A) {t : GK K →* Point e ω}
    {v : N.M.G →* Point e ω}
set_option maxHeartbeats 1700000

variable {O : Type u} [CommRing O] {b : ℕ} {X : FullSpace L p b ι O}
    {J : Type u} [Fintype (Cells Q)]
    {r : Reps L ι Λ}

theorem pull_close [IsDomain Λ] [IsDiscreteValuationRing Λ]
    (h : IntegralLift ρ S t) (hv : v.comp N.M.π = t)
    (D : X.Division Q J) (hb : MinorBound p L t r) : N.CloseBlock D (N.pullWords v) r := by
  obtain ⟨y,hy,hn,hm⟩ := hb
  choose u hu using fun z ↦ N.words_onto (N.M.π (y z))
  have hu' (z) : N.pullWords v (u z) = t (y z) :=
    (congrArg v (hu z)).trans (DFunLike.congr_fun hv (y z))
  have he : Point.tags.comp t = tag ρ := MonoidHom.ext h.tags
  refine ⟨u,fun z ↦ ?_,?_,?_⟩
  · rw [hu]
    rw [he,N.kernel_pair] at hy
    exact hy z
  · simp only [hu']
    exact hn
  simp only [hu']
  exact fun i ↦ hm i.val

end Marking
end BUFM.Primes

end
end


-- BUFM.WordWitness
section



set_option autoImplicit false
noncomputable section
namespace BUFM.Primes
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
open Pattern IsLocalRing Matrix Topology
universe u
variable {K : Type u} [Field K] {p : ℕ} [Fact p.Prime] {ι Z T : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)} {A : Set ℕ}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [DecidableEq ι]
    {L : Catalogue S T} {ρ : GK K →* Point d ν}
    [NumberField K] [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ]
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {ω : Z →* Λˣ}
open Catalogue Catalogue.FullSpace Presentation
namespace Marking
variable (N : Marking L p ρ C hS A) {t : GK K →* Point e ω}
    {v : N.M.G →* Point e ω}
set_option maxHeartbeats 1700000


variable {O : Type u} [CommRing O] [IsLocalRing O] {χ : Z →* Oˣ}
    {j : ResidueField R →+* ResidueField O} {u₀ : N.coords → O}
    {l : O →+* Λ} [IsLocalHom l] {r : Reps L ι Λ}
    [Fintype (Cells Q)] [IsDomain Λ] [IsDiscreteValuationRing Λ]
    [CharP (ResidueField Λ) p] [Finite (ResidueField Λ)] [IsHausdorff (maximalIdeal Λ) Λ]

/-- The global characteristic-p point on the unramified local branches,
with frames equal to one and all marking polynomials zero. -/
theorem word_witness (i : T) (hc : N.Centers j u₀)
    {f : R →+* ResidueField Λ} (h : ExactLift ρ S t f)
    (hj : ∀ x, ResidueField.map l (j (residue R x)) = f x)
    (hl : ∀ z, l (χ z).val = (ω z).val)
    (hr : ∀ i (x : L.oldGroup i), r i x = (t x.val).mat)
    (hb : MinorBound p L t r) :
    ∃ v : N.M.G →* Point e ω, AdicPoints v ∧ v.comp N.M.π = t ∧
      Global N.words.m N.run.seq.kernels i (N.pullWords v) 1 0 ∧
      N.Near χ u₀ l (N.pullWords v) 1 0 ∧ N.fitted (N.pullWords v) 1 r ∧
      (∀ {b : ℕ} {X : FullSpace L p b ι O} {J : Type u}
        (D : X.Division Q J), N.CloseBlock D (N.pullWords v) r) ∧
      ((Set.range (N.pullWords v)).Finite → (Set.range t).Finite) := by
  obtain ⟨v,ha,hv⟩ := N.to_source h.integral
  exact ⟨v,ha,hv,N.pull_global h.integral ha hv i,
    N.pull_near h.integral hv hc hl (fun x a b ↦ (h.entries x a b).trans (hj _).symm),
    N.pull_fitted hv hr,fun D ↦ N.pull_close h.integral hv D hb,N.pull_finite hv⟩
end Marking
end BUFM.Primes

end
end
