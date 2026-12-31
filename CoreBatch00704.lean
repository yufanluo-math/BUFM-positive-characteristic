import CoreBatch00542
import CoreBatch00648
import CoreBatch00108
import CoreBatch00649
import CoreBatch00109
import CoreBatch00116
import CoreBatch00117


-- BUFM.BaseFrobenius
section




/-! # The split Frobenius indices of the initial level -/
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
set_option maxHeartbeats 3000000

open Patch.RawRing
namespace Projection
variable {κ : Type u} [Fintype κ] [DecidableEq κ]

    {I₂ : ℕ → Ideal (N.WeightAlgebra X)}
    {d₂ : ℕ → ℕ}

open Filter
variable {K₂ : Type u} [Field K₂]

    {I₃ : Ideal (N.WeightAlgebra X)} {Y₂ : Level D κ K₂ I₃}
    {Y₃ : ∀ n, Level D κ K₂ (I₂ n)}





abbrev baseSign (N : Marking L p ρ C hS A) := d.δ.comp (N.V.ζ.comp N.V.q)
abbrev baseGroup (N : Marking L p ρ C hS A) := (baseSign N).ker

structure FixedPlace (N : Marking L p ρ C hS A) where
  z : Frobenius K
  hv : z.v ∉ S
  hs : N.M.π z.φ⁻¹ ∈ baseGroup N

def FixedPlace.x (z : FixedPlace N) : baseGroup N := ⟨N.M.π z.z.φ⁻¹,z.hs⟩

theorem clopen_base (B : Primes.Ground L p ρ) :
    IsClopen (baseGroup N : Set N.M.G) := by
  have ht : IsLocallyConstant (baseSign N) := (tag_cont (N := N) B).comp d.δ
  exact ⟨ht.isClosed_fiber 1,ht.isOpen_fiber 1⟩

theorem dense_base (B : Primes.Ground L p ρ) : DenseRange (FixedPlace.x (N := N)) := by
  have h := Chebotarev.split_dense C.cheb hS N.M.onto.continuous
    N.M.onto.surjective (clopen_base (N := N) B).isOpen
  refine h.mono ?_
  rintro x ⟨z,hz,he⟩
  exact ⟨⟨z,hz,by rw [he]; exact x.property⟩,Subtype.ext he⟩

def baseEven (D : N.Ambient e χ H.j i) (g : D.Even) : baseGroup N := by
  refine ⟨N.run.v g.val,?_⟩
  change d.δ (N.V.ζ (N.V.q (N.run.v g.val))) = 1
  rw [← D.tag_formula,H.refines.sign]
  exact g.property

def at_base (z : Frobenius K) (hz : z.v ∉ expand S (N.run.y m))
    (x : subgroup N m) (hx : levelπ N m z.φ⁻¹ = x.val) : FixedPlace N := by
  refine ⟨z,fun h ↦ hz (Or.inl h),?_⟩
  change d.δ (N.V.ζ (N.V.q _)) = 1
  rw [N.tags]
  change d.δ (ρ z.φ⁻¹).tag = 1
  rw [← signed_galois N m,hx]
  exact x.property

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.CMElements
section




/-! # Reading old and auxiliary Galois elements in the CM subgroup -/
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
set_option maxHeartbeats 3000000

open Patch.RawRing
namespace Projection
variable {κ : Type u} [Fintype κ] [DecidableEq κ]

    {I₂ : ℕ → Ideal (N.WeightAlgebra X)}
    {d₂ : ℕ → ℕ}

open Filter
variable {K₂ : Type u} [Field K₂]

    {I₃ : Ideal (N.WeightAlgebra X)} {Y₂ : Level D κ K₂ I₃}
    {Y₃ : ∀ n, Level D κ K₂ (I₂ n)}





def cmOld (B : Primes.Ground L p ρ) (k : T) : L.oldGroup k →* cmGroup ρ :=
  (decomp (L.w k)).subtype.codRestrict (cmGroup ρ) fun x ↦ by
    change d.δ (ρ x.val).tag = 1
    rw [B.old,Point.tag_one,map_one]

theorem FixedPlace.cm (z : FixedPlace N) : z.z.φ⁻¹ ∈ cmGroup ρ := by
  have h : d.δ (N.V.ζ (N.V.q (N.M.π z.z.φ⁻¹))) = 1 := z.hs
  rw [N.tags] at h
  exact h

def FixedPlace.element (z : FixedPlace N) : cmGroup ρ := ⟨_,z.cm⟩

theorem lift_cm {x : subgroup N m} {z : GK K} (h : levelπ N m z = x.val) :
    ∃ g : cmGroup ρ, g.val = z ∧ cmMap N m g = x := by
  have hs : d.δ (ρ z).tag = 1 :=
    (signed_galois N m _).symm.trans ((congrArg (signedLevel N m) h).trans x.property)
  exact ⟨⟨z,hs⟩,rfl,Subtype.ext h⟩

theorem cm_local (h : Aligned D m) (k : T) :
    (cmMap N m).comp (cmOld H.point k) = localMapAt h k :=
  MonoidHom.ext fun x ↦ Subtype.ext (old_at h k x).symm

theorem rep_local (h : Aligned D m) {r : cmGroup ρ →* Matrix ι ι K₂}
    {y : subgroup N m →* Matrix ι ι K₂} (he : ∀ g, y (cmMap N m g) = r g) (k : T) :
    y.comp (localMapAt h k) = r.comp (cmOld H.point k) := by
  rw [← cm_local h k]
  exact MonoidHom.ext fun x ↦ he _

theorem FixedPlace.read_level (z : Frobenius K) (hz : z.v ∉ expand S (N.run.y m))
    (x : subgroup N m) (hx : levelπ N m z.φ⁻¹ = x.val) :
    cmMap N m (at_base z hz x hx).element = x := Subtype.ext hx

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.FixedInitial
section


/-! # Construction of the fixed lattice action on the full base group -/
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
set_option maxHeartbeats 3000000

open Patch.RawRing
namespace Projection
variable {κ : Type u} [Fintype κ] [DecidableEq κ]

    {I₂ : ℕ → Ideal (N.WeightAlgebra X)}
    {d₂ : ℕ → ℕ}

open Filter
variable {K₂ : Type u} [Field K₂]

    {I₃ : Ideal (N.WeightAlgebra X)} {Y₂ : Level D κ K₂ I₃}
    {Y₃ : ∀ n, Level D κ K₂ (I₂ n)}





variable [IsDomain O] [IsDiscreteValuationRing O] {t₀ : N.words.B.U →* Point e χ} {r₀ : Reps L ι O} {B₀ : X.Frames O}
    {j₂ : O →+* K₂} {u : FixedPlace N → Oˣ} {A₀ : FixedPlace N → ℕ → Matrix κ κ O}
    {t₂ : baseGroup N → O}
    [TopologicalSpace O] [TopologicalSpace K₂] [T2Space K₂] [IsTopologicalRing K₂]

theorem fixed_initial [T2Space O] [IsTopologicalRing O] [CompactSpace O]
    [Nonempty ι] (σ : N.WeightAlgebra X →+* O)
    (hf : Function.Injective j₂) (hc : Continuous j₂)
    (hlc : ∀ l : ℕ, IsLocallyConstant (Ideal.Quotient.mk (maximalIdeal O ^ l)))
    (ht : Continuous t₂)
    (B : Patch.FixedSpectrum ι j₂ FixedPlace.x (fun z ↦ Primes.norm z.z.v) u A₀ t₂)
    (ha : ∀ g : D.Even, t₂ (baseEven D g) = (t₀ g.val).mat.val.trace) :
    ∃ F₀ : FixedAction N X κ, F₀.σ = σ ∧
      (∀ z : FixedPlace N, F₀.a (N.M.π z.z.φ⁻¹) = Patch.normalizedFirst u A₀ z) ∧
      ∀ g : D.Even, (F₀.a (N.run.v g.val)).mulVec F₀.v =
        (t₀ g.val).mat.val.trace • F₀.v := by
  obtain ⟨a,v,ha₁,hv,he,hs⟩ := B.interpolate hf hc (dense_base H.point) ht
  obtain ⟨b,hb,hb₁,_⟩ := Patch.extend_subspace (clopen_base (N := N) H.point) a ha₁
  let F₀ : FixedAction N X κ := ⟨σ,v,hv,b,fun k ↦ Patch.matrix_lc b hb _ (hlc k)⟩
  refine ⟨F₀,rfl,fun z ↦ (hb₁ z.x).trans (he z),fun g ↦ ?_⟩
  change (b (baseEven D g).val).mulVec v = (t₀ g.val).mat.val.trace • v
  rw [hb₁,hs,ha]

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.BaseCMMap
section



/-! # The fixed-level CM quotient and its surviving Galois systems -/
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
open Isobaric
variable {K₂ : Type u} [Field K₂] {s₁ : cmGroup ρ →* Matrix ι ι K₂}
    {y : baseGroup N →* Matrix ι ι K₂}


theorem base_sign (N : Marking L p ρ C hS A) (g : GK K) :
    baseSign N (N.M.π g) = d.δ (ρ g).tag := by
  change d.δ (N.V.ζ (N.V.q (N.M.π g))) = _
  rw [N.tags]
  rfl

def cmBase (N : Marking L p ρ C hS A) : cmGroup ρ →* baseGroup N :=
  (N.M.π.comp (cmGroup ρ).subtype).codRestrict (baseGroup N)
    fun g ↦ (base_sign N g.val).trans g.property

theorem cmBase_onto (N : Marking L p ρ C hS A) : Function.Surjective (cmBase N) := by
  intro x
  obtain ⟨g,hg⟩ := N.M.onto.surjective x.val
  refine ⟨⟨g,?_⟩,Subtype.ext hg⟩
  exact (base_sign N g).symm.trans ((congrArg (baseSign N) hg).trans x.property)

theorem cmBase_quotient (N : Marking L p ρ C hS A) (B : Primes.Ground L p ρ) :
    IsQuotientMap (cmBase N) := by
  haveI := Reduction.compact_galois (K := K)
  haveI : CompactSpace (cmGroup ρ) := isCompact_iff_compactSpace.mp
    ((B.lc.comp fun z ↦ d.δ z.tag).isClosed_fiber 1).isCompact
  have he : Continuous (cmBase N) :=
    (N.M.onto.continuous.comp continuous_subtype_val).subtype_mk _
  exact he.isClosedMap.isQuotientMap he (cmBase_onto N)

variable [Algebra O K₂]

theorem fixed_realization (N : Marking L p ρ C hS A) (B : Primes.Ground L p ρ)
    (hs : ∃ Y : IntegralModelAt p s₁, Surviving (O := O) Y S)
    (hu : CMUnramified S s₁) :
    ∃ y : baseGroup N →* Matrix ι ι K₂, ∀ g, y (cmBase N g) = s₁ g := by
  obtain ⟨Y,hY⟩ := hs
  apply Isobaric.factor (cmBase_onto N)
  intro x hx
  exact Y.through N.M B C.cheb hS hY.agrees hu x (congrArg Subtype.val hx)

theorem fixed_cont [TopologicalSpace K₂] (B : Primes.Ground L p ρ)
    (h : ∀ g, y (cmBase N g) = s₁ g)
    (hr : ∀ i j, Continuous fun x ↦ s₁ x i j) (i j) :
    Continuous fun g ↦ y g i j :=
  Isobaric.continuous_factor (cmBase_quotient N B) h hr i j

theorem fixed_place (z : FixedPlace N) : cmBase N z.element = z.x := rfl

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.FixedSites
section



/-! # All spherical labels come from the same geometric Frobenius representatives -/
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
open Isobaric
variable {K₂ : Type u} [Field K₂] {s₁ : cmGroup ρ →* Matrix ι ι K₂}
    {y : baseGroup N →* Matrix ι ι K₂}

open Control Spherical
variable {V₁ : Set (Place K)} {M₀ I₁ : Type u} [AddCommGroup M₀] [Module O M₀]
    [Fintype I₁] [DecidableEq I₁] {b₁ : Basis I₁ O M₀}
    {c₀ D₀ : Module.End O M₀} {u : FixedPlace N → Oˣ}
    {A₀ : FixedPlace N → ℕ → Module.End O M₀} {z : GoodIndex ρ V₁ → O}
    {U₀ : Type u} {β : FixedPlace N → ℕ → K₂}
    [Algebra O K₂] {P₁ : LinearMap.range c₀ →ₗ[O] (U₀ → K₂)}

def toFixed (N : Marking L p ρ C hS A) (h : S ⊆ V₁) (i : GoodIndex ρ V₁) :
    FixedPlace N := by
  refine ⟨i.z,fun h' ↦ i.outside (h h'),?_⟩
  rw [i.lift]
  exact (cmBase N i.g).property

theorem fixed_element (N : Marking L p ρ C hS A) (h : S ⊆ V₁) (i : GoodIndex ρ V₁) :
    (toFixed N h i).element = i.g := Subtype.ext i.lift

def coeffAt (h : S ⊆ V₁) (A₀ : FixedPlace N → ℕ → Module.End O M₀)
    (u : FixedPlace N → Oˣ) :=
  labelAction (A₀ ∘ toFixed N h) (u ∘ toFixed N h)

omit [IsNoetherianRing (MvPowerSeries N.coords O)] in
theorem coordinates_at [IsHausdorff (maximalIdeal O) O]
    (h : S ⊆ V₁)
    (hc : Retained (maximalIdeal O) b₁ D₀ (coeffAt h A₀ u) z c₀)
    (hi : IntegralCoordinates p s₁ z b₁ P₁)
    (hn : ∃ x, P₁ x ≠ 0)
    (he : ∀ i : FixedPlace N, i.z.v ∉ V₁ → ∀ j t,
      P₁ (push c₀ (A₀ i j) t) = β i j • P₁ t)
    (hs : ∀ i : FixedPlace N, i.z.v ∉ V₁ →
      Parameter (Primes.norm i.z.v) (s₁ i.element) (β i) (algebraMap O K₂ (u i).val)) :
    ∃ Y₀ : IntegralModelAt p s₁, Surviving (O := O) Y₀ V₁ := by
  refine hi.survival (α := β ∘ toFixed N h) hc
    (fun i ↦ he (toFixed N h i) i.outside) ?_ hn
  intro i
  rw [← fixed_element N h i]
  exact hs (toFixed N h i) i.outside

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.OriginalColumn
section



/-! # The original integral form at the fixed level survives with its prescribed trace -/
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
open Isobaric
variable {K₂ : Type u} [Field K₂] {s₁ : cmGroup ρ →* Matrix ι ι K₂}
    {y : baseGroup N →* Matrix ι ι K₂}

open Control Spherical
variable {V₁ : Set (Place K)} {M₀ I₁ : Type u} [AddCommGroup M₀] [Module O M₀]
    [Fintype I₁] [DecidableEq I₁] {b₁ : Basis I₁ O M₀}
    {c₀ D₀ : Module.End O M₀} {u : FixedPlace N → Oˣ}
    {A₀ : FixedPlace N → ℕ → Module.End O M₀} {z : GoodIndex ρ V₁ → O}
    {U₀ : Type u} {β : FixedPlace N → ℕ → K₂}
    [Algebra O K₂] {P₁ : LinearMap.range c₀ →ₗ[O] (U₀ → K₂)}

variable {R₀ : baseGroup N → Matrix ι ι O} {y₀ : M₀}
    {β₀ : FixedPlace N → ℕ → O} {a₂ : O}
    [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)]

def baseLabels (R₀ : baseGroup N → Matrix ι ι O) (i : GoodIndex ρ S) :=
  (R₀ (cmBase N i.g)).charpoly.coeff i.i

omit [IsNoetherianRing (MvPowerSeries N.coords O)] in
theorem original_column [Nonempty ι]
    (hf : Function.Injective (algebraMap O K₂)) (hm : (maximalIdeal O).FG)
    (hc : Retained (maximalIdeal O) b₁ D₀ (coeffAt (Set.Subset.refl S) A₀ u)
      (baseLabels R₀) c₀)
    (hv : D₀ y₀ = a₂ • y₀) (ha : IsUnit a₂)
    (he : ∀ i j, A₀ i j y₀ = β₀ i j • y₀)
    (hs : ∀ i : FixedPlace N, Parameter (Primes.norm i.z.v)
      ((algebraMap O K₂).mapMatrix (R₀ i.x)) (algebraMap O K₂ ∘ β₀ i)
      (algebraMap O K₂ (u i).val)) :
    c₀ y₀ = y₀ ∧ ∀ i : FixedPlace N,
      (u i).val • A₀ i 1 y₀ = (R₀ i.x).trace • y₀ := by
  refine ⟨hc.column (α := baseLabels R₀) hm hv ha ?_ (fun _ ↦ rfl),
    fun i ↦ first_column (A := A₀ i) hf (hs i) (he i 1)⟩
  intro i
  let j := toFixed N (Set.Subset.refl S) i
  have hh : j.x = cmBase N i.g := (fixed_place j).symm.trans
    (congrArg (cmBase N) (fixed_element N (Set.Subset.refl S) i))
  rw [baseLabels,← hh]
  exact coefficient_column hf (hs j) (he j) i.i

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.OriginalSpectrum
section



/-! # The fixed spectrum from the original form and its unquotiented classical companions -/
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
open Isobaric
variable {K₂ : Type u} [Field K₂] {s₁ : cmGroup ρ →* Matrix ι ι K₂}
    {y : baseGroup N →* Matrix ι ι K₂}

open Control Spherical
variable {V₁ : Set (Place K)} {M₀ I₁ : Type u} [AddCommGroup M₀] [Module O M₀]
    [Fintype I₁] [DecidableEq I₁] {b₁ : Basis I₁ O M₀}
    {c₀ D₀ : Module.End O M₀} {u : FixedPlace N → Oˣ}
    {A₀ : FixedPlace N → ℕ → Module.End O M₀} {z : GoodIndex ρ V₁ → O}
    {U₀ : Type u} {β : FixedPlace N → ℕ → K₂}
    [Algebra O K₂] {P₁ : LinearMap.range c₀ →ₗ[O] (U₀ → K₂)}
variable {R₀ : baseGroup N → Matrix ι ι O}
    [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)]


variable {κ E₀ : Type u} [Fintype κ] [DecidableEq κ]
    {Y₁ : E₀ → Type u} {P₂ : ∀ l, LinearMap.range c₀ →ₗ[O] (Y₁ l → K₂)}
    {r₂ : E₀ → cmGroup ρ →* Matrix ι ι K₂} {β₂ : FixedPlace N → E₀ → ℕ → K₂}
    [TopologicalSpace K₂] [Nonempty ι]
set_option maxHeartbeats 3000000

structure OriginalForm (b₁ : Basis I₁ O M₀) (D₀ : Module.End O M₀)
    (A₀ : FixedPlace N → ℕ → Module.End O M₀)
    (u : FixedPlace N → Oˣ) (R₀ : baseGroup N → Matrix ι ι O) (c₀ : Module.End O M₀) : Prop where
  cut : Retained (maximalIdeal O) b₁ D₀ (coeffAt (Set.Subset.refl S) A₀ u)
    (baseLabels R₀) c₀
  survives : ∃ y : M₀, y ≠ 0 ∧ c₀ y = y ∧
    ∀ i : FixedPlace N, (u i).val • A₀ i 1 y = (R₀ i.x).trace • y

structure OriginalComponents (b₁ : Basis I₁ O M₀) (A₀ : FixedPlace N → ℕ → Module.End O M₀)
    (u : FixedPlace N → Oˣ) (R₀ : baseGroup N → Matrix ι ι O)
    (P₂ : ∀ l, LinearMap.range c₀ →ₗ[O] (Y₁ l → K₂))
    (r₂ : E₀ → cmGroup ρ →* Matrix ι ι K₂) (β₂ : FixedPlace N → E₀ → ℕ → K₂) : Prop where
  nonzero : ∀ l, ∃ x, P₂ l x ≠ 0
  detect : ∀ x, (∀ l, P₂ l x = 0) → x = 0
  coordinates : ∀ l, IntegralCoordinates p (r₂ l) (baseLabels R₀) b₁ (P₂ l)
  unramified : ∀ l, CMUnramified S (r₂ l)
  continuous : ∀ l i j, Continuous fun g ↦ r₂ l g i j
  eigen : ∀ i l j x, P₂ l (push c₀ (A₀ i j) x) = β₂ i l j • P₂ l x
  satake : ∀ i l, Parameter (Primes.norm i.z.v) (r₂ l i.element)
    (β₂ i l) (algebraMap O K₂ (u i).val)

omit [IsNoetherianRing (MvPowerSeries N.coords O)] [Finite (ResidueField O)] [Nonempty ι] in
theorem original_spectrum (h₀ : Primes.Ground L p ρ) (B : Basis κ O (LinearMap.range c₀))
    (hf : Function.Injective (algebraMap O K₂))
    (f : OriginalForm b₁ D₀ A₀ u R₀ c₀)
    (h : OriginalComponents b₁ A₀ u R₀ P₂ r₂ β₂) :
    Nonempty (Patch.FixedSpectrum ι (algebraMap O K₂) FixedPlace.x
      (fun z ↦ Primes.norm z.z.v) u (rawFixed B A₀) (fun g ↦ (R₀ g).trace)) := by
  have h₁ (l : E₀) : ∃ y : baseGroup N →* Matrix ι ι K₂, ∀ g,
      y (cmBase N g) = r₂ l g := by
    refine fixed_realization (O := O) N h₀ ?_ (h.unramified l)
    exact coordinates_at (β := fun i ↦ β₂ i l) (Set.Subset.refl S) f.cut (h.coordinates l)
      (h.nonzero l) (fun i _ ↦ h.eigen i l) (fun i _ ↦ h.satake i l)
  choose y hy using h₁
  obtain ⟨_,hx',hx,he⟩ := f.survives
  refine bottom_spectrum (r := y) (β := β₂) B hf hx hx' he h.nonzero h.detect
    (fun l ↦ fixed_cont h₀ (hy l) (h.continuous l)) (fun i l ↦ h.eigen i l 1) ?_
  intro i l
  rw [← fixed_place i,hy]
  exact h.satake i l

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end


-- BUFM.TowerFiniteness
section



/-! # Two towers, the initial form, and the last positive-characteristic specialization -/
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

variable {P₁ : ι → ι → Prop} {e₁ : Symmetry P₁ Z} {l : O →+* Λ}
    {B₀ : X.Frames Λ} {u : Space N X →+* Λ}
    {t₁ : N.words.B.U →* Point e₁ ω} {Y₁ : T → Point e₁ ω}
    [Fintype (Polar.Cells P₁)] [IsDomain Λ] [IsDiscreteValuationRing Λ]
    {J₁ : Type u} {D₂ : X.Division P₁ J₁}

variable {t₀ : N.words.B.U →* Point e χ} {Y₀ : T → Point e χ}
    {r₀ : Reps L ι O} {U₀ : X.Frames O}
    (PF : ProjectiveFlags.{u}) (E : EtaleConstants.{u}) (NN : Normalizations.{u})
    (conn : Connectedness.{u}) (JN : Arc.NilpotentForm.{u})
    (Th : OldInputs.{u} p) (Prod : DomainProducts.{u})

include CA CF RB hp DP norm QF EL LD PF

set_option maxHeartbeats 5200000 in
theorem finite_from_towers (hO : Coefficient p O)
    (hD : FullSystem.Admits N X e χ G π i H.j)
    (hd : Diagonal N.run.seq.kernels d₂)
    (ht : Layers S₀ .trivial d₂ T₂) (hz : Layers S₀ .distinct d₂ T₃)
    (cong : ∀ g, Patch.AgreeAt (Ideal.span {weightC N X π}) T₂.act T₃.act (symbol g))
    (B : ∀ (V : X.ProductAt π) (W : D.Projection V), InitialData H W S₀ t₀ Y₀ r₀ U₀)
    (F : FixedForm H S₀ T₂ t₀ r₀ U₀)
    (heq : Global N.words.m N.run.seq.kernels i t₁ Y₁ 0)
    (hn : N.Near χ D.M.c l t₁ Y₁ 0) (hr : N.fitted t₁ Y₁ r) (hs : X.Special r B₀)
    (h : Refines e₁ e) (hc : N.CloseBlock D₂ t₁ r) (hu : l π = 0)
    (hw : ∀ k, FullSpace.prescribed S₀ r B₀ k = 1)
    (label : ι → Ξ) (hl : ∀ i j, label i = label j ↔ P₁ i j)
    (h₁ : ∀ (V : X.ProductAt π) (W : D.Projection V) (u : Space N X →+* Λ),
      u.comp W.base = l → W.Recorded S₀ u t₁ Y₁ 0 r B₀ →
      (W.family S₀).Leads W.old V.first.val (selectedBasis V G) (RingHom.ker u)) :
    (Set.range t₁).Finite := by
  haveI := hO.residue
  haveI := hO.prime
  letI : Fintype N.letters := Fintype.ofFinite _
  obtain ⟨_,ha⟩ := CA.complete O N.coords
  obtain ⟨_,_⟩ := CA.complete O (N.Parameters X)
  haveI := residue_series (τ := N.Parameters X) (Λ := O)
  obtain ⟨V,D₀,hD⟩ := hD
  obtain ⟨W⟩ := project (D := D) V
  obtain ⟨M⟩ := W.weight_map CA DP
  obtain ⟨Δ₀,hΔ⟩ := PF (W.space_coeff hO CA) (W.family S₀) W.old
  obtain ⟨u',h₀,⟨first⟩⟩ := start_from_form H M (B V W) ht F
  obtain ⟨u,hb,z⟩ := record_at W S₀ heq hn hr hs.basis (fun _ ↦ hs.unram)
  have hg := Patch.trace_congruent cong ht.levels.zero hz.levels.zero
  exact finite_word H CA CF RB hp M Δ₀ DP norm QF EL LD D₀ hO hΔ hD h₀ hd ht hz hg first
    z h hc (by rw [hb]; exact hu) (fun _ ↦ rfl) hw label hl (h₁ V W u hb z)

end Projection
end Ambient
end Marking
end BUFM.Primes

end
end
