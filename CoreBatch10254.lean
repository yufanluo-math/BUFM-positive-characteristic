import CoreBatch10242
import CoreBatch00733
import CoreBatch00253
import CoreBatch00274
import CoreBatch00283
import CoreBatch00288
import CoreBatch00250
import CoreBatch00735


-- Positive.JacquetComparison
section


/-! # The two inertial character formulas for a finite weight specialization -/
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
    {M I Y : Type u} [AddCommGroup M] [Module O M] [Fintype I]
    {b : Basis I O M} {c : Module.End O M}

open Isobaric
variable {T : Type u} {L : Catalogue S T}
    {ε ξ : GK K →* Fˣ} {b' b₀ : ℕ}

variable [TopologicalSpace F] [IsTopologicalRing F] {V₀ : Set (Place K)}
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 3100000

open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.IntegralModel Patch.Coefficients
open Patch.IntegralHecke Patch.RawRing
variable {X : FullSpace L p b₀ ι O} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {θ : X.WeightIndex → Oˣ} {η : Ω₀ →* Oˣ}
    {w : Full X.WeightIndex Ω₀ O p b' →+* F}


open BUFM.PositiveBG.AtCoefficient BUFM.Diagonal
variable {k : X.t}

variable {D₀ : UnitScalars S₀ θ k} {q : L.oldGroup k →* Matrix ι ι F}
local notation "σ₀" => BUFM.PositiveBG.AtCoefficient.incl (L.w k)
omit [IsDomain O] [IsDiscreteValuationRing O] [IsLocalRing O] [Fintype Ω₀]
    [IsTopologicalRing F] [TopologicalSpace F]

structure JacquetComparison (D₀ : UnitScalars S₀ θ k)
    (w : Full X.WeightIndex Ω₀ O p b' →+* F)
    (q : L.oldGroup k →* Matrix ι ι F) where
  act : D₀.Actions b'
  basis : ∀ j l, act j (D₀.A.art.ab (σ₀ (D₀.u l))).2 =
    BUFM.Diagonal.generator (p^b') ⟨k,j,l⟩
  natural : L.oldGroup k →* Matrix ι ι F
  twisted : ∀ x, q x = D₀.shifted F x • natural x
  periods : Periods.Matched natural σ₀ (D₀.inertial act w) (D₀.cyclotomic F)

theorem JacquetComparison.matching (c : JacquetComparison D₀ w q)
    (hw : ∀ x, w (algebraMap O (Full X.WeightIndex Ω₀ O p b') x) = algebraMap O F x) :
    Nonempty (Periods.LocalMatch (S₀ k) θ w (fun j l ↦ ⟨k,j,l⟩) q) := by
  refine ⟨{ I := inertia (L.w k)
            D := D₀.A.T
            E := D₀.A.E
            σ := σ₀
            A := D₀.A.art
            u := D₀.u
            lift := D₀.lift
            ε := D₀.cyclotomic F
            ξ := D₀.shifted F
            θ := D₀.inertial c.act w
            natural := c.natural
            matched := c.periods
            twisted := c.twisted
            cycl := ?_
            fixed := ?_
            tor := D₀.trivial c.act w
            coeff := ?_
            diamond := ?_ }⟩
  · intro t
    simp [UnitScalars.cyclotomic,D₀.cycl]
  · intro t
    simp [UnitScalars.shifted,D₀.fixed]
  · intro j l
    change w (algebraMap O _ _) = _
    rw [hw,D₀.values,Units.val_mul,Units.val_pow_eq_pow_val,map_mul,map_pow]
    rfl
  intro j l
  unfold UnitScalars.inertial
  rw [c.basis]

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.DiamondComparison
section



/-! # The ordered period comparison on the coherent weight quotients -/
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
    {M I Y : Type u} [AddCommGroup M] [Module O M] [Fintype I]
    {b : Basis I O M} {c : Module.End O M}

open Isobaric
variable {T : Type u} {L : Catalogue S T}
    {ε ξ : GK K →* Fˣ} {b' b₀ : ℕ}

variable [TopologicalSpace F] [IsTopologicalRing F] {V₀ : Set (Place K)}
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 3100000

open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.IntegralModel Patch.Coefficients
open Patch.IntegralHecke Patch.RawRing
variable {X : FullSpace L p b₀ ι O} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {θ : X.WeightIndex → Oˣ} {η : Ω₀ →* Oˣ}
    {w : Full X.WeightIndex Ω₀ O p b' →+* F}


open BUFM.PositiveBG.AtCoefficient BUFM.Diagonal
variable {k : X.t}


variable {D₀ : UnitScalars S₀ θ k} {q : L.oldGroup k →* Matrix ι ι F}
local notation "σ₀" => BUFM.PositiveBG.AtCoefficient.incl (L.w k)
omit [IsDomain O] [IsDiscreteValuationRing O] [IsLocalRing O] [Fintype Ω₀]
    [IsTopologicalRing F] [TopologicalSpace F]

def JacquetComparison.of_periods (n : L.oldGroup k →* Matrix ι ι F)
    (ht : ∀ x, q x = D₀.shifted F x • n x)
    (hp : Periods.Matched n σ₀ (D₀.inertial (D₀.diamonds b') w) (D₀.cyclotomic F)) :
    JacquetComparison D₀ w q where
  act := D₀.diamonds b'
  basis := (D₀.on_coordinates b').2
  natural := n
  twisted := ht
  periods := hp

theorem JacquetComparison.of_periods_lift
    (n : L.oldGroup k →* Matrix ι ι F) (ht : ∀ x, q x = D₀.shifted F x • n x)
    (τ : Fin (Fintype.card ι) → inertia (L.w k) → F)
    (he : ∀ j t, τ j t = w (MonoidAlgebra.of O (Factors X.WeightIndex Ω₀ p b')
      (D₀.localDiamond b' j t,1)))
    (hp : Periods.Matched n σ₀ τ (D₀.cyclotomic F)) :
    Nonempty (JacquetComparison D₀ w q) := by
  have e : τ = D₀.inertial (D₀.diamonds b') w := funext (fun j ↦ funext (he j))
  subst τ
  exact ⟨.of_periods n ht hp⟩

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.JacquetRow
section


/-! # Local reciprocity and actual diamond operators at a contributing constituent -/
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
    {M I Y : Type u} [AddCommGroup M] [Module O M] [Fintype I]
    {b : Basis I O M} {c : Module.End O M}

open Isobaric
variable {T : Type u} {L : Catalogue S T}
    {ε ξ : GK K →* Fˣ} {b' b₀ : ℕ}

variable [TopologicalSpace F] [IsTopologicalRing F] {V₀ : Set (Place K)}
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 3100000

open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.IntegralModel Patch.Coefficients
open Patch.IntegralHecke Patch.RawRing
variable {X : FullSpace L p b₀ ι O} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {θ : X.WeightIndex → Oˣ} {η : Ω₀ →* Oˣ}
    {w : Full X.WeightIndex Ω₀ O p b' →+* F}


open BUFM.PositiveBG.AtCoefficient BUFM.Diagonal
variable {k : X.t}

structure JacquetRow (B : Primes.Ground L p ρ) (χ : Z →* Oˣ) (S₀ : X.Directions)
    (θ : X.WeightIndex → Oˣ) (D₁ : ∀ k, UnitScalars S₀ θ k)
    (η : Ω₀ →* Oˣ) (V₀ : Set (Place K))
    (w : Full X.WeightIndex Ω₀ O p b' →+* F) (r : cmGroup ρ →* Matrix ι ι F) : Prop where
  realization : Nonempty (RealizedPacket L χ V₀ r)
  scalar : ∀ x, w (algebraMap O (Full X.WeightIndex Ω₀ O p b') x) = algebraMap O F x
  pAdic : ∀ k : X.t, Nonempty (JacquetComparison (D₁ k) w (r.comp (cmOld B k)))
  away : ∀ k : X.s, ∀ c : Choice, Assigned (match c with
    | .distinct => η | _ => 1) w → Patch.OldAt r (cmOld B k (X.away k).τ)
      (w.comp (constants _ _ _ p b') ∘ Patch.System.oldRoots (X.V k) c)



variable {D₁ : ∀ k, UnitScalars S₀ θ k}

omit [Fintype Ω₀] [IsTopologicalRing F] [IsDomain O] [IsDiscreteValuationRing O] [IsLocalRing O] in
theorem JacquetRow.row (h : JacquetRow B₀ χ S₀ θ D₁ η V₀ w r) :
    PacketRow B₀ χ S₀ θ η V₀ w r := by
  refine ⟨h.realization,?_,h.away⟩
  intro k
  exact (h.pAdic k).some.matching h.scalar

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.TheInertialDiagonalWithTheInverseCyclotomicWeight
section



/-! # The ordered characters on the entire inertia group in a common triangular basis -/

noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Reduction Ordinary Pattern Catalogue Patch.Coefficients PositiveBG.AtCoefficient
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000
variable {K : Type u} [Field K] {ι : Type u} [Fintype ι] [DecidableEq ι]
    {T : Type u} {S : Set (Place K)} {L : Catalogue S T}
    {p b' b₀ : ℕ} [Fact p.Prime]
    {D : Curves.Valuation.{u} p} {F : Type u} [Field F] [CharZero F] [Algebra D.D F]
    {X : L.FullSpace p b₀ ι D.D} {Ω : Type u} [CommGroup Ω] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {θ : X.WeightIndex → D.Dˣ}
    {w : Full X.WeightIndex Ω D.D p b' →+* F} {k : X.t}
    {B : UnitScalars S₀ θ k} {r : L.oldGroup k →* Matrix ι ι F}
local notation "ι₀" => BUFM.PositiveBG.AtCoefficient.incl (L.w k)
/-- At zero-based index j the exponent on the cyclotomic character is -j.
The equality holds on the full inertia group, in the same basis for all g. -/
theorem JacquetComparison.ordered_inertia (c : JacquetComparison B w r)
    (κ : ℤ_[p] →+* D.D) (hw : B.ε = inverseWeight κ (L.w k))
    (o : ι ≃ Fin (Fintype.card ι)) :
    ∃ P : GL ι F,
      (∀ g, On (upper fun j ↦ (o j).val) (P.inv * r g * P.val)) ∧
      ∀ t i, (P.inv * r (ι₀ t) * P.val) i i =
        B.inertial c.act w (o i) t *
          (algebraMap D.D F (κ (epsilon K p t.val).val))⁻¹ ^ (o i).val *
          B.shifted F (ι₀ t) := by
  obtain ⟨P,hs,he⟩ := c.periods.ordered o (B.shifted F)
  refine ⟨P, fun g ↦ by rw [c.twisted]; exact hs g,?_⟩
  intro t i
  rw [c.twisted,he]
  have e : B.cyclotomic F t = (algebraMap D.D F (κ (epsilon K p t.val).val))⁻¹ := by
    rw [UnitScalars.cyclotomic,hw,inverseWeight]
    let u := Units.map ((algebraMap D.D F).comp κ).toMonoidHom (epsilon K p t.val)
    change (↑u⁻¹ : F) = (u.val)⁻¹
    exact Units.val_inv_eq_inv_val _
  rw [e,mul_comm]

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.LabelledEigen
section



/-! # The action of a single diagonal factor from the free coordinates -/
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
    {M I Y : Type u} [AddCommGroup M] [Module O M] [Fintype I]
    {b : Basis I O M} {c : Module.End O M}

open Isobaric
variable {T : Type u} {L : Catalogue S T}
    {ε ξ : GK K →* Fˣ} {b' b₀ : ℕ}

variable [TopologicalSpace F] [IsTopologicalRing F] {V₀ : Set (Place K)}
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 3100000

open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.IntegralModel Patch.Coefficients
open Patch.IntegralHecke Patch.RawRing
variable {X : FullSpace L p b₀ ι O} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {θ : X.WeightIndex → Oˣ} {η : Ω₀ →* Oˣ}
    {w : Full X.WeightIndex Ω₀ O p b' →+* F}


open BUFM.PositiveBG.AtCoefficient BUFM.Diagonal
variable {k : X.t}


namespace UnitScalars
variable (D₀ : UnitScalars S₀ θ k)
omit [IsLocalRing O] [IsDomain O] [IsDiscreteValuationRing O]

open scoped Classical
variable (D₁ : ∀ k, UnitScalars S₀ θ k)

variable {W : Type u} [AddCommGroup W] [Module F W]
    (r : inertia (L.w k) →* Module.End F W) (v : W)
    (z : GroupOf X.WeightIndex (p^b') →* F)

omit [Algebra O F] [TopologicalSpace F] [IsTopologicalRing F] in
theorem labelled [CharZero K] (hc : Compared X k)
    (j : Fin (Fintype.card ι))
    (hf : ∀ x y, D₀.freeUnit y^(p^b') = D₀.freeUnit x → r x v = v)
    (hu : ∀ l, r (D₀.u l) v = z (BUFM.Diagonal.generator (p^b') ⟨k,j,l⟩) • v) :
    ∀ x, r x v = z (D₀.localDiamond b' j x) • v := by
  refine BUFM.Diagonal.extend_eigen r v (z.comp (D₀.localDiamond b' j))
    (D₀.localDiamond b' j) (slice X b' (k,j)) ?_ ?_ ?_
  · intro x
    rw [slice_local,if_pos rfl]
  · intro x hx
    obtain ⟨y,hy⟩ := (D₀.kernel hc _ _ x).mp hx
    rw [hf x y hy,MonoidHom.comp_apply,hx,map_one,one_smul]
  rintro ⟨i,a,l⟩
  rw [slice_generator]
  by_cases he : (i,a) = (k,j)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    rw [if_pos rfl]
    exact ⟨D₀.u l,D₀.local_basis _ _ _,by rw [MonoidHom.comp_apply,local_basis,hu]⟩
  rw [if_neg he]
  exact ⟨1,map_one _,by simp⟩
end UnitScalars


end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.AxisBasis
section



/-! # Free generators at a local ordinary eigenvector -/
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
    {M I Y : Type u} [AddCommGroup M] [Module O M] [Fintype I]
    {b : Basis I O M} {c : Module.End O M}

open Isobaric
variable {T : Type u} {L : Catalogue S T}
    {ε ξ : GK K →* Fˣ} {b' b₀ : ℕ}

variable [TopologicalSpace F] [IsTopologicalRing F] {V₀ : Set (Place K)}
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 3100000

open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.IntegralModel Patch.Coefficients
open Patch.IntegralHecke Patch.RawRing
variable {X : FullSpace L p b₀ ι O} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {θ : X.WeightIndex → Oˣ} {η : Ω₀ →* Oˣ}
    {w : Full X.WeightIndex Ω₀ O p b' →+* F}


open BUFM.PositiveBG.AtCoefficient BUFM.Diagonal
variable {k : X.t}


open Control.Adeles Periods Jacquet
variable {D₀ : UnitScalars S₀ θ k} {q : L.oldGroup k →* Matrix ι ι F}
    {z : Factors X.WeightIndex Ω₀ p b' →* F}
    {u : X.t × Fin (Fintype.card ι) → F}
omit [IsDomain O] [IsDiscreteValuationRing O] [IsLocalRing O] [Fintype Ω₀]
    [IsTopologicalRing F] [TopologicalSpace F]

open Control.Rectangle
variable (D : SmoothPrincipal F (Fintype.card ι) (Primes.norm (L.primes k).val))
    (δ : inertia (L.w k) →* D.Fˣ) (v : D.W)

structure AxisBasis (D₀ : UnitScalars S₀ θ k) (z : Factors X.WeightIndex Ω₀ p b' →* F)
    (D : SmoothPrincipal F (Fintype.card ι) (Primes.norm (L.primes k).val))
    (δ : inertia (L.w k) →* D.Fˣ) (v : D.W) : Prop where
  units : ∀ t, D.ord.order (δ t) = 0
  onto : ∀ x, D.ord.order x = 0 → ∃ t, δ t = x
  fixed : ∀ i x y, D₀.freeUnit y ^ (p^b') = D₀.freeUnit x →
    D.r (axis D.e i (δ x)) v = v
  basis : ∀ i l, D.r (axis D.e i (δ (D₀.u l))) v =
    z (BUFM.Diagonal.generator (p^b') ⟨k,i,l⟩,1) • v

omit [Algebra O F] in
theorem AxisBasis.values [CharZero K] (h : AxisBasis D₀ z D δ v)
    (hc : UnitScalars.Compared X k) :
    D.UnitValues δ v (fun j t ↦ z (D₀.localDiamond b' j t,1)) := by
  refine ⟨h.units,h.onto,fun i ↦ ?_⟩
  exact D₀.labelled (D.r.comp ((axis D.e i).comp δ)) v
    (z.comp (MonoidHom.inl _ _)) hc i (h.fixed i) (h.basis i)


end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.SplitOrdinary
section



/-! # The ordinary comparison from the measured fundamental eigenvalues -/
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
    {M I Y : Type u} [AddCommGroup M] [Module O M] [Fintype I]
    {b : Basis I O M} {c : Module.End O M}

open Isobaric
variable {T : Type u} {L : Catalogue S T}
    {ε ξ : GK K →* Fˣ} {b' b₀ : ℕ}

variable [TopologicalSpace F] [IsTopologicalRing F] {V₀ : Set (Place K)}
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 3100000

open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.IntegralModel Patch.Coefficients
open Patch.IntegralHecke Patch.RawRing
variable {X : FullSpace L p b₀ ι O} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {θ : X.WeightIndex → Oˣ} {η : Ω₀ →* Oˣ}
    {w : Full X.WeightIndex Ω₀ O p b' →+* F}


open BUFM.PositiveBG.AtCoefficient BUFM.Diagonal
variable {k : X.t}


open Control.Adeles Periods Jacquet
local notation "σ₀" => BUFM.PositiveBG.AtCoefficient.incl (L.w k)
variable {D₀ : UnitScalars S₀ θ k} {q : L.oldGroup k →* Matrix ι ι F}
    {z : Factors X.WeightIndex Ω₀ p b' →* F}
    {u : X.t × Fin (Fintype.card ι) → F}
omit [IsDomain O] [IsDiscreteValuationRing O] [IsLocalRing O] [Fintype Ω₀]
    [IsTopologicalRing F] [TopologicalSpace F]

/-- A finite-level local factor on the ordinary eigensystem. The
compatibility statement applies to a nonzero torus eigenvector in
the normalized Jacquet module. -/
structure SplitOrdinary (D₀ : UnitScalars S₀ θ k)
    (z : Factors X.WeightIndex Ω₀ p b' →* F)
    (q : L.oldGroup k →* Matrix ι ι F) (u : X.t × Fin (Fintype.card ι) → F) where
  natural : L.oldGroup k →* Matrix ι ι F
  twisted : ∀ x, q x = D₀.shifted F x • natural x
  ν : Slope F (Primes.norm (L.primes k).val)
  integral : ν.AboveRing O
  sq : F
  scale : sq^2 = (Primes.norm (L.primes k).val : F)
  D : SmoothPrincipal F (Fintype.card ι) (Primes.norm (L.primes k).val)
  v : D.W
  ne : v ≠ 0
  U : ℕ → F
  matches_eigenvalues : ∀ i : Fin (Fintype.card ι), U (i.val+1) = u (k,i)
  positive : D.AtPositive v U
  δ : inertia (L.w k) →* D.Fˣ
  basis : AxisBasis D₀ z D δ v
  B : SmoothPrincipal.Support (inertia (L.w k)) F (Fintype.card ι)
  support : D.OnJacquet δ sq B
  periods : SmoothPrincipal.HasPeriods B natural σ₀ (D₀.cyclotomic F) ν

theorem SplitOrdinary.comparison [CharZero F] [CharZero K]
    (hc : UnitScalars.Compared X k) (c : SplitOrdinary D₀ z q u)
    (hu : ∀ i, IntegralUnit O (u i)) :
    Nonempty (JacquetComparison D₀ (Patch.Coefficients.extend (algebraMap O F) z) q) := by
  have hv (i) (hi : 0 < i) (hn : i ≤ Fintype.card ι) : IntegralUnit O (c.U i) := by
    cases i with
    | zero => exact False.elim ((Nat.lt_irrefl _) hi)
    | succ i =>
      rw [c.matches_eigenvalues ⟨i,hn⟩]
      exact hu _
  have hw : c.sq ≠ 0 := fun h ↦ c.ν.residue (by rw [← c.scale,h,pow_two,zero_mul])
  obtain ⟨A⟩ := c.D.space.match_of_torus c.positive.system c.ne hv c.integral c.scale
    (fun _ ht ↦ (c.basis.values c.D c.δ c.v hc).parameter c.support c.periods hw ht)
  exact JacquetComparison.of_periods_lift c.natural c.twisted _
    (fun j t ↦ (extend_of (algebraMap O F) z _).symm) A

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.OrdinaryCompatibility
section




/-! # Local-global comparison for an irreducible smooth factor at p -/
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
    {M I Y : Type u} [AddCommGroup M] [Module O M] [Fintype I]
    {b : Basis I O M} {c : Module.End O M}

open Isobaric
variable {T : Type u} {L : Catalogue S T}
    {ε ξ : GK K →* Fˣ} {b' b₀ : ℕ}

variable [TopologicalSpace F] [IsTopologicalRing F] {V₀ : Set (Place K)}
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 3100000

open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.IntegralModel Patch.Coefficients
open Patch.IntegralHecke Patch.RawRing
variable {X : FullSpace L p b₀ ι O} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {θ : X.WeightIndex → Oˣ} {η : Ω₀ →* Oˣ}
    {w : Full X.WeightIndex Ω₀ O p b' →+* F}


open BUFM.PositiveBG.AtCoefficient BUFM.Diagonal
variable {k : X.t}

variable {D₀ : UnitScalars S₀ θ k} {q : L.oldGroup k →* Matrix ι ι F}
local notation "σ₀" => BUFM.PositiveBG.AtCoefficient.incl (L.w k)
omit [IsDomain O] [IsDiscreteValuationRing O] [IsLocalRing O] [Fintype Ω₀]
    [IsTopologicalRing F] [TopologicalSpace F]

open Control.Adeles Periods Jacquet
variable {z : Factors X.WeightIndex Ω₀ p b' →* F}
    {u : X.t × Fin (Fintype.card ι) → F}
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 270000

/-- The support comparison is only imposed for an embedding of this
representation into a normalized principal series. -/
structure OrdinaryCompatibility (D₀ : UnitScalars S₀ θ k)
    (z : Factors X.WeightIndex Ω₀ p b' →* F)
    (q : L.oldGroup k →* Matrix ι ι F) (u : X.t × Fin (Fintype.card ι) → F) where
  natural : L.oldGroup k →* Matrix ι ι F
  twisted : ∀ x, q x = D₀.shifted F x • natural x
  ν : Slope F (Primes.norm (L.primes k).val)
  integral : ν.AboveRing O
  sq : F
  scale : sq^2 = (Primes.norm (L.primes k).val : F)
  ne : sq ≠ 0
  I : Type u
  [finite : Fintype I]
  [ord : LinearOrder I]
  P : Panel.Place.{u}
  [top : TopologicalSpace (Matrix I I P.F)ˣ]
  [group : IsTopologicalGroup (Matrix I I P.F)ˣ]
  [units : TopologicalSpace P.Fˣ]
  d : P.Valuation
  D : Panel.Frame P I (Fintype.card ι)
  size : Fintype.card P.K = Primes.norm (L.primes k).val
  compact : IsCompact (D.N : Set (Matrix I I P.F)ˣ)
  W : Type u
  [add : AddCommGroup W]
  [mod : Module F W]
  r : (Matrix I I P.F)ˣ →* Module.End F W
  irr : Panel.Frame.IrreducibleSmooth (P := P) r
  v : W
  nonzero : v ≠ 0
  U : ℕ → F
  matches_eigenvalues : ∀ i : Fin (Fintype.card ι), U (i.val+1) = u (k,i)
  positive : (D.ordinary d size compact irr).AtPositive v U
  δ : inertia (L.w k) →* P.Fˣ
  basis : AxisBasis D₀ z (D.ordinary d size compact irr) δ v
  criterion : D.PrincipalCriterion d ne
  geometric : D.GeometricalLemma d ne
  comparison : ∀ ψ, D.PrincipalEmbedding d ne r ψ →
    SmoothPrincipal.FromWeil (D.supportOf sq δ ψ) natural σ₀ (D₀.cyclotomic F) ν

attribute [instance] OrdinaryCompatibility.finite OrdinaryCompatibility.ord
  OrdinaryCompatibility.add OrdinaryCompatibility.mod

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.OrdinaryPart
section



/-! # Local data on a summand before selecting ordinary eigenvalues -/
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
    {M I Y : Type u} [AddCommGroup M] [Module O M] [Fintype I]
    {b : Basis I O M} {c : Module.End O M}

open Isobaric
variable {T : Type u} {L : Catalogue S T}
    {ε ξ : GK K →* Fˣ} {b' b₀ : ℕ}

variable [TopologicalSpace F] [IsTopologicalRing F] {V₀ : Set (Place K)}
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 3100000

open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.IntegralModel Patch.Coefficients
open Patch.IntegralHecke Patch.RawRing
variable {X : FullSpace L p b₀ ι O} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {θ : X.WeightIndex → Oˣ} {η : Ω₀ →* Oˣ}
    {w : Full X.WeightIndex Ω₀ O p b' →+* F}


open BUFM.PositiveBG.AtCoefficient BUFM.Diagonal
variable {k : X.t}

variable {D₀ : UnitScalars S₀ θ k} {q : L.oldGroup k →* Matrix ι ι F}
local notation "σ₀" => BUFM.PositiveBG.AtCoefficient.incl (L.w k)
omit [IsDomain O] [IsDiscreteValuationRing O] [IsLocalRing O] [Fintype Ω₀]
    [IsTopologicalRing F] [TopologicalSpace F]

open Control.Adeles Periods Jacquet
variable {z : Factors X.WeightIndex Ω₀ p b' →* F}
    {u : X.t × Fin (Fintype.card ι) → F}
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 270000

open Control.Rectangle
variable {A : Type u} {P₀ : Adeles.Level A Y}
    {U₀ : X.t × Fin (Fintype.card ι) → Translates A}
    [MulAction (Factors X.WeightIndex Ω₀ p b') Y] {y : Y → F}

/-- All the hypotheses here refer to the space, the right translations
and the comparison at p. No ordinary vector enters in these data. -/
structure OrdinaryPart (D₀ : UnitScalars S₀ θ k) (q : L.oldGroup k →* Matrix ι ι F)
    (P₀ : Adeles.Level A Y) (U₀ : X.t × Fin (Fintype.card ι) → Translates A)
    (Ω₀ : Type u) [CommGroup Ω₀] (b' : ℕ) [MulAction (Factors X.WeightIndex Ω₀ p b') Y] where
  natural : L.oldGroup k →* Matrix ι ι F
  twisted : ∀ x, q x = D₀.shifted F x • natural x
  ν : Slope F (Primes.norm (L.primes k).val)
  integral : ν.AboveRing O
  sq : F
  scale : sq^2 = (Primes.norm (L.primes k).val : F)
  ne : sq ≠ 0
  I : Type u
  [finite : Fintype I]
  [ord : LinearOrder I]
  P : Panel.Place.{u}
  [top : TopologicalSpace (Matrix I I P.F)ˣ]
  [group : IsTopologicalGroup (Matrix I I P.F)ˣ]
  [units : TopologicalSpace P.Fˣ]
  d : P.Valuation
  D : Panel.Frame P I (Fintype.card ι)
  size : Fintype.card P.K = Primes.norm (L.primes k).val
  compact : IsCompact (D.N : Set (Matrix I I P.F)ˣ)
  W : Type u
  [add : AddCommGroup W]
  [mod : Module F W]
  r : (Matrix I I P.F)ˣ →* Module.End F W
  irr : Panel.Frame.IrreducibleSmooth (P := P) r
  δ : inertia (L.w k) →* P.Fˣ
  criterion : D.PrincipalCriterion d ne
  geometric : D.GeometricalLemma d ne
  comparison : ∀ ψ, D.PrincipalEmbedding d ne r ψ →
    SmoothPrincipal.FromWeil (D.supportOf sq δ ψ) natural σ₀ (D₀.cyclotomic F) ν
  τ : (Matrix I I P.F)ˣ → A → A
  localFactor : SummandFactor τ r
  unipotent : ∀ g : D.N, ∀ a, P₀.π (τ g.val a) = P₀.π a
  columns : ∀ i : Fin (Fintype.card ι), ColumnList P₀ τ D.N (D.t (i.val+1)) (U₀ (k,i))
  units_value : ∀ t, d.toDiscrete.order (δ t) = 0
  units_onto : ∀ x, d.toDiscrete.order x = 0 → ∃ t, δ t = x
  units_action : ∀ i t a, P₀.π (τ (axis D.e i (δ t)) a) =
    (D₀.localDiamond b' i t,(1 : Ω₀)) • P₀.π a

attribute [instance] OrdinaryPart.finite OrdinaryPart.ord OrdinaryPart.add OrdinaryPart.mod

def OrdinaryPart.Contains (C : OrdinaryPart D₀ q P₀ U₀ Ω₀ b') (y : Y → F) : Prop :=
  ∃ w, C.localFactor.model.Over P₀ w y

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.OrdinaryEmbedding
section


/-! # Determining the ordered support without assuming Jacquet compatibility -/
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
    {M I Y : Type u} [AddCommGroup M] [Module O M] [Fintype I]
    {b : Basis I O M} {c : Module.End O M}

open Isobaric
variable {T : Type u} {L : Catalogue S T}
    {ε ξ : GK K →* Fˣ} {b' b₀ : ℕ}

variable [TopologicalSpace F] [IsTopologicalRing F] {V₀ : Set (Place K)}
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 3100000

open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.IntegralModel Patch.Coefficients
open Patch.IntegralHecke Patch.RawRing
variable {X : FullSpace L p b₀ ι O} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {θ : X.WeightIndex → Oˣ} {η : Ω₀ →* Oˣ}
    {w : Full X.WeightIndex Ω₀ O p b' →+* F}


open BUFM.PositiveBG.AtCoefficient BUFM.Diagonal
variable {k : X.t}

variable {D₀ : UnitScalars S₀ θ k} {q : L.oldGroup k →* Matrix ι ι F}

omit [IsDomain O] [IsDiscreteValuationRing O] [IsLocalRing O] [Fintype Ω₀]
    [IsTopologicalRing F] [TopologicalSpace F]

open Control.Adeles Periods Jacquet
variable {z : Factors X.WeightIndex Ω₀ p b' →* F}
    {u : X.t × Fin (Fintype.card ι) → F}
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 270000

theorem OrdinaryCompatibility.split [CharZero F] (c : OrdinaryCompatibility D₀ z q u)
    (hu : ∀ i, IntegralUnit O (u i)) : Nonempty (SplitOrdinary D₀ z q u) := by
  letI := c.top
  letI := c.group
  letI := c.units
  let A := c.D.ordinary c.d c.size c.compact c.irr
  have hn (i : ℕ) (hi : i ≤ Fintype.card ι) : c.U i ≠ 0 := by
    cases i with
    | zero => rw [c.positive.empty]; exact one_ne_zero
    | succ i => rw [c.matches_eigenvalues ⟨i,hi⟩];exact (hu _).1
  have ht := A.space.torus c.positive.system c.nonzero hn c.scale c.ne
  have hi : Nontrivial (c.D.quotient c.r) := ⟨_,_,ht.1⟩
  obtain ⟨ψ,⟨E⟩⟩ := c.criterion c.W c.r c.irr hi
  exact ⟨{ natural := c.natural
           twisted := c.twisted
           ν := c.ν
           integral := c.integral
           sq := c.sq
           scale := c.scale
           D := A
           v := c.v
           ne := c.nonzero
           U := c.U
           matches_eigenvalues := c.matches_eigenvalues
           positive := c.positive
           δ := c.δ
           basis := c.basis
           B := c.D.supportOf c.sq c.δ ψ
           support := c.D.onJacquet c.d c.ne c.size c.compact c.irr c.δ c.geometric E
           periods := (c.comparison ψ E).orders (fun i ↦
             mul_ne_zero (pow_ne_zero _ c.ne)
               (((Group.isUnit c.P.uniformizer).map (ψ (c.D.e.symm i))).ne_zero)) }⟩

end BUFM.Primes.Marking.Ambient.Projection

end
end


-- Positive.ColumnRow
section




/-! # Unprojected local data for a classical automorphic contribution -/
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
    {M I Y : Type u} [AddCommGroup M] [Module O M] [Fintype I]
    {b : Basis I O M} {c : Module.End O M}

open Isobaric
variable {T : Type u} {L : Catalogue S T}
    {ε ξ : GK K →* Fˣ} {b' b₀ : ℕ}

variable [TopologicalSpace F] [IsTopologicalRing F] {V₀ : Set (Place K)}
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 3100000

open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.IntegralModel Patch.Coefficients
open Patch.IntegralHecke Patch.RawRing
variable {X : FullSpace L p b₀ ι O} {B₀ : Primes.Ground L p ρ}
    {Ω₀ : Type u} [CommGroup Ω₀] [Fintype Ω₀] [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {θ : X.WeightIndex → Oˣ} {η : Ω₀ →* Oˣ}
    {w : Full X.WeightIndex Ω₀ O p b' →+* F}


open BUFM.PositiveBG.AtCoefficient BUFM.Diagonal
variable {k : X.t}


open Control.Adeles Periods Jacquet

variable {D₀ : UnitScalars S₀ θ k} {q : L.oldGroup k →* Matrix ι ι F}
    {z : Factors X.WeightIndex Ω₀ p b' →* F}
    {u : X.t × Fin (Fintype.card ι) → F}
omit [IsDomain O] [IsDiscreteValuationRing O] [IsLocalRing O] [Fintype Ω₀]
    [IsTopologicalRing F]

def hasOldCharacter (η : Ω₀ →* Oˣ) (c : Choice) (z : Factors X.WeightIndex Ω₀ p b' →* F) :=
  ∀ d, z (1,d) = algebraMap O F (((match c with
    | .distinct => η | _ => 1) : Ω₀ →* Oˣ) d).val

structure ColumnRow (B : Primes.Ground L p ρ) (χ : Z →* Oˣ) (S₀ : X.Directions)
    (θ : X.WeightIndex → Oˣ) (D₁ : ∀ k, UnitScalars S₀ θ k)
    (η : Ω₀ →* Oˣ) (V₀ : Set (Place K))
    (z : Factors X.WeightIndex Ω₀ p b' →* F) (r : cmGroup ρ →* Matrix ι ι F)
    (u : X.t × Fin (Fintype.card ι) → F) : Prop where
  realization : Nonempty (RealizedPacket L χ V₀ r)
  pAdic : ∀ k : X.t, Nonempty (OrdinaryCompatibility (D₁ k) z (r.comp (cmOld B k)) u)
  away : OldSpectrum X η r (fun k ↦ cmOld B k (X.away k).τ)
    (z.comp (MonoidHom.inr _ Ω₀))

variable {D₁ : ∀ k, UnitScalars S₀ θ k}

theorem ColumnRow.jacquet [CharZero F] [CharZero K]
    (hc : ∀ k, UnitScalars.Compared X k) (h : ColumnRow B₀ χ S₀ θ D₁ η V₀ z r u)
    (hu : ∀ i, IntegralUnit O (u i)) :
    JacquetRow B₀ χ S₀ θ D₁ η V₀ (Patch.Coefficients.extend (algebraMap O F) z) r := by
  refine ⟨h.realization,extend_inc _ _,fun k ↦ ((h.pAdic k).some.split hu).some.comparison (hc k) hu,?_⟩
  intro k c he
  have hh : hasOldCharacter η c z := by
    intro d
    have hd := he d
    rw [extend_of,extend_inc] at hd
    exact hd
  have hm : (Patch.Coefficients.extend (algebraMap O F) z).comp
      (constants _ _ _ p b') = algebraMap O F := by
    ext x
    exact extend_inc _ _ _
  rw [hm]
  obtain ⟨δ,hδ,ha⟩ := h.away.at_place k
  have heq : (fun i ↦ z (1,δ i)) = algebraMap O F ∘ Patch.System.oldRoots (X.V k) c := by
    funext i
    rw [hh (δ i)]
    cases c <;> simp [Patch.System.oldRoots,hδ]
  rw [← heq]
  exact ha.old

end BUFM.Primes.Marking.Ambient.Projection

end
end
