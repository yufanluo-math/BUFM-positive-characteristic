import CoreBatch10577
import CoreBatch10534
import CoreBatch10527
import CoreBatch10249


-- AnyUnitShallow
section



/-! # Finite freeness at two independent families of local depths -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 720000
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Polar Control Spherical Matrix
universe u
variable {K : Type u} [Field K] [NumberField K] {ι : Type u}
    [Fintype ι] [LinearOrder ι] {T : Type u} {S : Set (Place K)}
    {L : Catalogue S T} {O : Type u} [CommRing O] {p : ℕ} [Fact p.Prime]
    {b₀ : ℕ} {X : Catalogue.FullSpace L p b₀ ι O} [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {θ : X.WeightIndex → Oˣ}
open BUFM.Diagonal Adeles BUFM.PositiveBG BUFM.PositiveBG.OrdinaryGroup
namespace UnitScalars.DeepAxes
variable {D₁ : ∀ k, UnitScalars S₀ θ k} {a b : ℕ} {r : LocalUnits X}
    {t s : X.t → ℕ}

open BUFM.Control.FixedDepth Adeles.CompactPoints
variable {A I Ω Y Z : Type u} [CommGroup Ω] [MulAction (primary X).GroupAt A]
    {D : CompactPoints A} {c : D.Part (primary X).GroupAt} {V : Subgroup D.H}
    {ψ : V →* Ω} {R : Representatives A I}
    [MulAction (GroupOf X.WeightIndex (p^a) × Ω) Y]
    {Sy : Site R O (GroupOf X.WeightIndex (p^a) × Ω) Y}
    {J : Ray D c Sy} {h : DeepAxes D₁ a r t} {ht : ∀ v, 0 < t v}
open Common InverseBases.GroupRing
open BUFM.PositiveBG.PlaceRing BUFM.PositiveBG.PlaceRing.UnitLevel
variable {m : X.t → ℕ}
    (hc : ∀ v, Compared X v) (hp : ∀ v : X.t, Primes.below (L.primes v).val = p)
    (ha : ∀ v, m v ≤ a)


variable {b' : X.t → ℕ} {hs : ∀ v, 0 < s v}
open BUFM.Control.FixedDepth.AnyAux


open IsLocalRing
attribute [local instance] finite_unitDelta
variable [Finite Ω] [IsLocalRing O] [IsNoetherianRing O] [Finite (ResidueField O)]
    [IsAdicComplete (maximalIdeal O) O] [CharP (ResidueField O) p]

theorem CartanAt.unit_shallow (d : CartanAt ψ h ht J)
    (B : Cut Sy (toLocal D₁ r Ω hc hp ha)) (L₀ : GoodLabels I O)
    (hb : ∀ v, 0 < b' v) (hmb : ∀ v, m v ≤ b' v) (hbt : ∀ v, b' v ≤ t v)
    (hsb : ∀ v, s v ≤ b' v) (away : AwayAt c (lower X hs) R (kernelGroup ψ))
    (reps : Lists (allFactors (primary X).N) (primary X).s R.positive)
    (hΩ : IsPGroup p Ω) :
    D.At (projection D (ordinaryGroupAt c ψ hb hmb)) (ordinaryGroupAt c ψ hb hmb) ∧
    AtShallow L₀ B.site (projection D (ordinaryGroupAt c ψ hb hmb)) := by
  obtain ⟨hl,hd⟩ := d.unit_orbit hc hp ha B hb hmb hbt hsb away
  letI : Fintype (primary X).V := inferInstanceAs (Fintype X.t)
  letI := hl.finite
  have act := d.unit_actions hc hp ha B hb hmb hbt hl
  obtain ⟨hm,hf⟩ := B.finite_free L₀
    (toLocal_primary (D₁:=D₁) (r:=r) hc hp ha hΩ)
  exact ⟨hl,atShallow_of_depths L₀ B.site _ reps hd act hm hf⟩

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.CartanAt.unit_shallow


end


-- AnyUnitSublevels
section



/-! # Pullback to a fixed system of deep orbits for every lower depth -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 54000000
set_option synthInstance.maxHeartbeats 2400000
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical Isobaric Dwork.Hecke
open PositiveBG PositiveBG.AtCoefficient Adeles Isobaric.Chamber
open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.Coefficients
open BUFM.Diagonal Jacquet CompactPoints Common Control.Cover PositiveBG.PlaceRing
open Iwahori.Alcove BUFM.PositiveBG.OrdinaryGroup
universe u
variable {K : Type u} [Field K] [NumberField K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [LinearOrder ι]
    {ρ : GK K →* Point d ν} {p : ℕ} [Fact p.Prime]
    {F : Type u} [Field F] {V₀ : Set (Place K)}
    {T : Type u} {L : Catalogue S T} {b₀ : ℕ}
    {D₀ : Curves.Valuation.{u} p}
    [Algebra D₀.D F] {z₀ : ℂ ≃+* F}
    {X : FullSpace L p b₀ ι D₀.D}
    [DecidableEq X.WeightIndex] {S₀ : X.Directions} {τ₀ : X.WeightIndex → D₀.Dˣ}
namespace UnitScalars.DeepAxes
variable {D₁ : ∀ k, UnitScalars S₀ τ₀ k} {j : ℕ} {r : LocalUnits X}
    {W : X.s → Panel.Place.{u}} {hj : OldDepth X j}
    {A : Type u}
    {Y₀ J : Type u}
    {T₀ : CompactPoints A} {U₀ : Subgroup T₀.H} {P₀ : Adeles.Level A Y₀}
    {R₀ : Representatives A (GoodIndex ρ V₀)}
    {W₁ : J → Panel.Place.{u}}
    [MulAction (primary X).GroupAt A] [MulAction (Panel.ProductGroup W ι) A]
    [MulAction (Panel.ProductGroup W₁ ι) A]
    {q : T₀.Part (Panel.ProductGroup W₁ ι)}
    {c₀ : T₀.Part (primary X).GroupAt} {o : T₀.Part (Panel.ProductGroup W ι)}
    {w₀ : (primary X).Shape} {v₀ : X.t}
    [CharZero F] {W' : T₀.SmoothPieces F}
open scoped Classical
open BUFM.Control.FixedDepth BUFM.Control.FixedDepth.AnyAux
variable {s₁ : X.t → ℕ} {hs₁ : ∀ v, 0 < s₁ v}


open BUFM.PositiveBG.PlaceRing.UnitLevel
variable {Ω : Type u} [CommGroup Ω] [Finite Ω] {V : Subgroup T₀.H}
    {ψ : V →* Ω} {N U : ℕ → Subgroup T₀.H}
    {t : ℕ → X.t → ℕ} {ht : ∀ i v, 0 < t i v} {h : ∀ i, DeepAxes D₁ i r (t i)}
    {L₀ : GoodLabels (GoodIndex ρ V₀) D₀.D}
    {χ : ∀ i, U i →* GroupOf X.WeightIndex (p^i) × Ω}


attribute [local instance] finite_unitDelta
/-- Fix one system of sites and all congruence cuts before varying the
triangular depth. In particular a single cut at depth i works for
every b between m and the depth of that site. -/
def Sublevels (c₀ : T₀.Part (primary X).GroupAt) (R₀ : Representatives A (GoodIndex ρ V₀))
    (s₁ : X.t → ℕ) (hc : ∀ v, Compared X v) (hover : ∀ v : X.t, Primes.below (L.primes v).val = p) (ψ : V →* Ω)
    (N : ℕ → Subgroup T₀.H)
    (r : LocalUnits X) {t : ℕ → X.t → ℕ} (ht : ∀ i v, 0 < t i v)
    (h : ∀ i, DeepAxes D₁ i r (t i)) (L₀ : GoodLabels (GoodIndex ρ V₀) D₀.D) : Prop :=
  ∃ (_ : ∀ i, MulAction (GroupOf X.WeightIndex (p^i) × Ω) (Orbit T₀ (N i)))
    (Q : ∀ i, Site R₀ D₀.D (GroupOf X.WeightIndex (p^i) × Ω) (Orbit T₀ (N i))),
    (∀ i, (Q i).P = projection T₀ (N i)) ∧
    (∃ E : ∀ i, Ray T₀ c₀ (Q i), ∀ i, CartanAt ψ (h i) (ht i) (E i)) ∧
    ∃ U : ∀ i (m : X.t → ℕ) (hi : ∀ v, m v ≤ i), Cut (Q i) (toLocal D₁ r Ω hc hover hi),
      ∀ i (m : X.t → ℕ) (hi : ∀ v, m v ≤ i) (b : X.t → ℕ)
        (hb : ∀ v, 0 < b v) (hmb : ∀ v, m v ≤ b v),
        (∀ v, s₁ v ≤ b v) → (∀ v, b v ≤ t i v) →
        T₀.At (projection T₀ (ordinaryGroupAt c₀ ψ hb hmb)) (ordinaryGroupAt c₀ ψ hb hmb) ∧
        AtShallow L₀ (U i m hi).site (projection T₀ (ordinaryGroupAt c₀ ψ hb hmb))

variable {e : MvPowerSeries X.WeightIndex D₀.D ≃+* BUFM.InverseBases.Coordinates.weights D₀.D X.WeightIndex p}
    {hc : ∀ v, Compared X v} {hover : ∀ v : X.t, Primes.below (L.primes v).val = p}

theorem OrbitLimit.sublevels
    (l : OrbitLimit (R₀:=R₀) (c₀:=c₀) e hc hover ψ N r ht h L₀)
    (away : AwayAt c₀ (lower X hs₁) R₀ (kernelGroup ψ))
    (reps : Lists (allFactors (primary X).N) (primary X).s R₀.positive)
    (hp : IsPGroup p Ω) :
    Sublevels c₀ R₀ s₁ hc hover ψ N r ht h L₀ := by
  obtain ⟨hl,act,hs⟩ := l
  letI : ∀ i, MulAction (GroupOf X.WeightIndex (p^i) × Ω) (Orbit T₀ (N i)) := act
  letI : ∀ i, Fintype (Orbit T₀ (N i)) := fun i ↦ @Fintype.ofFinite _ (hl i).finite
  letI : ∀ i, DecidableEq (Orbit T₀ (N i)) := fun _ ↦ Classical.typeDecidableEq _
  obtain ⟨Q,hQ,E,hE,_,_,U,_⟩ := hs
  refine ⟨act,Q,hQ,⟨E,hE⟩,U,?_⟩
  intro i m hi b hb hmb hsb hbt
  exact (hE i).unit_shallow hc hover hi (U i m hi) L₀ hb hmb hbt hsb away reps hp

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.OrbitLimit.sublevels

end


-- AnyUnitThree
section



/-! # All lower depths at each of the three ordinary towers -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 54000000
set_option synthInstance.maxHeartbeats 2400000
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical Isobaric Dwork.Hecke
open PositiveBG PositiveBG.AtCoefficient Adeles Isobaric.Chamber
open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.Coefficients
open BUFM.Diagonal Jacquet CompactPoints Common Control.Cover PositiveBG.PlaceRing
open Iwahori.Alcove BUFM.PositiveBG.OrdinaryGroup
universe u
variable {K : Type u} [Field K] [NumberField K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [LinearOrder ι]
    {ρ : GK K →* Point d ν} {p : ℕ} [Fact p.Prime]
    {F : Type u} [Field F] {V₀ : Set (Place K)}
    {T : Type u} {L : Catalogue S T} {b₀ : ℕ}
    {D₀ : Curves.Valuation.{u} p}
    [Algebra D₀.D F] {z₀ : ℂ ≃+* F}
    {X : FullSpace L p b₀ ι D₀.D}
    [DecidableEq X.WeightIndex] {S₀ : X.Directions} {τ₀ : X.WeightIndex → D₀.Dˣ}
namespace UnitScalars.DeepAxes
variable {D₁ : ∀ k, UnitScalars S₀ τ₀ k} {j : ℕ} {r : LocalUnits X}
    {W : X.s → Panel.Place.{u}} {hj : OldDepth X j}
    {A : Type u}
    {Y₀ J : Type u}
    {T₀ : CompactPoints A} {U₀ : Subgroup T₀.H} {P₀ : Adeles.Level A Y₀}
    {R₀ : Representatives A (GoodIndex ρ V₀)}
    {W₁ : J → Panel.Place.{u}}
    [MulAction (primary X).GroupAt A] [MulAction (Panel.ProductGroup W ι) A]
    [MulAction (Panel.ProductGroup W₁ ι) A]
    {q : T₀.Part (Panel.ProductGroup W₁ ι)}
    {c₀ : T₀.Part (primary X).GroupAt} {o : T₀.Part (Panel.ProductGroup W ι)}
    {w₀ : (primary X).Shape} {v₀ : X.t}
    [CharZero F] {W' : T₀.SmoothPieces F}
open scoped Classical
open BUFM.Control.FixedDepth BUFM.Control.FixedDepth.AnyAux
variable {s₁ : X.t → ℕ} {hs₁ : ∀ v, 0 < s₁ v}


open BUFM.PositiveBG.PlaceRing.UnitLevel
variable (B : ThreeParts q c₀ o (lower X hs₁) (Panel.hyperspecial W₁ ι)
      (Panel.iw W ι) U₀ R₀ P₀)
    (C : Panel.Characters hj.params W)
    {Δ : Type u} [CommGroup Δ] [Finite Δ] (δ : Panel.iw W₁ ι →* Δ)
    (D₁ : ∀ k, UnitScalars S₀ τ₀ k) (r : LocalUnits X)
    (L₀ : GoodLabels (GoodIndex ρ V₀) D₀.D)

def AllSublevels (e : MvPowerSeries X.WeightIndex D₀.D ≃+* BUFM.InverseBases.Coordinates.weights D₀.D X.WeightIndex p)
    (hc : ∀ v, Compared X v) (hover : ∀ v : X.t, Primes.below (L.primes v).val = p) : Prop :=
  ∃ (t : ℕ → X.t → ℕ) (ht : ∀ i v, 0 < t i v) (h : ∀ i, DeepAxes D₁ i r (t i)),
    (∀ i v, s₁ v ≤ t i v) ∧ (∀ i v, i ≤ t i v) ∧ (∀ i v, t i v ≤ t (i+1) v) ∧
    let N := fun i ↦ o.refineAt (c₀.refineAt U₀ (allFactors ((h i).level (ht i)).K))
      (kernelGroup (C.levels ι).oldMap)
    OrbitLimit (R₀:=R₀) (c₀:=c₀) e hc hover (awayWith B C δ) (fun i ↦ q.refineAt (N i) (kernelGroup δ)) r ht h L₀ ∧
    Sublevels c₀ R₀ s₁ hc hover (awayWith B C δ) (fun i ↦ q.refineAt (N i) (kernelGroup δ)) r ht h L₀ ∧
    OrbitLimit (R₀:=R₀) (c₀:=c₀) e hc hover (oldIwahori B C) (fun i ↦ q.refineAt (N i) (Panel.iw W₁ ι)) r ht h L₀ ∧
    Sublevels c₀ R₀ s₁ hc hover (oldIwahori B C) (fun i ↦ q.refineAt (N i) (Panel.iw W₁ ι)) r ht h L₀ ∧
    OrbitLimit (R₀:=R₀) (c₀:=c₀) e hc hover (oldOnly B C) N r ht h L₀ ∧
    Sublevels c₀ R₀ s₁ hc hover (oldOnly B C) N r ht h L₀

theorem AuxiliaryLimits.sublevels
    {e : MvPowerSeries X.WeightIndex D₀.D ≃+* BUFM.InverseBases.Coordinates.weights D₀.D X.WeightIndex p}
    {hc : ∀ v, Compared X v} {hover : ∀ v : X.t, Primes.below (L.primes v).val = p}
    (l : AuxiliaryLimits B C δ D₁ r L₀ e hc hover)
    (reps : Lists (allFactors (primary X).N) (primary X).s R₀.positive)
    (hp : IsPGroup p Δ) :
    AllSublevels B C δ D₁ r L₀ e hc hover := by
  obtain ⟨t,ht,h,hstart,hpow,hle,hY,hX,hL⟩ := l
  obtain ⟨aY,aX,aL⟩ := away_three B C δ
  have ho : IsPGroup p (oldGroup X j) := Cover.power_diagonal
  exact ⟨t,ht,h,hstart,hpow,hle,hY,hY.sublevels aY reps (Cover.power_product ho hp),
    hX,hX.sublevels aX reps ho,hL,hL.sublevels aL reps ho⟩

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.AuxiliaryLimits.sublevels

end


-- AnyAuxJointFlags
section



/-! # Compatible flag splittings on the same systems as the actual unit limits and sublevels -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 54000000
set_option synthInstance.maxHeartbeats 2400000
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical Isobaric Dwork.Hecke
open PositiveBG PositiveBG.AtCoefficient Adeles Isobaric.Chamber
open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.Coefficients
open BUFM.Diagonal Jacquet CompactPoints Common Control.Cover PositiveBG.PlaceRing
open Iwahori.Alcove BUFM.PositiveBG.OrdinaryGroup
universe u
variable {K : Type u} [Field K] [NumberField K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [LinearOrder ι]
    {ρ : GK K →* Point d ν} {p : ℕ} [Fact p.Prime]
    {F : Type u} [Field F] {V₀ : Set (Place K)}
    {T : Type u} {L : Catalogue S T} {b₀ : ℕ}
    {D₀ : Curves.Valuation.{u} p}
    [Algebra D₀.D F] {z₀ : ℂ ≃+* F}
    {X : FullSpace L p b₀ ι D₀.D}
    [DecidableEq X.WeightIndex] {S₀ : X.Directions} {τ₀ : X.WeightIndex → D₀.Dˣ}
namespace UnitScalars.DeepAxes
variable {D₁ : ∀ k, UnitScalars S₀ τ₀ k} {j : ℕ} {r : LocalUnits X}
    {W : X.s → Panel.Place.{u}} {hj : OldDepth X j}
    {A : Type u}
    {Y₀ J : Type u}
    {T₀ : CompactPoints A} {U₀ : Subgroup T₀.H} {P₀ : Adeles.Level A Y₀}
    {R₀ : Representatives A (GoodIndex ρ V₀)}
    {W₁ : J → Panel.Place.{u}}
    [MulAction (primary X).GroupAt A] [MulAction (Panel.ProductGroup W ι) A]
    [MulAction (Panel.ProductGroup W₁ ι) A]
    {q : T₀.Part (Panel.ProductGroup W₁ ι)}
    {c₀ : T₀.Part (primary X).GroupAt} {o : T₀.Part (Panel.ProductGroup W ι)}
    {w₀ : (primary X).Shape} {v₀ : X.t}
    [CharZero F] {W' : T₀.SmoothPieces F}
open scoped Classical
open BUFM.Control.FixedDepth BUFM.Control.FixedDepth.AnyAux
variable {s₁ : X.t → ℕ} {hs₁ : ∀ v, 0 < s₁ v}


open BUFM.PositiveBG.PlaceRing.UnitLevel
variable (B : ThreeParts q c₀ o (lower X hs₁) (Panel.hyperspecial W₁ ι)
      (Panel.iw W ι) U₀ R₀ P₀)
    (C : Panel.Characters hj.params W)
    {Δ : Type u} [CommGroup Δ] [Finite Δ] (δ : Panel.iw W₁ ι →* Δ)
    (D₁ : ∀ k, UnitScalars S₀ τ₀ k) (r : LocalUnits X)
    (L₀ : GoodLabels (GoodIndex ρ V₀) D₀.D)
variable [Fintype J] [DecidableEq X.s]

def FlaggedSublevels (e : MvPowerSeries X.WeightIndex D₀.D ≃+* BUFM.InverseBases.Coordinates.weights D₀.D X.WeightIndex p)
    (hc : ∀ v, Compared X v) (hover : ∀ v : X.t, Primes.below (L.primes v).val = p) : Prop :=
  ∃ (t : ℕ → X.t → ℕ) (ht : ∀ i v, 0 < t i v) (h : ∀ i, DeepAxes D₁ i r (t i)),
    (∀ i v, s₁ v ≤ t i v) ∧ (∀ i v, i ≤ t i v) ∧ (∀ i v, t i v ≤ t (i+1) v) ∧
    (∃ n, ∀ i, n ≤ i → SplitsAt B C D₁ r (h i) (ht i)) ∧
    let N := fun i ↦ o.refineAt (c₀.refineAt U₀ (allFactors ((h i).level (ht i)).K))
      (kernelGroup (C.levels ι).oldMap)
    OrbitLimit (R₀:=R₀) (c₀:=c₀) e hc hover (awayWith B C δ) (fun i ↦ q.refineAt (N i) (kernelGroup δ)) r ht h L₀ ∧
    Sublevels c₀ R₀ s₁ hc hover (awayWith B C δ) (fun i ↦ q.refineAt (N i) (kernelGroup δ)) r ht h L₀ ∧
    OrbitLimit (R₀:=R₀) (c₀:=c₀) e hc hover (oldIwahori B C) (fun i ↦ q.refineAt (N i) (Panel.iw W₁ ι)) r ht h L₀ ∧
    Sublevels c₀ R₀ s₁ hc hover (oldIwahori B C) (fun i ↦ q.refineAt (N i) (Panel.iw W₁ ι)) r ht h L₀ ∧
    OrbitLimit (R₀:=R₀) (c₀:=c₀) e hc hover (oldOnly B C) N r ht h L₀ ∧
    Sublevels c₀ R₀ s₁ hc hover (oldOnly B C) N r ht h L₀

variable {e : MvPowerSeries X.WeightIndex D₀.D ≃+* BUFM.InverseBases.Coordinates.weights D₀.D X.WeightIndex p}
    {hc : ∀ v, Compared X v} {hover : ∀ v : X.t, Primes.below (L.primes v).val = p}

theorem AllSublevels.splittings
    (hb : PrimaryBase X c₀ o v₀)
    (reps : Lists (allFactors (primary X).N) (primary X).s R₀.positive)
    (hq : Nonempty J → ∀ g ∈ T₀.Γ, q.proj g = 1 → g = 1)
    (hv : ∀ k, p^b₀ ∣ Nat.card (W₁ k).K - 1)
    (l : AllSublevels B C δ D₁ r L₀ e hc hover) :
    FlaggedSublevels B C δ D₁ r L₀ e hc hover := by
  obtain ⟨t,ht,h,hstart,hpow,hle,sublevels⟩ := l
  obtain ⟨n,hn⟩ := uniform_splittings B C D₁ r hb reps hq hv
  exact ⟨t,ht,h,hstart,hpow,hle,⟨n,fun i hi ↦
    hn (h i) (ht i) (fun v ↦ hi.trans (hpow i v))⟩,sublevels⟩

omit [DecidableEq X.s] in
theorem FlaggedSublevels.sublevels
    (l : FlaggedSublevels B C δ D₁ r L₀ e hc hover) :
    AllSublevels B C δ D₁ r L₀ e hc hover := by
  obtain ⟨t,ht,h,hstart,hpow,hle,_,sublevels⟩ := l
  exact ⟨t,ht,h,hstart,hpow,hle,sublevels⟩

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.AllSublevels.splittings
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.FlaggedSublevels.sublevels

end


-- AnyAuxFlagUnits
section


/-! # The comparison for the actual congruence quotients at every place over p -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 54000000
set_option synthInstance.maxHeartbeats 2400000
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical Isobaric Dwork.Hecke
open PositiveBG PositiveBG.AtCoefficient Adeles Isobaric.Chamber
open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.Coefficients
open BUFM.Diagonal Jacquet CompactPoints Common Control.Cover PositiveBG.PlaceRing
open Iwahori.Alcove BUFM.PositiveBG.OrdinaryGroup
universe u
variable {K : Type u} [Field K] [NumberField K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [LinearOrder ι]
    {ρ : GK K →* Point d ν} {p : ℕ} [Fact p.Prime]
    {F : Type u} [Field F] {V₀ : Set (Place K)}
    {T : Type u} {L : Catalogue S T} {b₀ : ℕ}
    {D₀ : Curves.Valuation.{u} p}
    [Algebra D₀.D F] {z₀ : ℂ ≃+* F}
    {X : FullSpace L p b₀ ι D₀.D}
    [DecidableEq X.WeightIndex] {S₀ : X.Directions} {τ₀ : X.WeightIndex → D₀.Dˣ}
namespace UnitScalars.DeepAxes
variable {D₁ : ∀ k, UnitScalars S₀ τ₀ k} {j : ℕ} {r : LocalUnits X}
    {W : X.s → Panel.Place.{u}} {hj : OldDepth X j}
    {A : Type u}
    {Y₀ J : Type u}
    {T₀ : CompactPoints A} {U₀ : Subgroup T₀.H} {P₀ : Adeles.Level A Y₀}
    {R₀ : Representatives A (GoodIndex ρ V₀)}
    {W₁ : J → Panel.Place.{u}}
    [MulAction (primary X).GroupAt A] [MulAction (Panel.ProductGroup W ι) A]
    [MulAction (Panel.ProductGroup W₁ ι) A]
    {q : T₀.Part (Panel.ProductGroup W₁ ι)}
    {c₀ : T₀.Part (primary X).GroupAt} {o : T₀.Part (Panel.ProductGroup W ι)}
    {w₀ : (primary X).Shape} {v₀ : X.t}
    [CharZero F] {W' : T₀.SmoothPieces F}
open scoped Classical
open BUFM.Control.FixedDepth BUFM.Control.FixedDepth.AnyAux
variable {s₁ : X.t → ℕ} {hs₁ : ∀ v, 0 < s₁ v}


open BUFM.PositiveBG.PlaceRing.UnitLevel
variable [Fintype J] [DecidableEq X.s]
    (B : ThreeParts q c₀ o (lower X hs₁) (Panel.hyperspecial W₁ ι)
      (Panel.iw W ι) U₀ R₀ P₀)
    (C : Panel.Characters hj.params W)
    (D₁ : ∀ k, UnitScalars S₀ τ₀ k) (r : LocalUnits X)
variable {i : ℕ} {t : X.t → ℕ} {h : DeepAxes D₁ i r t} {ht : ∀ v, 0 < t v}
    {M N : Type u} [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N]
    [MulAction (actionGroup X i j) M] [MulAction (actionGroup X i j) N]
    {S' : Site R₀ D₀.D (actionGroup X i j) M} {S'' : Site R₀ D₀.D (actionGroup X i j) N}
    {J' : Ray T₀ c₀ S'} {J'' : Ray T₀ c₀ S''}

attribute [local instance] finite_unitDelta

omit [DecidableEq X.s] in
theorem SplitsAt.units
    (f : SplitsAt B C D₁ r h ht)
    (dl : CartanAt (oldOnly B C) h ht J')
    (dx : CartanAt (oldIwahori B C) h ht J'') :
    ∃ F : Fibres (actionGroup X i j) M N (Panel.Flags W₁ ι),
      FlagsOver p (Panel.ProductGroup W₁ ι) S'.P S''.P F ∧
      ∀ (L₀ : GoodLabels (GoodIndex ρ V₀) D₀.D)
        (hc : ∀ v, Compared X v) (hover : ∀ v : X.t, Primes.below (L.primes v).val = p)
        (m : X.t → ℕ) (hi : ∀ v, m v ≤ i)
        (U : Cut S' (toLocal D₁ r (oldGroup X j) hc hover hi))
        (V : Cut S'' (toLocal D₁ r (oldGroup X j) hc hover hi)),
        Cut.AcrossQuotient (Γ:=UnitDelta X m × oldGroup X j) L₀ U V F := by
  obtain ⟨F,g,_,d⟩ := f dl dx
  exact ⟨F,g,fun L₀ hc hover m hi U V ↦ d L₀ (toLocal_onto hc hover hi) U V⟩

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.SplitsAt.units

end


-- AnyCoherentActual
section


/-! # Shared sites, Cartan rays, ordinary links, unit cuts and all lower depths -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 54000000
set_option synthInstance.maxHeartbeats 2400000
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical Isobaric Dwork.Hecke
open PositiveBG PositiveBG.AtCoefficient Adeles Isobaric.Chamber
open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.Coefficients
open BUFM.Diagonal Jacquet CompactPoints Common Control.Cover PositiveBG.PlaceRing
open Iwahori.Alcove BUFM.PositiveBG.OrdinaryGroup
universe u
variable {K : Type u} [Field K] [NumberField K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [LinearOrder ι]
    {ρ : GK K →* Point d ν} {p : ℕ} [Fact p.Prime]
    {F : Type u} [Field F] {V₀ : Set (Place K)}
    {T : Type u} {L : Catalogue S T} {b₀ : ℕ}
    {D₀ : Curves.Valuation.{u} p}
    [Algebra D₀.D F] {z₀ : ℂ ≃+* F}
    {X : FullSpace L p b₀ ι D₀.D}
    [DecidableEq X.WeightIndex] {S₀ : X.Directions} {τ₀ : X.WeightIndex → D₀.Dˣ}
namespace UnitScalars.DeepAxes
variable {D₁ : ∀ k, UnitScalars S₀ τ₀ k} {j : ℕ} {r : LocalUnits X}
    {W : X.s → Panel.Place.{u}} {hj : OldDepth X j}
    {A : Type u}
    {Y₀ J : Type u}
    {T₀ : CompactPoints A} {U₀ : Subgroup T₀.H} {P₀ : Adeles.Level A Y₀}
    {R₀ : Representatives A (GoodIndex ρ V₀)}
    {W₁ : J → Panel.Place.{u}}
    [MulAction (primary X).GroupAt A] [MulAction (Panel.ProductGroup W ι) A]
    [MulAction (Panel.ProductGroup W₁ ι) A]
    {q : T₀.Part (Panel.ProductGroup W₁ ι)}
    {c₀ : T₀.Part (primary X).GroupAt} {o : T₀.Part (Panel.ProductGroup W ι)}
    {w₀ : (primary X).Shape} {v₀ : X.t}
    [CharZero F] {W' : T₀.SmoothPieces F}
open scoped Classical
open BUFM.Control.FixedDepth BUFM.Control.FixedDepth.AnyAux
variable {s₁ : X.t → ℕ} {hs₁ : ∀ v, 0 < s₁ v}


open BUFM.PositiveBG.PlaceRing.UnitLevel
variable {Ω : Type u} [CommGroup Ω] [Finite Ω] {V : Subgroup T₀.H}
    {ψ : V →* Ω} {N U : ℕ → Subgroup T₀.H}
    {t : ℕ → X.t → ℕ} {ht : ∀ i v, 0 < t i v} {h : ∀ i, DeepAxes D₁ i r (t i)}
    {L₀ : GoodLabels (GoodIndex ρ V₀) D₀.D}
    {χ : ∀ i, U i →* GroupOf X.WeightIndex (p^i) × Ω}


attribute [local instance] finite_unitDelta
/-- Use a common family of ordinary sites and a common cut U at each
unit level. Each chosen cut is compared with every admissible lower
depth and is also the point of evaluation on every cofinal chain. -/
def CoherentActual (s₁ : X.t → ℕ) (e : MvPowerSeries X.WeightIndex D₀.D ≃+* BUFM.InverseBases.Coordinates.weights D₀.D X.WeightIndex p)
    {Δ : Type u} [CommGroup Δ] [Finite Δ] {V : Subgroup T₀.H} (ψ : V →* Δ)
    (r : LocalUnits X) {t : ℕ → X.t → ℕ} (ht : ∀ i v, 0 < t i v)
    (h : ∀ i, DeepAxes D₁ i r (t i)) (L₀ : GoodLabels (GoodIndex ρ V₀) D₀.D)
    {Y : ℕ → Type u} [∀ i, MulAction (GroupOf X.WeightIndex (p^i) × Δ) (Y i)]
    [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)] (P : ∀ i, Adeles.Level A (Y i))
    (hc : ∀ v, Compared X v) (hover : ∀ v : X.t, Primes.below (L.primes v).val = p) : Prop :=
  let π := fun i : ℕ ↦ BUFM.Diagonal.reductionMap X.WeightIndex
    (pow_dvd_pow p (Nat.le_succ i))
  ∃ Q : ∀ i, Site R₀ D₀.D (GroupOf X.WeightIndex (p^i) × Δ) (Y i),
      (∀ i, (Q i).P = P i) ∧
      ∃ D : ∀ i, Ray T₀ c₀ (Q i),
      (∀ i, CartanAt ψ (h i) (ht i) (D i)) ∧
      ∃ B' : ∀ i, Link (Q i) (Q (i+1)) ((π i).prodMap (MonoidHom.id Δ)),
        BUFM.InverseBases.Over
          (R := fun i ↦ MonoidAlgebra D₀.D (GroupOf X.WeightIndex (p^i) × Δ))
          (M := fun i ↦ (Q i).M L₀)
          (BUFM.InverseBases.GroupRing.fixed (G:=fun i ↦ GroupOf X.WeightIndex (p^i)) D₀.D Δ π)
          (fun i ↦ (B' i).transition L₀)
          (BUFM.InverseBases.Coordinates.full Δ e) ∧
        ∃ U : ∀ i (b : X.t → ℕ) (hi : ∀ v, b v ≤ i),
          Cut (Q i) ((weightToUnits D₁ r hc hover hi).prodMap (MonoidHom.id Δ)),
          (∀ i (b : X.t → ℕ) (hi : ∀ v, b v ≤ i),
            let B := U i b hi
            (∀ (d : X.t → ℕ) (hd : ∀ v, 0 < d v) (hbd : ∀ v, b v ≤ d v),
              (∀ v, s₁ v ≤ d v) → (∀ v, d v ≤ t i v) →
              T₀.At (projection T₀ (ordinaryGroupAt c₀ ψ hd hbd)) (ordinaryGroupAt c₀ ψ hd hbd) ∧
              AtShallow L₀ B.site (projection T₀ (ordinaryGroupAt c₀ ψ hd hbd))) ∧
            Evaluates (Δ:=fun j ↦ GroupOf X.WeightIndex (p^j) × Δ)
              (X:=Y) L₀ Q
              (BUFM.InverseBases.GroupRing.fixed (G:=fun j ↦ GroupOf X.WeightIndex (p^j)) D₀.D Δ π)
              (fun j ↦ (B' j).transition L₀)
              (BUFM.InverseBases.Coordinates.full Δ e) i B ∧
            ∃ W : Subgroup T₀.H, T₀.At B.site.P W ∧
              (∀ g : T₀.H, g ∈ W ↔
                ∃ (x : allFactors (lower X (ht i)).K) (y : V),
                  c₀.proj g = x.val ∧ g = y.val ∧
                  (∀ v j, ∃ ζ : (localRing X v)ˣ, IsOfFinOrder ζ ∧
                    PlaceRing.π (L.primes v).val ^ b v ∣
                      ((unitsCopy (L.primes v).val).symm (readUnits X (ht i) x v j)).val - ζ.val) ∧
                  ψ y = 1) ∧
              ∀ (u : (D i).U) (x : allFactors (lower X (ht i)).K) (y : V),
                c₀.proj u.val = x.val → u.val = y.val → ∀ a : A,
                  B.site.P.π (T₀.translate u.val a) =
                    ((reduceUnits X b (readUnits X (ht i) x))⁻¹, ψ y) • B.site.P.π a) ∧
          ∀ (c : ℕ → X.t → ℕ) (hstep : ∀ j v, c j v ≤ c (j+1) v),
            (∀ n : ℕ, ∃ j, ∀ v, n ≤ c j v) →
            ∀ (i : ℕ → ℕ) (hi : ∀ j v, c j v ≤ i j),
              ActualChain (Δ:=Δ) (Y:=Y) D₁ r hc hover L₀ Q B'
                (e:=BUFM.InverseBases.Coordinates.full Δ e) hstep hi
                (fun j ↦ U (i j) (c j) (hi j))

variable {e : MvPowerSeries X.WeightIndex D₀.D ≃+* BUFM.InverseBases.Coordinates.weights D₀.D X.WeightIndex p}
    {hc : ∀ v, Compared X v} {hover : ∀ v : X.t, Primes.below (L.primes v).val = p}

variable {Y : ℕ → Type u} [∀ i, MulAction (GroupOf X.WeightIndex (p^i) × Ω) (Y i)]
    [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)] {P' : ∀ i, Adeles.Level A (Y i)}

theorem ActualLimit.coherent
    (l : ActualLimit (R₀:=R₀) (c₀:=c₀) (Y:=Y) e ψ r ht h L₀ P' hc hover)
    (away : AwayAt c₀ (lower X hs₁) R₀ (kernelGroup ψ))
    (reps : Lists (allFactors (primary X).N) (primary X).s R₀.positive)
    (hp : IsPGroup p Ω) :
    CoherentActual (R₀:=R₀) (c₀:=c₀) (Y:=Y) s₁ e ψ r ht h L₀ P' hc hover := by
  obtain ⟨Q,hQ,D,hD,F,hF,U,hu,chains⟩ := l
  refine ⟨Q,hQ,D,hD,F,hF,U,?_,chains⟩
  intro i m hi
  refine ⟨?_,hu i m hi⟩
  intro b hb hmb hsb hbt
  exact (hD i).unit_shallow hc hover hi (U i m hi) L₀ hb hmb hbt hsb away reps hp

theorem CoherentActual.actual
    (l : CoherentActual (R₀:=R₀) (c₀:=c₀) (Y:=Y) s₁ e ψ r ht h L₀ P' hc hover) :
    ActualLimit (R₀:=R₀) (c₀:=c₀) (Y:=Y) e ψ r ht h L₀ P' hc hover := by
  obtain ⟨Q,hQ,D,hD,F,hF,U,hu,chains⟩ := l
  exact ⟨Q,hQ,D,hD,F,hF,U,fun i m hi ↦ (hu i m hi).2,chains⟩

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.ActualLimit.coherent
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.CoherentActual.actual

end


-- AnyEventualCharacter
section


/-! # Free translation at every intermediate triangular depth

Pass characters from deeper to shallower subgroups using the original
diagonal entries. Surjectivity descends from above, and vanishing on
stabilizers persists upon restricting a character to a deeper subgroup.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 720000
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Polar Control Spherical Matrix
universe u
variable {K : Type u} [Field K] [NumberField K] {ι : Type u}
    [Fintype ι] [LinearOrder ι] {T : Type u} {S : Set (Place K)}
    {L : Catalogue S T} {O : Type u} [CommRing O] {p : ℕ} [Fact p.Prime]
    {b₀ : ℕ} {X : Catalogue.FullSpace L p b₀ ι O} [DecidableEq X.WeightIndex]
    {S₀ : X.Directions} {θ : X.WeightIndex → Oˣ}
open BUFM.Diagonal Adeles BUFM.PositiveBG BUFM.PositiveBG.OrdinaryGroup
namespace UnitScalars.DeepAxes
variable {D₁ : ∀ k, UnitScalars S₀ θ k} {a b : ℕ} {r : LocalUnits X}
    {t s : X.t → ℕ}

open BUFM.Control.FixedDepth Adeles.CompactPoints
variable {A I Ω Y Z : Type u} [CommGroup Ω] [MulAction (primary X).GroupAt A]
    {D : CompactPoints A} {c : D.Part (primary X).GroupAt} {V : Subgroup D.H}
    {ψ : V →* Ω} {R : Representatives A I}
    [MulAction (GroupOf X.WeightIndex (p^a) × Ω) Y]
    {Sy : Site R O (GroupOf X.WeightIndex (p^a) × Ω) Y}
    {J : Ray D c Sy} {h : DeepAxes D₁ a r t} {ht : ∀ v, 0 < t v}
open Common InverseBases.GroupRing
open BUFM.PositiveBG.PlaceRing BUFM.PositiveBG.PlaceRing.UnitLevel
variable {m : X.t → ℕ}
    (hc : ∀ v, Compared X v) (hp : ∀ v : X.t, Primes.below (L.primes v).val = p)
    (ha : ∀ v, m v ≤ a)


open BUFM.Control.FixedDepth.AnyAux
variable {b' : X.t → ℕ} (hb : ∀ v, 0 < b' v) (hmb : ∀ v, m v ≤ b' v)

def levelCharacterAt (c : D.Part (primary X).GroupAt) (ψ : V →* Ω)
    (hb : ∀ v, 0 < b' v) (hmb : ∀ v, m v ≤ b' v) :
    c.refineAt V (allFactors (lower X hb).K) →* UnitDelta X m × Ω :=
  AnyAux.character c ψ (unitRead X hb hmb) MulEquiv.prodComm

omit [DecidableEq X.WeightIndex] in
theorem characterAt_kernel :
    ordinaryGroupAt c ψ hb hmb = kernelGroup (levelCharacterAt c ψ hb hmb) := by
  rw [ordinaryGroupAt,unitRead_kernel hb hmb]
  exact (AnyAux.kernel (e:=c) (χ:=ψ) (δ:=unitRead X hb hmb) (m:=MulEquiv.prodComm)).symm

omit [DecidableEq X.WeightIndex] in
theorem characterAt_read (u : c.refineAt V (allFactors (lower X hb).K))
    (x : allFactors (lower X hb).K) (y : V)
    (hx : c.proj u.val = x.val) (hy : u.val = y.val) :
    levelCharacterAt c ψ hb hmb u = ((reduceUnits X m (readUnits X hb x))⁻¹,ψ y) := by
  have h₁ : (⟨c.proj u.val,u.prop.2⟩ : allFactors (lower X hb).K) = x := Subtype.ext hx
  have h₂ : (⟨u.val,u.prop.1⟩ : V) = y := Subtype.ext hy
  rw [← h₁,← h₂]
  rfl

omit [DecidableEq X.WeightIndex] in
theorem characterAt_compatible (ht : ∀ v, 0 < t v) (hmt : ∀ v, m v ≤ t v)
    (u : c.refineAt V (allFactors (lower X ht).K))
    (w : c.refineAt V (allFactors (lower X hb).K)) (e : u.val = w.val) :
    levelCharacterAt c ψ ht hmt u = levelCharacterAt c ψ hb hmb w := by
  let x : allFactors (lower X ht).K := ⟨c.proj u.val,u.prop.2⟩
  let z : allFactors (lower X hb).K := ⟨c.proj w.val,w.prop.2⟩
  let y : V := ⟨w.val,w.prop.1⟩
  have hs : readUnits X ht x = readUnits X hb z := by
    funext v i
    apply Units.ext
    apply Subtype.ext
    change (c.proj u.val v).val i i = (c.proj w.val v).val i i
    rw [e]
  rw [characterAt_read ht hmt u x y rfl e,characterAt_read hb hmb w z y rfl rfl,hs]

theorem CartanAt.characterAt (d : CartanAt ψ h ht J) (hmt : ∀ v, m v ≤ t v)
    (u : J.U) (w : c.refineAt V (allFactors (lower X ht).K)) (e : u.val = w.val) :
    toLocal D₁ r Ω hc hp ha (J.η u) = levelCharacterAt c ψ ht hmt w := by
  let x : allFactors (lower X ht).K := ⟨c.proj w.val,w.prop.2⟩
  let y : V := ⟨w.val,w.prop.1⟩
  rw [characterAt_read ht hmt w x y rfl rfl]
  exact d.matrix_value (weightToUnits D₁ r hc hp ha) (reduceUnits X m)
    (weightToUnits_matrix D₁ r hc hp ha h ht) u x y (congrArg c.proj e) e

include hc hp ha in
theorem CartanAt.characterAt_onto (d : CartanAt ψ h ht J)
    (hbt : ∀ v, b' v ≤ t v) :
    Function.Surjective (levelCharacterAt c ψ hb hmb) := by
  intro g
  have ho : Function.Surjective ((toLocal D₁ r Ω hc hp ha).comp J.η) :=
    (toLocal_onto hc hp ha).comp J.onto
  obtain ⟨u,hu⟩ := ho g
  let w : c.refineAt V (allFactors (lower X ht).K) := ⟨u.val,d.base ▸ u.prop⟩
  let z : c.refineAt V (allFactors (lower X hb).K) :=
    ⟨w.val,w.prop.1,(deeper (frames X) hb ht hbt).inclusion w.prop.2⟩
  let hmt := fun v ↦ (hmb v).trans (hbt v)
  refine ⟨z,?_⟩
  rw [← characterAt_compatible hb hmb ht hmt w z rfl,← d.characterAt hc hp ha hmt u w rfl]
  exact hu

theorem CartanAt.characterAt_kills (d : CartanAt ψ h ht J)
    (U : Cut Sy (toLocal D₁ r Ω hc hp ha)) (hmt : ∀ v, m v ≤ t v)
    (htb : ∀ v, t v ≤ b' v) :
    Kills D (levelCharacterAt c ψ hb hmb) := by
  intro z a hz
  let w : c.refineAt V (allFactors (lower X ht).K) :=
    ⟨z.val,z.prop.1,(deeper (frames X) ht hb htb).inclusion z.prop.2⟩
  let u : J.U := ⟨w.val,d.base.symm ▸ w.prop⟩
  rw [← characterAt_compatible hb hmb ht hmt w z rfl,← d.characterAt hc hp ha hmt u w rfl]
  apply U.site.free (U.site.P.π a)
  exact (U.acts J u a).symm.trans ((congrArg U.site.P.π hz).trans (one_smul _ _).symm)

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.CartanAt.characterAt_onto
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.CartanAt.characterAt_kills

end


-- AnyCoherentLimit
section


/-! # One set of choices on the genuine adelic orbits -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 54000000
set_option synthInstance.maxHeartbeats 2400000
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical Isobaric Dwork.Hecke
open PositiveBG PositiveBG.AtCoefficient Adeles Isobaric.Chamber
open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.Coefficients
open BUFM.Diagonal Jacquet CompactPoints Common Control.Cover PositiveBG.PlaceRing
open Iwahori.Alcove BUFM.PositiveBG.OrdinaryGroup
universe u
variable {K : Type u} [Field K] [NumberField K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [LinearOrder ι]
    {ρ : GK K →* Point d ν} {p : ℕ} [Fact p.Prime]
    {F : Type u} [Field F] {V₀ : Set (Place K)}
    {T : Type u} {L : Catalogue S T} {b₀ : ℕ}
    {D₀ : Curves.Valuation.{u} p}
    [Algebra D₀.D F] {z₀ : ℂ ≃+* F}
    {X : FullSpace L p b₀ ι D₀.D}
    [DecidableEq X.WeightIndex] {S₀ : X.Directions} {τ₀ : X.WeightIndex → D₀.Dˣ}
namespace UnitScalars.DeepAxes
variable {D₁ : ∀ k, UnitScalars S₀ τ₀ k} {j : ℕ} {r : LocalUnits X}
    {W : X.s → Panel.Place.{u}} {hj : OldDepth X j}
    {A : Type u}
    {Y₀ J : Type u}
    {T₀ : CompactPoints A} {U₀ : Subgroup T₀.H} {P₀ : Adeles.Level A Y₀}
    {R₀ : Representatives A (GoodIndex ρ V₀)}
    {W₁ : J → Panel.Place.{u}}
    [MulAction (primary X).GroupAt A] [MulAction (Panel.ProductGroup W ι) A]
    [MulAction (Panel.ProductGroup W₁ ι) A]
    {q : T₀.Part (Panel.ProductGroup W₁ ι)}
    {c₀ : T₀.Part (primary X).GroupAt} {o : T₀.Part (Panel.ProductGroup W ι)}
    {w₀ : (primary X).Shape} {v₀ : X.t}
    [CharZero F] {W' : T₀.SmoothPieces F}
open scoped Classical
open BUFM.Control.FixedDepth BUFM.Control.FixedDepth.AnyAux
variable {s₁ : X.t → ℕ} {hs₁ : ∀ v, 0 < s₁ v}


open BUFM.PositiveBG.PlaceRing.UnitLevel
variable {Ω : Type u} [CommGroup Ω] [Finite Ω] {V : Subgroup T₀.H}
    {ψ : V →* Ω} {N U : ℕ → Subgroup T₀.H}
    {t : ℕ → X.t → ℕ} {ht : ∀ i v, 0 < t i v} {h : ∀ i, DeepAxes D₁ i r (t i)}
    {L₀ : GoodLabels (GoodIndex ρ V₀) D₀.D}
    {χ : ∀ i, U i →* GroupOf X.WeightIndex (p^i) × Ω}


attribute [local instance] finite_unitDelta
def CoherentLimit (s₁ : X.t → ℕ) (e : MvPowerSeries X.WeightIndex D₀.D ≃+* BUFM.InverseBases.Coordinates.weights D₀.D X.WeightIndex p)
    (hc : ∀ v, Compared X v) (hover : ∀ v : X.t, Primes.below (L.primes v).val = p) (ψ : V →* Ω)
    (N : ℕ → Subgroup T₀.H)
    (r : LocalUnits X) {t : ℕ → X.t → ℕ} (ht : ∀ i v, 0 < t i v)
    (h : ∀ i, DeepAxes D₁ i r (t i)) (L₀ : GoodLabels (GoodIndex ρ V₀) D₀.D) : Prop :=
  ∃ (l : ∀ i, T₀.At (projection T₀ (N i)) (N i))
    (_ : ∀ i, MulAction (GroupOf X.WeightIndex (p^i) × Ω) (Orbit T₀ (N i))),
    letI : ∀ i, Fintype (Orbit T₀ (N i)) := fun i ↦ @Fintype.ofFinite _ (l i).finite
    letI : ∀ i, DecidableEq (Orbit T₀ (N i)) := fun _ ↦ Classical.typeDecidableEq _
    CoherentActual (R₀:=R₀) (c₀:=c₀) (Y:=fun i ↦ Orbit T₀ (N i))
      s₁ e ψ r ht h L₀ (fun i ↦ projection T₀ (N i)) hc hover

variable {e : MvPowerSeries X.WeightIndex D₀.D ≃+* BUFM.InverseBases.Coordinates.weights D₀.D X.WeightIndex p}
    {hc : ∀ v, Compared X v} {hover : ∀ v : X.t, Primes.below (L.primes v).val = p}

theorem OrbitLimit.coherent
    (l : OrbitLimit (R₀:=R₀) (c₀:=c₀) e hc hover ψ N r ht h L₀)
    (away : AwayAt c₀ (lower X hs₁) R₀ (kernelGroup ψ))
    (reps : Lists (allFactors (primary X).N) (primary X).s R₀.positive)
    (hp : IsPGroup p Ω) :
    CoherentLimit (R₀:=R₀) (c₀:=c₀) s₁ e hc hover ψ N r ht h L₀ := by
  obtain ⟨hl,act,hs⟩ := l
  letI : ∀ i, MulAction (GroupOf X.WeightIndex (p^i) × Ω) (Orbit T₀ (N i)) := act
  letI : ∀ i, Fintype (Orbit T₀ (N i)) := fun i ↦ @Fintype.ofFinite _ (hl i).finite
  letI : ∀ i, DecidableEq (Orbit T₀ (N i)) := fun _ ↦ Classical.typeDecidableEq _
  exact ⟨hl,act,hs.coherent away reps hp⟩

theorem CoherentLimit.orbit
    (l : CoherentLimit (R₀:=R₀) (c₀:=c₀) s₁ e hc hover ψ N r ht h L₀) :
    OrbitLimit (R₀:=R₀) (c₀:=c₀) e hc hover ψ N r ht h L₀ := by
  obtain ⟨hl,act,hs⟩ := l
  letI : ∀ i, MulAction (GroupOf X.WeightIndex (p^i) × Ω) (Orbit T₀ (N i)) := act
  letI : ∀ i, Fintype (Orbit T₀ (N i)) := fun i ↦ @Fintype.ofFinite _ (hl i).finite
  letI : ∀ i, DecidableEq (Orbit T₀ (N i)) := fun _ ↦ Classical.typeDecidableEq _
  exact ⟨hl,act,hs.actual⟩

theorem CoherentLimit.sublevels
    (l : CoherentLimit (R₀:=R₀) (c₀:=c₀) s₁ e hc hover ψ N r ht h L₀) :
    Sublevels c₀ R₀ s₁ hc hover ψ N r ht h L₀ := by
  obtain ⟨hl,act,hs⟩ := l
  letI : ∀ i, MulAction (GroupOf X.WeightIndex (p^i) × Ω) (Orbit T₀ (N i)) := act
  letI : ∀ i, Fintype (Orbit T₀ (N i)) := fun i ↦ @Fintype.ofFinite _ (hl i).finite
  letI : ∀ i, DecidableEq (Orbit T₀ (N i)) := fun _ ↦ Classical.typeDecidableEq _
  obtain ⟨Q,hQ,E,hE,_,_,U,hu,_⟩ := hs
  exact ⟨act,Q,hQ,⟨E,hE⟩,U,fun i m hi ↦ (hu i m hi).1⟩

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.OrbitLimit.coherent
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.CoherentLimit.orbit
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.CoherentLimit.sublevels

end


-- AnyEventualOrbit
section



/-! # Free double cosets above a single specified depth -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 54000000
set_option synthInstance.maxHeartbeats 2400000
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical Isobaric Dwork.Hecke
open PositiveBG PositiveBG.AtCoefficient Adeles Isobaric.Chamber
open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.Coefficients
open BUFM.Diagonal Jacquet CompactPoints Common Control.Cover PositiveBG.PlaceRing
open Iwahori.Alcove BUFM.PositiveBG.OrdinaryGroup
universe u
variable {K : Type u} [Field K] [NumberField K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [LinearOrder ι]
    {ρ : GK K →* Point d ν} {p : ℕ} [Fact p.Prime]
    {F : Type u} [Field F] {V₀ : Set (Place K)}
    {T : Type u} {L : Catalogue S T} {b₀ : ℕ}
    {D₀ : Curves.Valuation.{u} p}
    [Algebra D₀.D F] {z₀ : ℂ ≃+* F}
    {X : FullSpace L p b₀ ι D₀.D}
    [DecidableEq X.WeightIndex] {S₀ : X.Directions} {τ₀ : X.WeightIndex → D₀.Dˣ}
namespace UnitScalars.DeepAxes
variable {D₁ : ∀ k, UnitScalars S₀ τ₀ k} {j : ℕ} {r : LocalUnits X}
    {W : X.s → Panel.Place.{u}} {hj : OldDepth X j}
    {A : Type u}
    {Y₀ J : Type u}
    {T₀ : CompactPoints A} {U₀ : Subgroup T₀.H} {P₀ : Adeles.Level A Y₀}
    {R₀ : Representatives A (GoodIndex ρ V₀)}
    {W₁ : J → Panel.Place.{u}}
    [MulAction (primary X).GroupAt A] [MulAction (Panel.ProductGroup W ι) A]
    [MulAction (Panel.ProductGroup W₁ ι) A]
    {q : T₀.Part (Panel.ProductGroup W₁ ι)}
    {c₀ : T₀.Part (primary X).GroupAt} {o : T₀.Part (Panel.ProductGroup W ι)}
    {w₀ : (primary X).Shape} {v₀ : X.t}
    [CharZero F] {W' : T₀.SmoothPieces F}
open scoped Classical
open BUFM.Control.FixedDepth BUFM.Control.FixedDepth.AnyAux
variable {s₁ : X.t → ℕ} {hs₁ : ∀ v, 0 < s₁ v}


open BUFM.PositiveBG.PlaceRing.UnitLevel
variable {Ω : Type u} [CommGroup Ω] [Finite Ω] {V : Subgroup T₀.H}
    {ψ : V →* Ω} {N U : ℕ → Subgroup T₀.H}
    {t : ℕ → X.t → ℕ} {ht : ∀ i v, 0 < t i v} {h : ∀ i, DeepAxes D₁ i r (t i)}
    {L₀ : GoodLabels (GoodIndex ρ V₀) D₀.D}

variable {hc : ∀ v, Compared X v} {hover : ∀ v : X.t, Primes.below (L.primes v).val = p}

/-- The action is specified on every adelic representative of the full
upper triangular subgroup, including its away component. -/
def FreeAt (c₀ : T₀.Part (primary X).GroupAt) (ψ : V →* Ω)
    {m b : X.t → ℕ} (hb : ∀ v, 0 < b v) (hmb : ∀ v, m v ≤ b v) : Prop :=
  let H := ordinaryGroupAt c₀ ψ hb hmb
  let Q := projection T₀ H
  T₀.At Q H ∧ Function.Surjective (levelCharacterAt c₀ ψ hb hmb) ∧
    ∃ _ : MulAction (UnitDelta X m × Ω) (Orbit T₀ H),
    Control.Free (UnitDelta X m × Ω) (Orbit T₀ H) ∧
      ∀ (u : c₀.refineAt V (allFactors (lower X hb).K))
        (x : allFactors (lower X hb).K) (y : V),
        c₀.proj u.val = x.val → u.val = y.val → ∀ a : A,
          Q.π (T₀.translate u.val a) = ((reduceUnits X m (readUnits X hb x))⁻¹,ψ y) • Q.π a

theorem Sublevels.free_above
    (l : Sublevels c₀ R₀ s₁ hc hover ψ N r ht h L₀)
    (hs : ∀ i v, s₁ v ≤ t i v) (hp : ∀ i v, i ≤ t i v)
    (m : X.t → ℕ) (i : ℕ) (hi : ∀ v, m v ≤ i)
    (b : X.t → ℕ) (hb : ∀ v, 0 < b v) (hmb : ∀ v, m v ≤ b v)
    (hle : ∀ v, t i v ≤ b v) : FreeAt c₀ ψ hb hmb := by
  obtain ⟨act,Q,hQ,⟨E,hE⟩,U,hU⟩ := l
  let j := Finset.univ.sup b
  have hj (v) : b v ≤ j := Finset.le_sup (f:=b) (Finset.mem_univ v)
  have hmj (v) : m v ≤ j := (hmb v).trans (hj v)
  have hbt (v) : b v ≤ t j v := (hj v).trans (hp j v)
  have hol := (hU j m hmj b hb hmb (fun v ↦ (hs i v).trans (hle v)) hbt).1
  have hon := (hE j).characterAt_onto hc hover hmj hb hmb hbt
  have hk := (hE i).characterAt_kills hc hover hi hb hmb (U i m hi)
    (fun v ↦ (hi v).trans (hp i v)) hle
  have eqn := characterAt_kernel (c:=c₀) (ψ:=ψ) hb hmb
  obtain ⟨ac,he⟩ := hol.kernel_action eqn hon
  have hl : T₀.At (projection T₀ (ordinaryGroupAt c₀ ψ hb hmb))
      (kernelGroup (levelCharacterAt c₀ ψ hb hmb)) := by
    rw [← eqn]
    exact hol
  refine ⟨hol,hon,ac,AnyAux.free hk hon hl he,?_⟩
  intro u x y hx hy a
  rw [he,characterAt_read hb hmb u x y hx hy]

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.Sublevels.free_above

end


-- AnyEventualThree
section



/-! # Simultaneous eventual freeness at all three levels -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 54000000
set_option synthInstance.maxHeartbeats 2400000
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical Isobaric Dwork.Hecke
open PositiveBG PositiveBG.AtCoefficient Adeles Isobaric.Chamber
open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.Coefficients
open BUFM.Diagonal Jacquet CompactPoints Common Control.Cover PositiveBG.PlaceRing
open Iwahori.Alcove BUFM.PositiveBG.OrdinaryGroup
universe u
variable {K : Type u} [Field K] [NumberField K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [LinearOrder ι]
    {ρ : GK K →* Point d ν} {p : ℕ} [Fact p.Prime]
    {F : Type u} [Field F] {V₀ : Set (Place K)}
    {T : Type u} {L : Catalogue S T} {b₀ : ℕ}
    {D₀ : Curves.Valuation.{u} p}
    [Algebra D₀.D F] {z₀ : ℂ ≃+* F}
    {X : FullSpace L p b₀ ι D₀.D}
    [DecidableEq X.WeightIndex] {S₀ : X.Directions} {τ₀ : X.WeightIndex → D₀.Dˣ}
namespace UnitScalars.DeepAxes
variable {D₁ : ∀ k, UnitScalars S₀ τ₀ k} {j : ℕ} {r : LocalUnits X}
    {W : X.s → Panel.Place.{u}} {hj : OldDepth X j}
    {A : Type u}
    {Y₀ J : Type u}
    {T₀ : CompactPoints A} {U₀ : Subgroup T₀.H} {P₀ : Adeles.Level A Y₀}
    {R₀ : Representatives A (GoodIndex ρ V₀)}
    {W₁ : J → Panel.Place.{u}}
    [MulAction (primary X).GroupAt A] [MulAction (Panel.ProductGroup W ι) A]
    [MulAction (Panel.ProductGroup W₁ ι) A]
    {q : T₀.Part (Panel.ProductGroup W₁ ι)}
    {c₀ : T₀.Part (primary X).GroupAt} {o : T₀.Part (Panel.ProductGroup W ι)}
    {w₀ : (primary X).Shape} {v₀ : X.t}
    [CharZero F] {W' : T₀.SmoothPieces F}
open scoped Classical
open BUFM.Control.FixedDepth BUFM.Control.FixedDepth.AnyAux
variable {s₁ : X.t → ℕ} {hs₁ : ∀ v, 0 < s₁ v}


open BUFM.PositiveBG.PlaceRing.UnitLevel
variable (B : ThreeParts q c₀ o (lower X hs₁) (Panel.hyperspecial W₁ ι)
      (Panel.iw W ι) U₀ R₀ P₀)
    (C : Panel.Characters hj.params W)
    {Δ : Type u} [CommGroup Δ] [Finite Δ] (δ : Panel.iw W₁ ι →* Δ)
    (D₁ : ∀ k, UnitScalars S₀ τ₀ k) (r : LocalUnits X)
    (L₀ : GoodLabels (GoodIndex ρ V₀) D₀.D)


open Filter

def FreeEventually : Prop :=
  ∀ (m : X.t → ℕ), ∀ᶠ b : X.t → ℕ in atTop,
    ∃ (hb : ∀ v, 0 < b v) (hmb : ∀ v, m v ≤ b v),
      FreeAt c₀ (awayWith B C δ) hb hmb ∧
      FreeAt c₀ (oldIwahori B C) hb hmb ∧
      FreeAt c₀ (oldOnly B C) hb hmb

theorem AllSublevels.free_eventually
    {e : MvPowerSeries X.WeightIndex D₀.D ≃+* BUFM.InverseBases.Coordinates.weights D₀.D X.WeightIndex p}
    {hc : ∀ v, Compared X v} {hover : ∀ v : X.t, Primes.below (L.primes v).val = p}
    (l : AllSublevels B C δ D₁ r L₀ e hc hover) :
    FreeEventually B C δ := by
  obtain ⟨t,ht,h,hs,hp,_,_,hY,_,hX,_,hL⟩ := l
  intro m
  let i := Finset.univ.sup m
  have hi (v) : m v ≤ i := Finset.le_sup (f:=m) (Finset.mem_univ v)
  filter_upwards [eventually_ge_atTop (t i)] with b hle
  have hb (v) : 0 < b v := (ht i v).trans_le (hle v)
  have hmb (v) : m v ≤ b v := (hi v).trans ((hp i v).trans (hle v))
  exact ⟨hb,hmb,hY.free_above hs hp m i hi b hb hmb hle,
    hX.free_above hs hp m i hi b hb hmb hle,hL.free_above hs hp m i hi b hb hmb hle⟩

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.AllSublevels.free_eventually

end


-- AnyUnitSplit
section



/-! # Local control for any family of split auxiliary primes and any triangular depth -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 45000000
set_option synthInstance.maxHeartbeats 1700000
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
open CompactPoints UnitScalars UnitScalars.DeepAxes Jacquet Isobaric Isobaric.Chamber
open BUFM.Control.FixedDepth.AnyAux
universe u
namespace LocalIndices.Roster
variable {K K' ι Z T R : Type u} [Field K] [Field K'] [NumberField K]
    [Algebra K K'] [Fintype ι] [LinearOrder ι] [Group Z] [Field R]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)} {ν : Z →* Rˣ}
    {ρ : GK K →* Point d ν} {L : Catalogue S T} {J : FieldView K K'}
    {p b₀ : ℕ} [Fact p.Prime] [Fintype T]
    {C : ClassicalPrimes K p} {hS : S.Finite} {A₀ : Set ℕ} {N : Marking L p ρ C hS A₀}
    (D : Roster L ι J) {D₀ : Curves.Valuation.{u} p} {X : FullSpace L p b₀ ι D₀.D}
    (sp : ∀ z : FixedPlace N, Completions.SplitAt J z.z.v)
    {F : Type u} [Field F] {j : ℂ ≃+* F} {D' : Definite J (Fintype.card ι)}
    {M : SplitComponents ι D'} {A' : SplitModels ι D' F}
    [DecidableEq X.WeightIndex] {S₀ : X.Directions} {τ₀ : X.WeightIndex → D₀.Dˣ}
    {D₁ : ∀ k, UnitScalars S₀ τ₀ k} {κ : ℤ_[p] →+* D₀.D} {θ : GK K →* D₀.Dˣ}
    {V₀ : Set (Place K)} {h : S ⊆ V₀} {Q : Type u} [Fintype Q]
    {W₁ : Q → Panel.Place.{u}} {l : ℕ}
open DefiniteCatalogue
attribute [local instance] act actOld
open scoped Classical

open BUFM.InverseBases

/-- The power series presentation and the local comparisons are fixed
before the support, auxiliary orders, characters and good labels. -/
def FullSplitControl (D : Roster L ι J) (sp : ∀ z : FixedPlace N, Completions.SplitAt J z.z.v)
    (F : Type u) [Field F] (R₁ : ReciprocitySystem.{u})
    (D₁ : ∀ k, UnitScalars S₀ τ₀ k) (hj : OldDepth X l) : Prop :=
  ∃ e : MvPowerSeries X.WeightIndex D₀.D ≃+* Coordinates.weights D₀.D X.WeightIndex p,
    (∀ i, Coordinates.Tests ((Coordinates.proj D₀.D X.WeightIndex p i).comp e.toRingHom)) ∧
    ∃ (hc : ∀ v, UnitScalars.Compared X v) (hover : ∀ v : X.t, Primes.below (L.primes v).val = p),
    ∀ {Q : Type u} [Fintype Q] (v : Q ↪ Place K), (∀ k, v k ∉ S) →
      (∀ k, Completions.SplitAt J (v k)) →
    ∀ {V₀ : Set (Place K)} (h : S ⊆ V₀), Set.range v ⊆ V₀ →
    ∃ (_ : MulAction (Panel.ProductGroup (fun k ↦ panel (v k)) ι) D.A)
      (q : D.model.Part (Panel.ProductGroup (fun k ↦ panel (v k)) ι))
      (P : D.FamilyInputs X sp h F q),
      ∀ a : Q → ℕ, (∀ k, p^(a k+b₀) ∣ Primes.norm (v k) - 1) →
        (∃ δ : ∀ k, (panel (v k)).Kˣ →* Multiplicative (ZMod (p ^ a k)),
          (∀ k, Function.Surjective (δ k)) ∧
          (∀ k x, δ k x = 1 ↔ ∃ y, y ^ (p ^ a k) = x) ∧
          ∀ k x, x^(p^b₀) = 1 → δ k x = 1) ∧
        ∀ δ : ∀ k, (panel (v k)).Kˣ →* Multiplicative (ZMod (p ^ a k)),
          (∀ k, Function.Surjective (δ k)) → ∀ L₀ : GoodLabels (GoodIndex ρ V₀) D₀.D,
          AllSublevels P.parts (oldUnits R₁ hj).chars
            (Panel.variableRetained (L:=fun k ↦ panel (v k)) (a:=a) δ ι)
            D₁ (primaryUnits R₁ X) L₀ e hc hover


theorem SplitControl.full {R₁ : ReciprocitySystem.{u}} {hj : OldDepth X l}
    (H : D.SplitControl sp F R₁ D₁ hj) : D.FullSplitControl sp F R₁ D₁ hj := by
  obtain ⟨e,he,hc,hover,allQ⟩ := H
  refine ⟨e,he,hc,hover,?_⟩
  intro Q _ v hext hs V₀ h hv
  obtain ⟨act,q,P,f⟩ := allQ v hext hs h hv
  letI := act
  refine ⟨act,q,P,?_⟩
  intro a hd
  obtain ⟨existsD,chooseD⟩ := f a hd
  refine ⟨existsD,?_⟩
  intro δ hδ L₀
  exact AuxiliaryLimits.sublevels P.parts (oldUnits R₁ hj).chars _ D₁ (primaryUnits R₁ X)
    L₀ (chooseD δ hδ L₀) P.positive Panel.variable_pgroup

end LocalIndices.Roster
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.SplitControl.full


end


-- AnyRawFlags
section




/-! # Raw flag maps on the two independent-depth ordinary subgroups -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 54000000
set_option synthInstance.maxHeartbeats 2400000
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical Isobaric Dwork.Hecke
open PositiveBG PositiveBG.AtCoefficient Adeles Isobaric.Chamber
open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.Coefficients
open BUFM.Diagonal Jacquet CompactPoints Common Control.Cover PositiveBG.PlaceRing
open Iwahori.Alcove BUFM.PositiveBG.OrdinaryGroup
universe u
variable {K : Type u} [Field K] [NumberField K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [LinearOrder ι]
    {ρ : GK K →* Point d ν} {p : ℕ} [Fact p.Prime]
    {F : Type u} [Field F] {V₀ : Set (Place K)}
    {T : Type u} {L : Catalogue S T} {b₀ : ℕ}
    {D₀ : Curves.Valuation.{u} p}
    [Algebra D₀.D F] {z₀ : ℂ ≃+* F}
    {X : FullSpace L p b₀ ι D₀.D}
    [DecidableEq X.WeightIndex] {S₀ : X.Directions} {τ₀ : X.WeightIndex → D₀.Dˣ}
namespace UnitScalars.DeepAxes
variable {D₁ : ∀ k, UnitScalars S₀ τ₀ k} {j : ℕ} {r : LocalUnits X}
    {W : X.s → Panel.Place.{u}} {hj : OldDepth X j}
    {A : Type u}
    {Y₀ J : Type u}
    {T₀ : CompactPoints A} {U₀ : Subgroup T₀.H} {P₀ : Adeles.Level A Y₀}
    {R₀ : Representatives A (GoodIndex ρ V₀)}
    {W₁ : J → Panel.Place.{u}}
    [MulAction (primary X).GroupAt A] [MulAction (Panel.ProductGroup W ι) A]
    [MulAction (Panel.ProductGroup W₁ ι) A]
    {q : T₀.Part (Panel.ProductGroup W₁ ι)}
    {c₀ : T₀.Part (primary X).GroupAt} {o : T₀.Part (Panel.ProductGroup W ι)}
    {w₀ : (primary X).Shape} {v₀ : X.t}
    [CharZero F] {W' : T₀.SmoothPieces F}
open scoped Classical
open BUFM.Control.FixedDepth BUFM.Control.FixedDepth.AnyAux
variable {s₁ : X.t → ℕ} {hs₁ : ∀ v, 0 < s₁ v}


open BUFM.PositiveBG.PlaceRing.UnitLevel
variable (B : ThreeParts q c₀ o (lower X hs₁) (Panel.hyperspecial W₁ ι)
      (Panel.iw W ι) U₀ R₀ P₀)
    (C : Panel.Characters hj.params W)
    {Δ : Type u} [CommGroup Δ] [Finite Δ] (δ : Panel.iw W₁ ι →* Δ)
    (D₁ : ∀ k, UnitScalars S₀ τ₀ k) (r : LocalUnits X)
    (L₀ : GoodLabels (GoodIndex ρ V₀) D₀.D)



variable [Fintype J] {M N : Type u} {P' : Adeles.Level A M} {Q' : Adeles.Level A N}
    {Γ₀ : Type u} [CommGroup Γ₀] {U' : Subgroup T₀.H} {χ₀ : U' →* Γ₀}
    {m b : X.t → ℕ}

omit [DecidableEq X.WeightIndex] in
theorem raw_flags
    (hb : ∀ v, 0 < b v) (hmb : ∀ v, m v ≤ b v)
    (hq : Nonempty J → ∀ g ∈ T₀.Γ, q.proj g = 1 → g = 1)
    (hv : ∀ k, p^b₀ ∣ Nat.card (W₁ k).K - 1)
    (dc : T₀.DiagonalCoordinates p b₀ ι χ₀)
    (hi : raisedAt hb c₀ U₀ ≤ U')
    (l : T₀.At P' (ordinaryGroupAt c₀ (oldOnly B C) hb hmb))
    (x : T₀.At Q' (ordinaryGroupAt c₀ (oldIwahori B C) hb hmb)) :
    RawFlags p (Panel.ProductGroup W₁ ι) (Panel.Flags W₁ ι) P' Q' := by
  let H := ordinaryGroupAt c₀ (oldOnly B C) hb hmb
  have hin : H ≤ raisedAt hb c₀ U₀ := fun _ hu ↦
    ⟨included (T:=T₀) (χ:=oldOnly B C) rfl hu.1,integralShape_le hb hmb hu.2⟩
  have hq' : ordinaryGroupAt c₀ (oldIwahori B C) hb hmb =
      q.refineAt H (Panel.iw W₁ ι) := by
    dsimp only [ordinaryGroupAt]
    rw [(away_kernels B C (1 : Panel.iw W₁ ι →* PUnit.{u+1})).2]
    ext g
    exact ⟨fun d ↦ ⟨⟨d.1.1,d.2⟩,d.1.2⟩,fun d ↦ ⟨⟨d.1.1,d.2⟩,d.1.2⟩⟩
  have hx : ∃ V, Box q H (Panel.hyperspecial W₁ ι) V := by
    dsimp only [H,ordinaryGroupAt]
    rw [oldOnly_kernel B C]
    exact ⟨_,((box_of_isolates B.auxiliary).refineAway B.fe _).refineAway B.ce _⟩
  obtain ⟨V,hV⟩ := hx
  rw [hq'] at x
  exact raw_geometric dc (hin.trans hi) hV hq hv l x

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.raw_flags

end


-- AnyRawEventual
section


/-! # Simultaneous freeness and both raw flag splittings for large lower depth -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 54000000
set_option synthInstance.maxHeartbeats 2400000
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module IsLocalRing Polar Control Spherical Isobaric Dwork.Hecke
open PositiveBG PositiveBG.AtCoefficient Adeles Isobaric.Chamber
open TameGeometry Catalogue Catalogue.FullSpace Ordinary Patch.Coefficients
open BUFM.Diagonal Jacquet CompactPoints Common Control.Cover PositiveBG.PlaceRing
open Iwahori.Alcove BUFM.PositiveBG.OrdinaryGroup
universe u
variable {K : Type u} [Field K] [NumberField K] {ι Z : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [LinearOrder ι]
    {ρ : GK K →* Point d ν} {p : ℕ} [Fact p.Prime]
    {F : Type u} [Field F] {V₀ : Set (Place K)}
    {T : Type u} {L : Catalogue S T} {b₀ : ℕ}
    {D₀ : Curves.Valuation.{u} p}
    [Algebra D₀.D F] {z₀ : ℂ ≃+* F}
    {X : FullSpace L p b₀ ι D₀.D}
    [DecidableEq X.WeightIndex] {S₀ : X.Directions} {τ₀ : X.WeightIndex → D₀.Dˣ}
namespace UnitScalars.DeepAxes
variable {D₁ : ∀ k, UnitScalars S₀ τ₀ k} {j : ℕ} {r : LocalUnits X}
    {W : X.s → Panel.Place.{u}} {hj : OldDepth X j}
    {A : Type u}
    {Y₀ J : Type u}
    {T₀ : CompactPoints A} {U₀ : Subgroup T₀.H} {P₀ : Adeles.Level A Y₀}
    {R₀ : Representatives A (GoodIndex ρ V₀)}
    {W₁ : J → Panel.Place.{u}}
    [MulAction (primary X).GroupAt A] [MulAction (Panel.ProductGroup W ι) A]
    [MulAction (Panel.ProductGroup W₁ ι) A]
    {q : T₀.Part (Panel.ProductGroup W₁ ι)}
    {c₀ : T₀.Part (primary X).GroupAt} {o : T₀.Part (Panel.ProductGroup W ι)}
    {w₀ : (primary X).Shape} {v₀ : X.t}
    [CharZero F] {W' : T₀.SmoothPieces F}
open scoped Classical
open BUFM.Control.FixedDepth BUFM.Control.FixedDepth.AnyAux
variable {s₁ : X.t → ℕ} {hs₁ : ∀ v, 0 < s₁ v}


open BUFM.PositiveBG.PlaceRing.UnitLevel
variable (B : ThreeParts q c₀ o (lower X hs₁) (Panel.hyperspecial W₁ ι)
      (Panel.iw W ι) U₀ R₀ P₀)
    (C : Panel.Characters hj.params W)
    {Δ : Type u} [CommGroup Δ] (δ : Panel.iw W₁ ι →* Δ)
    (D₁ : ∀ k, UnitScalars S₀ τ₀ k) (r : LocalUnits X)
    (L₀ : GoodLabels (GoodIndex ρ V₀) D₀.D)


open Filter
variable [Fintype J] [DecidableEq X.s]

/-- At each fixed diagonal depth, this holds at all sufficiently large
lower depths on precisely the three given adelic quotients. -/
def RawEventually : Prop :=
  ∀ (m : X.t → ℕ), ∀ᶠ b : X.t → ℕ in atTop,
    ∃ (hb : ∀ v, 0 < b v) (hmb : ∀ v, m v ≤ b v),
      FreeAt c₀ (awayWith B C δ) hb hmb ∧
      FreeAt c₀ (oldIwahori B C) hb hmb ∧
      FreeAt c₀ (oldOnly B C) hb hmb ∧
      RawFlags p (Panel.ProductGroup W₁ ι) (Panel.Flags W₁ ι)
        (projection T₀ (ordinaryGroupAt c₀ (oldOnly B C) hb hmb))
        (projection T₀ (ordinaryGroupAt c₀ (oldIwahori B C) hb hmb))

include D₁ r in
theorem FreeEventually.raw
    (hb : PrimaryBase X c₀ o v₀)
    (hq : Nonempty J → ∀ g ∈ T₀.Γ, q.proj g = 1 → g = 1)
    (hv : ∀ k, p^b₀ ∣ Nat.card (W₁ k).K - 1)
    (l : FreeEventually B C δ) :
    RawEventually B C δ := by
  obtain ⟨s,hs,_,u,hu⟩ := select D₁ 0 r C v₀ s₁ hb.over hb.bound
  have H := u.diagonal_test hs B hu hb.faithful
  intro m
  filter_upwards [l m,eventually_ge_atTop s] with b hfree hsb
  obtain ⟨hpos,hmb,hY,hX,hL⟩ := hfree
  have hi : raisedAt hpos c₀ U₀ ≤ raisedAt hs c₀ U₀ :=
    fun _ hx ↦ ⟨hx.1,(deeper (frames X) hs hpos hsb).inclusion hx.2⟩
  exact ⟨hpos,hmb,hY,hX,hL,raw_flags B C hpos hmb hq hv H hi hL.1 hX.1⟩

omit [DecidableEq X.s] [DecidableEq X.WeightIndex] in
theorem RawEventually.free
    (l : RawEventually B C δ) : FreeEventually B C δ := by
  intro m
  filter_upwards [l m] with b h
  obtain ⟨hb,hmb,hY,hX,hL,_⟩ := h
  exact ⟨hb,hmb,hY,hX,hL⟩

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.FreeEventually.raw
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.RawEventually.free

end
