import CoreBatch10637
import AnyGlobalDiamond
import CoreBatch10579
import CoreBatch10577


-- AnyAuxPaired
section



/-! # Both transfers on one family of orbit levels and actual congruence cuts -/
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

/-- The same three systems support the auxiliary diagonal quotient for
every i and the two split flag maps for every sufficiently large i. The
bound is uniform over labels, retained quotients and choices of sites. -/
def PairedSublevels (e : MvPowerSeries X.WeightIndex D₀.D ≃+* BUFM.InverseBases.Coordinates.weights D₀.D X.WeightIndex p)
    (hc : ∀ v, Compared X v) (hover : ∀ v : X.t, Primes.below (L.primes v).val = p) : Prop :=
  ∃ (t : ℕ → X.t → ℕ) (ht : ∀ i v, 0 < t i v) (h : ∀ i, DeepAxes D₁ i r (t i)),
    (∀ i v, s₁ v ≤ t i v) ∧ (∀ i v, i ≤ t i v) ∧ (∀ i v, t i v ≤ t (i+1) v) ∧
    (∀ i, DiamondAt B C δ D₁ r (h i) (ht i)) ∧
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

theorem AllSublevels.paired
    (hb : PrimaryBase X c₀ o v₀)
    (reps : Lists (allFactors (primary X).N) (primary X).s R₀.positive)
    (hq : Nonempty J → ∀ g ∈ T₀.Γ, q.proj g = 1 → g = 1)
    (hv : ∀ k, p^b₀ ∣ Nat.card (W₁ k).K - 1)
    (l : AllSublevels B C δ D₁ r L₀ e hc hover) :
    PairedSublevels B C δ D₁ r L₀ e hc hover := by
  obtain ⟨t,ht,h,hstart,hpow,hle,flags,sublevels⟩ :=
    AllSublevels.splittings B C δ D₁ r L₀ hb reps hq hv l
  exact ⟨t,ht,h,hstart,hpow,hle,fun i ↦ diamond_at B C δ D₁ r (h i) (ht i) reps,
    flags,sublevels⟩

omit [DecidableEq X.s] in
theorem PairedSublevels.sublevels
    (l : PairedSublevels B C δ D₁ r L₀ e hc hover) :
    AllSublevels B C δ D₁ r L₀ e hc hover := by
  obtain ⟨t,ht,h,hstart,hpow,hle,_,_,sublevels⟩ := l
  exact ⟨t,ht,h,hstart,hpow,hle,sublevels⟩

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.AllSublevels.paired
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.PairedSublevels.sublevels

end


-- AnyCoherentPaired
section



/-! # Simultaneous lower depth comparisons and cofinal systems on the paired towers -/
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

def CoherentPaired (e : MvPowerSeries X.WeightIndex D₀.D ≃+* BUFM.InverseBases.Coordinates.weights D₀.D X.WeightIndex p)
    (hc : ∀ v, Compared X v) (hover : ∀ v : X.t, Primes.below (L.primes v).val = p) : Prop :=
  ∃ (t : ℕ → X.t → ℕ) (ht : ∀ i v, 0 < t i v) (h : ∀ i, DeepAxes D₁ i r (t i)),
    (∀ i v, s₁ v ≤ t i v) ∧ (∀ i v, i ≤ t i v) ∧ (∀ i v, t i v ≤ t (i+1) v) ∧
    (∀ i, DiamondAt B C δ D₁ r (h i) (ht i)) ∧
    (∃ n, ∀ i, n ≤ i → SplitsAt B C D₁ r (h i) (ht i)) ∧
    let N := fun i ↦ o.refineAt (c₀.refineAt U₀ (allFactors ((h i).level (ht i)).K))
      (kernelGroup (C.levels ι).oldMap)
    CoherentLimit (c₀:=c₀) (R₀:=R₀) s₁ e hc hover (awayWith B C δ) (fun i ↦ q.refineAt (N i) (kernelGroup δ)) r ht h L₀ ∧
    CoherentLimit (c₀:=c₀) (R₀:=R₀) s₁ e hc hover (oldIwahori B C) (fun i ↦ q.refineAt (N i) (Panel.iw W₁ ι)) r ht h L₀ ∧
    CoherentLimit (c₀:=c₀) (R₀:=R₀) s₁ e hc hover (oldOnly B C) N r ht h L₀

variable {e : MvPowerSeries X.WeightIndex D₀.D ≃+* BUFM.InverseBases.Coordinates.weights D₀.D X.WeightIndex p}
    {hc : ∀ v, Compared X v} {hover : ∀ v : X.t, Primes.below (L.primes v).val = p}

omit [DecidableEq X.s] in
theorem PairedSublevels.coherent
    (l : PairedSublevels B C δ D₁ r L₀ e hc hover)
    (reps : Lists (allFactors (primary X).N) (primary X).s R₀.positive)
    (hp : IsPGroup p Δ) :
    CoherentPaired B C δ D₁ r L₀ e hc hover := by
  obtain ⟨t,ht,h,hstart,hpow,hle,diamond,flags,hY,_,hX,_,hL,_⟩ := l
  obtain ⟨aY,aX,aL⟩ := away_three B C δ
  have ho : IsPGroup p (oldGroup X j) := Cover.power_diagonal
  exact ⟨t,ht,h,hstart,hpow,hle,diamond,flags,
    hY.coherent aY reps (Cover.power_product ho hp),
    hX.coherent aX reps ho,hL.coherent aL reps ho⟩

omit [DecidableEq X.s] in
theorem CoherentPaired.sublevels
    (l : CoherentPaired B C δ D₁ r L₀ e hc hover) :
    PairedSublevels B C δ D₁ r L₀ e hc hover := by
  obtain ⟨t,ht,h,hstart,hpow,hle,diamond,flags,hY,hX,hL⟩ := l
  exact ⟨t,ht,h,hstart,hpow,hle,diamond,flags,
    hY.orbit,hY.sublevels,hX.orbit,hX.sublevels,hL.orbit,hL.sublevels⟩

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.PairedSublevels.coherent
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.CoherentPaired.sublevels

end


-- AnyAuxOrdinaryAt
section



/-! # Simultaneous flag splittings on all lower ordinary levels -/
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

variable {e : MvPowerSeries X.WeightIndex D₀.D ≃+* BUFM.InverseBases.Coordinates.weights D₀.D X.WeightIndex p}
    {hc : ∀ v, Compared X v} {hover : ∀ v : X.t, Primes.below (L.primes v).val = p}


attribute [local instance] finite_unitDelta

/-- Split pullback and split flag trace on the two prescribed double
coset sets, with actual good and ordinary operators and actual shifts. -/
def OrdinaryFlagsAt {m b : X.t → ℕ} (hb : ∀ v, 0 < b v) (hmb : ∀ v, m v ≤ b v)
    (s : Panel.Flags W₁ ι → Panel.ProductGroup W₁ ι) : Prop :=
  let L' := ordinaryGroupAt c₀ (oldOnly B C) hb hmb
  let X' := ordinaryGroupAt c₀ (oldIwahori B C) hb hmb
  T₀.At (projection T₀ L') L' ∧ T₀.At (projection T₀ X') X' ∧
    LocalizedFlags (UnitDelta X m × oldGroup X j) R₀ L₀
      (projection T₀ L') (projection T₀ X') s

/-- Here b ranges over all admissible positive depths, independently
of the auxiliary power levels used to construct the inverse limit. -/
def OrdinaryFlags : Prop :=
  ∀ (m b : X.t → ℕ) (hb : ∀ v, 0 < b v) (hmb : ∀ v, m v ≤ b v),
    (∀ v, s₁ v ≤ b v) → ∃ s, OrdinaryFlagsAt B C L₀ hb hmb s

variable {N M : ℕ → Subgroup T₀.H}
    {t : ℕ → X.t → ℕ} {ht : ∀ i v, 0 < t i v} {h : ∀ i, DeepAxes D₁ i r (t i)}

/- At a fixed high power level the same translations work for every
lower depth and every retained system of congruence quotients. -/
omit [DecidableEq X.s] in
theorem SplitsAt.ordinary_window {i : ℕ}
    (f : SplitsAt B C D₁ r (h i) (ht i))
    (l : CoherentLimit (c₀:=c₀) (R₀:=R₀) s₁ e hc hover (oldOnly B C) N r ht h L₀)
    (x : CoherentLimit (c₀:=c₀) (R₀:=R₀) s₁ e hc hover (oldIwahori B C) M r ht h L₀) :
    ∃ s, ∀ (m : X.t → ℕ), (∀ v, m v ≤ i) → ∀ (b : X.t → ℕ)
      (hb : ∀ v, 0 < b v) (hmb : ∀ v, m v ≤ b v),
      (∀ v, s₁ v ≤ b v) → (∀ v, b v ≤ t i v) → OrdinaryFlagsAt B C L₀ hb hmb s := by
  obtain ⟨hl,al,l₀⟩ := l
  obtain ⟨hx,ax,x₀⟩ := x
  letI : ∀ i, MulAction (actionGroup X i j) (Orbit T₀ (N i)) := al
  letI : ∀ i, MulAction (actionGroup X i j) (Orbit T₀ (M i)) := ax
  letI : ∀ i, Fintype (Orbit T₀ (N i)) := fun i ↦ @Fintype.ofFinite _ (hl i).finite
  letI : ∀ i, Fintype (Orbit T₀ (M i)) := fun i ↦ @Fintype.ofFinite _ (hx i).finite
  letI : ∀ i, DecidableEq (Orbit T₀ (N i)) := fun _ ↦ Classical.typeDecidableEq _
  letI : ∀ i, DecidableEq (Orbit T₀ (M i)) := fun _ ↦ Classical.typeDecidableEq _
  obtain ⟨S',_,dl,hd,_,_,U,hu,_⟩ := l₀
  obtain ⟨S'',_,dx,he,_,_,V,hv,_⟩ := x₀
  obtain ⟨F,g,_,a⟩ := f (hd i) (he i)
  obtain ⟨s,hs⟩ := g.translated
  refine ⟨s,?_⟩
  intro m hi b hb hmb hsb hbt
  obtain ⟨u₀,u⟩ := (hu i m hi).1 b hb hmb hsb hbt
  obtain ⟨v₀,v⟩ := (hv i m hi).1 b hb hmb hsb hbt
  exact ⟨u₀,v₀,descend_flags g hs
    (a L₀ (toLocal_onto (D₁:=D₁) (r:=r) hc hover hi) (U i m hi) (V i m hi)) u v⟩

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.SplitsAt.ordinary_window

end


-- AnyPairedSplit
section



/-! # The two maps between the three ordinary towers on each split support -/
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
def PairedSplitControl (D : Roster L ι J) (sp : ∀ z : FixedPlace N, Completions.SplitAt J z.z.v)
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
          PairedSublevels P.parts (oldUnits R₁ hj).chars
            (Panel.variableRetained (L:=fun k ↦ panel (v k)) (a:=a) δ ι)
            D₁ (primaryUnits R₁ X) L₀ e hc hover


theorem FullSplitControl.paired {R₁ : ReciprocitySystem.{u}} {hj : OldDepth X l}
    {v₀ : X.t} (hb : PrimaryBase X (D.c X) (D.o X) v₀)
    (H : D.FullSplitControl sp F R₁ D₁ hj) : D.PairedSplitControl sp F R₁ D₁ hj := by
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
  have dep := residue_depth v a b₀ hd
  have base : ∀ k, p^b₀ ∣ Nat.card (panel (v k)).K - 1 := fun k ↦
    dvd_trans (pow_dvd_pow p (Nat.le_add_left b₀ (a k))) (dep k)
  exact AllSublevels.paired P.parts (oldUnits R₁ hj).chars _ D₁ (primaryUnits R₁ X)
    L₀ hb P.positive P.faithful base (chooseD δ hδ L₀)

end LocalIndices.Roster
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.FullSplitControl.paired



end


-- AnyPairedCoherent
section




/-! # The same cuts for all levels, both maps and the inverse limit -/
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
def CoherentSplitControl (D : Roster L ι J) (sp : ∀ z : FixedPlace N, Completions.SplitAt J z.z.v)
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
          FreeEventually P.parts (oldUnits R₁ hj).chars
            (Panel.variableRetained (L:=fun k ↦ panel (v k)) (a:=a) δ ι) ∧
          CoherentPaired P.parts (oldUnits R₁ hj).chars
            (Panel.variableRetained (L:=fun k ↦ panel (v k)) (a:=a) δ ι)
            D₁ (primaryUnits R₁ X) L₀ e hc hover


theorem PairedSplitControl.coherent {R₁ : ReciprocitySystem.{u}} {hj : OldDepth X l}
    (H : D.PairedSplitControl sp F R₁ D₁ hj) : D.CoherentSplitControl sp F R₁ D₁ hj := by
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
  have chosen := chooseD δ hδ L₀
  have a₀ := PairedSublevels.sublevels P.parts (oldUnits R₁ hj).chars _ D₁ (primaryUnits R₁ X)
    L₀ chosen
  exact ⟨AllSublevels.free_eventually P.parts (oldUnits R₁ hj).chars _ D₁ (primaryUnits R₁ X)
    L₀ a₀,PairedSublevels.coherent P.parts (oldUnits R₁ hj).chars _ D₁ (primaryUnits R₁ X)
    L₀ chosen P.positive Panel.variable_pgroup⟩

end LocalIndices.Roster
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.PairedSplitControl.coherent

end


-- AnyAuxOrdinary
section


/-! # Split summation at all prescribed ordinary levels on the coherent towers -/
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

variable {e : MvPowerSeries X.WeightIndex D₀.D ≃+* BUFM.InverseBases.Coordinates.weights D₀.D X.WeightIndex p}
    {hc : ∀ v, Compared X v} {hover : ∀ v : X.t, Primes.below (L.primes v).val = p}


attribute [local instance] finite_unitDelta

/- Representatives can be fixed simultaneously for any finite rectangle
of lower levels. A single upper bound b₀ controls the triangular depth
and, through m ≤ b, all the diagonal levels. -/
omit [DecidableEq X.s] in
theorem CoherentPaired.ordinary_bounded
    (l : CoherentPaired B C δ D₁ r L₀ e hc hover) (b₀ : X.t → ℕ) :
    ∃ s, ∀ (m b : X.t → ℕ) (hb : ∀ v, 0 < b v) (hmb : ∀ v, m v ≤ b v),
      (∀ v, s₁ v ≤ b v) → (∀ v, b v ≤ b₀ v) → OrdinaryFlagsAt B C L₀ hb hmb s := by
  obtain ⟨t,ht,h,_,hpow,_,_,⟨n,hn⟩,_,x,a⟩ := l
  obtain ⟨k,hk⟩ := (Set.finite_range b₀).bddAbove
  let i := max k n
  have lt (v : X.t) : b₀ v ≤ i := (hk (Set.mem_range_self v)).trans (le_max_left _ _)
  obtain ⟨s,hs⟩ := SplitsAt.ordinary_window B C D₁ r L₀ (hn i (le_max_right _ _)) a x
  refine ⟨s,?_⟩
  intro m b hb hmb hsb hbb
  have hbi (v : X.t) : b v ≤ i := (hbb v).trans (lt v)
  exact hs m (fun v ↦ (hmb v).trans (hbi v)) b hb hmb hsb
    (fun v ↦ (hbi v).trans (hpow i v))

omit [DecidableEq X.s] in
theorem CoherentPaired.ordinary_flags
    (l : CoherentPaired B C δ D₁ r L₀ e hc hover) : OrdinaryFlags B C L₀ := by
  intro m b hb hmb hsb
  obtain ⟨s,hs⟩ := CoherentPaired.ordinary_bounded B C δ D₁ r L₀ l b
  exact ⟨s,hs m b hb hmb hsb (fun _ ↦ le_rfl)⟩

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.CoherentPaired.ordinary_bounded
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.CoherentPaired.ordinary_flags

end


-- AnyPairedIntegral
section




/-! # The integral and localized assertions at all split auxiliary supports -/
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
def IntegralSplitControl (D : Roster L ι J) (sp : ∀ z : FixedPlace N, Completions.SplitAt J z.z.v)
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
          RawEventually P.parts (oldUnits R₁ hj).chars
            (Panel.variableRetained (L:=fun k ↦ panel (v k)) (a:=a) δ ι) ∧
          OrdinaryFlags P.parts (oldUnits R₁ hj).chars L₀ ∧
          CoherentPaired P.parts (oldUnits R₁ hj).chars
            (Panel.variableRetained (L:=fun k ↦ panel (v k)) (a:=a) δ ι)
            D₁ (primaryUnits R₁ X) L₀ e hc hover


theorem CoherentSplitControl.integral {R₁ : ReciprocitySystem.{u}} {hj : OldDepth X l}
    {v₀ : X.t} (hb : PrimaryBase X (D.c X) (D.o X) v₀)
    (H : D.CoherentSplitControl sp F R₁ D₁ hj) : D.IntegralSplitControl sp F R₁ D₁ hj := by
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
  obtain ⟨hf,ht⟩ := chooseD δ hδ L₀
  have dep := residue_depth v a b₀ hd
  have base : ∀ k, p^b₀ ∣ Nat.card (panel (v k)).K - 1 := fun k ↦
    dvd_trans (pow_dvd_pow p (Nat.le_add_left b₀ (a k))) (dep k)
  exact ⟨FreeEventually.raw (B:=P.parts) (C:=(oldUnits R₁ hj).chars) (δ:=_) (D₁:=D₁) (r:=primaryUnits R₁ X) hb P.faithful base hf,CoherentPaired.ordinary_flags P.parts (oldUnits R₁ hj).chars _
    D₁ (primaryUnits R₁ X) L₀ ht,ht⟩

end LocalIndices.Roster
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CoherentSplitControl.integral


end


-- AnyUnitEvery
section



/-! # All split supports and lower depths on one spectral catalogue -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 48000000
set_option synthInstance.maxHeartbeats 2200000
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
open UnitScalars UnitScalars.DeepAxes Isobaric Isobaric.Chamber PositiveBG.AtCoefficient Dwork.Hecke Spherical
open TameGeometry Ordinary Patch.IntegralModel Patch.Coefficients Patch.IntegralHecke Patch.RawRing Control.Cover SinglePlace
open scoped Classical
universe u

variable (D : DefiniteCatalogue.{u})
def everySplitDepth (R₁ : ReciprocitySystem.{u}) (R₂ : LocalWeil.Reciprocity R₁)
    {E : Arithmetic.{u}} (B : Definite.BorelTheorem E) : Prop :=
  ∀ {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    {ι Z R T : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι] [Group Z] [Field R] [Fintype T]
    {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Rˣ} {ρ : GK K →* Point d ν}
    {S : Set (Place K)} {L : Catalogue S T} {p : ℕ} [Fact p.Prime]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {ψ : Z →* V.Dˣ}
    (J : FieldView K K') {ℓ : ℕ}, ∀ (hp : PositiveField J ρ) (ha : Admissible J S ℓ),
    let W := Definite.standard B L ha ι
    ∀ (hs : ContainsP S p) (B₀ : Primes.Ground L p ρ)
    {κ : ℤ_[p] →+* V.D} {θ : GK K →* V.Dˣ}, Tate.Normalization κ ρ ψ θ →
    ∀ c : Coefficient.Comparison V.D,
      letI := Valued.mk' c.A.valuation
      ∃ A', W.SpectralInputs A' (D.components J ι) R₂ B₀ κ c.j (fun _ e ↦ c.atPrime e) ∧
      ∀ {b l : ℕ} (a : PositiveBG.LocalParameters L p b l ι V.D)
        [DecidableEq (a.space E).WeightIndex] {S₀ : (a.space E).Directions}
        {τ₀ : (a.space E).WeightIndex → V.Dˣ} {D₁ : ∀ k, UnitScalars S₀ τ₀ k},
        Ready S₀ τ₀ D₁ κ θ → ∀ {j : ℕ} (hj : OldDepth (a.space E) j)
          (N : Marking L p ρ (E.primes K p) (FieldLevel.finite L) ∅),
            W.FullSplitControl (N:=N) (LocalIndices.split hp ha hs) (Coefficient.Closure V.D) R₁ D₁ hj

variable {D} {E : Arithmetic.{u}} {R₁ : ReciprocitySystem.{u}} {B : Definite.BorelTheorem E}

theorem everySplitLevel.full {R₂ : LocalWeil.Reciprocity R₁}
    (h : D.everySplitLevel R₁ R₂ B) : D.everySplitDepth R₁ R₂ B := by
  intro K K' _ _ _ _ _ ι Z R T _ _ _ _ _ _ P d ν ρ S L p _ V _ ψ J ℓ hp ha
  intro W hs B₀ κ θ ht c
  letI := Valued.mk' c.A.valuation
  obtain ⟨A',hA,f⟩ := h J hp ha hs B₀ ht c
  refine ⟨A',hA,?_⟩
  intro b l a _ S₀ τ₀ D₁ hr j hj N
  exact LocalIndices.Roster.SplitControl.full W (LocalIndices.split hp ha hs) (f a hr hj N)

end BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue
end
#check @BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue.spectral.everySplitLevel
#check @BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue.everySplitLevel.full
#print axioms BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue.everySplitLevel.full

end


-- AnyPairedEvery
section



/-! # Eventual freeness, both flag maps and one family of congruence cuts -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 48000000
set_option synthInstance.maxHeartbeats 2200000
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
open UnitScalars UnitScalars.DeepAxes Isobaric Isobaric.Chamber PositiveBG.AtCoefficient Dwork.Hecke Spherical
open TameGeometry Ordinary Patch.IntegralModel Patch.Coefficients Patch.IntegralHecke Patch.RawRing Control.Cover SinglePlace
open scoped Classical
universe u

variable (D : DefiniteCatalogue.{u})
def everySplitControl (R₁ : ReciprocitySystem.{u}) (R₂ : LocalWeil.Reciprocity R₁)
    {E : Arithmetic.{u}} (B : Definite.BorelTheorem E) : Prop :=
  ∀ {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    {ι Z R T : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι] [Group Z] [Field R] [Fintype T]
    {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Rˣ} {ρ : GK K →* Point d ν}
    {S : Set (Place K)} {L : Catalogue S T} {p : ℕ} [Fact p.Prime]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {ψ : Z →* V.Dˣ}
    (J : FieldView K K') {ℓ : ℕ}, ∀ (hp : PositiveField J ρ) (ha : Admissible J S ℓ),
    let W := Definite.standard B L ha ι
    ∀ (hs : ContainsP S p) (B₀ : Primes.Ground L p ρ)
    {κ : ℤ_[p] →+* V.D} {θ : GK K →* V.Dˣ}, Tate.Normalization κ ρ ψ θ →
    ∀ c : Coefficient.Comparison V.D,
      letI := Valued.mk' c.A.valuation
      ∃ A', W.SpectralInputs A' (D.components J ι) R₂ B₀ κ c.j (fun _ e ↦ c.atPrime e) ∧
      ∀ {b l : ℕ} (a : PositiveBG.LocalParameters L p b l ι V.D)
        [DecidableEq (a.space E).WeightIndex] {S₀ : (a.space E).Directions}
        {τ₀ : (a.space E).WeightIndex → V.Dˣ} {D₁ : ∀ k, UnitScalars S₀ τ₀ k},
        Ready S₀ τ₀ D₁ κ θ → ∀ {j : ℕ} (hj : OldDepth (a.space E) j)
          (N : Marking L p ρ (E.primes K p) (FieldLevel.finite L) ∅),
            W.CoherentSplitControl (N:=N) (LocalIndices.split hp ha hs) (Coefficient.Closure V.D) R₁ D₁ hj

variable {D} {E : Arithmetic.{u}} {R₁ : ReciprocitySystem.{u}} {B : Definite.BorelTheorem E}

theorem everySplitDepth.coherent {R₂ : LocalWeil.Reciprocity R₁}
    (h : D.everySplitDepth R₁ R₂ B) : D.everySplitControl R₁ R₂ B := by
  intro K K' _ _ _ _ _ ι Z R T _ _ _ _ _ _ P d ν ρ S L p _ V _ ψ J ℓ hp ha
  intro W hs B₀ κ θ ht c
  letI := Valued.mk' c.A.valuation
  obtain ⟨A',hA,f⟩ := h J hp ha hs B₀ ht c
  refine ⟨A',hA,?_⟩
  intro b l a _ S₀ τ₀ D₁ hr j hj N
  obtain ⟨v₀⟩ := a.distinguished E hs
  have hB := W.primary_from_ready (LocalIndices.Roster.exact_support a E) hr v₀
  have hP := LocalIndices.Roster.FullSplitControl.paired W (LocalIndices.split hp ha hs)
    hB (f a hr hj N)
  exact LocalIndices.Roster.PairedSplitControl.coherent W (LocalIndices.split hp ha hs) hP

end BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue.everySplitDepth.coherent

end


-- AnyPairedEnd
section



/-! # Integral and localized flag maps in the same spectral realization -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 48000000
set_option synthInstance.maxHeartbeats 2200000
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue
open Matrix Module IsLocalRing Reduction Polar Control Adeles PositiveBG
open DescentPrime Completions PlaceRing Catalogue Catalogue.FullSpace
open UnitScalars UnitScalars.DeepAxes Isobaric Isobaric.Chamber PositiveBG.AtCoefficient Dwork.Hecke Spherical
open TameGeometry Ordinary Patch.IntegralModel Patch.Coefficients Patch.IntegralHecke Patch.RawRing Control.Cover SinglePlace
open scoped Classical
universe u

variable (D : DefiniteCatalogue.{u})
def everySplitIntegral (R₁ : ReciprocitySystem.{u}) (R₂ : LocalWeil.Reciprocity R₁)
    {E : Arithmetic.{u}} (B : Definite.BorelTheorem E) : Prop :=
  ∀ {K K' : Type u} [Field K] [Field K'] [NumberField K] [NumberField K'] [Algebra K K']
    {ι Z R T : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι] [Group Z] [Field R] [Fintype T]
    {P : ι → ι → Prop} {d : Symmetry P Z} {ν : Z →* Rˣ} {ρ : GK K →* Point d ν}
    {S : Set (Place K)} {L : Catalogue S T} {p : ℕ} [Fact p.Prime]
    {V : Curves.Valuation.{u} p} [CharZero V.D] {ψ : Z →* V.Dˣ}
    (J : FieldView K K') {ℓ : ℕ}, ∀ (hp : PositiveField J ρ) (ha : Admissible J S ℓ),
    let W := Definite.standard B L ha ι
    ∀ (hs : ContainsP S p) (B₀ : Primes.Ground L p ρ)
    {κ : ℤ_[p] →+* V.D} {θ : GK K →* V.Dˣ}, Tate.Normalization κ ρ ψ θ →
    ∀ c : Coefficient.Comparison V.D,
      letI := Valued.mk' c.A.valuation
      ∃ A', W.SpectralInputs A' (D.components J ι) R₂ B₀ κ c.j (fun _ e ↦ c.atPrime e) ∧
      ∀ {b l : ℕ} (a : PositiveBG.LocalParameters L p b l ι V.D)
        [DecidableEq (a.space E).WeightIndex] {S₀ : (a.space E).Directions}
        {τ₀ : (a.space E).WeightIndex → V.Dˣ} {D₁ : ∀ k, UnitScalars S₀ τ₀ k},
        Ready S₀ τ₀ D₁ κ θ → ∀ {j : ℕ} (hj : OldDepth (a.space E) j)
          (N : Marking L p ρ (E.primes K p) (FieldLevel.finite L) ∅),
            W.IntegralSplitControl (N:=N) (LocalIndices.split hp ha hs) (Coefficient.Closure V.D) R₁ D₁ hj

variable {D} {E : Arithmetic.{u}} {R₁ : ReciprocitySystem.{u}} {B : Definite.BorelTheorem E}

theorem everySplitControl.integral {R₂ : LocalWeil.Reciprocity R₁}
    (h : D.everySplitControl R₁ R₂ B) : D.everySplitIntegral R₁ R₂ B := by
  intro K K' _ _ _ _ _ ι Z R T _ _ _ _ _ _ P d ν ρ S L p _ V _ ψ J ℓ hp ha
  intro W hs B₀ κ θ ht c
  letI := Valued.mk' c.A.valuation
  obtain ⟨A',hA,f⟩ := h J hp ha hs B₀ ht c
  refine ⟨A',hA,?_⟩
  intro b l a _ S₀ τ₀ D₁ hr j hj N
  obtain ⟨v₀⟩ := a.distinguished E hs
  have hB := W.primary_from_ready (LocalIndices.Roster.exact_support a E) hr v₀
  exact LocalIndices.Roster.CoherentSplitControl.integral W (LocalIndices.split hp ha hs)
    hB (f a hr hj N)

end BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue.everySplitControl.integral


end


-- AnyRawOvergroups
section


/-! # All away levels between the diagonal kernel and the upper Iwahori -/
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



variable [Fintype J] {M N : Type u} {P' : Adeles.Level A M} {Q' : Adeles.Level A N}
    {Γ₀ : Type u} [CommGroup Γ₀] {U' : Subgroup T₀.H} {χ₀ : U' →* Γ₀}
    {m b : X.t → ℕ}

/-- The omitted or partly retained old and primary diagonal conditions
may also be imposed jointly. No factorization of the chosen quotient is
required, and the lower depth is unchanged. -/
def AllAwayFlags (hb : ∀ v, 0 < b v) (hmb : ∀ v, m v ≤ b v) : Prop :=
  ∀ H : Subgroup T₀.H, ordinaryGroupAt c₀ (oldOnly B C) hb hmb ≤ H →
    H ≤ raisedAt hb c₀ U₀ →
    let L := q.refineAt H (Panel.iw W₁ ι)
    T₀.At (projection T₀ H) H ∧ T₀.At (projection T₀ L) L ∧
    RawFlags p (Panel.ProductGroup W₁ ι) (Panel.Flags W₁ ι) (projection T₀ H) (projection T₀ L)

omit [DecidableEq X.WeightIndex] in
theorem all_away_flags
    (hb : ∀ v, 0 < b v) (hmb : ∀ v, m v ≤ b v)
    (hq : Nonempty J → ∀ g ∈ T₀.Γ, q.proj g = 1 → g = 1)
    (hv : ∀ k, p^b₀ ∣ Nat.card (W₁ k).K - 1)
    (dc : T₀.DiagonalCoordinates p b₀ ι χ₀)
    (hi : raisedAt hb c₀ U₀ ≤ U')
    (x : FreeAt c₀ (oldIwahori B C) hb hmb) :
    AllAwayFlags B C hb hmb := by
  intro H hH hB L
  have hL : ordinaryGroupAt c₀ (oldIwahori B C) hb hmb ≤ L := by
    dsimp only [ordinaryGroupAt]
    rw [(away_kernels B C (1 : Panel.iw W₁ ι →* PUnit.{u+1})).2]
    exact fun _ hz ↦ ⟨hH ⟨hz.1.1,hz.2⟩,hz.1.2⟩
  have hl : L ≤ H := inf_le_left
  have hu : H ≤ U₀ := hB.trans inf_le_left
  have opL : IsOpen (L : Set T₀.H) := Subgroup.isOpen_mono hL x.1.opn
  have opH : IsOpen (H : Set T₀.H) := Subgroup.isOpen_mono hl opL
  have atH : T₀.At (projection T₀ H) H :=
    At.from_cosets _ opH (B.base.compact.of_isClosed_subset (H.isClosed_of_isOpen opH) hu)
  have atL : T₀.At (projection T₀ L) L :=
    At.from_cosets _ opL (atH.compact.of_isClosed_subset (L.isClosed_of_isOpen opL) hl)
  have isol : q.factorMap.Isolates H (Panel.hyperspecial W₁ ι) := by
    refine ⟨?_,fun z hz ↦ B.auxiliary.exit z (hu hz)⟩
    intro g hg
    apply hH
    dsimp only [ordinaryGroupAt]
    rw [oldOnly_kernel B C]
    refine ⟨⟨B.auxiliary.enter g hg,?_⟩,?_⟩
    · change o.proj (q.incl g) ∈ kernelGroup (C.levels ι).oldMap
      rw [B.fe g]
      exact Subgroup.one_mem _
    change c₀.proj (q.incl g) ∈ allFactors (integralShape X hb hmb).K
    rw [B.ce g]
    exact Subgroup.one_mem _
  exact ⟨atH,atL,raw_geometric dc (hB.trans hi) (box_of_isolates isol) hq hv atH atL⟩

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.all_away_flags

end


-- AnyRawEveryAway
section


/-! # One depth bound for all the intermediate away levels -/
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
def RawEveryAway : Prop :=
  ∀ (m : X.t → ℕ), ∀ᶠ b : X.t → ℕ in atTop,
    ∃ (hb : ∀ v, 0 < b v) (hmb : ∀ v, m v ≤ b v),
      FreeAt c₀ (awayWith B C δ) hb hmb ∧
      FreeAt c₀ (oldIwahori B C) hb hmb ∧
      FreeAt c₀ (oldOnly B C) hb hmb ∧
      AllAwayFlags B C hb hmb ∧
      RawFlags p (Panel.ProductGroup W₁ ι) (Panel.Flags W₁ ι)
        (projection T₀ (ordinaryGroupAt c₀ (oldOnly B C) hb hmb))
        (projection T₀ (ordinaryGroupAt c₀ (oldIwahori B C) hb hmb))

include D₁ r in
theorem RawEventually.all_away
    (hb : PrimaryBase X c₀ o v₀)
    (hq : Nonempty J → ∀ g ∈ T₀.Γ, q.proj g = 1 → g = 1)
    (hv : ∀ k, p^b₀ ∣ Nat.card (W₁ k).K - 1)
    (l : RawEventually B C δ) :
    RawEveryAway B C δ := by
  obtain ⟨s,hs,_,u,hu⟩ := select D₁ 0 r C v₀ s₁ hb.over hb.bound
  have H := u.diagonal_test hs B hu hb.faithful
  intro m
  filter_upwards [l m,eventually_ge_atTop s] with b hfree hsb
  obtain ⟨hpos,hmb,hY,hX,hL,hraw⟩ := hfree
  have hi : raisedAt hpos c₀ U₀ ≤ raisedAt hs c₀ U₀ :=
    fun _ hx ↦ ⟨hx.1,(deeper (frames X) hs hpos hsb).inclusion hx.2⟩
  exact ⟨hpos,hmb,hY,hX,hL,all_away_flags B C hpos hmb hq hv H hi hX,hraw⟩

include D₁ r in
theorem FreeEventually.raw_all
    (hb : PrimaryBase X c₀ o v₀)
    (hq : Nonempty J → ∀ g ∈ T₀.Γ, q.proj g = 1 → g = 1)
    (hv : ∀ k, p^b₀ ∣ Nat.card (W₁ k).K - 1)
    (l : FreeEventually B C δ) :
    RawEveryAway B C δ :=
  RawEventually.all_away (D₁:=D₁) (r:=r) B C δ hb hq hv
    (FreeEventually.raw (D₁:=D₁) (r:=r) B C δ hb hq hv l)

omit [DecidableEq X.s] [DecidableEq X.WeightIndex] in
theorem RawEveryAway.raw
    (l : RawEveryAway B C δ) : RawEventually B C δ := by
  intro m
  filter_upwards [l m] with b h
  obtain ⟨hb,hmb,hY,hX,hL,_,hraw⟩ := h
  exact ⟨hb,hmb,hY,hX,hL,hraw⟩

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.RawEventually.all_away
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.FreeEventually.raw_all
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.RawEveryAway.raw
#check @BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.FreeEventually.raw
#check @BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.FreeEventually.raw_all

end


-- AnyCoherentThree
section



/-! # Simultaneous lower depth comparisons and cofinal systems on all three towers -/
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

def CoherentThree (e : MvPowerSeries X.WeightIndex D₀.D ≃+* BUFM.InverseBases.Coordinates.weights D₀.D X.WeightIndex p)
    (hc : ∀ v, Compared X v) (hover : ∀ v : X.t, Primes.below (L.primes v).val = p) : Prop :=
  ∃ (t : ℕ → X.t → ℕ) (ht : ∀ i v, 0 < t i v) (h : ∀ i, DeepAxes D₁ i r (t i)),
    (∀ i v, s₁ v ≤ t i v) ∧ (∀ i v, i ≤ t i v) ∧ (∀ i v, t i v ≤ t (i+1) v) ∧
    let N := fun i ↦ o.refineAt (c₀.refineAt U₀ (allFactors ((h i).level (ht i)).K))
      (kernelGroup (C.levels ι).oldMap)
    CoherentLimit (c₀:=c₀) (R₀:=R₀) s₁ e hc hover (awayWith B C δ) (fun i ↦ q.refineAt (N i) (kernelGroup δ)) r ht h L₀ ∧
    CoherentLimit (c₀:=c₀) (R₀:=R₀) s₁ e hc hover (oldIwahori B C) (fun i ↦ q.refineAt (N i) (Panel.iw W₁ ι)) r ht h L₀ ∧
    CoherentLimit (c₀:=c₀) (R₀:=R₀) s₁ e hc hover (oldOnly B C) N r ht h L₀

variable {e : MvPowerSeries X.WeightIndex D₀.D ≃+* BUFM.InverseBases.Coordinates.weights D₀.D X.WeightIndex p}
    {hc : ∀ v, Compared X v} {hover : ∀ v : X.t, Primes.below (L.primes v).val = p}

theorem AllSublevels.coherent
    (l : AllSublevels B C δ D₁ r L₀ e hc hover)
    (reps : Lists (allFactors (primary X).N) (primary X).s R₀.positive)
    (hp : IsPGroup p Δ) :
    CoherentThree B C δ D₁ r L₀ e hc hover := by
  obtain ⟨t,ht,h,hstart,hpow,hle,hY,_,hX,_,hL,_⟩ := l
  obtain ⟨aY,aX,aL⟩ := away_three B C δ
  have ho : IsPGroup p (oldGroup X j) := Cover.power_diagonal
  exact ⟨t,ht,h,hstart,hpow,hle,
    hY.coherent aY reps (Cover.power_product ho hp),
    hX.coherent aX reps ho,hL.coherent aL reps ho⟩

theorem CoherentThree.sublevels
    (l : CoherentThree B C δ D₁ r L₀ e hc hover) :
    AllSublevels B C δ D₁ r L₀ e hc hover := by
  obtain ⟨t,ht,h,hstart,hpow,hle,hY,hX,hL⟩ := l
  exact ⟨t,ht,h,hstart,hpow,hle,
    hY.orbit,hY.sublevels,hX.orbit,hX.sublevels,hL.orbit,hL.sublevels⟩

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.AllSublevels.coherent
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.CoherentThree.sublevels

end
