import CoreBatch10515
import CoreBatch10508
import Positive.TamePairing
import BUFM.LocalRootTest
import CoreBatch10247
import CoreBatch10238
import CoreBatch10249


-- AnyAuxTower
section



/-! # Control of the tower on the actual orbits of the prescribed compact opens -/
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


variable {Ω : Type u} [CommGroup Ω] [Finite Ω] {V : Subgroup T₀.H}
    {ψ : V →* Ω} {N U : ℕ → Subgroup T₀.H}
    {t : ℕ → X.t → ℕ} {ht : ∀ i v, 0 < t i v} {h : ∀ i, DeepAxes D₁ i r (t i)}
    {L₀ : GoodLabels (GoodIndex ρ V₀) D₀.D}
    {χ : ∀ i, U i →* GroupOf X.WeightIndex (p^i) × Ω}

def OrbitTower (ψ : V →* Ω)
    (N : ℕ → Subgroup T₀.H)
    (r : LocalUnits X) {t : ℕ → X.t → ℕ} (ht : ∀ i v, 0 < t i v)
    (h : ∀ i, DeepAxes D₁ i r (t i)) (L₀ : GoodLabels (GoodIndex ρ V₀) D₀.D) : Prop :=
  ∃ (l : ∀ i, T₀.At (projection T₀ (N i)) (N i))
    (_ : ∀ i, MulAction (GroupOf X.WeightIndex (p^i) × Ω) (Orbit T₀ (N i))),
    letI : ∀ i, Fintype (Orbit T₀ (N i)) := fun i ↦ @Fintype.ofFinite _ (l i).finite
    letI : ∀ i, DecidableEq (Orbit T₀ (N i)) := fun _ ↦ Classical.typeDecidableEq _
    OnCosets (R₀:=R₀) (c₀:=c₀) (Y:=fun i ↦ Orbit T₀ (N i))
      ψ r ht h L₀ (fun i ↦ projection T₀ (N i))

theorem Describes.tower (d : ∀ i, Describes c₀ ψ (h i) (ht i) (χ i))
    (l : ∀ i, AnyAux.Regular D₀.D c₀ ((h i).level (ht i)) R₀ (N i) (χ i))
    (hle : ∀ i v, t i v ≤ t (i+1) v)
    (reps : Lists (allFactors (primary X).N) (primary X).s R₀.positive)
    (hp : IsPGroup p Ω) :
    OrbitTower (R₀:=R₀) (c₀:=c₀) ψ N r ht h L₀ := by
  choose act Q hQ using fun i ↦ (d i).site (l i) reps
  letI : ∀ i, MulAction (GroupOf X.WeightIndex (p^i) × Ω) (Orbit T₀ (N i)) := act
  have hl := fun i ↦ (l i).data.level.level
  letI : ∀ i, Fintype (Orbit T₀ (N i)) := fun i ↦ @Fintype.ofFinite _ (hl i).finite
  letI : ∀ i, DecidableEq (Orbit T₀ (N i)) := fun _ ↦ Classical.typeDecidableEq _
  choose D hD using fun i ↦ (hQ i).2
  exact ⟨hl,act,Q,fun i ↦ (hQ i).1,fun i ↦ (hQ i).2,
    cartan_control D₁ r t ht hle h L₀ Q D hD reps hp⟩

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.Describes.tower

end


-- AnyAuxThree
section


/-! # Three simultaneous ordinary systems at one fixed auxiliary set -/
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


variable (B : ThreeParts q c₀ o (lower X hs₁) (Panel.hyperspecial W₁ ι)
      (Panel.iw W ι) U₀ R₀ P₀)
    (C : Panel.Characters hj.params W)
    {Δ : Type u} [CommGroup Δ] [Finite Δ] (δ : Panel.iw W₁ ι →* Δ)
    (D₁ : ∀ k, UnitScalars S₀ τ₀ k) (r : LocalUnits X)
    (L₀ : GoodLabels (GoodIndex ρ V₀) D₀.D)

/-- At every primary depth these are precisely the orbits for the old
kernel, further refined at Q respectively by the auxiliary kernel, the
Iwahori, or no subgroup at all inside the hyperspecial. -/
def AuxiliaryTowers : Prop :=
  ∃ (t : ℕ → X.t → ℕ) (ht : ∀ i v, 0 < t i v) (h : ∀ i, DeepAxes D₁ i r (t i)),
    (∀ i v, s₁ v ≤ t i v) ∧ (∀ i v, i ≤ t i v) ∧ (∀ i v, t i v ≤ t (i+1) v) ∧
    let N := fun i ↦ o.refineAt (c₀.refineAt U₀ (allFactors ((h i).level (ht i)).K))
      (kernelGroup (C.levels ι).oldMap)
    OrbitTower (R₀:=R₀) (c₀:=c₀) (awayWith B C δ)
      (fun i ↦ q.refineAt (N i) (kernelGroup δ)) r ht h L₀ ∧
    OrbitTower (R₀:=R₀) (c₀:=c₀) (oldIwahori B C)
      (fun i ↦ q.refineAt (N i) (Panel.iw W₁ ι)) r ht h L₀ ∧
    OrbitTower (R₀:=R₀) (c₀:=c₀) (oldOnly B C) N r ht h L₀

theorem auxiliary_towers
    {t : ℕ → X.t → ℕ} {ht : ∀ i v, 0 < t i v} (h : ∀ i, DeepAxes D₁ i r (t i))
    (hs : ∀ i v, s₁ v ≤ t i v) (hi : ∀ i v, i ≤ t i v)
    (hle : ∀ i v, t i v ≤ t (i+1) v)
    (reps : Lists (allFactors (primary X).N) (primary X).s R₀.positive)
    (hδ : IsPGroup p Δ)
    (reg : ∀ i,
    let A₁ := kernelGroup ((h i).action (ht i) B C)
    let S := (h i).level (ht i)
    AnyAux.Regular D₀.D c₀ S R₀ (q.refineAt A₁ (kernelGroup δ))
      (totalWith B C δ (h i) (ht i)) ∧
      AnyAux.Regular D₀.D c₀ S R₀ (q.refineAt A₁ (Panel.iw W₁ ι))
        (AnyAux.forget q ((h i).action (ht i) B C) (Panel.iw W₁ ι)) ∧
      AnyAux.Regular D₀.D c₀ S R₀ A₁ ((h i).action (ht i) B C)) :
    AuxiliaryTowers B C δ D₁ r L₀ := by
  have dx := fun i ↦ describe_three B C δ (h i) (ht i)
  have ho : IsPGroup p (oldGroup X j) := Cover.power_diagonal
  refine ⟨t,ht,h,hs,hi,hle,?_⟩
  let N := fun i ↦ kernelGroup ((h i).action (ht i) B C)
  have he : (fun i ↦ o.refineAt (c₀.refineAt U₀ (allFactors ((h i).level (ht i)).K))
      (kernelGroup (C.levels ι).oldMap)) = N :=
    funext fun i ↦ ((h i).action_kernel (ht i) B C).symm
  rw [he]
  exact ⟨Describes.tower (fun i ↦ (dx i).1) (fun i ↦ (reg i).1) hle reps
      (Cover.power_product ho hδ),
    Describes.tower (fun i ↦ (dx i).2.1) (fun i ↦ (reg i).2.1) hle reps ho,
    Describes.tower (fun i ↦ (dx i).2.2) (fun i ↦ (reg i).2.2) hle reps ho⟩

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.auxiliary_towers

end


-- AnyAuxFromQuotient
section


/-! # From any auxiliary quotient annihilating the stabilizers to the three systems -/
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


variable (B : ThreeParts q c₀ o (lower X hs₁) (Panel.hyperspecial W₁ ι)
      (Panel.iw W ι) U₀ R₀ P₀)
    (C : Panel.Characters hj.params W)
    {Δ : Type u} [CommGroup Δ] [Finite Δ] (δ : Panel.iw W₁ ι →* Δ)
    (D₁ : ∀ k, UnitScalars S₀ τ₀ k) (r : LocalUnits X)
    (L₀ : GoodLabels (GoodIndex ρ V₀) D₀.D)

def Invisible (p b₀ : ℕ) [Fact p.Prime] (q : T₀.Part (Panel.ProductGroup W₁ ι))
    (δ : Panel.iw W₁ ι →* Δ) : Prop :=
  ∀ {U : Subgroup T₀.H} {Γ : Type u} [CommGroup Γ] {χ : U →* Γ},
    T₀.DiagonalCoordinates p b₀ ι χ → IsCompact (U : Set T₀.H) →
      ∀ (u : U) (hg : q.proj u.val ∈ Panel.iw W₁ ι) (a : A),
        T₀.translate u.val a = a → δ ⟨_,hg⟩ = 1

variable [DecidableEq X.s]

attribute [local instance] gridAct productAct

theorem auxiliary_three_levels
    (hd : IsPGroup p Δ) (hδ : Function.Surjective δ)
    (hi : q.OpenAt (Panel.iw W₁ ι)) (hk : q.OpenAt (kernelGroup δ))
    (hq : Invisible p b₀ q δ)
    (hb : PrimaryBase X c₀ o v₀)
    (reps : Lists (allFactors (primary X).N) (primary X).s R₀.positive)
    (j₀ : ℂ ≃+* F) (hι : Function.Injective (algebraMap D₀.D F))
    (hw : ∀ i, T₀.AutomorphicPart (W'.space i))
    (d : ∀ H : Subgroup (primary X).GroupAt, AnyAux.LocalModels F T₀
      (q.refineAt (o.refineAt (c₀.refineAt U₀ H) (kernelGroup (C.levels ι).oldMap))
        (kernelGroup δ)) R₀) :
    AuxiliaryTowers B C δ D₁ r L₀ := by
  obtain ⟨t,ht,hstart,hpow,hle,h,hr⟩ :=
    select_nested D₁ r C v₀ (fun _ ↦ s₁) hb.over hb.bound
  have upper := fun i ↦ deeper (frames X) hs₁ (ht i) (hstart i)
  have H := EntryTopology.principal (L:=panels X) (ι:=ι) hb.primary
  have hp (i : ℕ) : c₀.OpenAt (allFactors (lower X (ht i)).K) := H.open_full (t i)
  have htop (i : ℕ) : c₀.OpenAt (allFactors ((h i).level (ht i)).K) :=
    H.open_fine ((h i).entries (orderIndex ι))
  have ha := hb.away.principal.open_old C
  apply auxiliary_towers B C δ D₁ r L₀ (ht:=ht) h hstart hpow hle reps hd
  intro i
  have ht' := (h i).diagonal_test (ht i) B (hr i) hb.faithful
  exact regular_three B C δ (h i) (ht i) j₀ hι hw (hr i) hb.faithful
    (upper i) (hp i) (htop i) ha reps hδ hi hk
    (hq ht' (B.raised (upper i) (hp i)).2.1) d

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.auxiliary_three_levels

end


-- AnyAuxUniformFlags
section



/-! # The two splittings on any two systems with sufficiently deep common primary level -/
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


variable [Fintype J] [DecidableEq X.s]
    (B : ThreeParts q c₀ o (lower X hs₁) (Panel.hyperspecial W₁ ι)
      (Panel.iw W ι) U₀ R₀ P₀)
    (C : Panel.Characters hj.params W)
    (D₁ : ∀ k, UnitScalars S₀ τ₀ k) (r : LocalUnits X)

def SplitsAt {i : ℕ} {t : X.t → ℕ} (h : DeepAxes D₁ i r t) (ht : ∀ v, 0 < t v) : Prop :=
  ∀ {M N : Type u} [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N]
    [MulAction (actionGroup X i j) M] [MulAction (actionGroup X i j) N]
    {S' : Site R₀ D₀.D (actionGroup X i j) M} {S'' : Site R₀ D₀.D (actionGroup X i j) N}
    {J' : Ray T₀ c₀ S'} {J'' : Ray T₀ c₀ S''},
    CartanAt (oldOnly B C) h ht J' → CartanAt (oldIwahori B C) h ht J'' →
      SplitFlags p (Panel.ProductGroup W₁ ι) (Panel.Flags W₁ ι) S' S''

theorem uniform_splittings
    (hb : PrimaryBase X c₀ o v₀)
    (reps : Lists (allFactors (primary X).N) (primary X).s R₀.positive)
    (hq : Nonempty J → ∀ g ∈ T₀.Γ, q.proj g = 1 → g = 1)
    (hv : ∀ k, p^b₀ ∣ Nat.card (W₁ k).K - 1) :
    ∃ b : ℕ, ∀ {i : ℕ} {t : X.t → ℕ} (h : DeepAxes D₁ i r t) (ht : ∀ v, 0 < t v),
      (∀ v, b ≤ t v) → SplitsAt B C D₁ r h ht := by
  obtain ⟨s,hs,hstart,u,hu⟩ := select D₁ 0 r C v₀ s₁ hb.over hb.bound
  obtain ⟨b,hb'⟩ := (Set.finite_range s).bddAbove
  have H := u.diagonal_test hs B hu hb.faithful
  refine ⟨b,?_⟩
  intro i t h ht hdeep
  have ht' (v : X.t) : s v ≤ t v := (hb' (Set.mem_range_self v)).trans (hdeep v)
  have hd := deeper (frames X) hs₁ ht (fun v ↦ (hstart v).trans (ht' v))
  have hi : raisedAt ht c₀ U₀ ≤ raisedAt hs c₀ U₀ :=
    fun _ hx ↦ ⟨hx.1,(deeper (frames X) hs ht ht').inclusion hx.2⟩
  intro M N _ _ _ _ _ _ S' S'' J' J'' dl dx
  exact cartan_split B C h ht reps hd hq hv H hi dl dx

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.uniform_splittings

end


-- AnyAuxVariable
section


/-! # The exact local divisibilities suffice at all three levels -/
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


variable (B : ThreeParts q c₀ o (lower X hs₁) (Panel.hyperspecial W₁ ι)
      (Panel.iw W ι) U₀ R₀ P₀)
    (C : Panel.Characters hj.params W)
    [Fintype J] [DecidableEq X.s]
    (a : J → ℕ) (δ₁ : ∀ k, (W₁ k).Kˣ →* Multiplicative (ZMod (p ^ a k)))
    (D₁ : ∀ k, UnitScalars S₀ τ₀ k) (r : LocalUnits X)
    (L₀ : GoodLabels (GoodIndex ρ V₀) D₀.D)

omit [Fintype J] [DecidableEq X.s] in
theorem variable_invisible
    (hq : ∀ k, p^(a k+b₀) ∣ Nat.card (W₁ k).K - 1) :
    Invisible p b₀ q (Panel.variableRetained (L:=W₁) (a:=a) δ₁ ι) := by
  intro U Γ _ χ c hu
  exact c.kill_variable hu δ₁ hq q

theorem variable_three_levels
    (hq : ∀ k, p^(a k+b₀) ∣ Nat.card (W₁ k).K - 1)
    (hd : ∀ k, Function.Surjective (δ₁ k))
    (he : EntryTopology q)
    (hb : PrimaryBase X c₀ o v₀)
    (reps : Lists (allFactors (primary X).N) (primary X).s R₀.positive)
    (j₀ : ℂ ≃+* F) (hι : Function.Injective (algebraMap D₀.D F))
    (hw : ∀ i, T₀.AutomorphicPart (W'.space i))
    (d : ∀ H : Subgroup (primary X).GroupAt, AnyAux.LocalModels F T₀
      (q.refineAt (o.refineAt (c₀.refineAt U₀ H) (kernelGroup (C.levels ι).oldMap))
        (kernelGroup (Panel.variableRetained (L:=W₁) (a:=a) δ₁ ι))) R₀) :
    AuxiliaryTowers B C (Panel.variableRetained (L:=W₁) (a:=a) δ₁ ι) D₁ r L₀ :=
  auxiliary_three_levels B C _ D₁ r L₀ Panel.variable_pgroup
    (Panel.variableRetained_onto (L:=W₁) (a:=a) δ₁ ι hd)
    he.principal.open_iw (he.principal.open_variable (L:=W₁) (a:=a) δ₁)
    (variable_invisible a δ₁ hq) hb reps j₀ hι hw d

end UnitScalars.DeepAxes
end BUFM.Primes.Marking.Ambient.Projection
end
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.variable_invisible
#print axioms BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.variable_three_levels

end


-- LocalScopeAnnihilator
section


/-! # The two separate equations in the local annihilator

For a functional Y and two matrices X,Z, the convention is
(X Y Z)(B) = Y(Z B X). Thus (df_M(Y M))(B) = Y(df_M(M B)).
The equality is tested on the summand, without a trace identification.
-/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.SubDual
open Matrix Tame Polynomial
open BUFM.Dual (Mat Form dPoly dPoly_left dPoly_zero)

variable {ι R F G : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] [Group F]
    [Group G] [TopologicalSpace G] {P : Projector ι R} {r : F →* Mat ι R}
    {v : G →* F} {φ τ : G} {f : R[X]} {a b p q : ℕ}
    {y : F → Form ι R}

theorem orthogonal_equations (h : Supported P r) (s t : F)
    (hc : Commute (r t) (r s)) :
    Orthogonal P r y s t f ↔
      (∀ Z, On P Z → y t (r t * Z) = y s (dPoly (r s) (r s * Z) f)) ∧
      (∀ u : R[X], u.degree < (Fintype.card ι : WithBot ℕ) →
        y s (r t⁻¹ * aeval (r s) u) = 0) := by
  constructor
  · intro o
    refine ⟨marking_value h.order h.image o hc, ?_⟩
    intro u hu
    have e := o 0 (map_zero (mask P)) u hu
    rw [mul_zero, zero_mul, map_zero, dPoly_zero, zero_add] at e
    exact e.symm
  rintro ⟨hZ, hu⟩ V hV u hd
  have ht : r t * r t⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have ht' : r t⁻¹ * r t = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have hs : r s * r s⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  let Z := r t⁻¹ * (r s⁻¹ * V * r s)
  have hz : On P Z :=
    h.order.mul (h.image _) (h.order.mul (h.order.mul (h.image _) hV) (h.image _))
  have hct : Commute (r t⁻¹) (r s) := by
    show r t⁻¹ * r s = r s * r t⁻¹
    calc
      _ = r t⁻¹ * (r s * (r t * r t⁻¹)) := by rw [ht, mul_one]
      _ = r s * r t⁻¹ := by
        rw [← Matrix.mul_assoc (r s), ← hc.eq, ← Matrix.mul_assoc,
          ← Matrix.mul_assoc, ht', one_mul]
  have e₁ : r t * Z = r s⁻¹ * V * r s := by
    unfold Z
    rw [← Matrix.mul_assoc, ht, one_mul]
  have e₂ : r s * Z = r t⁻¹ * (V * r s) := by
    unfold Z
    rw [← Matrix.mul_assoc, ← hct.eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc (r s), ← Matrix.mul_assoc (r s), hs, one_mul]
  have he := hZ Z hz
  rw [e₁, e₂, dPoly_left _ _ _ hct] at he
  rw [mul_add, map_add, hu u hd, add_zero]
  exact he

theorem pairing_equations [Nontrivial R] {h : Supported P r}
    (d : Level p q a b h v φ τ f) (hy : ConjugationCocycle P r y)
    (hC : Presented p q φ τ (Extension (cup h hy))) :
    Annihilates h y v φ τ f ↔
      (∀ Z, On P Z → y (v τ) (r (v τ) * Z) =
        y (v φ) (dPoly (r (v φ)) (r (v φ) * Z) f)) ∧
      (∀ u : R[X], u.degree < (Fintype.card ι : WithBot ℕ) →
        y (v φ) (r (v τ)⁻¹ * aeval (r (v φ)) u) = 0) ∧
      y (v φ) (r (v φ)) = 0 := by
  have hc : Commute (r (v τ)) (r (v φ)) := by
    show r (v τ) * r (v φ) = r (v φ) * r (v τ)
    rw [← map_mul r, ← map_mul r, base_commutes d]
  rw [pairing d hy hC]
  constructor
  · intro o
    obtain ⟨hz,ht⟩ := (orthogonal_equations h _ _ hc).mp o
    exact ⟨hz,ht,marking_trace o hc d.polynomial⟩
  rintro ⟨hz,ht,_⟩
  exact (orthogonal_equations h _ _ hc).mpr ⟨hz,ht⟩

end BUFM.SubDual
end

#print axioms BUFM.SubDual.pairing_equations


end


-- LocalScopeSlices
section


/-! The ordinary and unramified block tests over arbitrary complete local
coefficients. Off-diagonal extension parameters are unrestricted. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
namespace BUFM.Primes.Catalogue
open Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
open Ordinary Matrix IsLocalRing
universe u
variable {K : Type u} [Field K] {p : ℕ} [Fact p.Prime] {S : Set (Place K)}
    {ι Z T J : Type u} [Group Z] [Fintype T] [Fintype ι] [DecidableEq ι] [DecidableEq J]
    {P : ι → ι → Prop} {d : Symmetry P Z} {L : Catalogue S T}
    {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ]
    [Finite (ResidueField Λ)] [CharP (ResidueField Λ) p]
    {ν : Z →* Λˣ} {H : L.FieldDuality p}

def BlockTest (l : ι → J) (X : LocalValues L.oldGroup d ν) (i : T) (j : J) : Prop :=
  let b := fun t ↦ l t = j
  (∃ (D : AtP p (L.oldGroup i)) (o : Index {t // b t})
      (r : L.oldGroup i →* GL {t // b t} Λ) (u : GL {t // b t} Λ),
      D.InBasis o r u ∧ ∀ g, (X i g).mat.val.toBlock b b = (r g).val) ∨
  (∀ g : L.oldGroup i, InertiaAt (L.w i) g.val → (X i g).mat.val.toBlock b b = 1)

theorem block_roots (ht : H.OnUnits) {l : ι → J} {X : LocalValues L.oldGroup d ν}
    {Q : Type u} [Group Q] {χ : Q →* ℤ_[p]} {part : J → Prop}
    (h : ∀ i j, part j → BlockTest (p := p) l X i j) :
    RootCondition l X H.root χ part := by
  intro a _ _ i j hj
  rcases h i j hj with ⟨D,o,r,u,hr,he⟩|hu
  · rw [Polar.slice,he]
    exact hr.torsion_det (ht.torsion i a)
  · rw [Polar.slice,hu _ (ht.inertia i a),det_one]

end BUFM.Primes.Catalogue
#print axioms BUFM.Primes.Catalogue.block_roots


end
end


-- AnySpecializationGeometricIdentify
section



/-! # Identification with the given summation and inverse pullbacks

Each result applies to the map in changeAt using its first equality.
The equalities concern the actual underlying functions, so the harmless
distinction between the group ring of the identity map and the identity
ring map requires no transport in the statement.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 7400000
set_option synthInstance.maxHeartbeats 780000
noncomputable section
namespace BUFM.Control.FixedDepth.Cut
open IsLocalRing MonoidAlgebra Adeles InverseBases
universe u
variable {A I O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [Finite (ResidueField O)] [IsAdicComplete (maximalIdeal O) O]
    {R : Representatives A I} (L : GoodLabels I O)
    {B C : Type u} [CommGroup B] [CommGroup C] [Finite B] [Finite C]
    {Δ : ℕ → Type u} [∀ i, CommGroup (Δ i)] [∀ i, Finite (Δ i)] {i j : ℕ}
    (d : ∀ i, Δ (i+1) →* Δ i) {q : Δ i →* B} {c : B →* C}
    {X : ℕ → Type u} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, MulAction (Δ i) (X i)] {S : ∀ i, Site R O (Δ i) (X i)}
    (D : ∀ i, Link (S i) (S (i+1)) (d i))
    {W : Type u} [CommRing W]
    {e : W ≃+* scalars (R:=fun i ↦ MonoidAlgebra O (Δ i)) (fun i ↦ mapDomainRingHom O (d i))}
    (H : Over (R:=fun i ↦ MonoidAlgebra O (Δ i)) (M:=fun i ↦ (S i).M L)
      (fun i ↦ mapDomainRingHom O (d i)) (fun i ↦ (D i).transition L) e)

include H in
theorem ext_sections (U : Cut (S i) q) {Z : Type u}
    {h t : U.site.M L → Z}
    (hm : ∀ x : sections (R:=fun i ↦ MonoidAlgebra O (Δ i)) (M:=fun i ↦ (S i).M L)
      (fun i ↦ mapDomainRingHom O (d i)) (fun i ↦ (D i).transition L),
      h (U.sum L (x.1 i)) = t (U.sum L (x.1 i))) : h = t := by
  funext y
  obtain ⟨z,rfl⟩ := U.onto L y
  obtain ⟨x,rfl⟩ := (H.2.2 i).2.1 z
  exact hm x

include H in
/-- On two cuts of the same stage the transition is the orbit sum for
the divided orbit, including its actual intermediate site. -/
theorem sameStage_eq_sum {r : Δ i →* C} (U : Cut (S i) q) (V : Cut (S i) r)
    (hq : Function.Surjective q) (hc : ∀ z, c (q z) = r z)
    (h : U.site.M L → V.site.M L)
    (hm : ∀ x : sections (R:=fun i ↦ MonoidAlgebra O (Δ i)) (M:=fun i ↦ (S i).M L)
      (fun i ↦ mapDomainRingHom O (d i)) (fun i ↦ (D i).transition L),
      h (U.sum L (x.1 i)) = V.sum L (x.1 i)) :
    h = ⇑((V.middle hq hc U.link).sum L) := by
  apply ext_sections L d D H U
  intro x
  exact (hm x).trans (V.sum_twice hq hc U.link L (x.1 i))

include H in
/-- On adjacent depths and a fixed quotient it is the inverse pullback
defined by the geometric comparison. -/
theorem adjacent_eq_compare {r : Δ (i+1) →* B} (U : Cut (S i) q) (V : Cut (S (i+1)) r)
    (hd : Function.Surjective (d i)) (hq : Function.Surjective q)
    (hc : ∀ z, q (d i z) = r z) (h : V.site.M L → U.site.M L)
    (hm : ∀ x : sections (R:=fun i ↦ MonoidAlgebra O (Δ i)) (M:=fun i ↦ (S i).M L)
      (fun i ↦ mapDomainRingHom O (d i)) (fun i ↦ (D i).transition L),
      h (V.sum L (x.1 (i+1))) = U.sum L (x.1 i)) :
    h = ⇑(compare hd hq hc U V (D i) L) := by
  apply ext_sections L d D H V
  intro x
  exact (hm x).trans (((compare_sum hd hq hc U V (D i) L (x.1 (i+1))).trans
    (congrArg (U.sum L) (x.2 i))).symm)

include H in
/-- At arbitrary distances this identifies the algebraic transition with
the comparison obtained by composing the geometric pullbacks. -/
theorem window_eq_change {n : ℕ} (r : ∀ t, n ≤ t → Δ t →* B)
    (K : ∀ t ht, Cut (S t) (r t ht)) (hi : n ≤ i) (hij : i ≤ j)
    (hd : ∀ t, Function.Surjective (d t)) (hr : ∀ t ht, Function.Surjective (r t ht))
    (hc : ∀ t ht z, r t ht (d t z) = r (t+1) (Nat.le_succ_of_le ht) z) :
    let U := K i hi
    let V := K j (hi.trans hij)
    let Z := sections (R:=fun i ↦ MonoidAlgebra O (Δ i)) (M:=fun i ↦ (S i).M L)
      (fun i ↦ mapDomainRingHom O (d i)) (fun i ↦ (D i).transition L)
    ∃ (m : V.X → U.X) (g : V.site.M L ≃ₗ[MonoidAlgebra O B] U.site.M L),
      U.site.P.Compatible V.site.P m ∧
      (∀ b : B, ∀ y, m (b • y) = b • m y) ∧
      (∀ y, V.site.values L (g.symm y) = pull O m (U.site.values L y)) ∧
      (∀ x : Z, g (V.sum L (x.1 j)) = U.sum L (x.1 i)) ∧
      (∀ h : V.site.M L → U.site.M L,
        (∀ x : Z, h (V.sum L (x.1 j)) = U.sum L (x.1 i)) → h = ⇑g) := by
  obtain ⟨m,g,hm,hb,hg,hx⟩ := window d D L r K hi hij hd hr hc
  refine ⟨m,g,hm,hb,hg,fun x ↦ hx x.1 x.2,?_⟩
  intro h hh
  apply ext_sections L d D H (K j (hi.trans hij))
  intro x
  exact (hh x).trans (hx x.1 x.2).symm

end BUFM.Control.FixedDepth.Cut
end
#print axioms BUFM.Control.FixedDepth.Cut.sameStage_eq_sum
#print axioms BUFM.Control.FixedDepth.Cut.adjacent_eq_compare
#print axioms BUFM.Control.FixedDepth.Cut.window_eq_change

end


-- AnySplitRealization
section



/-! # Simultaneous changes away from Q in one arithmetic realization -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 14000000
set_option synthInstance.maxHeartbeats 680000
noncomputable section
namespace BUFM.Control.Cover.AuxiliarySubgroups
open Diagonal Patch.Coefficients Iwahori.Alcove Adeles Panel CompactPoints Common FixedDepth
universe u
variable {p j a : ℕ} [Fact p.Prime] {O ι ιw J Ω M₀ I : Type u}
    [CommGroup Ω] [CommRing O] [Fintype ι] [LinearOrder ι] [Fintype J] [DecidableEq J]
    {R₀ : Representatives M₀ I}
    {X₀ : Type u} {T₀ : CompactPoints M₀} {C₀ : Grid.{u}} [MulAction C₀.GroupAt M₀]
    {Z₁ : Panel.MarkedSet p J} {P₀ : Parameters J O p j} {u₀ : ℕ}
    {deep : ∀ k, p^(3*j+u₀) ∣ P₀.q k - 1}
    {base : Level M₀ X₀}
variable {B : AuxiliarySubgroups (a:=a) (ι:=ι) T₀ C₀ R₀ base Z₁ P₀ u₀ deep ιw Ω}
variable (F : B.Realization) (reps : Lists (allFactors C₀.N) C₀.s R₀.positive)

open IsLocalRing
variable [Fintype ιw] [Fintype Ω] [IsLocalRing O] [CharP (ResidueField O) p]
    [IsNoetherianRing O] [Finite (ResidueField O)] [IsAdicComplete (maximalIdeal O) O]
    [Fintype F.L] [DecidableEq F.L] [Fintype F.X] [DecidableEq F.X]
    {Γ Ξ : Type u} [CommGroup Γ] [Finite Γ] [CommGroup Ξ] [MulAction Ξ F.Y]
    {q : Factors ιw Ω p a →* Γ}

/-- The site equalities retained in the three towers suffice. No equality
between independently chosen Hecke data or bases is needed. -/
theorem Realization.at_cuts
    (labels : GoodLabels I O)
    (SY : Site R₀ O Ξ F.Y)
    {SX : Site R₀ O (Factors ιw Ω p a) F.X}
    {SL : Site R₀ O (Factors ιw Ω p a) F.L}
    (hy : SY.P = F.QY) (hx : SX.P = F.QX) (hl : SL.P = F.QL)
    (U : Cut SL q) (V : Cut SX q) (hq : Function.Surjective q) :
    Cut.AcrossQuotient labels U V (F.levels.panel reps).level.fibres := by
  let P := F.levels.panel reps
  have hY : Formulas R₀ F.QY SY.H := hy ▸ SY.reads
  have hX : SX.P.Compatible F.QY P.cover.π := by
    rw [hx]
    exact P.fine_map
  have hL : SL.P.Compatible SX.P P.level.forget := by
    rw [hl,hx]
    exact P.coarse_map
  exact P.auxiliary.at_cuts hY hX hL labels U V hq

end BUFM.Control.Cover.AuxiliarySubgroups
end
#print axioms BUFM.Control.Cover.AuxiliarySubgroups.Realization.at_cuts

end
