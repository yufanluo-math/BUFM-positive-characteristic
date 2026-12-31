import CoreBatch00281
import CoreBatch00295
import CoreBatch00290
import CoreBatch00287
import CoreBatch00280


-- Positive.AuxiliarySubgroups
section





/-! # Auxiliary subgroups specified at the hyperspecial level -/
noncomputable section
namespace BUFM.Control.Cover
open Matrix Diagonal Patch Patch.Coefficients Iwahori Alcove Adeles Panel
universe u v w
set_option maxHeartbeats 1200000

variable {p j a : ℕ} [Fact p.Prime] {O ι ιw J Ω M₀ I X Y L Z : Type u}
    [CommGroup Ω] [CommRing O] [Fintype ι] [LinearOrder ι] [Fintype J] [DecidableEq J]
    {R₀ : Representatives M₀ I}

open CompactPoints Common
variable {X₀ L₀ : Type u} {T₀ : CompactPoints M₀} {C₀ : Grid.{u}} [MulAction C₀.GroupAt M₀]
    {Z₁ : Panel.MarkedSet p J} {P₀ : Parameters J O p j} {u₀ : ℕ}
    {deep : ∀ k, p^(3*j+u₀) ∣ P₀.q k - 1}
    {base : Level M₀ X₀}
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 145000


structure AuxiliarySubgroups (T₀ : CompactPoints M₀) (C₀ : Grid.{u}) [MulAction C₀.GroupAt M₀]
    (R₀ : Representatives M₀ I) (base : Level M₀ X₀)
    (Z₁ : MarkedSet p J) (P₀ : Parameters J O p j) (u₀ : ℕ) (deep : ∀ k, p^(3*j+u₀) ∣ P₀.q k - 1)
    (ιw Ω : Type u) [CommGroup Ω] {a : ℕ} where
  places : J → Panel.Place.{u}
  reciprocity : ResidueMaps Z₁ P₀ places
  [act : MulAction (ProductGroup places ι) M₀]
  q : T₀.Part (ProductGroup places ι)
  c : T₀.Part C₀.GroupAt
  U : Subgroup T₀.H
  V : Subgroup T₀.H
  W₁ : C₀.Shape
  W₂ : C₀.Shape
  χ : U →* Factors ιw Ω p a
  variablesAtP : DiagonalCoordinates T₀ p u₀ ι χ
  raises : DeeperSubgroup c W₂ R₀ base U
  ordinary : SharedSubgroup q c W₁ R₀ (kernelGroup χ)
  splits : Box q (kernelGroup χ) (hyperspecial places ι) V
  separates : Nonempty J → ∀ g ∈ T₀.Γ, q.proj g = 1 → g = 1
  supported : SupportedUnits q c χ R₀
  openX : q.OpenAt (iw places ι)
  openY : q.OpenAt (kernelGroup (Panel.retained reciprocity.chars.δ ι))

attribute [instance] AuxiliarySubgroups.act

namespace AuxiliarySubgroups
variable (B : AuxiliarySubgroups (a:=a) (ι:=ι) T₀ C₀ R₀ base Z₁ P₀ u₀ deep ιw Ω)

abbrev δ := Panel.retained B.reciprocity.chars.δ ι
abbrev UL := kernelGroup B.χ
abbrev UX := B.q.refineAt B.UL (iw B.places ι)
abbrev UY := B.q.refineAt B.UL (kernelGroup B.δ)

omit [Fintype J] [DecidableEq J]

theorem splitX : Box B.q B.UX (iw B.places ι) B.V :=
  B.splits.narrow (iw_le _ _)

theorem splitY : Box B.q B.UY (kernelGroup B.δ) B.V :=
  B.splits.narrow (le_trans (show kernelGroup B.δ ≤ iw B.places ι from by
    rintro _ ⟨u,_,rfl⟩
    exact u.prop) (iw_le _ _))

theorem onto : Function.Surjective B.χ := by
  intro d
  obtain ⟨u,hu,_⟩ := B.supported d
  exact ⟨u,hu⟩

theorem twice : B.q.refineAt B.UX (kernelGroup B.δ) = B.UY := by
  ext t
  change ((t ∈ B.UL ∧ B.q.proj t ∈ iw B.places ι) ∧ B.q.proj t ∈ kernelGroup B.δ) ↔
    t ∈ B.UL ∧ B.q.proj t ∈ kernelGroup B.δ
  refine ⟨fun h ↦ ⟨h.1.1,h.2⟩,fun h ↦ ⟨⟨h.1,?a⟩,h.2⟩⟩
  obtain ⟨u,_,he⟩ := h.2
  exact he ▸ u.prop

theorem away : ∀ d, ∃ u : B.U, B.χ u = d ∧ B.q.proj u.val = 1 := by
  intro d
  obtain ⟨u,hu,he,_⟩ := B.supported d
  exact ⟨u,hu,he⟩

end AuxiliarySubgroups

end BUFM.Control.Cover

end
end


-- Positive.RealizeSubgroups
section


/-! # Realizing all finite level actions on orbit sets -/
noncomputable section
namespace BUFM.Control.Cover
open Matrix Diagonal Patch Patch.Coefficients Iwahori Alcove Adeles Panel
universe u v w
set_option maxHeartbeats 1200000

variable {p j a : ℕ} [Fact p.Prime] {O ι ιw J Ω M₀ I X Y L Z : Type u}
    [CommGroup Ω] [CommRing O] [Fintype ι] [LinearOrder ι] [Fintype J] [DecidableEq J]
    {R₀ : Representatives M₀ I}

open CompactPoints Common
variable {X₀ L₀ : Type u} {T₀ : CompactPoints M₀} {C₀ : Grid.{u}} [MulAction C₀.GroupAt M₀]
    {Z₁ : Panel.MarkedSet p J} {P₀ : Parameters J O p j} {u₀ : ℕ}
    {deep : ∀ k, p^(3*j+u₀) ∣ P₀.q k - 1}
    {base : Level M₀ X₀}
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 145000

namespace AuxiliarySubgroups
variable (B : AuxiliarySubgroups (a:=a) (ι:=ι) T₀ C₀ R₀ base Z₁ P₀ u₀ deep ιw Ω)

structure Realization (B : AuxiliarySubgroups (a:=a) (ι:=ι) T₀ C₀ R₀ base Z₁ P₀ u₀ deep ιw Ω)
    where
  L₀ : Type u
  L : Type u
  X : Type u
  Y : Type u
  [al : MulAction (Factors ιw Ω p a) L]
  [ax : MulAction (Factors ιw Ω p a) X]
  [ay : MulAction (Factors ιw Ω p a) Y]
  [ay' : MulAction (GroupOf (J × ι) (p^(2*j))) Y]
  QL₀ : Level M₀ L₀
  QL : Level M₀ L
  QX : Level M₀ X
  QY : Level M₀ Y
  raises : Raised B.c B.W₂ R₀ base QL₀ B.U
  ordinaryL : OrdinaryLevel B.c B.W₁ R₀ QL B.UL
  ordinaryX : OrdinaryLevel B.c B.W₁ R₀ QX B.UX
  ordinaryY : OrdinaryLevel B.c B.W₁ R₀ QY B.UY
  lifts : Lifts B.q B.c B.χ R₀ QX QY QL
  units : ∀ u : iw B.places ι, ∀ z, QY.π (u.val⁻¹ • z) = B.δ u • QY.π z

attribute [instance] Realization.al Realization.ax Realization.ay Realization.ay'

theorem realize : Nonempty B.Realization := by
  obtain ⟨L₀,QL₀,h₀⟩ := B.raises.raised
  obtain ⟨L,QL,hL⟩ := B.ordinary.orbits
  obtain ⟨X,QX,hX⟩ := B.ordinary.narrow B.openX
  obtain ⟨Y,QY,hY⟩ := B.ordinary.narrow B.openY
  obtain ⟨al,hl⟩ := hL.level.kernel_action rfl B.onto
  obtain ⟨ax,hx⟩ := hX.level.outside_action rfl B.away
  obtain ⟨ay,hy⟩ := hY.level.outside_action rfl B.away
  have he : T₀.At QY (B.q.refineAt B.UX (kernelGroup B.δ)) := by
    rw [B.twice]
    exact hY.level
  obtain ⟨ay',hy'⟩ := B.splitX.auxiliary_action (B.reciprocity.chars.surjective ι) he
  exact ⟨⟨L₀,L,X,Y,QL₀,QL,QX,QY,h₀,hL.original,hX,hY,
    ⟨B.supported,hl,hx,hy⟩,hy'⟩⟩

end AuxiliarySubgroups

end BUFM.Control.Cover

end
end


-- Positive.RealizedLevels
section


/-! # The three auxiliary levels with compatible diagonal actions -/
noncomputable section
namespace BUFM.Control.Cover
open Matrix Diagonal Patch Patch.Coefficients Iwahori Alcove Adeles Panel
universe u v w
set_option maxHeartbeats 1200000

variable {p j a : ℕ} [Fact p.Prime] {O ι ιw J Ω M₀ I X Y L Z : Type u}
    [CommGroup Ω] [CommRing O] [Fintype ι] [LinearOrder ι] [Fintype J] [DecidableEq J]
    {R₀ : Representatives M₀ I}

open CompactPoints Common
variable {X₀ L₀ : Type u} {T₀ : CompactPoints M₀} {C₀ : Grid.{u}} [MulAction C₀.GroupAt M₀]
    {Z₁ : Panel.MarkedSet p J} {P₀ : Parameters J O p j} {u₀ : ℕ}
    {deep : ∀ k, p^(3*j+u₀) ∣ P₀.q k - 1}
    {base : Level M₀ X₀}
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 145000

namespace AuxiliarySubgroups
variable {B : AuxiliarySubgroups (a:=a) (ι:=ι) T₀ C₀ R₀ base Z₁ P₀ u₀ deep ιw Ω}

def Realization.levels (D : B.Realization) :
    GlobalLevels (a:=a) (ι:=ι) T₀ C₀ R₀ base D.QY Z₁ P₀ u₀ deep D.QX D.QL D.QL₀ ιw Ω where
  places := B.places
  reciprocity := B.reciprocity
  act := B.act
  q := B.q
  c := B.c
  U := B.U
  V := B.V
  UL := B.UL
  UX := B.UX
  UY := B.UY
  W₁ := B.W₁
  W₂ := B.W₂
  χ := B.χ
  variablesAtP := B.variablesAtP
  retainedLevel := rfl
  raises := D.raises
  ordinaryL := D.ordinaryL
  ordinaryX := D.ordinaryX
  ordinaryY := D.ordinaryY
  splitsL := B.splits
  splitsX := B.splitX
  splitsY := B.splitY
  separates := B.separates
  apart := B.ordinary.apart
  good i j := (B.ordinary.good i j).outside
  lifts := D.lifts
  units := D.units

end AuxiliarySubgroups

end BUFM.Control.Cover

end
end


-- Positive.BoxFromProjections
section




/-! # Recovering a product decomposition from the two inclusion tests -/
noncomputable section
namespace BUFM.Control.Adeles
open Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {G A X Y Z I : Type u} [Group G] [MulAction G A]
    {P : Level A X} {Q : Level A Y} {D : Level A Z} {K L N : Subgroup G}
    {R : Representatives A I}


open MulAction
namespace CompactPoints
variable {T : CompactPoints A} {B : Type u} [Group B] [MulAction B A]

variable {U V : Subgroup T.H} {e : T.Part G} {f : T.Part B}

open Jacquet Common
variable {C : Grid.{u}} [MulAction C.GroupAt A] {W W' W₀ : C.Shape}
    {c : T.Part C.GroupAt} {L₀ : Subgroup B}

theorem box_of_isolates (h : e.factorMap.Isolates U K) :
    Box e U K (U ⊓ e.proj.ker) where
  zero _ hv := hv.2
  product x := by
    constructor
    · intro hx
      have hk : e.proj x ∈ K := h.exit x hx
      refine ⟨⟨x * (e.incl (e.proj x))⁻¹, U.mul_mem hx (U.inv_mem (h.enter _ hk)),?_⟩,
        ⟨_,hk⟩,inv_mul_cancel_right _ _⟩
      change e.proj (x * (e.incl (e.proj x))⁻¹) = 1
      rw [map_mul,map_inv,e.left,mul_inv_cancel]
    rintro ⟨v,k,rfl⟩
    exact U.mul_mem v.prop.1 (h.enter _ k.prop)

theorem Part.OpenAt.narrow {U : Subgroup T.H} (h : e.OpenAt K)
    (ho : IsOpen (U : Set T.H)) (hc : IsCompact (U : Set T.H)) :
    IsOpen (e.refineAt U K : Set T.H) ∧ IsCompact (e.refineAt U K : Set T.H) :=
  ⟨ho.inter h,hc.inter_right ((K.comap e.proj).isClosed_of_isOpen h)⟩

end CompactPoints
end BUFM.Control.Adeles

end
end


-- Positive.ListsByProjection
section


/-! # Finite Hecke representative sets by projecting a compact adelic subgroup -/
noncomputable section
namespace BUFM.Control.Adeles
open Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {G A X Y Z I : Type u} [Group G] [MulAction G A]
    {P : Level A X} {Q : Level A Y} {D : Level A Z} {K L N : Subgroup G}
    {R : Representatives A I}


open MulAction
namespace CompactPoints
variable {T : CompactPoints A} {B : Type u} [Group B] [MulAction B A]

variable {U V : Subgroup T.H} {e : T.Part G} {f : T.Part B}

open Jacquet Common
variable {C : Grid.{u}} [MulAction C.GroupAt A] {W W' W₀ : C.Shape}
    {c : T.Part C.GroupAt} {L₀ : Subgroup B}

variable {s : G}

theorem finite_projection (h : e.factorMap.Isolates U K)
    (a : T.At P U) (r : PositiveStep N K K s) :
    (PositiveStep.cosets N K s).Finite := by
  let m : T.H → G ⧸ K := fun t ↦ QuotientGroup.mk (e.proj t)
  have hm (x y : T.H) (he : QuotientGroup.mk (s:=U) x = QuotientGroup.mk y) : m x = m y := by
    apply QuotientGroup.eq.mpr
    rw [← map_inv,← map_mul]
    exact h.exit _ (QuotientGroup.eq.mp he)
  let f : T.H ⧸ U → G ⧸ K := Quotient.lift m (fun x y he ↦ hm x y (Quotient.sound he))
  have ha := (steady_step U (e.incl s)).finite_cosets a.compact a.opn
  refine (ha.image f).subset ?_
  rintro _ ⟨n,rfl⟩
  let x : U := ⟨_,h.enter _ (r.left n.prop)⟩
  refine ⟨_,⟨x,rfl⟩,?_⟩
  change QuotientGroup.mk (s:=K) (e.proj (e.incl n.val * e.incl s)) = _
  rw [map_mul,e.left,e.left]

theorem at_projection (h : e.factorMap.Isolates U K) (a : T.At P U)
    (r : PositiveStep N K K s) : ∃ D : Translates A, Lists N s D := by
  letI := (finite_projection h a r).fintype
  exact ⟨_,_,inferInstance,r.cosetReps,rfl⟩

theorem at_prime (h : e.factorMap.Isolates U K) (a : T.At P U) (s : G) :
    ∃ D : Translates A, Lists K s D := at_projection h a (steady_step K s)

end CompactPoints
end BUFM.Control.Adeles

end
end


-- Positive.OutsideThree
section


/-! # Spherical translations outside three disjoint families of places -/
noncomputable section
namespace BUFM.Control.Adeles
open Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {G A X Y Z I : Type u} [Group G] [MulAction G A]
    {P : Level A X} {Q : Level A Y} {D : Level A Z} {K L N : Subgroup G}
    {R : Representatives A I}


open MulAction
namespace CompactPoints
variable {T : CompactPoints A} {B : Type u} [Group B] [MulAction B A]

variable {U V : Subgroup T.H} {e : T.Part G} {f : T.Part B}

open Jacquet Common
variable {C : Grid.{u}} [MulAction C.GroupAt A] {W W' W₀ : C.Shape}
    {c : T.Part C.GroupAt} {L₀ : Subgroup B}

def OutsideThree (e : T.Part G) (c : T.Part C.GroupAt) (f : T.Part B) (U : Subgroup T.H)
    (S : Translates A) : Prop :=
  ∃ (D : Type u) (_ : Group D) (_ : MulAction D A) (d : T.Part D) (H : Subgroup D) (a : D),
    e.Apart d ∧ c.Apart d ∧ f.Apart d ∧ d.factorMap.Isolates U H ∧ Lists H a S

namespace OutsideThree
variable {S : Translates A}

theorem original (h : OutsideThree e c f U S) : SphericalBox c U S := by
  obtain ⟨D,g,m,d,H,a,_,hc,_,hk,ha⟩ := h
  exact ⟨D,g,m,d,H,_,a,hc,box_of_isolates hk,ha⟩

theorem primary (h : OutsideThree e c f U S) (K : Subgroup C.GroupAt) :
    SphericalBox c (c.refineAt U K) S := by
  obtain ⟨D,g,m,d,H,a,_,hc,_,hk,ha⟩ := h
  exact ⟨D,g,m,d,H,_,a,hc,(box_of_isolates hk).refineAway hc _,ha⟩

theorem narrow (h : OutsideThree e c f U S) (K : Subgroup C.GroupAt) (L : Subgroup B) :
    SphericalOutside e c (f.refineAt (c.refineAt U K) L) S := by
  obtain ⟨D,g,m,d,H,a,he,hc,hf,hk,ha⟩ := h
  exact ⟨D,g,m,d,H,_,a,hc,he,((box_of_isolates hk).refineAway hc _).refineAway hf _,ha⟩

theorem remote (h : OutsideThree e c f U S) (x : C.GroupAt) (y : B) :
    T.Remote (c.incl x * f.incl y) S := by
  obtain ⟨D,g,m,d,H,a,_,hc,hf,_,J,r,z,rfl⟩ := h
  intro i
  let t := ((z.c i).val * a)⁻¹
  exact ⟨d.incl t,((c.other x _ (hc t)).symm.mul_right (f.other y _ (hf t)).symm),d.acts _⟩

end OutsideThree

end CompactPoints
end BUFM.Control.Adeles

end
end


-- Positive.ThreeParts
section


/-! # Simultaneous refinement in the ordinary, old and auxiliary factors -/
noncomputable section
namespace BUFM.Control.Adeles
open Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {G A X Y Z I : Type u} [Group G] [MulAction G A]
    {P : Level A X} {Q : Level A Y} {D : Level A Z} {K L N : Subgroup G}
    {R : Representatives A I}


open MulAction
namespace CompactPoints
variable {T : CompactPoints A} {B : Type u} [Group B] [MulAction B A]

variable {U V : Subgroup T.H} {e : T.Part G} {f : T.Part B}

open Jacquet Common
variable {C : Grid.{u}} [MulAction C.GroupAt A] {W W' W₀ : C.Shape}
    {c : T.Part C.GroupAt} {L₀ : Subgroup B}

structure ThreeParts (e : T.Part G) (c : T.Part C.GroupAt) (f : T.Part B)
    (W : C.Shape) (K : Subgroup G) (L : Subgroup B) (U : Subgroup T.H)
    (R : Representatives A I) (P : Level A X) : Prop where
  base : T.At P U
  ordinary : c.factorMap.Isolates U (allFactors W.K)
  old : f.factorMap.Isolates U L
  auxiliary : e.factorMap.Isolates U K
  ec : e.Apart c
  ef : e.Apart f
  ce : c.Apart e
  fe : f.Apart e
  fc : f.Apart c
  cf : c.Apart f
  good : ∀ i j, OutsideThree e c f U (R.good i j)

namespace ThreeParts
variable (b : ThreeParts e c f W K L₀ U R P)
include b

theorem initial : OrdinaryLevel c W R P U :=
  ⟨b.base,⟨_,box_of_isolates b.ordinary⟩,fun i j ↦ (b.good i j).original⟩

theorem raised (hw : Grid.Deeper W W') (hk : c.OpenAt (allFactors W'.K)) :
    DeeperSubgroup c W' R P (c.refineAt U (allFactors W'.K)) := by
  obtain ⟨ho,hc⟩ := hk.narrow b.base.opn b.base.compact
  have h := box_of_isolates b.ordinary
  exact ⟨ho,hc,W,U,_,b.base,hw,h,h.narrow hw.inclusion,fun i j ↦ (b.good i j).primary _⟩

theorem ordinary_after (hw : allFactors W'.K ≤ allFactors W.K)
    (hk : c.OpenAt (allFactors W'.K)) {L' : Subgroup B} (hl : f.OpenAt L') :
    SharedSubgroup e c W' R (f.refineAt (c.refineAt U (allFactors W'.K)) L') := by
  obtain ⟨ho,hc⟩ := hk.narrow b.base.opn b.base.compact
  obtain ⟨ho',hc'⟩ := hl.narrow ho hc
  exact ⟨ho',hc',⟨_,((box_of_isolates b.ordinary).narrow hw).refineAway b.fc _⟩,
    b.ec,fun i j ↦ (b.good i j).narrow _ _⟩

theorem auxiliary_after (H : Subgroup C.GroupAt) (L' : Subgroup B) :
    ∃ V, Box e (f.refineAt (c.refineAt U H) L') K V :=
  ⟨_,((box_of_isolates b.auxiliary).refineAway b.ce _).refineAway b.fe _⟩

end ThreeParts

end CompactPoints
end BUFM.Control.Adeles

end
end


-- Positive.SupportedProducts
section


/-! # Units lifting the product diagonal character with trivial auxiliary components -/
noncomputable section
namespace BUFM.Control.Adeles
open Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {G A X Y Z I : Type u} [Group G] [MulAction G A]
    {P : Level A X} {Q : Level A Y} {D : Level A Z} {K L N : Subgroup G}
    {R : Representatives A I}


open MulAction
namespace CompactPoints
variable {T : CompactPoints A} {B : Type u} [Group B] [MulAction B A]

variable {U V : Subgroup T.H} {e : T.Part G} {f : T.Part B}

open Jacquet Common
variable {C : Grid.{u}} [MulAction C.GroupAt A] {W W' W₀ : C.Shape}
    {c : T.Part C.GroupAt} {L₀ : Subgroup B}

namespace ThreeParts
variable (b : ThreeParts e c f W K L₀ U R P)
    {H : Subgroup C.GroupAt} {L' : Subgroup B}
include b

theorem lift (hle : H ≤ allFactors W.K) (x : H) (y : L₀) :
    ∃ u : c.refineAt U H, c.proj u.val = x.val ∧ f.proj u.val = y.val ∧
      e.proj u.val = 1 ∧ ∀ i j, T.Remote u.val (R.good i j) := by
  let a := c.incl x.val * f.incl y.val
  have hx : c.proj a = x.val := by unfold a; rw [map_mul,c.left,b.cf _,mul_one]
  have hy : f.proj a = y.val := by unfold a; rw [map_mul,b.fc _,f.left,one_mul]
  have hz : e.proj a = 1 := by unfold a; rw [map_mul,b.ec _,b.ef _,one_mul]
  have hu : a ∈ U := U.mul_mem (b.ordinary.enter _ (hle x.prop)) (b.old.enter _ y.prop)
  have ha : a ∈ c.refineAt U H := ⟨hu,show c.proj a ∈ H from hx.symm ▸ x.prop⟩
  exact ⟨⟨a,ha⟩,hx,hy,hz,fun i j ↦ (b.good i j).remote _ _⟩

theorem old_values (g : T.H) (hg : g ∈ c.refineAt U H) :
    f.proj g ∈ L₀ := b.old.exit g hg.1

theorem old_box (H : Subgroup C.GroupAt) :
    ∃ V, Box f (c.refineAt U H) L₀ V :=
  ⟨_,(box_of_isolates b.old).refineAway b.cf _⟩

end ThreeParts

end CompactPoints
end BUFM.Control.Adeles

end
end


-- Positive.ProjectionAtFinalLevel
section



/-! # The three local subgroups on the final auxiliary level -/
noncomputable section
namespace BUFM.Control.Adeles
open Module Finset
universe u v w
set_option maxHeartbeats 1200000

variable {G A X Y Z I : Type u} [Group G] [MulAction G A]
    {P : Level A X} {Q : Level A Y} {D : Level A Z} {K L N : Subgroup G}
    {R : Representatives A I}


open MulAction
namespace CompactPoints
variable {T : CompactPoints A} {B : Type u} [Group B] [MulAction B A]

variable {U V : Subgroup T.H} {e : T.Part G} {f : T.Part B}

open Jacquet Common
variable {C : Grid.{u}} [MulAction C.GroupAt A] {W W' W₀ : C.Shape}
    {c : T.Part C.GroupAt} {L₀ : Subgroup B}

namespace ThreeParts
variable (b : ThreeParts e c f W K L₀ U R P)
    {H : Subgroup C.GroupAt} {L' : Subgroup B}
include b

variable {K' : Subgroup G}

omit b in
abbrev cut (e : T.Part G) (c : T.Part C.GroupAt) (f : T.Part B)
    (U : Subgroup T.H) (H : Subgroup C.GroupAt) (L' : Subgroup B) (K' : Subgroup G) :=
  e.refineAt (f.refineAt (c.refineAt U H) L') K'

theorem primary_cut (hc : H ≤ allFactors W.K) :
    c.factorMap.Isolates (cut e c f U H L' K') H :=
  ((((box_of_isolates b.ordinary).narrow hc).refineAway b.fc L').refineAway b.ec K').isolates

theorem old_cut (hf : L' ≤ L₀) :
    f.factorMap.Isolates (cut e c f U H L' K') L' :=
  ((((box_of_isolates b.old).refineAway b.cf H).narrow hf).refineAway b.ef K').isolates

theorem auxiliary_cut (he : K' ≤ K) :
    e.factorMap.Isolates (cut e c f U H L' K') K' := by
  obtain ⟨_,h⟩ := b.auxiliary_after H L'
  exact (h.narrow he).isolates

omit b in
theorem cut_at {D : Type u} [Group D] [MulAction D A] {d : T.Part D} {J : Subgroup D}
    (he : e.Apart d) (hc : c.Apart d) (hf : f.Apart d)
    (hd : d.factorMap.Isolates U J) : d.factorMap.Isolates (cut e c f U H L' K') J :=
  ((((box_of_isolates hd).refineAway hc H).refineAway hf L').refineAway he K').isolates

end ThreeParts

end CompactPoints
end BUFM.Control.Adeles

end
end


-- Positive.SupportOfTheIntegralBasis
section


/-! # Support of any integral basis after passing to the Fermat eigenlines -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open Fermat Matching
open scoped Classical
namespace Diagonal
variable {O E V ι : Type u} [CommRing O] [IsDomain O] [Field E] [Fintype V]
    [DecidableEq V] [Fintype ι] {m : ℕ} [NeZero m] {s : ι → ZMod m}
    {ξ : Oˣ} {f : O →+* E}
set_option maxHeartbeats 2400000

variable [DecidableEq ι] {a : (Slots s → rootsOfUnity m O) →* Matrix V V O}
   {c : O} (C : Decomposition s f a)
   (F : Frame (part (a.comp (symmetry s O).subtype) (select s O) c) ι)


theorem eigen_frame (z : symmetry s O) : a z.val * F.U = (select s O z).val • F.U := by
  let b := a.comp (symmetry s O).subtype
  change b z * F.U = _
  calc
    _ = b z * (part b (select s O) c * F.U) := by rw [Parts.fix_left F]
    _ = _ := by rw [← Matrix.mul_assoc,left,Matrix.smul_mul,Parts.fix_left F]

theorem rows_supported [Nonempty ι] (hs : Admissible s)
    (hf : Function.Injective f) (hx : IsPrimitiveRoot ξ m)
    (i : Characters (Slots s) m) (hi : i ∉ Set.range hs.row) (j : ι) :
    columns C F i j = 0 := by
  by_contra hn
  refine hi (hs.in_rows (separates hf hx) i ?_)
  intro z hz
  let y : symmetry s O := ⟨z,hz⟩
  have he : diagonal (fun t : Characters (Slots s) m ↦ tupleChar (eigenvalue f) t.val z) *
      columns C F = f (select s O y).val • columns C F := by
    rw [columns,← Matrix.mul_assoc,eigen_dual,Matrix.mul_assoc]
    have h : f.mapMatrix (a z) * F.U.map f = f (select s O y).val • F.U.map f := by
      change (a y.val).map f * F.U.map f = _
      rw [← Matrix.map_mul,eigen_frame F]
      ext i j
      simp only [map_apply,Matrix.smul_apply,smul_eq_mul,map_mul]
    rw [h,Matrix.mul_smul]
  have hr := congrArg (fun M ↦ M i j) he
  simp only [Matrix.diagonal_mul,Matrix.smul_apply,smul_eq_mul] at hr
  exact (mul_right_cancel₀ hn hr).trans (eval f (exponentAt s) y)

end Diagonal
end BUFM.Dwork.DualPair.Integral

end
end


-- Positive.FermatDeckPolynomial
section


/-! # The polynomial of the inverse loop at the Fermat point -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open Fermat Matching
open scoped Classical
namespace Diagonal
variable {O E V ι : Type u} [CommRing O] [IsDomain O] [Field E] [Fintype V]
    [DecidableEq V] [Fintype ι] {m : ℕ} [NeZero m] {s : ι → ZMod m}
    {ξ : Oˣ} {f : O →+* E}
set_option maxHeartbeats 2400000

variable [DecidableEq ι] {a : (Slots s → rootsOfUnity m O) →* Matrix V V O}
   {c : O} (C : Decomposition s f a)
   (F : Frame (part (a.comp (symmetry s O).subtype) (select s O) c) ι)


/-- In the pullback convention the inverse loop at zero changes only
the distinguished coordinate, by the inverse of the selected root. -/
def deck (s : ι → ZMod m) (i : ι) (hx : IsPrimitiveRoot ξ m) :
    Slots s → rootsOfUnity m O :=
  Pi.mulSingle (.inl i) (⟨ξ⁻¹,(mem_rootsOfUnity _ _).mpr hx.inv.pow_eq_one⟩ : rootsOfUnity m O)

include C in
theorem deck_polynomial [Nonempty ι] (hs : Admissible s)
    (hf : Function.Injective f) (hx : IsPrimitiveRoot ξ m) (i : ι)
    (T : Matrix ι ι O) (he : a (deck s i hx) * F.U = F.U * T) :
    (f.mapMatrix T).charpoly = (diagonal fun j ↦ (f (ξ⁻¹).val) ^ (s j).val).charpoly := by
  let z := deck s i hx
  let d (t : Characters (Slots s) m) := tupleChar (eigenvalue f) t.val z
  have h : diagonal d * columns C F = columns C F * f.mapMatrix T := by
    unfold d
    rw [columns,← Matrix.mul_assoc,eigen_dual,Matrix.mul_assoc,Matrix.mul_assoc]
    change C.L * ((a (deck s i hx)).map f * F.U.map f) = C.L * (F.U.map f * T.map f)
    rw [← Matrix.map_mul,he,Matrix.map_mul]
  have hd : d ∘ hs.row = fun j ↦ (f (ξ⁻¹).val) ^ (s j).val := by
    funext j
    simp only [Function.comp_apply,d,z,deck]
    unfold tupleChar Fermat.weight
    rw [prod_eq_single_of_mem (.inl i) (mem_univ _) (fun x _ hxi ↦ by
      rw [Pi.mulSingle_eq_of_ne hxi];exact map_one (eigenvalue f _)),Pi.mulSingle_eq_same]
    change f ((ξ⁻¹).val ^ ((0 : ZMod m) + s j).val) = _
    rw [zero_add,map_pow]
  rw [restricted_polynomial hs.row d (columns_injective C F)
    (rows_supported C F hs hf hx) h,hd]

end Diagonal
end BUFM.Dwork.DualPair.Integral

end
end


-- Positive.PullbackOnDiagonal
section


/-! # Conversion from pullback eigencharacters to the inverse projector weights -/
noncomputable section
namespace BUFM.Dwork.Fermat
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open scoped Classical
variable {m : ℕ} [NeZero m] {α ι : Type u} [Fintype α] [Fintype ι]
    {s : ι → ZMod m} {q : ℕ} {F E Ω : Type u}
    [Field F] [Field E] [Field Ω] {ζ : F} {ξ : E}
    {Y : ZMod m → (rootsOfUnity m F →* Ω)} {T : Matrix ι ι Ω}
set_option maxHeartbeats 2400000

def pullback (Y : ZMod m → (rootsOfUnity m F →* Ω)) (z : α → rootsOfUnity m F) :
    Matrix (Characters α m) (Characters α m) Ω :=
  diagonal fun w ↦ tupleChar Y w.val z

theorem tuple_inverse (j : E →+* Ω) (hz : IsPrimitiveRoot ζ m) (hx : IsPrimitiveRoot ξ m)
    (a : α → ZMod m) (z : α → rootsOfUnity m F) :
    (tupleChar (twist (j.toMonoidHom.comp (Orientation.mapRoot hz hx.inv))) a z)⁻¹ =
      tupleChar (twist (j.toMonoidHom.comp (Orientation.mapRoot hz hx))) a z := by
  rw [tupleChar,tupleChar,weight,weight,← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl (fun i _ ↦ ?_)
  change (j (ξ⁻¹ ^ Orientation.index hz (z i ^ (a i).val)))⁻¹ =
    j (ξ ^ Orientation.index hz (z i ^ (a i).val))
  rw [inv_pow,map_inv₀,inv_inv]

theorem pullback_matrix (j : E →+* Ω) (hz : IsPrimitiveRoot ζ m) (hx : IsPrimitiveRoot ξ m)
    (z : α → rootsOfUnity m F) :
    fullDiagonal (twist (j.toMonoidHom.comp (Orientation.mapRoot hz hx.inv))) z =
      pullback (twist (j.toMonoidHom.comp (Orientation.mapRoot hz hx))) z := by
  unfold fullDiagonal pullback
  exact congrArg Matrix.diagonal (funext fun i ↦ tuple_inverse j hz hx i.val z)

end BUFM.Dwork.Fermat

end
end


-- Positive.LiftDiagonalRoots
section



/-! # Matching integral diagonal automorphisms at a good reduction -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open Fermat Matching
open scoped Classical
namespace Diagonal
variable {O E V ι : Type u} [CommRing O] [IsDomain O] [Field E] [Fintype V]
    [DecidableEq V] [Fintype ι] {m : ℕ} [NeZero m] {s : ι → ZMod m}
    {ξ : Oˣ} {f : O →+* E}
set_option maxHeartbeats 2400000

variable {B : Type u} [Field B] {ζ : B} (hz : IsPrimitiveRoot ζ m)
    (hx : IsPrimitiveRoot ξ m)

omit [IsDomain O] [NeZero m] in
theorem fraction_root (f : O →+* E) (hf : Function.Injective f) (hx : IsPrimitiveRoot ξ m) :
    IsPrimitiveRoot (f ξ.val) m :=
  (IsPrimitiveRoot.coe_units_iff.mpr hx).map_of_injective hf

def liftValue (hz : IsPrimitiveRoot ζ m) (hx : IsPrimitiveRoot ξ m)
    (x : rootsOfUnity m B) : rootsOfUnity m O :=
  ⟨ξ^(Orientation.index hz x),by rw [mem_rootsOfUnity,← pow_mul,mul_comm,pow_mul,hx.pow_eq_one,one_pow]⟩

omit [IsDomain O] in
theorem mapped (hf : Function.Injective f) (x : rootsOfUnity m B) :
    f (liftValue hz hx x).val.val = Orientation.mapRoot hz (fraction_root f hf hx) x := by
  change f (ξ.val ^ Orientation.index hz x) = _
  rw [map_pow]
  rfl

def liftRoot (hz : IsPrimitiveRoot ζ m) (hx : IsPrimitiveRoot ξ m) :
    rootsOfUnity m B →* rootsOfUnity m O where
  toFun := liftValue hz hx
  map_one' := by
    apply rootsOfUnity.coe_injective
    apply IsFractionRing.injective O (FractionRing O)
    rw [mapped hz hx (IsFractionRing.injective _ _) ,map_one]
    exact (map_one (algebraMap O (FractionRing O))).symm
  map_mul' x y := by
    apply rootsOfUnity.coe_injective
    apply IsFractionRing.injective O (FractionRing O)
    change _ = algebraMap O (FractionRing O)
      ((liftValue hz hx x).val.val * (liftValue hz hx y).val.val)
    rw [map_mul, mapped hz hx (IsFractionRing.injective _ _), mapped hz hx (IsFractionRing.injective _ _), mapped hz hx (IsFractionRing.injective _ _),map_mul]

variable {Ω : Type u} [Field Ω] (j : E →+* Ω)

theorem correspondence (hf : Function.Injective f)
    (z : Slots s → rootsOfUnity m B) (t : Slots s → ZMod m) :
    tupleChar (eigenvalue (j.comp f)) t (liftRoot hz hx ∘ z) =
      tupleChar (twist (j.toMonoidHom.comp (Orientation.mapRoot hz
        (fraction_root f hf hx)))) t z := by
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  change j (f ((liftValue hz hx (z i)).val.val ^ (t i).val)) =
    j (Orientation.mapRoot hz (fraction_root f hf hx) ((z i) ^ (t i).val))
  rw [map_pow f,mapped hz hx hf,map_pow (Orientation.mapRoot hz (fraction_root f hf hx))]

end Diagonal
end BUFM.Dwork.DualPair.Integral

end
end


-- Positive.FermatEigenbasis
section


/-! # Katz's basis and the action of Frobenius at zero -/
noncomputable section
namespace BUFM.Dwork.Fermat
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open scoped Classical
variable {m : ℕ} [NeZero m] {α ι : Type u} [Fintype α] [Fintype ι]
    {s : ι → ZMod m} {q : ℕ} {F E Ω : Type u}
    [Field F] [Field E] [Field Ω] {ζ : F} {ξ : E}
    {Y : ZMod m → (rootsOfUnity m F →* Ω)} {T : Matrix ι ι Ω}
set_option maxHeartbeats 2400000

/-- Fermat decomposition in an arbitrary basis of the odd middle
cohomology. The columns of A are the one-dimensional eigenspaces
of Katz, Lemma 3.1, in the convention of pullback by each diagonal. -/
structure FermatBasis (s : ι → ZMod m) (q : ℕ)
    (Y : ZMod m → (rootsOfUnity m F →* Ω)) (T : Matrix ι ι Ω) where
  V : Type u
  [fin : Fintype V]
  [dec : DecidableEq V]
  Φ : Matrix V V Ω
  σ : (Slots s → rootsOfUnity m F) → Matrix V V Ω
  A : Matrix V (Characters (Slots s) m) Ω
  B : Matrix (Characters (Slots s) m) V Ω
  left : B * A = 1
  right : A * B = 1
  eigenspaces : ∀ z, σ z * A = A * pullback Y z
  commutes : ∀ z, σ z * Φ = Φ * σ z
  inclusion : Matrix V ι Ω
  faithful : Function.Injective inclusion.mulVec
  equivariant : Φ * inclusion = inclusion * T
  summand : ∀ z, (∏ i, z i) = 1 →
    σ z * inclusion = tupleChar Y (exponentAt s) z • inclusion
  lefschetz : ∀ z, (Nat.card (FixedLine q z) : Ω) =
    (∑ i ∈ Finset.range (m-1), (q:Ω)^i) - (σ z * Φ).trace

attribute [instance] FermatBasis.fin FermatBasis.dec

namespace FermatBasis
variable (C : FermatBasis s q Y T)

theorem dual (z : Slots s → rootsOfUnity m F) : pullback Y z * C.B = C.B * C.σ z := by
  calc
    _ = (C.B * C.A) * pullback Y z * C.B := by rw [C.left,one_mul]
    _ = _ := by rw [Matrix.mul_assoc C.B,← C.eigenspaces,
      ← Matrix.mul_assoc,Matrix.mul_assoc _ C.A,C.right,Matrix.mul_one]

theorem compatible (z : Slots s → rootsOfUnity m F) :
    pullback Y z * (C.B * C.Φ * C.A) = C.B * C.Φ * C.A * pullback Y z := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,C.dual,
    Matrix.mul_assoc C.B,C.commutes,← Matrix.mul_assoc,Matrix.mul_assoc _ (C.σ z),
    C.eigenspaces,← Matrix.mul_assoc]

end FermatBasis

end BUFM.Dwork.Fermat

end
end


-- Positive.FermatCountInEigenbasis
section


/-! # Changing basis in the full fixed-point formula -/
noncomputable section
namespace BUFM.Dwork.Fermat
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open scoped Classical
variable {m : ℕ} [NeZero m] {α ι : Type u} [Fintype α] [Fintype ι]
    {s : ι → ZMod m} {q : ℕ} {F E Ω : Type u}
    [Field F] [Field E] [Field Ω] {ζ : F} {ξ : E}
    {Y : ZMod m → (rootsOfUnity m F →* Ω)} {T : Matrix ι ι Ω}
set_option maxHeartbeats 2400000

namespace FermatBasis
variable (C : FermatBasis s q Y T)

theorem faithful_inclusion : Function.Injective (C.B * C.inclusion).mulVec := by
  intro x y h
  apply C.faithful
  have h₀ := congrArg C.A.mulVec h
  rw [mulVec_mulVec,mulVec_mulVec,← Matrix.mul_assoc,C.right,Matrix.one_mul] at h₀
  exact h₀

theorem intertwines :
    C.B * C.Φ * C.A * (C.B * C.inclusion) = C.B * C.inclusion * T := by
  rw [← Matrix.mul_assoc,Matrix.mul_assoc _ C.A,C.right,Matrix.mul_one,
    Matrix.mul_assoc,C.equivariant,Matrix.mul_assoc]

theorem change_trace (z : Slots s → rootsOfUnity m F) :
    (pullback Y z * (C.B * C.Φ * C.A)).trace = (C.σ z * C.Φ).trace := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,C.dual,Matrix.trace_mul_comm,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,C.right,Matrix.one_mul]

def full (j : E →+* Ω) (hz : IsPrimitiveRoot ζ m) (hx : IsPrimitiveRoot ξ m)
    (C : FermatBasis s q (twist (j.toMonoidHom.comp (Orientation.mapRoot hz hx))) T)
    (hm : Odd (m-2)) :
    FullTrace s q (twist (j.toMonoidHom.comp (Orientation.mapRoot hz hx.inv))) T := by
  refine ⟨C.B * C.Φ * C.A,C.B * C.inclusion,C.faithful_inclusion,
    fun z ↦ ?_,C.intertwines,fun z h ↦ ?_,fun z ↦ ?_⟩
  · rw [pullback_matrix,C.compatible]
  · rw [pullback_matrix,tuple_inverse,← Matrix.mul_assoc,C.dual,
      Matrix.mul_assoc,C.summand z h,Matrix.mul_smul]
  rw [pullback_matrix,C.change_trace,C.lefschetz,hm.neg_one_pow,neg_one_mul,sub_eq_add_neg]

end FermatBasis

end BUFM.Dwork.Fermat

end
end


-- Positive.LiftedFermatAction
section



/-! # Matching the Fermat eigenbasis and the integral summand after reduction -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 1200000

open Fermat Matching
open scoped Classical
namespace Diagonal
variable {O E V ι : Type u} [CommRing O] [IsDomain O] [Field E] [Fintype V]
    [DecidableEq V] [Fintype ι] {m : ℕ} [NeZero m] {s : ι → ZMod m}
    {ξ : Oˣ} {f : O →+* E}
set_option maxHeartbeats 2400000

variable [DecidableEq ι] {a : (Slots s → rootsOfUnity m O) →* Matrix V V O}
   {c : O} 
   (F : Frame (part (a.comp (symmetry s O).subtype) (select s O) c) ι)


variable {B : Type u} [Field B] [Fintype B] {ζ : B} (hz : IsPrimitiveRoot ζ m)
    (hx : IsPrimitiveRoot ξ m) {Ω : Type u} [Field Ω] (j : E →+* Ω)
    (hf : Function.Injective f)

abbrev scalar := twist (j.toMonoidHom.comp (Orientation.mapRoot hz (fraction_root f hf hx)))
abbrev diagonalAt (hz : IsPrimitiveRoot ζ m) (hx : IsPrimitiveRoot ξ m)
    (j : E →+* Ω) (f : O →+* E)
    (a : (Slots s → rootsOfUnity m O) →* Matrix V V O)
    (z : Slots s → rootsOfUnity m B) :=
  (j.comp f).mapMatrix (a (liftRoot hz hx ∘ z))

omit [Fintype B] in
theorem lifted_summand (z : Slots s → rootsOfUnity m B) (hz' : ∏ i, z i = 1) :
    diagonalAt hz hx j f a z * F.U.map (j.comp f) =
      tupleChar (scalar hz hx j hf) (exponentAt s) z • F.U.map (j.comp f) := by
  let y : symmetry s O := ⟨liftRoot hz hx ∘ z,by
    change ∏ i, liftRoot hz hx (z i) = 1
    rw [← map_prod,hz',map_one]⟩
  change (a y.val).map (j.comp f) * F.U.map (j.comp f) = _
  rw [← Matrix.map_mul,eigen_frame F]
  have hv : (j.comp f) (select s O y).val =
      tupleChar (scalar hz hx j hf) (exponentAt s) z :=
    (eval _ (exponentAt s) y).trans (correspondence hz hx j hf z _)
  ext i k
  simp only [map_apply,Matrix.smul_apply,smul_eq_mul,map_mul,hv]

omit [Fintype B] [DecidableEq ι] in
theorem lifted_eigen (C : Decomposition s (j.comp f) a) (z : Slots s → rootsOfUnity m B) :
    diagonalAt hz hx j f a z * C.U = C.U * pullback (scalar hz hx j hf) z := by
  rw [diagonalAt,C.eigen,pullback]
  exact congrArg (fun w ↦ C.U * diagonal w)
    (funext fun t : Characters (Slots s) m ↦ correspondence hz hx j hf z t.val)

theorem faithful (q : O →+* Ω) : Function.Injective (F.U.map q).mulVec := by
  have he : F.L.map q * F.U.map q = 1 := by
    rw [← Matrix.map_mul,F.lu]
    exact q.mapMatrix.map_one
  have h : Function.LeftInverse (F.L.map q).mulVec (F.U.map q).mulVec := by
    intro x
    rw [Matrix.mulVec_mulVec,he,one_mulVec]
  exact h.injective

end Diagonal
end BUFM.Dwork.DualPair.Integral

end
end
