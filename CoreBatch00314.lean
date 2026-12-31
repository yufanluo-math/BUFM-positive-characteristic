import CoreBatch00286
import CoreBatch00297
import CoreBatch00295
import CoreBatch00287
import CoreBatch00285
import CoreBatch00281
import CoreBatch00278
import CoreBatch00293


-- Positive.SpectralTower
section




/-! # The spectral decomposition of the full auxiliary level -/
noncomputable section
namespace BUFM.Control.Cover
open Adeles Iwahori Matrix Diagonal Patch.Coefficients
universe u v w
set_option maxHeartbeats 1200000

variable {O G ι K J I M₀ X₀ : Type u} [CommRing O] [Group G] [Field K]
    [Fintype ι] [DecidableEq ι] [DecidableEq J] [Algebra O K]
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 200000

inductive SpectralTower (T₀ : CompactPoints M₀) (C₀ : Grid.{u}) [MulAction C₀.GroupAt M₀] (p j a : ℕ) [Fact p.Prime] (ιw Ω : Type u)
    [Fintype ιw] [DecidableEq ιw] [CommGroup Ω] [Fintype Ω]
    (Z₁ : Panel.MarkedSet p J) (P₀ : Alcove.Parameters J O p j) (u₀ : ℕ) (deep : ∀ k, p^(3*j+u₀) ∣ P₀.q k - 1)
    (R₀ : Representatives M₀ I) (base : Level M₀ X₀) (D : GoodLabels I O) (φ : I → G)
    {J₀ : Type u} (b : (I → ℕ → K) → OnSpaces (Factors ιw Ω p a) M₀ J₀ K (G →* Matrix ι ι K))
    (At : J → G → G → Prop) : Prop
  | levels {L₀ L X Y E : Type u} [Fintype J] [LinearOrder ι]
      [MulAction (Factors ιw Ω p a) L] [MulAction (Factors ιw Ω p a) X]
      [MulAction (Factors ιw Ω p a) Y] [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
      {T : E → Type u} [∀ e, Fintype (T e)] [∀ e, DecidableEq (T e)]
      {QY : Level M₀ Y} {QX : Level M₀ X} {QL : Level M₀ L} {QL₀ : Level M₀ L₀}
      [Fintype E] [DecidableEq E] {S : FiniteSpectrum Y E T K} {α : I → E → ℕ → K}
      (A₀ : GlobalLevels (a:=a) (ι:=ι) T₀ C₀ R₀ base QY Z₁ P₀ u₀ deep QX QL QL₀ ιw Ω)
      {U₀ : J₀ → Translates M₀}
      (hu : C₀.Columns U₀) (hb : S.Preserves QY U₀)
      (ho : ∀ hp : Lists (allFactors C₀.N) C₀.s R₀.positive,
        FromSummands (A₀.panel hp) S α b At U₀)

variable {p j a : ℕ} [Fact p.Prime] {J₀ ιw Ω : Type u} [Fintype ιw] [DecidableEq ιw]
    [CommGroup Ω] [Fintype Ω] {T₀ : CompactPoints M₀} {C₀ : Grid.{u}} [MulAction C₀.GroupAt M₀]
    {P₁ : (Factors ιw Ω p a →* K) → (G →* Matrix ι ι K) → (J₀ → K) → Prop}
    {b : (I → ℕ → K) → OnSpaces (Factors ιw Ω p a) M₀ J₀ K (G →* Matrix ι ι K)}
    {c : OnSpaces (Factors ιw Ω p a) M₀ J₀ K (G →* Matrix ι ι K)}
    {Z₁ : Panel.MarkedSet p J} {P₀ : Alcove.Parameters J O p j} {u₀ : ℕ}
    {deep : ∀ k, p^(3*j+u₀) ∣ P₀.q k - 1} {R₀ : Representatives M₀ I} {base : Level M₀ X₀}
    {D : GoodLabels I O} {φ : I → G} {At : J → G → G → Prop}

theorem SpectralTower.grid [Fintype C₀.V] (hs : Supplies D φ b c) (ht : ActsAtGood R₀ b)
    (hc : Reads c P₁) (hf : Function.Injective (algebraMap O K))
    (hp : Lists (allFactors C₀.N) C₀.s R₀.positive)
    (h : SpectralTower T₀ C₀ p j a ιw Ω Z₁ P₀ u₀ deep R₀ base D φ b At) :
    GridTower T₀ C₀ p j a ιw Ω Z₁ P₀ u₀ deep R₀ base D φ P₁ At := by
  classical
  cases h with
  | levels A hu hb ho =>
    let f {X : Type u} {P : Level M₀ X} {U : Subgroup T₀.H} (l : T₀.At P U) :=
      @Fintype.ofFinite X l.finite
    letI := f A.raised
    letI := f A.ordinaryL.level
    letI := f A.ordinaryX.level
    letI := f A.ordinaryY.level
    obtain ⟨_,ends⟩ := A.raises.depths.ends
    have hY := A.ordinaryY.factored.level
    have hm := (hY.operators hp hu).effective
    exact .levels (A.panel hp) A.deck hY A.ordinaryX.factored.level A.ordinaryL.factored.level
      ends.level A.diamonds ends.path
      (FiniteSpectrum.injective_components _ hf) ((ho hp).good ht).project hu hb.intertwine
      (((ho hp).ordered hs).constituents hc hb hm)

end BUFM.Control.Cover

end
end


-- Positive.ChangeSpectrum
section



/-! # Passing from local models to the discrete description at all depths -/
noncomputable section
namespace BUFM.Control.Cover
open Adeles Iwahori Matrix Diagonal Patch.Coefficients
universe u v w
set_option maxHeartbeats 1200000

variable {O G ι K J I M₀ X₀ : Type u} [CommRing O] [Group G] [Field K]
    [Fintype ι] [DecidableEq ι] [DecidableEq J] [Algebra O K]
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 200000

variable {p j a : ℕ} [Fact p.Prime] {J₀ ιw Ω : Type u} [Fintype ιw] [DecidableEq ιw]
    [CommGroup Ω] [Fintype Ω] {T₀ : CompactPoints M₀} {C₀ : Grid.{u}} [MulAction C₀.GroupAt M₀]
    {P₁ : (Factors ιw Ω p a →* K) → (G →* Matrix ι ι K) → (J₀ → K) → Prop}
    {b : (I → ℕ → K) → OnSpaces (Factors ιw Ω p a) M₀ J₀ K (G →* Matrix ι ι K)}
    {c : OnSpaces (Factors ιw Ω p a) M₀ J₀ K (G →* Matrix ι ι K)}
    {Z₁ : Panel.MarkedSet p J} {P₀ : Alcove.Parameters J O p j} {u₀ : ℕ}
    {deep : ∀ k, p^(3*j+u₀) ∣ P₀.q k - 1} {R₀ : Representatives M₀ I} {base : Level M₀ X₀}
    {D : GoodLabels I O} {φ : I → G} {At : J → G → G → Prop}


theorem SpectralTower.change
    {b₁ : Labelled ι G ιw Ω I M₀ J₀ K p a} (h₁ : ImpliesLocal b b₁)
    (h : SpectralTower T₀ C₀ p j a ιw Ω Z₁ P₀ u₀ deep R₀ base D φ b At) :
    SpectralTower T₀ C₀ p j a ιw Ω Z₁ P₀ u₀ deep R₀ base D φ b₁ At := by
  cases h with
  | levels A hu hb ho =>
    exact .levels A hu hb (fun hp ↦ (ho hp).change h₁)

end BUFM.Control.Cover

end
end


-- Positive.PanelSpaces
section



/-! # Automorphic spaces on the quotient before imposing the auxiliary level -/
noncomputable section
namespace BUFM.Control.Cover
open Matrix Diagonal Patch Patch.Coefficients Iwahori Alcove Adeles Panel
universe u v w
set_option maxHeartbeats 1200000

variable {p j a : ℕ} [Fact p.Prime] {O ι ιw J Ω M₀ I X Y L Z : Type u}
    [CommGroup Ω] [CommRing O] [Fintype ι] [LinearOrder ι] [Fintype J] [DecidableEq J]
    [MulAction (Factors ιw Ω p a) X] [MulAction (Factors ιw Ω p a) Y]
    [MulAction (Factors ιw Ω p a) L] [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
    {R₀ : Representatives M₀ I} {QY : Level M₀ Y}
    {Q : Cover (Factors ιw Ω p a) (GroupOf (J × ι) (p^(2*j))) X Y}

open CompactPoints Common
variable {X₀ L₀ : Type u} {T₀ : CompactPoints M₀} {C₀ : Grid.{u}} [MulAction C₀.GroupAt M₀]
    {Z₁ : Panel.MarkedSet p J} {P₀ : Parameters J O p j} {u₀ : ℕ}
    {deep : ∀ k, p^(3*j+u₀) ∣ P₀.q k - 1}
    {QX : Level M₀ X} {QL : Level M₀ L} {QL₀ : Level M₀ L₀} {base : Level M₀ X₀}
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 145000

open Adeles.Pieces
variable {G K J₀ : Type u} [Group G] [Field K] [Algebra O K]
    {A : PanelQuotient (a:=a) (ι:=ι) T₀ R₀ QY Z₁ P₀ u₀ deep QX QL ιw Ω}
    {U : J₀ → Translates M₀}
    {b : (I → ℕ → K) → OnSpaces (Factors ιw Ω p a) M₀ J₀ K (G →* Matrix ι ι K)}
    {At : J → G → G → Prop}

namespace PanelQuotient

abbrev kernelAt (A : PanelQuotient (a:=a) (ι:=ι) T₀ R₀ QY Z₁ P₀ u₀ deep QX QL ιw Ω) :=
  kernelGroup (A.reciprocity.chars.levels ι).χ

/-- The pieces on the space of functions with level only away from the
auxiliary places. Each is stable under the full product of their groups. -/
structure SpectralFamily (A : PanelQuotient (a:=a) (ι:=ι) T₀ R₀ QY Z₁ P₀ u₀ deep QX QL ιw Ω)
    (K : Type u) [Field K] where
  index : Type u
  V : index → Submodule K (A.M → K)
  stable : ∀ i g x, x ∈ V i → Pieces.translation A.M K (g : ProductGroup A.places ι) x ∈ V i
  indep : iSupIndep V
  total : ∀ y, pull K A.F.π y ∈ iSup V

omit [Fintype J] [DecidableEq J] [Algebra O K] in
theorem SpectralFamily.level (T : SpectralFamily A K) : Pieces.AtLevel A.F A.kernelAt T.V :=
  at_quotient (kernel_quotient A.kernel) T.stable T.indep T.total

abbrev SpectralFamily.atY (T : SpectralFamily A K) := Pieces.restricted A.F T.V

structure PiecesAt (T : SpectralFamily A K) (U : J₀ → Translates M₀)
    (b : (I → ℕ → K) → OnSpaces (Factors ιw Ω p a) M₀ J₀ K (G →* Matrix ι ι K))
    (At : J → G → G → Prop) : Prop where
  columns : ∀ i j y, y ∈ T.atY i → (U j).op QY y ∈ T.atY i
  local_data : ∀ i, T.atY i ≠ ⊥ → ∃ (α : I → ℕ → K) (z : Factors ιw Ω p a →* K)
    (r : G →* Matrix ι ι K),
    (∀ d y, y ∈ T.atY i → shift d y = z d • y) ∧ b α QY U (T.atY i) r ∧
      ∀ k g v, At k g v → Nonempty (SplitCompatibility A.reciprocity k (T.level.action i) r g v)

end PanelQuotient
end BUFM.Control.Cover

end
end


-- Positive.WeightOnPanel
section




/-! # Diamond operators away from the auxiliary places -/
noncomputable section
namespace BUFM.Control.Cover
open Matrix Diagonal Patch Patch.Coefficients Iwahori Alcove Adeles Panel
universe u v w
set_option maxHeartbeats 1200000

variable {p j a : ℕ} [Fact p.Prime] {O ι ιw J Ω M₀ I X Y L Z : Type u}
    [CommGroup Ω] [CommRing O] [Fintype ι] [LinearOrder ι] [Fintype J] [DecidableEq J]
    [MulAction (Factors ιw Ω p a) X] [MulAction (Factors ιw Ω p a) Y]
    [MulAction (Factors ιw Ω p a) L] [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
    {R₀ : Representatives M₀ I} {QY : Level M₀ Y}
    {Q : Cover (Factors ιw Ω p a) (GroupOf (J × ι) (p^(2*j))) X Y}

open CompactPoints Common
variable {X₀ L₀ : Type u} {T₀ : CompactPoints M₀} {C₀ : Grid.{u}} [MulAction C₀.GroupAt M₀]
    {Z₁ : Panel.MarkedSet p J} {P₀ : Parameters J O p j} {u₀ : ℕ}
    {deep : ∀ k, p^(3*j+u₀) ∣ P₀.q k - 1}
    {QX : Level M₀ X} {QL : Level M₀ L} {QL₀ : Level M₀ L₀} {base : Level M₀ X₀}
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 145000

open Adeles.Pieces
variable {G K J₀ : Type u} [Group G] [Field K] [Algebra O K]
    {A : PanelQuotient (a:=a) (ι:=ι) T₀ R₀ QY Z₁ P₀ u₀ deep QX QL ιw Ω}
    {U : J₀ → Translates M₀}
    {b : (I → ℕ → K) → OnSpaces (Factors ιw Ω p a) M₀ J₀ K (G →* Matrix ι ι K)}
    {At : J → G → G → Prop}

namespace PanelQuotient

variable {T : SpectralFamily A K}
    [Fintype ιw] [DecidableEq ιw] [Fintype Ω] [CharZero K] [IsAlgClosed K]

structure WeightAction (T : SpectralFamily A K) where
  op : Factors ιw Ω p a →* Module.End K (A.M → K)
  stable : ∀ i d x, x ∈ T.V i → op d x ∈ T.V i
  commute : ∀ d (g : ProductGroup A.places ι) x,
    Pieces.translation A.M K g (op d x) = op d (Pieces.translation A.M K g x)
  follows : ∀ d y, op d (pull K A.F.π y) = pull K A.F.π (shift d y)

namespace WeightAction
variable (B : WeightAction T)

omit [Algebra O K] [Fintype J] [DecidableEq J] [CharZero K] [IsAlgClosed K] [Fintype ιw] [DecidableEq ιw] [Fintype Ω] in
theorem invariant : Diamond.Invariant T.V B.op := ⟨B.stable,T.indep⟩

def refined (B : WeightAction T) : SpectralFamily A K where
  index := T.index × (Factors ιw Ω p a →* Kˣ)
  V := Diamond.split T.V B.op
  stable := by
    intro i g x hx
    refine ⟨T.stable _ _ _ hx.1,fun d ↦ ?_⟩
    rw [← B.commute,hx.2 d,map_smul]
  indep := B.invariant.independent
  total y := B.invariant.total (T.total y)

abbrev key (i : B.refined.index) := Prod.fst (α := T.index) (β := Factors ιw Ω p a →* Kˣ) i
abbrev char (i : B.refined.index) := Prod.snd (α := T.index) (β := Factors ιw Ω p a →* Kˣ) i

def factor (i : B.refined.index) :
    Jacquet.Factor (T.level.action (B.key i)) (B.refined.level.action i) where
  π := ((Diamond.projector B.op (B.char i)).comp (T.V (B.key i)).subtype).codRestrict _
    (fun x ↦ ⟨Diamond.maps (B.stable _) _ x.prop, Diamond.projects _ _ _⟩)
  ι := (B.refined.V i).subtype.codRestrict _ (fun x ↦ x.prop.1)
  project g x :=
    Subtype.ext (Diamond.intertwines B.op (B.char i) _ (fun d ↦ B.commute d g) x.val).symm
  embed _ _ := rfl
  left z := Subtype.ext (Diamond.fixed z.prop.2)

end WeightAction

end PanelQuotient
end BUFM.Control.Cover

end
end


-- Positive.PanelWeightVectors
section



/-! # The level after decomposition by the finite group at the prescribed places -/
noncomputable section
namespace BUFM.Control.Cover
open Matrix Diagonal Patch Patch.Coefficients Iwahori Alcove Adeles Panel
universe u v w
set_option maxHeartbeats 1200000

variable {p j a : ℕ} [Fact p.Prime] {O ι ιw J Ω M₀ I X Y L Z : Type u}
    [CommGroup Ω] [CommRing O] [Fintype ι] [LinearOrder ι] [Fintype J] [DecidableEq J]
    [MulAction (Factors ιw Ω p a) X] [MulAction (Factors ιw Ω p a) Y]
    [MulAction (Factors ιw Ω p a) L] [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
    {R₀ : Representatives M₀ I} {QY : Level M₀ Y}
    {Q : Cover (Factors ιw Ω p a) (GroupOf (J × ι) (p^(2*j))) X Y}

open CompactPoints Common
variable {X₀ L₀ : Type u} {T₀ : CompactPoints M₀} {C₀ : Grid.{u}} [MulAction C₀.GroupAt M₀]
    {Z₁ : Panel.MarkedSet p J} {P₀ : Parameters J O p j} {u₀ : ℕ}
    {deep : ∀ k, p^(3*j+u₀) ∣ P₀.q k - 1}
    {QX : Level M₀ X} {QL : Level M₀ L} {QL₀ : Level M₀ L₀} {base : Level M₀ X₀}
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 145000

open Adeles.Pieces
variable {G K J₀ : Type u} [Group G] [Field K] [Algebra O K]
    {A : PanelQuotient (a:=a) (ι:=ι) T₀ R₀ QY Z₁ P₀ u₀ deep QX QL ιw Ω}
    {U : J₀ → Translates M₀}
    {b : (I → ℕ → K) → OnSpaces (Factors ιw Ω p a) M₀ J₀ K (G →* Matrix ι ι K)}
    {At : J → G → G → Prop}

namespace PanelQuotient

variable {T : SpectralFamily A K}
    [Fintype ιw] [DecidableEq ιw] [Fintype Ω] [CharZero K] [IsAlgClosed K]

namespace WeightAction
variable (B : WeightAction T)
omit [Fintype J] [DecidableEq J] [Algebra O K]

theorem member (i : B.refined.index) (y : Y → K) :
    y ∈ B.refined.atY i ↔ y ∈ T.atY (B.key i) ∧
      ∀ d, shift d y = Diamond.value (B.char i) d • y := by
  change pull K A.F.π y ∈ (T.V (B.key i) ⊓ Diamond.weight B.op (B.char i)) ↔ _
  rw [Submodule.mem_inf]
  refine and_congr_right fun _ ↦ ⟨fun h d ↦ ?_,fun h d ↦ ?_⟩
  · apply Pieces.injective A.F
    rw [map_smul,← B.follows,h d]
  · rw [B.follows,h,map_smul]

theorem below (i : B.refined.index) : B.refined.atY i ≤ T.atY (B.key i) :=
  fun y h ↦ ((B.member i y).mp h).1

theorem stable_columns
    (hc : ∀ i j y, y ∈ T.atY i → (U j).op QY y ∈ T.atY i)
    (hd : ∀ j (d : Factors ιw Ω p a) (y : Y → K),
      shift d ((U j).op QY y) = (U j).op QY (shift d y))
    (i : B.refined.index) (j : J₀) (y : Y → K) (hy : y ∈ B.refined.atY i) :
    (U j).op QY y ∈ B.refined.atY i := by
  obtain ⟨hv,hz⟩ := (B.member i y).mp hy
  refine (B.member _ _).mpr ⟨hc _ _ _ hv, fun d ↦ ?_⟩
  rw [hd,hz,map_smul]

end WeightAction

end PanelQuotient
end BUFM.Control.Cover

end
end


-- Positive.BeforeWeight
section


/-! # Application of compatibility and stable factors before separating weights -/
noncomputable section
namespace BUFM.Control.Cover
open Matrix Diagonal Patch Patch.Coefficients Iwahori Alcove Adeles Panel
universe u v w
set_option maxHeartbeats 1200000

variable {p j a : ℕ} [Fact p.Prime] {O ι ιw J Ω M₀ I X Y L Z : Type u}
    [CommGroup Ω] [CommRing O] [Fintype ι] [LinearOrder ι] [Fintype J] [DecidableEq J]
    [MulAction (Factors ιw Ω p a) X] [MulAction (Factors ιw Ω p a) Y]
    [MulAction (Factors ιw Ω p a) L] [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
    {R₀ : Representatives M₀ I} {QY : Level M₀ Y}
    {Q : Cover (Factors ιw Ω p a) (GroupOf (J × ι) (p^(2*j))) X Y}

open CompactPoints Common
variable {X₀ L₀ : Type u} {T₀ : CompactPoints M₀} {C₀ : Grid.{u}} [MulAction C₀.GroupAt M₀]
    {Z₁ : Panel.MarkedSet p J} {P₀ : Parameters J O p j} {u₀ : ℕ}
    {deep : ∀ k, p^(3*j+u₀) ∣ P₀.q k - 1}
    {QX : Level M₀ X} {QL : Level M₀ L} {QL₀ : Level M₀ L₀} {base : Level M₀ X₀}
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 145000

open Adeles.Pieces
variable {G K J₀ : Type u} [Group G] [Field K] [Algebra O K]
    {A : PanelQuotient (a:=a) (ι:=ι) T₀ R₀ QY Z₁ P₀ u₀ deep QX QL ιw Ω}
    {U : J₀ → Translates M₀}
    {b : (I → ℕ → K) → OnSpaces (Factors ιw Ω p a) M₀ J₀ K (G →* Matrix ι ι K)}
    {At : J → G → G → Prop}

namespace PanelQuotient

variable {T : SpectralFamily A K}
    [Fintype ιw] [DecidableEq ιw] [Fintype Ω] [CharZero K] [IsAlgClosed K]

def Restricts {M Δ N Y' K' I' : Type u} [CommGroup Δ] [Field K']
    (c : I' → OnSpaces Δ M N K' Y') : Prop :=
  ∀ {X' : Type u} [MulAction Δ X'] {P : Level M X'} {U : N → Translates M}
    {s t : Set (X' → K')} {r : Y'} {a : I'}, t ⊆ s → c a P U s r → c a P U t r

structure Whole (T : SpectralFamily A K) (U : J₀ → Translates M₀)
    (b : (I → ℕ → K) → OnSpaces (Factors ιw Ω p a) M₀ J₀ K (G →* Matrix ι ι K))
    (At : J → G → G → Prop) : Prop where
  columns : ∀ i j y, y ∈ T.atY i → (U j).op QY y ∈ T.atY i
  local_data : ∀ i, T.atY i ≠ ⊥ → ∃ (α : I → ℕ → K) (r : G →* Matrix ι ι K),
    b α QY U (T.atY i) r ∧
      ∀ k g v, At k g v → Nonempty (SplitCompatibility A.reciprocity k (T.level.action i) r g v)

omit [Fintype J] in
theorem Whole.pieces (B : WeightAction T)
    (h : Whole T U b At) (hb : Restricts b)
    (hd : ∀ j (d : Factors ιw Ω p a) (y : Y → K),
      shift d ((U j).op QY y) = (U j).op QY (shift d y)) :
    PiecesAt B.refined U b At := by
  refine ⟨B.stable_columns h.columns hd,?_⟩
  intro i hi
  have hn : T.atY (B.key i) ≠ ⊥ := fun h ↦ hi (bot_unique ((B.below i).trans h.le))
  obtain ⟨α,r,hw,hc⟩ := h.local_data _ hn
  refine ⟨α,Diamond.value (B.char i),r,fun d y hy ↦ ((B.member i y).mp hy).2 d,
    hb (B.below i) hw, fun k g v hp ↦ ?_⟩
  exact (hc k g v hp).map (fun H ↦ H.factor (B.factor i))

end PanelQuotient
end BUFM.Control.Cover

end
end


-- Positive.GlobalSummands
section



/-! # One automorphic decomposition at all depths and the induced diamond operators -/
noncomputable section
namespace BUFM.Control.Cover
open Matrix Diagonal Patch Patch.Coefficients Iwahori Alcove Adeles Panel
universe u v w
set_option maxHeartbeats 1200000

variable {p j a : ℕ} [Fact p.Prime] {O ι ιw J Ω M₀ I X Y L Z : Type u}
    [CommGroup Ω] [CommRing O] [Fintype ι] [LinearOrder ι] [Fintype J] [DecidableEq J]
    [MulAction (Factors ιw Ω p a) X] [MulAction (Factors ιw Ω p a) Y]
    [MulAction (Factors ιw Ω p a) L] [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
    {R₀ : Representatives M₀ I} {QY : Level M₀ Y}
    {Q : Cover (Factors ιw Ω p a) (GroupOf (J × ι) (p^(2*j))) X Y}

open CompactPoints Common
variable {X₀ L₀ : Type u} {T₀ : CompactPoints M₀} {C₀ : Grid.{u}} [MulAction C₀.GroupAt M₀]
    {Z₁ : Panel.MarkedSet p J} {P₀ : Parameters J O p j} {u₀ : ℕ}
    {deep : ∀ k, p^(3*j+u₀) ∣ P₀.q k - 1}
    {QX : Level M₀ X} {QL : Level M₀ L} {QL₀ : Level M₀ L₀} {base : Level M₀ X₀}
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 145000

namespace GlobalLevels
variable (B : GlobalLevels (a:=a) (ι:=ι) T₀ C₀ R₀ base QY Z₁ P₀ u₀ deep QX QL QL₀ ιw Ω)

open PanelQuotient
variable {G K J₀ : Type u} [Group G] [Field K] [Algebra O K]
    {U : J₀ → Translates M₀}
    {b : (I → ℕ → K) → OnSpaces (Factors ιw Ω p a) M₀ J₀ K (G →* Matrix ι ι K)}
    {At : J → G → G → Prop}
    (hp : Lists (allFactors C₀.N) C₀.s R₀.positive) (W : SmoothPieces T₀ K)

def spaces : (B.panel hp).SpectralFamily K where
  index := W.index
  V := W.outer B.outside
  stable := W.outer_stable B.outside
  indep := W.outer_independent B.outside
  total := W.outer_total B.outside B.splitsY B.ordinaryY.level

omit [Algebra O K] [Fintype J] [DecidableEq J] in
theorem at_level (i : W.index) :
    (B.spaces hp W).atY i = Adeles.Pieces.restricted QY W.space i :=
  W.level_eq B.outside B.splitsY B.ordinaryY.level i

def supported : Outside.Lifted B.q B.V B.χ :=
  Outside.lifted B.splitsL B.retainedLevel (fun d ↦ by
    obtain ⟨t,ht,he,_⟩ := B.lifts.supported d
    exact ⟨t,ht,he⟩)

def weightAction : WeightAction (B.spaces hp W) where
  op := B.supported.action B.outside K
  stable i d x hx := by
    have he : pull K B.outside.q.π (B.supported.action B.outside K d x) =
        pull K (T₀.translate (B.supported.rep d).val) (pull K B.outside.q.π x) :=
      funext (B.supported.apply_rep B.outside d x)
    exact (congrArg (fun f ↦ f ∈ W.space i) he).mpr
      (W.stable i (B.supported.rep d).val (pull K B.outside.q.π x) hx)
  commute d g x := funext (B.supported.central B.outside d g⁻¹ x)
  follows d y := by
    funext m
    have he := B.splitsY.transfer B.outside B.ordinaryY.level (B.supported.normal (B.supported.rep d))
      _ (B.lifts.small _ (B.supported.supported d)) m
    rw [B.supported.section_eq] at he
    exact congrArg y he
end GlobalLevels


end BUFM.Control.Cover

end
end


-- Positive.FinitePanelSpectrum
section


/-! # Finiteness, choice of coordinates and the simultaneous auxiliary projection -/
noncomputable section
namespace BUFM.Control.Cover
open Matrix Diagonal Patch Patch.Coefficients Iwahori Alcove Adeles Panel
universe u v w
set_option maxHeartbeats 1200000

variable {p j a : ℕ} [Fact p.Prime] {O ι ιw J Ω M₀ I X Y L Z : Type u}
    [CommGroup Ω] [CommRing O] [Fintype ι] [LinearOrder ι] [Fintype J] [DecidableEq J]
    [MulAction (Factors ιw Ω p a) X] [MulAction (Factors ιw Ω p a) Y]
    [MulAction (Factors ιw Ω p a) L] [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
    {R₀ : Representatives M₀ I} {QY : Level M₀ Y}
    {Q : Cover (Factors ιw Ω p a) (GroupOf (J × ι) (p^(2*j))) X Y}

open CompactPoints Common
variable {X₀ L₀ : Type u} {T₀ : CompactPoints M₀} {C₀ : Grid.{u}} [MulAction C₀.GroupAt M₀]
    {Z₁ : Panel.MarkedSet p J} {P₀ : Parameters J O p j} {u₀ : ℕ}
    {deep : ∀ k, p^(3*j+u₀) ∣ P₀.q k - 1}
    {QX : Level M₀ X} {QL : Level M₀ L} {QL₀ : Level M₀ L₀} {base : Level M₀ X₀}
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 145000

open Adeles.Pieces
variable {G K J₀ : Type u} [Group G] [Field K] [Algebra O K]
    {A : PanelQuotient (a:=a) (ι:=ι) T₀ R₀ QY Z₁ P₀ u₀ deep QX QL ιw Ω}
    {U : J₀ → Translates M₀}
    {b : (I → ℕ → K) → OnSpaces (Factors ιw Ω p a) M₀ J₀ K (G →* Matrix ι ι K)}
    {At : J → G → G → Prop}

namespace PanelQuotient

set_option maxHeartbeats 6000000
variable {T : SpectralFamily A K}

omit [Fintype J] in
theorem PiecesAt.finite [Finite Y] (h : PiecesAt T U b At) :
    ∃ (E : Type u) (_ : Fintype E) (_ : DecidableEq E) (Z : E → Type u)
      (_ : ∀ e, Fintype (Z e)) (_ : ∀ e, DecidableEq (Z e))
      (S : FiniteSpectrum Y E Z K) (α : I → E → ℕ → K),
      S.Preserves QY U ∧ FromSummands A S α b At U := by
  obtain ⟨E,fe,di,l,hl,hn,hs⟩ := Decomposition.finite_sum T.level.independent T.level.complete
  let S := Decomposition.spectrum hs
  have he : ∀ e, Set.range (S.inc e) = (T.atY (l e) : Set (Y → K)) :=
    fun e ↦ Decomposition.image hs e
  choose α z r hw hd hc using fun e ↦ h.local_data _ (hn e)
  refine ⟨E,fe,di,_,inferInstance,inferInstance,S,(fun i e ↦ α e i),?_,?_⟩
  · intro j e v
    have hh : (U j).op QY (S.inc e v) ∈ (T.atY (l e) : Set (Y → K)) := by
      apply h.columns
      rw [← SetLike.mem_coe,← he]
      exact ⟨v,rfl⟩
    rw [← he] at hh
    obtain ⟨w,hw'⟩ := hh
    exact ⟨w,hw'.symm⟩
  · unfold FromSummands
    refine ⟨z,r,fun e d v ↦ hw e d _ ?_,fun e ↦ ?_,fun e ↦ ?_⟩
    · rw [← SetLike.mem_coe,← he]
      exact ⟨v,rfl⟩
    · rw [he]
      exact hd e
    · exact ⟨{ W := T.V (l e)
               R := T.level.action (l e)
               b := Pieces.AtLevel.lift he e
               chart := T.level.chart he e
               component := T.level.productProjection he O hl e
               localAt := hc e }⟩

end PanelQuotient
end BUFM.Control.Cover

end
end


-- Positive.GlobalPlaceInclusion
section




/-! # Embedding the split factor at a partial level into the whole representation -/
noncomputable section
namespace BUFM.Control.Cover
open Matrix Diagonal Patch Patch.Coefficients Iwahori Alcove Adeles Panel
universe u v w
set_option maxHeartbeats 1200000

variable {p j a : ℕ} [Fact p.Prime] {O ι ιw J Ω M₀ I X Y L Z : Type u}
    [CommGroup Ω] [CommRing O] [Fintype ι] [LinearOrder ι] [Fintype J] [DecidableEq J]
    [MulAction (Factors ιw Ω p a) X] [MulAction (Factors ιw Ω p a) Y]
    [MulAction (Factors ιw Ω p a) L] [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
    {R₀ : Representatives M₀ I} {QY : Level M₀ Y}
    {Q : Cover (Factors ιw Ω p a) (GroupOf (J × ι) (p^(2*j))) X Y}

open CompactPoints Common
variable {X₀ L₀ : Type u} {T₀ : CompactPoints M₀} {C₀ : Grid.{u}} [MulAction C₀.GroupAt M₀]
    {Z₁ : Panel.MarkedSet p J} {P₀ : Parameters J O p j} {u₀ : ℕ}
    {deep : ∀ k, p^(3*j+u₀) ∣ P₀.q k - 1}
    {QX : Level M₀ X} {QL : Level M₀ L} {QL₀ : Level M₀ L₀} {base : Level M₀ X₀}
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 145000

namespace GlobalLevels
variable (B : GlobalLevels (a:=a) (ι:=ι) T₀ C₀ R₀ base QY Z₁ P₀ u₀ deep QX QL QL₀ ιw Ω)

open PanelQuotient
variable {G K J₀ : Type u} [Group G] [Field K] [Algebra O K]
    {U : J₀ → Translates M₀}
    {b : (I → ℕ → K) → OnSpaces (Factors ιw Ω p a) M₀ J₀ K (G →* Matrix ι ι K)}
    {At : J → G → G → Prop}
    (hp : Lists (allFactors C₀.N) C₀.s R₀.positive) (W : SmoothPieces T₀ K)


abbrev place (i : W.index) (k : J) :=
  W.representation i (B.q.incl.comp (Panel.enter B.places ι k))

abbrev away (i : W.index) (k : J) :=
  ((B.panel hp).reciprocity.chars.levels ι).awaySpace k ((B.spaces hp W).level.action i)

def intoFull (i : W.index) (k : J) :
    B.away hp W i k →ₗ[K] W.space i :=
  (W.fromOuter B.outside i).comp (B.away hp W i k).subtype

omit [Fintype J] [DecidableEq J] [Algebra O K] in
theorem intoFull_injective (i : W.index) (k : J) :
    Function.Injective (B.intoFull hp W i k) :=
  fun _ _ h ↦ Subtype.ext (W.fromOuter_injective B.outside i h)

abbrev fromPlace (i : W.index) (k : J) :=
  ((B.panel hp).reciprocity.chars.levels ι).inside k ((B.spaces hp W).level.action i)

omit [Fintype J] [Algebra O K] in
theorem intoFull_equivariant (i : W.index) (k : J)
    (g : localGL B.places ι k) (x : B.away hp W i k) :
    B.intoFull hp W i k (B.fromPlace hp W i k g x) =
      B.place W i k g (B.intoFull hp W i k x) := by
  apply Subtype.ext
  funext a
  have he := W.equivariant B.outside i (Panel.enter B.places ι k g) x.val a
  change _ = x.val.val (B.outside.q.π (T₀.translate (B.q.incl (Panel.enter B.places ι k g⁻¹)) a))
  rw [map_inv (Panel.enter B.places ι k) g]
  exact he

variable {B hp W}
omit [Fintype J] in
theorem comparison_at_level {r : G →* Matrix ι ι K} {φ τ : G} {k : J} {i : W.index}
    (C : LocalComparison B.reciprocity k (B.place W i k) r φ τ) :
    Nonempty (LocalComparison (W := ↥(B.away hp W i k)) (B.panel hp).reciprocity k (B.fromPlace hp W i k) r φ τ) :=
  C.restrict (B.intoFull hp W i k) (B.intoFull_injective hp W i k) (B.intoFull_equivariant hp W i k)
end GlobalLevels


end BUFM.Control.Cover

end
end


-- Positive.OrderOnPieces
section


/-! # Independence of the given equality test on matrix indices -/
noncomputable section
namespace BUFM.Control.Cover
open Matrix Diagonal Patch Patch.Coefficients Iwahori Alcove Adeles Panel
universe u v w
set_option maxHeartbeats 1200000

variable {p j a : ℕ} [Fact p.Prime] {O ι ιw J Ω M₀ I X Y L Z : Type u}
    [CommGroup Ω] [CommRing O] [Fintype ι] [LinearOrder ι] [Fintype J] [DecidableEq J]
    [MulAction (Factors ιw Ω p a) X] [MulAction (Factors ιw Ω p a) Y]
    [MulAction (Factors ιw Ω p a) L] [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
    {R₀ : Representatives M₀ I} {QY : Level M₀ Y}
    {Q : Cover (Factors ιw Ω p a) (GroupOf (J × ι) (p^(2*j))) X Y}

open CompactPoints Common
variable {X₀ L₀ : Type u} {T₀ : CompactPoints M₀} {C₀ : Grid.{u}} [MulAction C₀.GroupAt M₀]
    {Z₁ : Panel.MarkedSet p J} {P₀ : Parameters J O p j} {u₀ : ℕ}
    {deep : ∀ k, p^(3*j+u₀) ∣ P₀.q k - 1}
    {QX : Level M₀ X} {QL : Level M₀ L} {QL₀ : Level M₀ L₀} {base : Level M₀ X₀}
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 145000

open Adeles.Pieces
variable {G K J₀ : Type u} [Group G] [Field K] [Algebra O K]
    {A : PanelQuotient (a:=a) (ι:=ι) T₀ R₀ QY Z₁ P₀ u₀ deep QX QL ιw Ω}
    {U : J₀ → Translates M₀}
    {b : (I → ℕ → K) → OnSpaces (Factors ιw Ω p a) M₀ J₀ K (G →* Matrix ι ι K)}
    {At : J → G → G → Prop}

namespace PanelQuotient

variable [d : DecidableEq ι]

def AtOrder (T : SpectralFamily A K) (U : J₀ → Translates M₀)
    (b : (I → ℕ → K) → OnSpaces (Factors ιw Ω p a) M₀ J₀ K (G →* Matrix ι ι K))
    (At : J → G → G → Prop) : Prop := by
  have he : d = (@LinearOrder.toDecidableEq ι _) := Subsingleton.elim _ _
  subst d
  exact PiecesAt T U b At

omit [Fintype J] in
theorem AtOrder.finite [Finite Y] {T : SpectralFamily A K}
    {b₁ : (I → ℕ → K) → OnSpaces (Factors ιw Ω p a) M₀ J₀ K (G →* Matrix ι ι K)}
    (h : AtOrder T U b₁ At) :
    ∃ (E : Type u) (_ : Fintype E) (_ : DecidableEq E) (Z : E → Type u)
      (_ : ∀ e, Fintype (Z e)) (_ : ∀ e, DecidableEq (Z e))
      (S : FiniteSpectrum Y E Z K) (α : I → E → ℕ → K),
      S.Preserves QY U ∧ FromSummands A S α b₁ At U := by
  have he : d = (@LinearOrder.toDecidableEq ι _) := Subsingleton.elim _ _
  subst d
  exact PiecesAt.finite h

end PanelQuotient
end BUFM.Control.Cover

end
end


-- Positive.WholeRepresentations
section




/-! # From a global discrete constituent to its weight subspaces at the finite level -/
noncomputable section
namespace BUFM.Control.Cover
open Matrix Diagonal Patch Patch.Coefficients Iwahori Alcove Adeles Panel
universe u v w
set_option maxHeartbeats 1200000

variable {p j a : ℕ} [Fact p.Prime] {O ι ιw J Ω M₀ I X Y L Z : Type u}
    [CommGroup Ω] [CommRing O] [Fintype ι] [LinearOrder ι] [Fintype J] [DecidableEq J]
    [MulAction (Factors ιw Ω p a) X] [MulAction (Factors ιw Ω p a) Y]
    [MulAction (Factors ιw Ω p a) L] [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
    {R₀ : Representatives M₀ I} {QY : Level M₀ Y}
    {Q : Cover (Factors ιw Ω p a) (GroupOf (J × ι) (p^(2*j))) X Y}

open CompactPoints Common
variable {X₀ L₀ : Type u} {T₀ : CompactPoints M₀} {C₀ : Grid.{u}} [MulAction C₀.GroupAt M₀]
    {Z₁ : Panel.MarkedSet p J} {P₀ : Parameters J O p j} {u₀ : ℕ}
    {deep : ∀ k, p^(3*j+u₀) ∣ P₀.q k - 1}
    {QX : Level M₀ X} {QL : Level M₀ L} {QL₀ : Level M₀ L₀} {base : Level M₀ X₀}
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 145000

namespace GlobalLevels
variable (B : GlobalLevels (a:=a) (ι:=ι) T₀ C₀ R₀ base QY Z₁ P₀ u₀ deep QX QL QL₀ ιw Ω)

open PanelQuotient
variable {G K J₀ : Type u} [Group G] [Field K] [Algebra O K]
    {U : J₀ → Translates M₀}
    {b : (I → ℕ → K) → OnSpaces (Factors ιw Ω p a) M₀ J₀ K (G →* Matrix ι ι K)}
    {At : J → G → G → Prop}
    (hp : Lists (allFactors C₀.N) C₀.s R₀.positive) (W : SmoothPieces T₀ K)

def OnRepresentations (B : GlobalLevels (a:=a) (ι:=ι) T₀ C₀ R₀ base QY Z₁ P₀ u₀ deep QX QL QL₀ ιw Ω)
    (U : J₀ → Translates M₀)
    (c₁ : (I → ℕ → K) → OnComponents (Factors ιw Ω p a) T₀ J₀ K (G →* Matrix ι ι K))
    (At : J → G → G → Prop) : Prop :=
  ∀ V : Submodule K (M₀ → K), ∀ h : T₀.AutomorphicPart V,
    V.comap (Adeles.pull K QY.π) ≠ ⊥ →
    ∃ (α : I → ℕ → K) (r : G →* Matrix ι ι K),
    c₁ α h QY B.UY U r ∧
      ∀ k g v, At k g v →
        OnSimple B.reciprocity k h (B.q.incl.comp (Panel.enter B.places ι k)) r g v

variable {B hp W} {c₁ : (I → ℕ → K) → OnComponents (Factors ιw Ω p a) T₀ J₀ K (G →* Matrix ι ι K)}

omit [Fintype J] in
theorem OnRepresentations.whole [CharZero K] (j₀ : ℂ ≃+* K) (h : B.OnRepresentations U c₁ At)
    (hr : Adeles.Restriction c₁ b)
    (hw : ∀ i, T₀.AutomorphicPart (W.space i)) (hu : C₀.Columns U) :
    Whole (B.spaces hp W) U b At := by
  refine ⟨?_,?_⟩
  · intro i j y hy
    rw [B.at_level] at hy ⊢
    have he := (B.ordinaryY.factored.level.operators hp hu).effective j
    obtain ⟨u,_,hL⟩ := hu
    exact W.at_sum (B.apart.off (hL j)) he i hy
  · intro i hi
    rw [B.at_level] at hi ⊢
    obtain ⟨α,r,hb,hc⟩ := h _ (hw i) hi
    refine ⟨α,r,hr B.ordinaryY.level hi hb,?_⟩
    intro k g v ha
    obtain ⟨C⟩ := (hc k g v ha).global j₀ (q:=B.q) B.splitsY B.ordinaryY.level hi
    rw [(hw i).representation W i] at C
    exact comparison_at_level (hp:=hp) (B:=B) (W:=W) (i:=i) C

variable [Fintype ιw] [DecidableEq ιw] [Fintype Ω] [CharZero K] [IsAlgClosed K]

omit [Fintype J] in
theorem OnRepresentations.decompose (j₀ : ℂ ≃+* K) (h : B.OnRepresentations U c₁ At)
    (hr : Adeles.Restriction c₁ b)
    (hw : ∀ i, T₀.AutomorphicPart (W.space i))
    (hu : C₀.Columns U) (hb : Restricts b) :
    PiecesAt (B.weightAction hp W).refined U b At :=
  (h.whole (hp:=hp) j₀ hr hw hu).pieces _ hb
    (Grid.column_commutes B.ordinaryY.factored.level hp hu B.diamonds)
end GlobalLevels


end BUFM.Control.Cover

end
end


-- Positive.SpaceTower
section


/-! # From the decomposition away from auxiliary primes to the finite-level tower -/
noncomputable section
namespace BUFM.Control.Cover
open Adeles Iwahori Matrix Diagonal Patch.Coefficients
universe u v w
set_option maxHeartbeats 1200000

variable {O G ι K J I M₀ X₀ : Type u} [CommRing O] [Group G] [Field K]
    [Fintype ι] [d : DecidableEq ι] [DecidableEq J] [Algebra O K]
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 200000

inductive SpaceTower (T₀ : CompactPoints M₀) (C₀ : Grid.{u}) [MulAction C₀.GroupAt M₀] (p j a : ℕ) [Fact p.Prime] (ιw Ω : Type u)
    [Fintype ιw] [DecidableEq ιw] [CommGroup Ω] [Fintype Ω]
    (Z₁ : Panel.MarkedSet p J) (P₀ : Alcove.Parameters J O p j) (u₀ : ℕ) (deep : ∀ k, p^(3*j+u₀) ∣ P₀.q k - 1)
    (R₀ : Representatives M₀ I) (base : Level M₀ X₀) (D : GoodLabels I O) (φ : I → G)
    {J₀ : Type u} (b : (I → ℕ → K) → OnSpaces (Factors ιw Ω p a) M₀ J₀ K (G →* Matrix ι ι K))
    (At : J → G → G → Prop) : Prop
  | levels {L₀ L X Y : Type u} [Fintype J] [LinearOrder ι]
      [MulAction (Factors ιw Ω p a) L] [MulAction (Factors ιw Ω p a) X]
      [MulAction (Factors ιw Ω p a) Y] [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
      {QY : Level M₀ Y} {QX : Level M₀ X} {QL : Level M₀ L} {QL₀ : Level M₀ L₀}
      (A₀ : GlobalLevels (a:=a) (ι:=ι) T₀ C₀ R₀ base QY Z₁ P₀ u₀ deep QX QL QL₀ ιw Ω)
      {U₀ : J₀ → Translates M₀}
      (hu : C₀.Columns U₀) (hp : Lists (allFactors C₀.N) C₀.s R₀.positive)
      (T : (A₀.panel hp).SpectralFamily K) (h : PanelQuotient.AtOrder (d:=d) T U₀ b At)

variable {p j a : ℕ} [Fact p.Prime] {J₀ ιw Ω : Type u} [Fintype ιw] [DecidableEq ιw]
    [CommGroup Ω] [Fintype Ω] {T₀ : CompactPoints M₀} {C₀ : Grid.{u}} [MulAction C₀.GroupAt M₀]
    {P₁ : (Factors ιw Ω p a →* K) → (G →* Matrix ι ι K) → (J₀ → K) → Prop}
    {b : (I → ℕ → K) → OnSpaces (Factors ιw Ω p a) M₀ J₀ K (G →* Matrix ι ι K)}
    {c : OnSpaces (Factors ιw Ω p a) M₀ J₀ K (G →* Matrix ι ι K)}
    {Z₁ : Panel.MarkedSet p J} {P₀ : Alcove.Parameters J O p j} {u₀ : ℕ}
    {deep : ∀ k, p^(3*j+u₀) ∣ P₀.q k - 1} {R₀ : Representatives M₀ I} {base : Level M₀ X₀}
    {D : GoodLabels I O} {φ : I → G} {At : J → G → G → Prop}

theorem SpaceTower.spectral
    (h : SpaceTower T₀ C₀ p j a ιw Ω Z₁ P₀ u₀ deep R₀ base D φ b At) :
    SpectralTower T₀ C₀ p j a ιw Ω Z₁ P₀ u₀ deep R₀ base D φ b At := by
  cases h with
  | levels A hu hp T h =>
    haveI := A.ordinaryY.level.finite
    obtain ⟨_,_,_,_,_,_,S,α,hs,ha⟩ := h.finite
    exact .levels A hu hs (fun _ ↦ ha)

end BUFM.Control.Cover

end
end


-- Positive.OrderOnRepresentations
section



/-! # Restoring the prescribed ordering of the representation indices -/
noncomputable section
namespace BUFM.Control.Cover
open Matrix Diagonal Patch Patch.Coefficients Iwahori Alcove Adeles Panel
universe u v w
set_option maxHeartbeats 1200000

variable {p j a : ℕ} [Fact p.Prime] {O ι ιw J Ω M₀ I X Y L Z : Type u}
    [CommGroup Ω] [CommRing O] [Fintype ι] [LinearOrder ι] [Fintype J] [DecidableEq J]
    [MulAction (Factors ιw Ω p a) X] [MulAction (Factors ιw Ω p a) Y]
    [MulAction (Factors ιw Ω p a) L] [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
    {R₀ : Representatives M₀ I} {QY : Level M₀ Y}
    {Q : Cover (Factors ιw Ω p a) (GroupOf (J × ι) (p^(2*j))) X Y}

open CompactPoints Common
variable {X₀ L₀ : Type u} {T₀ : CompactPoints M₀} {C₀ : Grid.{u}} [MulAction C₀.GroupAt M₀]
    {Z₁ : Panel.MarkedSet p J} {P₀ : Parameters J O p j} {u₀ : ℕ}
    {deep : ∀ k, p^(3*j+u₀) ∣ P₀.q k - 1}
    {QX : Level M₀ X} {QL : Level M₀ L} {QL₀ : Level M₀ L₀} {base : Level M₀ X₀}
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 145000

namespace GlobalLevels
variable (B : GlobalLevels (a:=a) (ι:=ι) T₀ C₀ R₀ base QY Z₁ P₀ u₀ deep QX QL QL₀ ιw Ω)

open PanelQuotient
variable {G K J₀ : Type u} [Group G] [Field K] [Algebra O K]
    {U : J₀ → Translates M₀}
    {b : (I → ℕ → K) → OnSpaces (Factors ιw Ω p a) M₀ J₀ K (G →* Matrix ι ι K)}
    {At : J → G → G → Prop}
    (hp : Lists (allFactors C₀.N) C₀.s R₀.positive) (W : SmoothPieces T₀ K)

variable [d : DecidableEq ι]

def TransferAt (B : GlobalLevels (a:=a) (ι:=ι) T₀ C₀ R₀ base QY Z₁ P₀ u₀ deep QX QL QL₀ ιw Ω)
    (U : J₀ → Translates M₀)
    (c₁ : (I → ℕ → K) → OnComponents (Factors ιw Ω p a) T₀ J₀ K (G →* Matrix ι ι K))
    (At : J → G → G → Prop) : Prop := by
  have he : d = (@LinearOrder.toDecidableEq ι _) := Subsingleton.elim _ _
  subst d
  exact B.OnRepresentations U c₁ At

variable [Fintype ιw] [DecidableEq ιw] [Fintype Ω] [CharZero K] [IsAlgClosed K]
    {B hp W} {b₁ : (I → ℕ → K) → OnSpaces (Factors ιw Ω p a) M₀ J₀ K (G →* Matrix ι ι K)}
    {c₁ : (I → ℕ → K) → OnComponents (Factors ιw Ω p a) T₀ J₀ K (G →* Matrix ι ι K)}

omit [Fintype J] in
theorem TransferAt.split (j₀ : ℂ ≃+* K) (h : B.TransferAt U c₁ At)
    (hr : Adeles.Restriction c₁ b₁)
    (hw : ∀ i, T₀.AutomorphicPart (W.space i)) (hu : C₀.Columns U)
    (hb : Restricts b₁) :
    AtOrder (B.weightAction hp W).refined U b₁ At := by
  have he : d = (@LinearOrder.toDecidableEq ι _) := Subsingleton.elim _ _
  subst d
  exact OnRepresentations.decompose (hp:=hp) j₀ h hr hw hu hb
end GlobalLevels


end BUFM.Control.Cover

end
end
