import CoreBatch00314
import CoreBatch00301
import CoreBatch00287


-- Positive.SmoothTower
section



/-! # A single smooth automorphic decomposition before fixing levels or characters -/
noncomputable section
namespace BUFM.Control.Cover
open Adeles Iwahori Matrix Diagonal Patch.Coefficients
universe u v w
set_option maxHeartbeats 1200000

variable {O G ι K J I M₀ X₀ : Type u} [CommRing O] [Group G] [Field K]
    [Fintype ι] [d : DecidableEq ι] [DecidableEq J] [Algebra O K]
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 200000

inductive SmoothTower (T₀ : CompactPoints M₀) (C₀ : Grid.{u}) [MulAction C₀.GroupAt M₀] (p j a : ℕ) [Fact p.Prime] (ιw Ω : Type u)
    [Fintype ιw] [DecidableEq ιw] [CommGroup Ω] [Fintype Ω]
    (Z₁ : Panel.MarkedSet p J) (P₀ : Alcove.Parameters J O p j) (u₀ : ℕ) (deep : ∀ k, p^(3*j+u₀) ∣ P₀.q k - 1)
    (R₀ : Representatives M₀ I) (base : Level M₀ X₀) (D : GoodLabels I O) (φ : I → G)
    {J₀ : Type u} (c₁ : (I → ℕ → K) → OnComponents (Factors ιw Ω p a) T₀ J₀ K (G →* Matrix ι ι K))
    (At : J → G → G → Prop) : Prop
  | levels {L₀ L X Y : Type u} [Fintype J] [LinearOrder ι]
      [MulAction (Factors ιw Ω p a) L] [MulAction (Factors ιw Ω p a) X]
      [MulAction (Factors ιw Ω p a) Y] [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
      {QY : Level M₀ Y} {QX : Level M₀ X} {QL : Level M₀ L} {QL₀ : Level M₀ L₀}
      (A₀ : GlobalLevels (a:=a) (ι:=ι) T₀ C₀ R₀ base QY Z₁ P₀ u₀ deep QX QL QL₀ ιw Ω)
      {U₀ : J₀ → Translates M₀}
      (hu : C₀.Columns U₀) (hp : Lists (allFactors C₀.N) C₀.s R₀.positive)
      (h : A₀.TransferAt (d:=d) U₀ c₁ At)

variable {p j a : ℕ} [Fact p.Prime] {J₀ ιw Ω : Type u} [Fintype ιw] [DecidableEq ιw]
    [CommGroup Ω] [Fintype Ω] {T₀ : CompactPoints M₀} {C₀ : Grid.{u}} [MulAction C₀.GroupAt M₀]
    {P₁ : (Factors ιw Ω p a →* K) → (G →* Matrix ι ι K) → (J₀ → K) → Prop}
    {b : (I → ℕ → K) → OnSpaces (Factors ιw Ω p a) M₀ J₀ K (G →* Matrix ι ι K)}
    {c₁ : (I → ℕ → K) → OnComponents (Factors ιw Ω p a) T₀ J₀ K (G →* Matrix ι ι K)}
    {c : OnSpaces (Factors ιw Ω p a) M₀ J₀ K (G →* Matrix ι ι K)}
    {Z₁ : Panel.MarkedSet p J} {P₀ : Alcove.Parameters J O p j} {u₀ : ℕ}
    {deep : ∀ k, p^(3*j+u₀) ∣ P₀.q k - 1} {R₀ : Representatives M₀ I} {base : Level M₀ X₀}
    {D : GoodLabels I O} {φ : I → G} {At : J → G → G → Prop}


variable [CharZero K] [IsAlgClosed K] {W : T₀.SmoothPieces K}

theorem SmoothTower.spaces (j₀ : ℂ ≃+* K) (hr : Adeles.Restriction c₁ b)
    (hb : PanelQuotient.Restricts b)
    (hw : ∀ i, T₀.AutomorphicPart (W.space i))
    (h : SmoothTower T₀ C₀ p j a ιw Ω Z₁ P₀ u₀ deep R₀ base D φ c₁ At) :
    SpaceTower T₀ C₀ p j a ιw Ω Z₁ P₀ u₀ deep R₀ base D φ b At := by
  cases h with
  | levels A hu hp h =>
    exact .levels A hu hp _ (h.split (hp:=hp) j₀ hr hw hu hb)

end BUFM.Control.Cover

end
end


-- Positive.AtSubgroup
section




/-! # A transfer condition on fixed vectors of individual smooth representations -/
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

variable {G K J₀ : Type u} [Group G] [Field K] [Algebra O K]
    {U : J₀ → Translates M₀}
    {c₁ : (I → ℕ → K) → OnComponents (Factors ιw Ω p a) T₀ J₀ K (G →* Matrix ι ι K)}
    {At : J → G → G → Prop}

def AtSubgroup (B : AuxiliarySubgroups (a:=a) (ι:=ι) T₀ C₀ R₀ base Z₁ P₀ u₀ deep ιw Ω)
    (U : J₀ → Translates M₀)
    (c₁ : (I → ℕ → K) → OnComponents (Factors ιw Ω p a) T₀ J₀ K (G →* Matrix ι ι K))
    (At : J → G → G → Prop) : Prop :=
  ∀ V : Submodule K (M₀ → K), ∀ h : T₀.AutomorphicPart V,
    Jacquet.FixSpace (F:=K) (V:=↥V) (h.whole.comp B.UY.subtype) ≠ ⊥ →
    ∃ (α : I → ℕ → K) (r : G →* Matrix ι ι K),
      (∀ {Y : Type u} [MulAction (Factors ιw Ω p a) Y] (Q : Level M₀ Y),
        T₀.At Q B.UY → (∀ u : B.U, B.q.proj u.val = 1 → ∀ z,
          Q.π (T₀.translate u.val z) = B.χ u • Q.π z) → c₁ α h Q B.UY U r) ∧
      ∀ k g v, At k g v →
        OnSimple B.reciprocity k h (B.q.incl.comp (Panel.enter B.places ι k)) r g v

omit [Fintype J] in
theorem AtSubgroup.transfer (h : B.AtSubgroup U c₁ At) (D : B.Realization) :
    D.levels.OnRepresentations U c₁ At := by
  intro V a hn
  obtain ⟨α,r,hq,ht⟩ := h V a (a.contributes D.ordinaryY.level hn)
  exact ⟨α,r,hq D.QY D.ordinaryY.level D.lifts.small,ht⟩

end AuxiliarySubgroups

end BUFM.Control.Cover

end
end


-- Positive.AtOrderedSubgroup
section



/-! # Independence of the equality decision in a transfer on fixed vectors -/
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

variable {G K J₀ : Type u} [Group G] [Field K] [Algebra O K]
    {U : J₀ → Translates M₀}
    {At : J → G → G → Prop}

variable [d : DecidableEq ι]

def AtOrder (B : AuxiliarySubgroups (a:=a) (ι:=ι) T₀ C₀ R₀ base Z₁ P₀ u₀ deep ιw Ω)
    (U : J₀ → Translates M₀)
    (c₁ : (I → ℕ → K) → OnComponents (Factors ιw Ω p a) T₀ J₀ K (G →* Matrix ι ι K))
    (At : J → G → G → Prop) : Prop := by
  have he : d = (@LinearOrder.toDecidableEq ι _) := Subsingleton.elim _ _
  subst d
  exact B.AtSubgroup U c₁ At

variable {c₁ : (I → ℕ → K) → OnComponents (Factors ιw Ω p a) T₀ J₀ K (G →* Matrix ι ι K)}

omit [Fintype J] in
theorem AtOrder.transfer (h : B.AtOrder (d:=d) U c₁ At) (D : B.Realization) :
    D.levels.TransferAt (d:=d) U c₁ At := by
  have he : d = (@LinearOrder.toDecidableEq ι _) := Subsingleton.elim _ _
  subst d
  exact AtSubgroup.transfer (B:=B) (U:=U) (c₁:=c₁) (At:=At) h D

end AuxiliarySubgroups

end BUFM.Control.Cover

end
end


-- Positive.ProductTower
section



/-! # A tower specified by compact subgroups and smooth fixed vectors -/
noncomputable section
namespace BUFM.Control.Cover
open Adeles Iwahori Matrix Diagonal Patch.Coefficients
universe u v w
set_option maxHeartbeats 1200000

variable {O G ι K J I M₀ X₀ : Type u} [CommRing O] [Group G] [Field K]
    [Fintype ι] [d : DecidableEq ι] [DecidableEq J] [Algebra O K]
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 200000

inductive ProductTower (T₀ : CompactPoints M₀) (C₀ : Grid.{u}) [MulAction C₀.GroupAt M₀] (p j a : ℕ) [Fact p.Prime] (ιw Ω : Type u)
    [Fintype ιw] [DecidableEq ιw] [CommGroup Ω] [Fintype Ω]
    (Z₁ : Panel.MarkedSet p J) (P₀ : Alcove.Parameters J O p j) (u₀ : ℕ) (deep : ∀ k, p^(3*j+u₀) ∣ P₀.q k - 1)
    (R₀ : Representatives M₀ I) (base : Level M₀ X₀)
    {J₀ : Type u} (c₁ : (I → ℕ → K) → OnComponents (Factors ιw Ω p a) T₀ J₀ K (G →* Matrix ι ι K))
    (At : J → G → G → Prop) : Prop
  | subgroups [Fintype J] [LinearOrder ι]
      (A₀ : AuxiliarySubgroups (a:=a) (ι:=ι) T₀ C₀ R₀ base Z₁ P₀ u₀ deep ιw Ω)
      {U₀ : J₀ → Translates M₀}
      (hu : C₀.Columns U₀) (hp : Lists (allFactors C₀.N) C₀.s R₀.positive)
      (h : A₀.AtOrder (d:=d) U₀ c₁ At)

variable {p j a : ℕ} [Fact p.Prime] {J₀ ιw Ω : Type u} [Fintype ιw] [DecidableEq ιw]
    [CommGroup Ω] [Fintype Ω] {T₀ : CompactPoints M₀} {C₀ : Grid.{u}} [MulAction C₀.GroupAt M₀]
    {P₁ : (Factors ιw Ω p a →* K) → (G →* Matrix ι ι K) → (J₀ → K) → Prop}
    {b : (I → ℕ → K) → OnSpaces (Factors ιw Ω p a) M₀ J₀ K (G →* Matrix ι ι K)}
    {c₁ : (I → ℕ → K) → OnComponents (Factors ιw Ω p a) T₀ J₀ K (G →* Matrix ι ι K)}
    {c : OnSpaces (Factors ιw Ω p a) M₀ J₀ K (G →* Matrix ι ι K)}
    {Z₁ : Panel.MarkedSet p J} {P₀ : Alcove.Parameters J O p j} {u₀ : ℕ}
    {deep : ∀ k, p^(3*j+u₀) ∣ P₀.q k - 1} {R₀ : Representatives M₀ I} {base : Level M₀ X₀}
    {D : GoodLabels I O} {φ : I → G} {At : J → G → G → Prop}


theorem ProductTower.smooth (h : ProductTower T₀ C₀ p j a ιw Ω Z₁ P₀ u₀ deep R₀ base c₁ At) :
    SmoothTower T₀ C₀ p j a ιw Ω Z₁ P₀ u₀ deep R₀ base D φ c₁ At := by
  cases h with
  | subgroups B hu hp h =>
    obtain ⟨D₀⟩ := B.realize
    exact .levels D₀.levels hu hp (h.transfer D₀)

end BUFM.Control.Cover

end
end
