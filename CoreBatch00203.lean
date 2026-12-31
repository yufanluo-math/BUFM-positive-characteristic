import CoreBatch00195
import CoreBatch00191
import CoreBatch00121
import CoreBatch00197
import Positive.IntertwineSums
import CoreBatch00108


-- Positive.HyperspecialLevel
section




/-! # The finite Weyl subgroup and the shape of the hyperspecial quotient -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Control
open Matrix Diagonal RegularAction Patch Truncated IsLocalRing Patch.Coefficients
open Iwahori Module LinearMap MulAction
universe u
variable {p : ℕ} [Fact p.Prime] {j a : ℕ}
    {O G κ ι K J ιw Ω : Type u} [CommGroup Ω] [CommRing O] [Group G] [Field K]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype J] [DecidableEq J] [Fintype ιw] [DecidableEq ιw] [Fintype Ω]
    [Algebra O K] [IsLocalRing O] [CharP (ResidueField O) p]
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 160000

namespace Cover
variable {X Y Z L W E U : Type u} [Group W]
    [MulAction (Factors ιw Ω p a) X] [MulAction (Factors ιw Ω p a) Y] [MulAction (Factors ιw Ω p a) L] [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
    [Fintype U] [DecidableEq U] [Fintype Z]
    {T : E → Type u} [∀ e, Fintype (T e)] [∀ e, DecidableEq (T e)]
    {Q : Cover (Factors ιw Ω p a) (GroupOf (J × ι) (p^(2*j))) X Y} {F : Fibres (Factors ιw Ω p a) L X Z}
    {m : Free (Factors ιw Ω p a) L} {h : Free (Factors ιw Ω p a) X} {k : Free (Factors ιw Ω p a) Y}
    {d : Module.End O (X → O)} {b : Module.End O (Y → O)} {c : Module.End O (L → O)}
    {hd : Equivariant (Factors ιw Ω p a) d} {hb : Equivariant (Factors ιw Ω p a) b} {hc : Equivariant (Factors ιw Ω p a) c}
    {B : Basis ((GroupOf (J × ι) (p^(2*j))) × U) (Full ιw Ω O p a) (factor k hb)}
    {w : E → (Full ιw Ω O p a) →+* K} {V : ∀ e, LinearMap.range b →ₗ[O] (T e → K)}
    {l : Length W} {C : Coweights p j l (J × ι) O}
    {t : W → commuting (Factors ιw Ω p a) b} {r₁ : WeylGroup J ι →* W}


open RawHecke
variable [IsNoetherianRing O] [Finite (ResidueField O)] [IsAdicComplete (maximalIdeal O) O]
  {I : Type u} {D : GoodLabels I O}
  [Fintype Y] [DecidableEq Y] {H : RawHecke I O (Y → O)}
  {t₀ : W → Module.End O (Y → O)}
  {V₀ : ∀ i, (Y → O) →ₗ[O] (T i → K)}
  {ρ : E → G →* Matrix ι ι K} {φ : I → G}

variable (A : AffineLevel (a := a) (Ω := Ω) (ιw := ιw) H C t₀ r₁)
    (Z₀ : Pieces (J := J) H D φ t₀ j w V₀ ρ)

structure Hyperspecial (A : AffineLevel (a := a) (Ω := Ω) (ιw := ιw) H C t₀ r₁)
    (Q : Cover (Factors ιw Ω p a) (GroupOf (J × ι) (p^(2*j))) X Y)
    (L Z : Type u) [MulAction (Factors ιw Ω p a) L] where
  hyp : Subgroup A.group
  [action : MulAction hyp Z]
  level : FlagQuotient (Factors ιw Ω p a) hyp A.M L X Z
  maps : level.fine = Q.π ∘ A.π
  rel : Z → Z → WeylGroup J ι
  stable : ∀ (g : hyp) z u, rel (g • z) (g • u) = rel z u
  depth : level.AtDepth p
  cell : ∀ σ, ∃ y : hyp, y.val = A.m (r₁ σ) ∧
    Cell A.U hyp level.base y (fun z ↦ rel level.base z = σ)

attribute [instance] Hyperspecial.action
variable {A} (B₀ : Hyperspecial A Q L Z)

def Hyperspecial.fibres : Fibres (Factors ιw Ω p a) L X Z := B₀.level.fibres

def Hyperspecial.pos : Position B₀.fibres (WeylGroup J ι) :=
  B₀.level.position B₀.rel B₀.stable

end Cover
end BUFM.Control

end
end


-- Positive.WeylLink
section


/-! # The two level actions of each Weyl element are linked -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Control
open Matrix Diagonal RegularAction Patch Truncated IsLocalRing Patch.Coefficients
open Iwahori Module LinearMap MulAction
universe u
variable {p : ℕ} [Fact p.Prime] {j a : ℕ}
    {O G κ ι K J ιw Ω : Type u} [CommGroup Ω] [CommRing O] [Group G] [Field K]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype J] [DecidableEq J] [Fintype ιw] [DecidableEq ιw] [Fintype Ω]
    [Algebra O K] [IsLocalRing O] [CharP (ResidueField O) p]
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 160000

namespace Cover
variable {X Y Z L W E U : Type u} [Group W]
    [MulAction (Factors ιw Ω p a) X] [MulAction (Factors ιw Ω p a) Y] [MulAction (Factors ιw Ω p a) L] [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
    [Fintype U] [DecidableEq U] [Fintype Z]
    {T : E → Type u} [∀ e, Fintype (T e)] [∀ e, DecidableEq (T e)]
    {Q : Cover (Factors ιw Ω p a) (GroupOf (J × ι) (p^(2*j))) X Y} {F : Fibres (Factors ιw Ω p a) L X Z}
    {m : Free (Factors ιw Ω p a) L} {h : Free (Factors ιw Ω p a) X} {k : Free (Factors ιw Ω p a) Y}
    {d : Module.End O (X → O)} {b : Module.End O (Y → O)} {c : Module.End O (L → O)}
    {hd : Equivariant (Factors ιw Ω p a) d} {hb : Equivariant (Factors ιw Ω p a) b} {hc : Equivariant (Factors ιw Ω p a) c}
    {B : Basis ((GroupOf (J × ι) (p^(2*j))) × U) (Full ιw Ω O p a) (factor k hb)}
    {w : E → (Full ιw Ω O p a) →+* K} {V : ∀ e, LinearMap.range b →ₗ[O] (T e → K)}
    {l : Length W} {C : Coweights p j l (J × ι) O}
    {t : W → commuting (Factors ιw Ω p a) b} {r₁ : WeylGroup J ι →* W}


open RawHecke
variable [IsNoetherianRing O] [Finite (ResidueField O)] [IsAdicComplete (maximalIdeal O) O]
  {I : Type u} {D : GoodLabels I O}
  [Fintype Y] [DecidableEq Y] {H : RawHecke I O (Y → O)}
  {t₀ : W → Module.End O (Y → O)}
  {V₀ : ∀ i, (Y → O) →ₗ[O] (T i → K)}
  {ρ : E → G →* Matrix ι ι K} {φ : I → G}

variable (A : AffineLevel (a := a) (Ω := Ω) (ιw := ιw) H C t₀ r₁)
    (Z₀ : Pieces (J := J) H D φ t₀ j w V₀ ρ)

variable {A} (B₀ : Hyperspecial A Q L Z)
omit [CharP (ResidueField O) p] [Fintype Ω] [Fintype ιw] [DecidableEq ιw]

theorem Hyperspecial.weyl_link (r : Pair Q d (H.projector D)) (σ : WeylGroup J ι) :
    Linked Q d (B₀.pos.op σ) (H.projector D) (A.restrict D (r₁ σ)).val := by
  obtain ⟨y,hy,hc⟩ := B₀.cell σ
  have ht := A.operators.reps (r₁ σ)
  rw [← hy] at ht
  obtain ⟨I₁,i₁,S,_,_,hs⟩ := ht
  have hh := B₀.level.from_cell (O := O) B₀.stable hc S
  rw [B₀.maps] at hh
  exact r.lower_link A.operators.onto A.operators.quotient A.operators.action
    hs hh (H.compatible (A.away _) D)

end Cover
end BUFM.Control

end
end


-- Positive.OrdinaryFlags
section


/-! # Integral passage to hyperspecial level on the ordinary part -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Control
open Matrix Diagonal RegularAction Patch Truncated IsLocalRing Patch.Coefficients
open Iwahori Module LinearMap MulAction
universe u
variable {p : ℕ} [Fact p.Prime] {j a : ℕ}
    {O G κ ι K J ιw Ω : Type u} [CommGroup Ω] [CommRing O] [Group G] [Field K]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype J] [DecidableEq J] [Fintype ιw] [DecidableEq ιw] [Fintype Ω]
    [Algebra O K] [IsLocalRing O] [CharP (ResidueField O) p]
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 160000

namespace Cover
variable {X Y Z L W E U : Type u} [Group W]
    [MulAction (Factors ιw Ω p a) X] [MulAction (Factors ιw Ω p a) Y] [MulAction (Factors ιw Ω p a) L] [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
    [Fintype U] [DecidableEq U] [Fintype Z]
    {T : E → Type u} [∀ e, Fintype (T e)] [∀ e, DecidableEq (T e)]
    {Q : Cover (Factors ιw Ω p a) (GroupOf (J × ι) (p^(2*j))) X Y} {F : Fibres (Factors ιw Ω p a) L X Z}
    {m : Free (Factors ιw Ω p a) L} {h : Free (Factors ιw Ω p a) X} {k : Free (Factors ιw Ω p a) Y}
    {d : Module.End O (X → O)} {b : Module.End O (Y → O)} {c : Module.End O (L → O)}
    {hd : Equivariant (Factors ιw Ω p a) d} {hb : Equivariant (Factors ιw Ω p a) b} {hc : Equivariant (Factors ιw Ω p a) c}
    {B : Basis ((GroupOf (J × ι) (p^(2*j))) × U) (Full ιw Ω O p a) (factor k hb)}
    {w : E → (Full ιw Ω O p a) →+* K} {V : ∀ e, LinearMap.range b →ₗ[O] (T e → K)}
    {l : Length W} {C : Coweights p j l (J × ι) O}
    {t : W → commuting (Factors ιw Ω p a) b} {r₁ : WeylGroup J ι →* W}


open RawHecke
variable [IsNoetherianRing O] [Finite (ResidueField O)] [IsAdicComplete (maximalIdeal O) O]
  {I : Type u} {D : GoodLabels I O}
  [Fintype Y] [DecidableEq Y] {H : RawHecke I O (Y → O)}
  {t₀ : W → Module.End O (Y → O)}
  {V₀ : ∀ i, (Y → O) →ₗ[O] (T i → K)}
  {ρ : E → G →* Matrix ι ι K} {φ : I → G}

variable (A : AffineLevel (a := a) (Ω := Ω) (ιw := ιw) H C t₀ r₁)
    (Z₀ : Pieces (J := J) H D φ t₀ j w V₀ ρ)

variable {A} (B₀ : Hyperspecial A Q L Z)
omit [CharP (ResidueField O) p] [Fintype Ω] [Fintype ιw] [DecidableEq ιw]
variable [Fintype X] [DecidableEq X] [Fintype L] [DecidableEq L]
    {H₁ : RawHecke I O (X → O)} {H₂ : RawHecke I O (L → O)}

structure Across (B₀ : Hyperspecial A Q L Z)
    (H₁ : RawHecke I O (X → O)) (H₂ : RawHecke I O (L → O)) : Prop where
  pull : H₂.Intertwines H₁ B₀.fibres.pull
  sum : H₁.Intertwines H₂ B₀.fibres.summation

theorem Hyperspecial.flags (h : Across B₀ H₁ H₂)
    (r : Pair Q (H₁.projector D) (H.projector D)) :
    Flags r (A.restrict D) r₁ B₀.pos (H₂.projector D) :=
  ⟨B₀.weyl_link r,
    fun x ↦ (h.pull.projector (H₂.selected D) (H₁.selected D) x).symm,
    fun x ↦ (h.sum.projector (H₁.selected D) (H₂.selected D) x).symm,
    FlagQuotient.AtDepth.fixed_flags B₀.level B₀.depth⟩

end Cover
end BUFM.Control

end
end


-- Positive.RawSquare
section



/-! # Commutation data on the four unprojected spaces -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Control
open Matrix Diagonal RegularAction Patch Truncated IsLocalRing Patch.Coefficients
open Iwahori Module LinearMap MulAction
universe u
variable {p : ℕ} [Fact p.Prime] {j a : ℕ}
    {O G κ ι K J ιw Ω : Type u} [CommGroup Ω] [CommRing O] [Group G] [Field K]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype J] [DecidableEq J] [Fintype ιw] [DecidableEq ιw] [Fintype Ω]
    [Algebra O K] [IsLocalRing O] [CharP (ResidueField O) p]
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 160000

namespace Cover
variable {X Y Z L W E U : Type u} [Group W]
    [MulAction (Factors ιw Ω p a) X] [MulAction (Factors ιw Ω p a) Y] [MulAction (Factors ιw Ω p a) L] [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
    [Fintype U] [DecidableEq U] [Fintype Z]
    {T : E → Type u} [∀ e, Fintype (T e)] [∀ e, DecidableEq (T e)]
    {Q : Cover (Factors ιw Ω p a) (GroupOf (J × ι) (p^(2*j))) X Y} {F : Fibres (Factors ιw Ω p a) L X Z}
    {m : Free (Factors ιw Ω p a) L} {h : Free (Factors ιw Ω p a) X} {k : Free (Factors ιw Ω p a) Y}
    {d : Module.End O (X → O)} {b : Module.End O (Y → O)} {c : Module.End O (L → O)}
    {hd : Equivariant (Factors ιw Ω p a) d} {hb : Equivariant (Factors ιw Ω p a) b} {hc : Equivariant (Factors ιw Ω p a) c}
    {B : Basis ((GroupOf (J × ι) (p^(2*j))) × U) (Full ιw Ω O p a) (factor k hb)}
    {w : E → (Full ιw Ω O p a) →+* K} {V : ∀ e, LinearMap.range b →ₗ[O] (T e → K)}
    {l : Length W} {C : Coweights p j l (J × ι) O}
    {t : W → commuting (Factors ιw Ω p a) b} {r₁ : WeylGroup J ι →* W}


open RawHecke
variable [IsNoetherianRing O] [Finite (ResidueField O)] [IsAdicComplete (maximalIdeal O) O]
  {I : Type u} {D : GoodLabels I O}
  [Fintype Y] [DecidableEq Y] {H : RawHecke I O (Y → O)}
  {t₀ : W → Module.End O (Y → O)}
  {V₀ : ∀ i, (Y → O) →ₗ[O] (T i → K)}
  {ρ : E → G →* Matrix ι ι K} {φ : I → G}

variable (A : AffineLevel (a := a) (Ω := Ω) (ιw := ιw) H C t₀ r₁)
    (Z₀ : Pieces (J := J) H D φ t₀ j w V₀ ρ)

variable [Fintype X] [DecidableEq X] [Fintype L] [DecidableEq L]
    {H₁ : RawHecke I O (X → O)} {H₂ : RawHecke I O (L → O)}

variable {A} {A₁ L₀ : Type u} [CommGroup A₁] [MulAction A₁ L] [MulAction A₁ L₀]
  [Fintype L₀] [DecidableEq L₀] {R : Cover A₁ (Factors ιw Ω p a) L₀ L}
  {H₀ : RawHecke I O (L₀ → O)} {B₀ : Hyperspecial A Q L Z}
  {M : Type u} [AddCommGroup M] [Module O M] {H₃ : RawHecke I O M} {c₃ : Module.End O M}
  {W₀ : Basis κ O (LinearMap.range c₃)}
  {W₁ : Basis κ O (LinearMap.range (H₀.projector D))}
  {P : ((Full ιw Ω O p a) →+* K) → (G →* Matrix ι ι K) → Prop}
  {GoodAt : G → ℕ → Oˣ → Matrix κ κ O → Prop} {At : J → G → G → Prop}
set_option maxHeartbeats 5200000

structure Square (B₀ : Hyperspecial A Q L Z) (R : Cover A₁ (Factors ιw Ω p a) L₀ L)
    (H₁ : RawHecke I O (X → O)) (H₂ : RawHecke I O (L → O))
    (H₀ : RawHecke I O (L₀ → O)) : Prop where
  top : Transition H₁ H Q
  bottom : Transition H₀ H₂ R
  flags : Across B₀ H₁ H₂
  left : Shifts (Factors ιw Ω p a) H₁
  right : Shifts (Factors ιw Ω p a) H

variable (hk : Square B₀ R H₁ H₂ H₀)

omit [CharP (ResidueField O) p] [∀ e, DecidableEq (T e)]
    in
include hk Z₀ in
theorem Square.good (hm : H₃.ReadsBasis H₀ W₀ W₁) (i : I) :
    Unramified Q B₀.fibres R (H₁.projector D) (H₂.projector D)
      (restrictRows H D V₀) ρ W₁ (φ i) (D.q i) (D.u i)
      (toMatrix W₀ W₀ (push c₃ (H₃.T i 1))) := by
  refine ⟨RawHecke.element hk.right (H.selected D) i,Z₀.α i,H₁.T i 1,H₂.T i 1,H₀.T i 1,
    Z₀.eigen i,Z₀.satake i,hk.left.good i 1,hk.bottom.shift.good i 1,?_,?_,?_,?_,?_,hm i 1⟩
  · exact hk.top.linked (H₁.selected D) (H.selected D) i 1
  · exact H₂.compatible (H₂.hecke i 1) D
  · exact fun x ↦ (hk.flags.pull.good i 1 x).symm
  · exact H₀.compatible (H₀.hecke i 1) D
  · exact fun x ↦ (hk.bottom.pull.good i 1 x).symm

end Cover
end BUFM.Control

end
end


-- Positive.LocalBeforeCut
section


/-! # Auxiliary translations and inertia on unprojected coordinates -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Control
open Matrix Diagonal RegularAction Patch Truncated IsLocalRing Patch.Coefficients
open Iwahori Module LinearMap MulAction
universe u
variable {p : ℕ} [Fact p.Prime] {j a : ℕ}
    {O G κ ι K J ιw Ω : Type u} [CommGroup Ω] [CommRing O] [Group G] [Field K]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype J] [DecidableEq J] [Fintype ιw] [DecidableEq ιw] [Fintype Ω]
    [Algebra O K] [IsLocalRing O] [CharP (ResidueField O) p]
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 160000

namespace Cover
variable {X Y Z L W E U : Type u} [Group W]
    [MulAction (Factors ιw Ω p a) X] [MulAction (Factors ιw Ω p a) Y] [MulAction (Factors ιw Ω p a) L] [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
    [Fintype U] [DecidableEq U] [Fintype Z]
    {T : E → Type u} [∀ e, Fintype (T e)] [∀ e, DecidableEq (T e)]
    {Q : Cover (Factors ιw Ω p a) (GroupOf (J × ι) (p^(2*j))) X Y} {F : Fibres (Factors ιw Ω p a) L X Z}
    {m : Free (Factors ιw Ω p a) L} {h : Free (Factors ιw Ω p a) X} {k : Free (Factors ιw Ω p a) Y}
    {d : Module.End O (X → O)} {b : Module.End O (Y → O)} {c : Module.End O (L → O)}
    {hd : Equivariant (Factors ιw Ω p a) d} {hb : Equivariant (Factors ιw Ω p a) b} {hc : Equivariant (Factors ιw Ω p a) c}
    {B : Basis ((GroupOf (J × ι) (p^(2*j))) × U) (Full ιw Ω O p a) (factor k hb)}
    {w : E → (Full ιw Ω O p a) →+* K} {V : ∀ e, LinearMap.range b →ₗ[O] (T e → K)}
    {l : Length W} {C : Coweights p j l (J × ι) O}
    {t : W → commuting (Factors ιw Ω p a) b} {r₁ : WeylGroup J ι →* W}


open RawHecke
variable [IsNoetherianRing O] [Finite (ResidueField O)] [IsAdicComplete (maximalIdeal O) O]
  {I : Type u} {D : GoodLabels I O}
  [Fintype Y] [DecidableEq Y] {H : RawHecke I O (Y → O)}
  {t₀ : W → Module.End O (Y → O)}
  {V₀ : ∀ i, (Y → O) →ₗ[O] (T i → K)}
  {ρ : E → G →* Matrix ι ι K} {φ : I → G}

variable (A : AffineLevel (a := a) (Ω := Ω) (ιw := ιw) H C t₀ r₁)
    (Z₀ : Pieces (J := J) H D φ t₀ j w V₀ ρ)

open Jacquet
def LocalOnFull (C : Coweights p j l (J × ι) O) (t : W → Module.End O (Y → O))
    (V : ∀ e, (Y → O) →ₗ[O] (T e → K))
    (ρ : E → G →* Matrix ι ι K) (i : E) (z₀ : J) (φ τ : G) :=
  ∃ (W' : Type u) (_ : Group W') (π : W' →* G) (χ : ι → W' →* K)
    (f u : W') (M D : ι → Matrix (T i) (T i) K)
    (A : ι → Bool → Matrix (T i) (T i) K),
    π f = φ ∧ π u = τ ∧ Nonempty (Monodromy.Data (ρ i) π χ) ∧
    (∀ v y x, V i (t (C.c (z₀,v) y) x) = A v y *ᵥ V i x) ∧
    (∀ v, algebraMap O K (C.twist (z₀,v)).val •
      CoweightValue (T := T) (i := i) C (z₀,v) (A v) false =
        M v * CoweightValue (T := T) (i := i) C (z₀,v) (A v) true) ∧
    (∀ v x, V i (shift (Diagonal.generator (p^(2*j)) (z₀,v)) x) =
      D v *ᵥ V i x) ∧
    Nonempty (Isotypic M D (fun v ↦ χ v f) (fun v ↦ χ v u))


omit [CharP (ResidueField O) p] [Fintype Ω] [Fintype ιw] [DecidableEq ιw] in
theorem AffineLevel.local_action (r : Pair Q d (H.projector D))
    (z₀ : J) (i : E) (g v : G) (h : LocalOnFull C t₀ V₀ ρ i z₀ g v) :
    LocalAction r C (A.restrict D) (restrictRows H D V₀) ρ i z₀ g v := by
  obtain ⟨B,gB,π,χ,f,u,M,R,U,hf,hu,h₀,hv,he,hd,hs⟩ := h
  refine ⟨B,gB,π,χ,f,u,M,R,U,hf,hu,h₀,?_,he,?_,hs⟩
  · intro j' y x
    exact (congrArg (V₀ i) (RawHecke.push_val (A.away (C.c (z₀,j') y)) x)).trans (hv _ _ _)
  intro j' x
  let d' := Diagonal.generator (p^(2*j)) (z₀,j')
  have ha : (push (H.projector D) (shift d') x).val = shift d' x.val :=
    (r.shift d' x.val).trans (congrArg (shift d') (r.second.fixed x))
  exact (congrArg (V₀ i) ha).trans (hd _ _)

end Cover
end BUFM.Control

end
end


-- Positive.SpacesFromSquare
section



/-! # The four unprojected levels give the integral space comparison -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Control
open Matrix Diagonal RegularAction Patch Truncated IsLocalRing Patch.Coefficients
open Iwahori Module LinearMap MulAction
universe u
variable {p : ℕ} [Fact p.Prime] {j a : ℕ}
    {O G κ ι K J ιw Ω : Type u} [CommGroup Ω] [CommRing O] [Group G] [Field K]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype J] [DecidableEq J] [Fintype ιw] [DecidableEq ιw] [Fintype Ω]
    [Algebra O K] [IsLocalRing O] [CharP (ResidueField O) p]
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 160000

namespace Cover
variable {X Y Z L W E U : Type u} [Group W]
    [MulAction (Factors ιw Ω p a) X] [MulAction (Factors ιw Ω p a) Y] [MulAction (Factors ιw Ω p a) L] [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
    [Fintype U] [DecidableEq U] [Fintype Z]
    {T : E → Type u} [∀ e, Fintype (T e)] [∀ e, DecidableEq (T e)]
    {Q : Cover (Factors ιw Ω p a) (GroupOf (J × ι) (p^(2*j))) X Y} {F : Fibres (Factors ιw Ω p a) L X Z}
    {m : Free (Factors ιw Ω p a) L} {h : Free (Factors ιw Ω p a) X} {k : Free (Factors ιw Ω p a) Y}
    {d : Module.End O (X → O)} {b : Module.End O (Y → O)} {c : Module.End O (L → O)}
    {hd : Equivariant (Factors ιw Ω p a) d} {hb : Equivariant (Factors ιw Ω p a) b} {hc : Equivariant (Factors ιw Ω p a) c}
    {B : Basis ((GroupOf (J × ι) (p^(2*j))) × U) (Full ιw Ω O p a) (factor k hb)}
    {w : E → (Full ιw Ω O p a) →+* K} {V : ∀ e, LinearMap.range b →ₗ[O] (T e → K)}
    {l : Length W} {C : Coweights p j l (J × ι) O}
    {t : W → commuting (Factors ιw Ω p a) b} {r₁ : WeylGroup J ι →* W}


open RawHecke
variable [IsNoetherianRing O] [Finite (ResidueField O)] [IsAdicComplete (maximalIdeal O) O]
  {I : Type u} {D : GoodLabels I O}
  [Fintype Y] [DecidableEq Y] {H : RawHecke I O (Y → O)}
  {t₀ : W → Module.End O (Y → O)}
  {V₀ : ∀ i, (Y → O) →ₗ[O] (T i → K)}
  {ρ : E → G →* Matrix ι ι K} {φ : I → G}

variable (A : AffineLevel (a := a) (Ω := Ω) (ιw := ιw) H C t₀ r₁)
    (Z₀ : Pieces (J := J) H D φ t₀ j w V₀ ρ)

variable [Fintype X] [DecidableEq X] [Fintype L] [DecidableEq L]
    {H₁ : RawHecke I O (X → O)} {H₂ : RawHecke I O (L → O)}

variable {A} {A₁ L₀ : Type u} [CommGroup A₁] [MulAction A₁ L] [MulAction A₁ L₀]
  [Fintype L₀] [DecidableEq L₀] {R : Cover A₁ (Factors ιw Ω p a) L₀ L}
  {H₀ : RawHecke I O (L₀ → O)} {B₀ : Hyperspecial A Q L Z}
  {M : Type u} [AddCommGroup M] [Module O M] {H₃ : RawHecke I O M} {c₃ : Module.End O M}
  {W₀ : Basis κ O (LinearMap.range c₃)}
  {W₁ : Basis κ O (LinearMap.range (H₀.projector D))}
  {P : ((Full ιw Ω O p a) →+* K) → (G →* Matrix ι ι K) → Prop}
  {GoodAt : G → ℕ → Oˣ → Matrix κ κ O → Prop} {At : J → G → G → Prop}
set_option maxHeartbeats 5200000

def ReadsSites (H₃ : RawHecke I O M) (D : GoodLabels I O) (φ : I → G)
    (W₀ : Basis κ O (LinearMap.range c₃)) (GoodAt : G → ℕ → Oˣ → Matrix κ κ O → Prop) :=
  ∀ g q u V, GoodAt g q u V → ∃ i, φ i = g ∧ D.q i = q ∧ D.u i = u ∧
    toMatrix W₀ W₀ (push c₃ (H₃.T i 1)) = V

variable {I₃ : Type u} [Fintype I₃] [DecidableEq I₃] {b₃ : Basis I₃ O M}

omit [CharP (ResidueField O) p] in
theorem Square.spaces (Z₀ : Pieces (J := J) H D φ t₀ j w V₀ ρ)
    (hk : Square B₀ R H₁ H₂ H₀) (hf : Free (Factors ιw Ω p a) X) (hz : Nonempty Z)
    (hj : 0 < j) (hs : H₃.Selected D b₃ c₃) (hR : ReadsSites H₃ D φ W₀ GoodAt)
    (hD : Steps H₃ H₀) (hp : ∀ i, P (w i) (ρ i))
    (ha : ∀ z₀ i g v, At z₀ g v → LocalOnFull C t₀ V₀ ρ i z₀ g v) :
    InSpaces p j a ιw Ω P GoodAt At := by
  obtain ⟨W₁,hm⟩ := hD.basis hs (H₀.selected D) W₀
  have r := hk.top.pair (H₁.selected D) (H.selected D)
  have s := hk.bottom.pair (H₀.selected D) (H₂.selected D)
  refine ⟨A₁,L₀,L,X,Y,Z,W,E,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,T,inferInstance,inferInstance,Q,B₀.fibres,R,H₀.projector D,
    H₂.projector D,H₁.projector D,H.projector D,W₁,w,restrictRows H D V₀,ρ,l,C,
    A.restrict D,r₁,r,B₀.pos,hf,s,hk.left.equivariant (H₁.selected D),
    hk.right.equivariant (H.selected D),hk.bottom.shift.equivariant (H₂.selected D),
    hz,A.operators_on_range Z₀ hj r,B₀.flags hk.flags r,hp,?_,?_⟩
  · intro g q u M₀ h
    obtain ⟨i,rfl,rfl,rfl,rfl⟩ := hR g q u M₀ h
    exact hk.good Z₀ hm i
  exact fun z₀ i g v h ↦ A.local_action r z₀ i g v (ha z₀ i g v h)

end Cover
end BUFM.Control

end
end


-- Positive.Appearing
section


/-! # Spherical eigensystems visible on the cut -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Control
open Matrix Diagonal RegularAction Patch Truncated IsLocalRing Patch.Coefficients
open Iwahori Module LinearMap MulAction
universe u
variable {p : ℕ} [Fact p.Prime] {j a : ℕ}
    {O G κ ι K J ιw Ω : Type u} [CommGroup Ω] [CommRing O] [Group G] [Field K]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype J] [DecidableEq J] [Fintype ιw] [DecidableEq ιw] [Fintype Ω]
    [Algebra O K] [IsLocalRing O] [CharP (ResidueField O) p]
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 160000

namespace Cover
variable {X Y Z L W E U : Type u} [Group W]
    [MulAction (Factors ιw Ω p a) X] [MulAction (Factors ιw Ω p a) Y] [MulAction (Factors ιw Ω p a) L] [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
    [Fintype U] [DecidableEq U] [Fintype Z]
    {T : E → Type u} [∀ e, Fintype (T e)] [∀ e, DecidableEq (T e)]
    {Q : Cover (Factors ιw Ω p a) (GroupOf (J × ι) (p^(2*j))) X Y} {F : Fibres (Factors ιw Ω p a) L X Z}
    {m : Free (Factors ιw Ω p a) L} {h : Free (Factors ιw Ω p a) X} {k : Free (Factors ιw Ω p a) Y}
    {d : Module.End O (X → O)} {b : Module.End O (Y → O)} {c : Module.End O (L → O)}
    {hd : Equivariant (Factors ιw Ω p a) d} {hb : Equivariant (Factors ιw Ω p a) b} {hc : Equivariant (Factors ιw Ω p a) c}
    {B : Basis ((GroupOf (J × ι) (p^(2*j))) × U) (Full ιw Ω O p a) (factor k hb)}
    {w : E → (Full ιw Ω O p a) →+* K} {V : ∀ e, LinearMap.range b →ₗ[O] (T e → K)}
    {l : Length W} {C : Coweights p j l (J × ι) O}
    {t : W → commuting (Factors ιw Ω p a) b} {r₁ : WeylGroup J ι →* W}


open RawHecke
variable [IsNoetherianRing O] [Finite (ResidueField O)] [IsAdicComplete (maximalIdeal O) O]
  {I : Type u} {D : GoodLabels I O}
  [Fintype Y] [DecidableEq Y] {H : RawHecke I O (Y → O)}
  {t₀ : W → Module.End O (Y → O)}
  {V₀ : ∀ i, (Y → O) →ₗ[O] (T i → K)}
  {ρ : E → G →* Matrix ι ι K} {φ : I → G}

variable (Z₀ : Pieces (J := J) H D φ t₀ j w V₀ ρ)
omit [Group W] [Fintype ιw] [DecidableEq ιw] [Fintype Ω] [Fact p.Prime]
    [CharP (ResidueField O) p] [Fintype J] [DecidableEq J] [∀ e, DecidableEq (T e)]
include Z₀

inductive Appears (D : GoodLabels I O) (φ : I → G) (r : G →* Matrix ι ι K) : Prop
  | at_level {Y T : Type u} [Fintype Y] [DecidableEq Y] [Finite T]
      (H : RawHecke I O (Y → O)) (V : LinearMap.range (H.projector D) →ₗ[O] (T → K))
      (α : I → ℕ → K)
      (good : ∀ z j x, V (push (H.projector D) (H.T z j) x) = α z j • V x)
      (satake : ∀ z, Spherical.Parameter (D.q z) (r (φ z)) (α z)
        (algebraMap O K (D.u z).val))
      (ne : ∃ x, V x ≠ 0)


theorem Pieces.appears (i : E) : Appears D φ (ρ i) :=
  .at_level H (restrictRows H D V₀ i) (fun z ↦ Z₀.α z i)
    (fun z ↦ Z₀.eigen z i) (fun z ↦ Z₀.satake z i) (Z₀.seen i)

end Cover
end BUFM.Control

end
end


-- Positive.UncutTower
section



/-! # The raw tower yields the finite spaces with appearing spherical eigensystems -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Control
open Matrix Diagonal RegularAction Patch Truncated IsLocalRing Patch.Coefficients
open Iwahori Module LinearMap MulAction
universe u
variable {p : ℕ} [Fact p.Prime] {j a : ℕ}
    {O G κ ι K J ιw Ω : Type u} [CommGroup Ω] [CommRing O] [Group G] [Field K]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype J] [DecidableEq J] [Fintype ιw] [DecidableEq ιw] [Fintype Ω]
    [Algebra O K] [IsLocalRing O] [CharP (ResidueField O) p]
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 160000

namespace Cover
variable {X Y Z L W E U : Type u} [Group W]
    [MulAction (Factors ιw Ω p a) X] [MulAction (Factors ιw Ω p a) Y] [MulAction (Factors ιw Ω p a) L] [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
    [Fintype U] [DecidableEq U] [Fintype Z]
    {T : E → Type u} [∀ e, Fintype (T e)] [∀ e, DecidableEq (T e)]
    {Q : Cover (Factors ιw Ω p a) (GroupOf (J × ι) (p^(2*j))) X Y} {F : Fibres (Factors ιw Ω p a) L X Z}
    {m : Free (Factors ιw Ω p a) L} {h : Free (Factors ιw Ω p a) X} {k : Free (Factors ιw Ω p a) Y}
    {d : Module.End O (X → O)} {b : Module.End O (Y → O)} {c : Module.End O (L → O)}
    {hd : Equivariant (Factors ιw Ω p a) d} {hb : Equivariant (Factors ιw Ω p a) b} {hc : Equivariant (Factors ιw Ω p a) c}
    {B : Basis ((GroupOf (J × ι) (p^(2*j))) × U) (Full ιw Ω O p a) (factor k hb)}
    {w : E → (Full ιw Ω O p a) →+* K} {V : ∀ e, LinearMap.range b →ₗ[O] (T e → K)}
    {l : Length W} {C : Coweights p j l (J × ι) O}
    {t : W → commuting (Factors ιw Ω p a) b} {r₁ : WeylGroup J ι →* W}


open RawHecke
variable [IsNoetherianRing O] [Finite (ResidueField O)] [IsAdicComplete (maximalIdeal O) O]
  {I : Type u} {D : GoodLabels I O}
  [Fintype Y] [DecidableEq Y] {H : RawHecke I O (Y → O)}
  {t₀ : W → Module.End O (Y → O)}
  {V₀ : ∀ i, (Y → O) →ₗ[O] (T i → K)}
  {ρ : E → G →* Matrix ι ι K} {φ : I → G}

variable (A : AffineLevel (a := a) (Ω := Ω) (ιw := ιw) H C t₀ r₁)
    (Z₀ : Pieces (J := J) H D φ t₀ j w V₀ ρ)

variable [Fintype X] [DecidableEq X] [Fintype L] [DecidableEq L]
    {H₁ : RawHecke I O (X → O)} {H₂ : RawHecke I O (L → O)}

variable {A} {A₁ L₀ : Type u} [CommGroup A₁] [MulAction A₁ L] [MulAction A₁ L₀]
  [Fintype L₀] [DecidableEq L₀] {R : Cover A₁ (Factors ιw Ω p a) L₀ L}
  {H₀ : RawHecke I O (L₀ → O)} {B₀ : Hyperspecial A Q L Z}
  {M : Type u} [AddCommGroup M] [Module O M] {H₃ : RawHecke I O M} {c₃ : Module.End O M}
  {W₀ : Basis κ O (LinearMap.range c₃)}
  {W₁ : Basis κ O (LinearMap.range (H₀.projector D))}
  {P : ((Full ιw Ω O p a) →+* K) → (G →* Matrix ι ι K) → Prop}
  {GoodAt : G → ℕ → Oˣ → Matrix κ κ O → Prop} {At : J → G → G → Prop}
set_option maxHeartbeats 5200000

/-- Four unprojected finite sets. The cut is a construction, not a
prescribed idempotent or a prescribed matrix comparison. -/
inductive Tower (p j a : ℕ) [Fact p.Prime] (ιw Ω : Type u)
    [Fintype ιw] [DecidableEq ιw] [CommGroup Ω] [Fintype Ω]
    (H₃ : RawHecke I O M) (D : GoodLabels I O) (φ : I → G)
    (P : ((Full ιw Ω O p a) →+* K) → (G →* Matrix ι ι K) → Prop)
    (At : J → G → G → Prop) : Prop
  | levels {A₁ L₀ L X Y Z W E : Type u} [CommGroup A₁] [Group W]
      [MulAction A₁ L₀] [MulAction A₁ L]
      [MulAction (Factors ιw Ω p a) L] [MulAction (Factors ιw Ω p a) X]
      [MulAction (Factors ιw Ω p a) Y] [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
      [Fintype L₀] [DecidableEq L₀] [Fintype L] [DecidableEq L]
      [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z]
      {T : E → Type u} [∀ e, Fintype (T e)] [∀ e, DecidableEq (T e)]
      {Q : Cover (Factors ιw Ω p a) (GroupOf (J × ι) (p^(2*j))) X Y}
      {R : Cover A₁ (Factors ιw Ω p a) L₀ L}
      {H : RawHecke I O (Y → O)} {H₁ : RawHecke I O (X → O)}
      {H₂ : RawHecke I O (L → O)} {H₀ : RawHecke I O (L₀ → O)}
      {l : Length W} {C : Coweights p j l (J × ι) O}
      {t₀ : W → Module.End O (Y → O)} {r₁ : WeylGroup J ι →* W}
      {A : AffineLevel (a := a) (Ω := Ω) (ιw := ιw) H C t₀ r₁}
      {B₀ : Hyperspecial A Q L Z}
      {w : E → (Full ιw Ω O p a) →+* K} {V₀ : ∀ i, (Y → O) →ₗ[O] (T i → K)}
      {ρ : E → G →* Matrix ι ι K} (pieces : Pieces (J := J) H D φ t₀ j w V₀ ρ)
      (square : Square B₀ R H₁ H₂ H₀) (depth : Steps H₃ H₀)
      (rows : ∀ i, P (w i) (ρ i))
      (localData : ∀ z₀ i g v, At z₀ g v → LocalOnFull C t₀ V₀ ρ i z₀ g v)

variable {I₃ : Type u} [Fintype I₃] [DecidableEq I₃] {b₃ : Basis I₃ O M}


omit [CharP (ResidueField O) p] in
theorem Square.appearing (hk : Square B₀ R H₁ H₂ H₀)
    (Z₀ : Pieces (J := J) H D φ t₀ j w V₀ ρ)
    (hj : 0 < j) (hs : H₃.Selected D b₃ c₃) (hR : ReadsSites H₃ D φ W₀ GoodAt)
    (hD : Steps H₃ H₀) (hp : ∀ i, P (w i) (ρ i))
    (ha : ∀ z₀ i g v, At z₀ g v → LocalOnFull C t₀ V₀ ρ i z₀ g v) :
    InSpaces p j a ιw Ω (fun v r ↦ P v r ∧ Appears D φ r) GoodAt At :=
  hk.spaces Z₀ (B₀.fibres.free_above R.free) ⟨B₀.level.base⟩ hj hs hR hD
    (fun i ↦ ⟨hp i,Z₀.appears i⟩) ha

omit [CharP (ResidueField O) p] in
theorem Tower.spaces (h : Tower p j a ιw Ω H₃ D φ P At)
    (hj : 0 < j) (hs : H₃.Selected D b₃ c₃) (hR : ReadsSites H₃ D φ W₀ GoodAt) :
    InSpaces p j a ιw Ω (fun v r ↦ P v r ∧ Appears D φ r) GoodAt At := by
  cases h with
  | levels pieces square depth rows localData =>
    exact square.appearing pieces hj hs hR depth rows localData

end Cover
end BUFM.Control

end
end


-- Positive.HeckePullSquare
section



/-! # All transfer identities follow from pullback compatibility at the three inclusions -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Control
open Matrix Diagonal RegularAction Patch Truncated IsLocalRing Patch.Coefficients
open Iwahori Module LinearMap MulAction
universe u
variable {p : ℕ} [Fact p.Prime] {j a : ℕ}
    {O G κ ι K J ιw Ω : Type u} [CommGroup Ω] [CommRing O] [Group G] [Field K]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype J] [DecidableEq J] [Fintype ιw] [DecidableEq ιw] [Fintype Ω]
    [Algebra O K] [IsLocalRing O] [CharP (ResidueField O) p]
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 160000

namespace Cover
variable {X Y Z L W E U : Type u} [Group W]
    [MulAction (Factors ιw Ω p a) X] [MulAction (Factors ιw Ω p a) Y] [MulAction (Factors ιw Ω p a) L] [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
    [Fintype U] [DecidableEq U] [Fintype Z]
    {T : E → Type u} [∀ e, Fintype (T e)] [∀ e, DecidableEq (T e)]
    {Q : Cover (Factors ιw Ω p a) (GroupOf (J × ι) (p^(2*j))) X Y} {F : Fibres (Factors ιw Ω p a) L X Z}
    {m : Free (Factors ιw Ω p a) L} {h : Free (Factors ιw Ω p a) X} {k : Free (Factors ιw Ω p a) Y}
    {d : Module.End O (X → O)} {b : Module.End O (Y → O)} {c : Module.End O (L → O)}
    {hd : Equivariant (Factors ιw Ω p a) d} {hb : Equivariant (Factors ιw Ω p a) b} {hc : Equivariant (Factors ιw Ω p a) c}
    {B : Basis ((GroupOf (J × ι) (p^(2*j))) × U) (Full ιw Ω O p a) (factor k hb)}
    {w : E → (Full ιw Ω O p a) →+* K} {V : ∀ e, LinearMap.range b →ₗ[O] (T e → K)}
    {l : Length W} {C : Coweights p j l (J × ι) O}
    {t : W → commuting (Factors ιw Ω p a) b} {r₁ : WeylGroup J ι →* W}


open RawHecke
variable [IsNoetherianRing O] [Finite (ResidueField O)] [IsAdicComplete (maximalIdeal O) O]
  {I : Type u} {D : GoodLabels I O}
  [Fintype Y] [DecidableEq Y] {H : RawHecke I O (Y → O)}
  {t₀ : W → Module.End O (Y → O)}
  {V₀ : ∀ i, (Y → O) →ₗ[O] (T i → K)}
  {ρ : E → G →* Matrix ι ι K} {φ : I → G}

variable (A : AffineLevel (a := a) (Ω := Ω) (ιw := ιw) H C t₀ r₁)
    (Z₀ : Pieces (J := J) H D φ t₀ j w V₀ ρ)

variable [Fintype X] [DecidableEq X] [Fintype L] [DecidableEq L]
    {H₁ : RawHecke I O (X → O)} {H₂ : RawHecke I O (L → O)}

variable {A} {A₁ L₀ : Type u} [CommGroup A₁] [MulAction A₁ L] [MulAction A₁ L₀]
  [Fintype L₀] [DecidableEq L₀] {R : Cover A₁ (Factors ιw Ω p a) L₀ L}
  {H₀ : RawHecke I O (L₀ → O)} {B₀ : Hyperspecial A Q L Z}
  {M : Type u} [AddCommGroup M] [Module O M] {H₃ : RawHecke I O M} {c₃ : Module.End O M}
  {W₀ : Basis κ O (LinearMap.range c₃)}
  {W₁ : Basis κ O (LinearMap.range (H₀.projector D))}
  {P : ((Full ιw Ω O p a) →+* K) → (G →* Matrix ι ι K) → Prop}
  {GoodAt : G → ℕ → Oˣ → Matrix κ κ O → Prop} {At : J → G → G → Prop}
set_option maxHeartbeats 5200000

omit [CharP (ResidueField O) p] [IsNoetherianRing O] [Finite (ResidueField O)]
  [IsAdicComplete (maximalIdeal O) O]

omit [DecidableEq J] [Fintype ιw] [DecidableEq ιw] [Fintype Ω] [IsLocalRing O]
  [Fintype Y] [DecidableEq Y] [Fintype X] [DecidableEq X] [Fintype L] [DecidableEq L] in
theorem Hyperspecial.intertwine_cell (B₀ : Hyperspecial A Q L Z)
    (h : H₁.Intertwines H Q.fibres.pull) (σ : WeylGroup J ι) :
    H₁.Intertwines H₁ (B₀.pos.op σ) := by
  apply h.descend Q.pull_inj (A.away (r₁ σ))
  obtain ⟨y,hy,hc⟩ := B₀.cell σ
  have ht := A.operators.reps (r₁ σ)
  rw [← hy] at ht
  obtain ⟨I₁,i₁,S,_,_,hs⟩ := ht
  have hh := B₀.level.from_cell (O := O) B₀.stable hc S
  rw [B₀.maps] at hh
  exact hs.pull A.operators.onto Q.π _ hh

omit [IsLocalRing O] [Fintype Y] [DecidableEq Y] [Fintype X] [DecidableEq X]
  [Fintype L] [DecidableEq L] [Fintype L₀] [DecidableEq L₀] in
theorem Square.of_pull
    (ht : H₁.Intertwines H Q.fibres.pull) (hb : H₀.Intertwines H₂ R.fibres.pull)
    (hf : H₂.Intertwines H₁ B₀.fibres.pull)
    (he : Shifts (Factors ιw Ω p a) H)
    (hv : Shifts (GroupOf (J × ι) (p^(2*j))) H) :
    Square B₀ R H₁ H₂ H₀ := by
  have h₁ := RawHecke.Shifts.descend Q ht he
  have hinj : Function.Injective (B₀.fibres.pull (O := O)) :=
    Function.LeftInverse.injective (B₀.fibres.retract B₀.level.base)
  have h₂ : Shifts (Factors ιw Ω p a) H₂ := by
    intro g
    apply hf.descend hinj (h₁ g)
    exact fun x ↦ funext fun y ↦ congrArg x (B₀.fibres.trans g y)
  exact ⟨of_shifts Q ht hv,of_shifts R hb h₂,
    ⟨hf,hf.sum_of_norm hinj (fun f ↦ (B₀.pos.bruhat f).symm)
      (B₀.intertwine_cell ht)⟩,h₁,he⟩

end Cover
end BUFM.Control

end
end


-- Positive.TowerFromFormulas
section




/-! # Constructing the tower from a single set of translation formulas -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Control
open Matrix Diagonal RegularAction Patch Truncated IsLocalRing Patch.Coefficients
open Iwahori Module LinearMap MulAction
universe u
variable {p : ℕ} [Fact p.Prime] {j a : ℕ}
    {O G κ ι K J ιw Ω : Type u} [CommGroup Ω] [CommRing O] [Group G] [Field K]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype J] [DecidableEq J] [Fintype ιw] [DecidableEq ιw] [Fintype Ω]
    [Algebra O K] [IsLocalRing O] [CharP (ResidueField O) p]
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 160000

namespace Cover
variable {X Y Z L W E U : Type u} [Group W]
    [MulAction (Factors ιw Ω p a) X] [MulAction (Factors ιw Ω p a) Y] [MulAction (Factors ιw Ω p a) L] [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
    [Fintype U] [DecidableEq U] [Fintype Z]
    {T : E → Type u} [∀ e, Fintype (T e)] [∀ e, DecidableEq (T e)]
    {Q : Cover (Factors ιw Ω p a) (GroupOf (J × ι) (p^(2*j))) X Y} {F : Fibres (Factors ιw Ω p a) L X Z}
    {m : Free (Factors ιw Ω p a) L} {h : Free (Factors ιw Ω p a) X} {k : Free (Factors ιw Ω p a) Y}
    {d : Module.End O (X → O)} {b : Module.End O (Y → O)} {c : Module.End O (L → O)}
    {hd : Equivariant (Factors ιw Ω p a) d} {hb : Equivariant (Factors ιw Ω p a) b} {hc : Equivariant (Factors ιw Ω p a) c}
    {B : Basis ((GroupOf (J × ι) (p^(2*j))) × U) (Full ιw Ω O p a) (factor k hb)}
    {w : E → (Full ιw Ω O p a) →+* K} {V : ∀ e, LinearMap.range b →ₗ[O] (T e → K)}
    {l : Length W} {C : Coweights p j l (J × ι) O}
    {t : W → commuting (Factors ιw Ω p a) b} {r₁ : WeylGroup J ι →* W}


open RawHecke
variable [IsNoetherianRing O] [Finite (ResidueField O)] [IsAdicComplete (maximalIdeal O) O]
  {I : Type u} {D : GoodLabels I O}
  [Fintype Y] [DecidableEq Y] {H : RawHecke I O (Y → O)}
  {t₀ : W → Module.End O (Y → O)}
  {V₀ : ∀ i, (Y → O) →ₗ[O] (T i → K)}
  {ρ : E → G →* Matrix ι ι K} {φ : I → G}

variable (A : AffineLevel (a := a) (Ω := Ω) (ιw := ιw) H C t₀ r₁)
    (Z₀ : Pieces (J := J) H D φ t₀ j w V₀ ρ)

variable [Fintype X] [DecidableEq X] [Fintype L] [DecidableEq L]
    {H₁ : RawHecke I O (X → O)} {H₂ : RawHecke I O (L → O)}

variable {A} {A₁ L₀ : Type u} [CommGroup A₁] [MulAction A₁ L] [MulAction A₁ L₀]
  [Fintype L₀] [DecidableEq L₀] {R : Cover A₁ (Factors ιw Ω p a) L₀ L}
  {H₀ : RawHecke I O (L₀ → O)} {B₀ : Hyperspecial A Q L Z}
  {M : Type u} [AddCommGroup M] [Module O M] {H₃ : RawHecke I O M} {c₃ : Module.End O M}
  {W₀ : Basis κ O (LinearMap.range c₃)}
  {W₁ : Basis κ O (LinearMap.range (H₀.projector D))}
  {P : ((Full ιw Ω O p a) →+* K) → (G →* Matrix ι ι K) → Prop}
  {GoodAt : G → ℕ → Oˣ → Matrix κ κ O → Prop} {At : J → G → G → Prop}
set_option maxHeartbeats 5200000

omit [CharP (ResidueField O) p]

open Adeles
variable {M₀ X₀ : Type u} {QY : Level M₀ Y} {QX : Level M₀ X}
    {QL : Level M₀ L} {QL₀ : Level M₀ L₀} {base : Level M₀ X₀}
    {H₄ : RawHecke I O (X₀ → O)} {R₀ : Representatives M₀ I}

/-- Only the initial and the finest sets of operators are specified. -/
theorem Tower.from_formulas
    (B₀ : Hyperspecial A Q L Z) (R : Cover A₁ (Factors ιw Ω p a) L₀ L)
    (top : Formulas R₀ QY H) (first : Formulas R₀ base H₄)
    (qx : QX.Compatible QY Q.π) (ql : QL.Compatible QX B₀.fibres.π)
    (q₀ : QL₀.Compatible QL R.π)
    (ex : Effective R₀ QX) (el : Effective R₀ QL) (e₀ : Effective R₀ QL₀)
    (ep : R₀.Normalized QY (Factors ιw Ω p a))
    (eq : R₀.Normalized QY (GroupOf (J × ι) (p^(2*j))))
    (d : Lowering R₀ base QL₀) (pieces : Pieces (J := J) H D φ t₀ j w V₀ ρ)
    (rows : ∀ i, P (w i) (ρ i))
    (hl : ∀ z₀ i g v, At z₀ g v → LocalOnFull C t₀ V₀ ρ i z₀ g v) :
    Tower p j a ιw Ω H₄ D φ P At := by
  obtain ⟨H₁,f₁⟩ := top.descend qx ex
  obtain ⟨H₂,f₂⟩ := f₁.descend ql el
  obtain ⟨H₀,f₀⟩ := f₂.descend q₀ e₀
  refine .levels (A := A) (B₀ := B₀) (R := R) (H₁ := H₁) (H₂ := H₂)
    pieces ?_ (d.steps first f₀) rows hl
  exact Square.of_pull (f₁.intertwine top qx) (f₀.intertwine f₂ q₀)
    (f₂.intertwine f₁ ql) (top.shifts ep) (top.shifts eq)

end Cover
end BUFM.Control

end
end
