import CoreBatch00293
import CoreBatch00298
import CoreBatch00278
import CoreBatch00277


-- Positive.SimpleAtP
section




/-! # A copy of a Steinberg twist from a simple constituent at the places above the coefficient prime -/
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

variable {F : Type u} [Field F]

variable {D E : T.FreeOpen} {x y : A → F}

variable (j : ℂ ≃+* F)
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 2600000

open Jacquet Jacquet.UnitaryForm
variable {M : Submodule F (A → F)} {a : T.AutomorphicPart M}

variable {C : Grid.{u}} [MulAction C.GroupAt A] {W : C.Shape}
    {c : T.Part C.GroupAt}
    [TopologicalSpace C.GroupAt] [IsTopologicalGroup C.GroupAt]
open scoped Classical

def SpecialType (c : T.Part C.GroupAt) (a : T.AutomorphicPart M) :=
  ∀ D : Submodule F M, ∀ b : SimplePart (a.atPlace c.incl) D,
    ∃ η : C.UnitsAtAll →* F, Grid.UnramifiedTwist η ∧
      ∃ i : C.special F →ₗ[F] D, Function.Injective i ∧
        ∀ g x, i (Grid.onSpecial η g x) = b.2.1.subaction g (i x)

include j in
theorem SpecialType.copy [CharZero F] (hs : SpecialType c a)
    (hc : Continuous c.factorMap.applied) (hb : Box c U (allFactors W.K) V)
    (ho : IsOpen (allFactors W.K : Set C.GroupAt))
    (hv : ProductAway.HasVector a V) (P : Level A X) :
    letI := T.act
    ∃ E : Grid.Copy F W A V, E.space P ⊆ Grid.levelSpace P M := by
  letI := T.act
  obtain ⟨v,hv,ht⟩ := hv
  obtain ⟨D,b,he⟩ := a.at_vector j c.factorMap hc hv
  obtain ⟨η,hη,i,hi,hg⟩ := hs D b
  let d := M.subtype.comp (D.subtype.comp i)
  have hi' : Function.Injective d :=
    M.subtype_injective.comp (D.subtype_injective.comp hi)
  have h₁ (g : C.GroupAt) x m : d (Grid.onSpecial η g x) m = d x (g⁻¹ • m) := by
    change (i _).val.val m = (i x).val.val (g⁻¹ • m)
    rw [hg]
    change (i x).val.val (T.translate (c.incl g)⁻¹ m) = _
    rw [c.acts,map_inv]
  have h₂ (u : V) x m : d x (u.val • m) = d x m := by
    let t : V := u⁻¹
    have h₀ := he t.val (ht _ t.prop) (hb.zero _ t.prop) _ (i x).prop
    have h₃ := congrFun (congrArg Subtype.val h₀) m
    change (i x).val.val (T.translate u.val⁻¹⁻¹ m) = _ at h₃
    rw [inv_inv] at h₃
    exact h₃
  refine ⟨⟨η,hη.trivial W,ho,⟨d,hi',h₁⟩,h₂⟩,?_⟩
  rintro y ⟨x,hx⟩
  have hxy : d x = y ∘ P.π := funext hx
  change y ∘ P.π ∈ M
  rw [← hxy]
  exact (i x).val.prop

end CompactPoints

end BUFM.Control.Adeles

end
end


-- Positive.SphericalAway
section





/-! # Recovering a spherical model from an outside invariant vector -/
noncomputable section
namespace BUFM.Isobaric.Chamber
open Matrix Finset
universe u v w
set_option maxHeartbeats 1200000


open Control Control.Panel Adeles Jacquet Jacquet.UnitaryForm Jacquet.Series
variable {A Y F ι : Type u} [Field F] [Fintype ι] {w : Fˣ} {z : ι → F}
    {Q : Level A Y} {R : ℕ → Translates A} {s : Set (Y → F)} {y : Y → F} {j q : ℕ}
    {T : CompactPoints A} {U : Subgroup T.H} {M : Submodule F (A → F)}
    {a : T.AutomorphicPart M}
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 140000

open CompactPoints
namespace SphericalSite
variable {S : SphericalSite T ι q R} {V : Subgroup T.H} {C : Grid.{u}}
    [MulAction C.GroupAt A] {e : T.Part C.GroupAt} {K : Subgroup C.GroupAt}

theorem outside (hu : S.standard U) (hb : Box e U K V) (he : e.Apart S.factor) :
    S.standard V where
  enter g hg := (hb.ker ⟨_,hu.enter _ hg⟩).mp (Subtype.ext (he g))
  exit x hx := hu.exit x (hb.contains ⟨x,hx⟩)

variable (j₀ : ℂ ≃+* F) [CharZero F]

include j₀ in
theorem realizes.from_outside (hs : S.realizes a w z) (hu : S.standard U)
    (hb : Box e U K V) (he : e.Apart S.factor) (hc : Continuous S.factor.factorMap.applied)
    (l : T.At Q U) (hv : ProductAway.HasVector a V) :
    Nonempty (SphericalModel Q R (Grid.levelSpace Q M) w z q) := by
  obtain ⟨v,hv,ht⟩ := hv
  obtain ⟨D,b,_⟩ := a.at_vector j₀ S.factor.factorMap hc hv
  have hn : FixSpace (a.whole.comp V.subtype) ≠ ⊥ :=
    (Submodule.ne_bot_iff _).mpr ⟨v,fun t ↦ ht _ t.prop,hv⟩
  obtain ⟨P⟩ := hs D b ((outside hu hb he).nonzero a.irreducible b hn)
  refine ⟨{ S with
    fixed := S.factor.fixed hu l
    W := ↥M
    r := a.atPlace S.factor.incl
    image := P.image (S.factor.factorMap.translates a.irreducible b)
    C := a.opAt S.factor
    contains := ?_ }⟩
  exact fun y hy ↦ a.contains S.factor hy

end SphericalSite

end BUFM.Isobaric.Chamber

end
end
