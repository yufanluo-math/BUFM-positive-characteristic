import CoreBatch10215
import BUFM.FlagMapConstruction
import CoreBatch00281
import CoreBatch00195
import CoreBatch00287
import CoreBatch00285
import CoreBatch00274
import CoreBatch00203
import BUFM.MarkedRelations
import BUFM.RelativeQuotient
import BUFM.FreeModel
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.GroupTheory.QuotientGroup.Basic
import BUFM.TestTargets
import BUFM.TraceZeroTest
import Positive.TraceZeroTest
import BUFM.MarkedCoefficients
import BUFM.CommuteAtLimit
import BUFM.ResidualLimit


-- AnySplitDescent
section


/-! # Descent of integral maps through simultaneous quotients of two ordinary levels -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 330000
noncomputable section
namespace BUFM.Control.FixedDepth
open IsLocalRing MonoidAlgebra Adeles
universe u
variable {O Δ Γ X Y A I : Type u} [CommRing O] [CommGroup Δ] [CommGroup Γ]
    [MulAction Δ Y] [MulAction Δ X] {q : Δ →* Γ}
    {R : Representatives A I} {S : Site R O Δ X} {T : Site R O Δ Y}
    [Finite Δ] [Finite Γ] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [IsLocalRing O] [IsNoetherianRing O] [Finite (ResidueField O)]
    [IsAdicComplete (maximalIdeal O) O]
    (L : GoodLabels I O)

namespace Cut
variable (U : Cut S q) (V : Cut T q)
attribute [local instance] finKer

theorem back_scalars (r : MonoidAlgebra O Δ) (x : U.site.M L) :
    U.back L (mapDomainRingHom O q r • x) = r • U.back L x := by
  induction r using MonoidAlgebra.induction_on with
  | hM d => rw [map_of,U.back_equivariant]
  | hadd r s hr hs => rw [map_add,add_smul,map_add,hr,hs,add_smul]
  | hsmul a r hr =>
    rw [show mapDomainRingHom O q (a • r) = a • mapDomainRingHom O q r from
          map_smul (mapDomainAlgHom O O q) a r,
      smul_assoc,map_smul,hr,smul_assoc]

/-- A map over the original group ring descends through the quotient. Both
pullback and summation commute with that same map. The argument also applies
in residue characteristic two and when the kernel has order divisible by p. -/
theorem descend_linear (hq : Function.Surjective q)
    (f : S.M L →ₗ[MonoidAlgebra O Δ] T.M L) :
    ∃ g : U.site.M L →ₗ[MonoidAlgebra O Γ] V.site.M L,
      (∀ x, V.back L (g x) = f (U.back L x)) ∧
      (∀ y, g (U.sum L y) = V.sum L (f y)) := by
  have hr (x : U.site.M L) : f (U.back L x) ∈ LinearMap.range (V.back L) := by
    apply (V.back_range L _).mpr
    intro d
    rw [← map_smul,← U.back_equivariant,MonoidHom.mem_ker.mp d.property,map_one,one_smul]
  choose g hg using fun x ↦ (LinearMap.mem_range.mp (hr x))
  let G : U.site.M L →ₗ[MonoidAlgebra O Γ] V.site.M L :=
    { toFun := g
      map_add' := by
        intro x y
        apply V.injective L
        rw [hg,map_add,map_add,map_add,hg,hg]
      map_smul' := by
        intro a x
        obtain ⟨r,rfl⟩ := map_onto O hq a
        apply V.injective L
        rw [RingHom.id_apply,hg,U.back_scalars,V.back_scalars,map_smul,hg] }
  refine ⟨G,hg,?_⟩
  intro y
  apply V.injective L
  change V.back L (g _) = _
  rw [hg,U.back_sum,V.back_sum,map_sum]
  exact Finset.sum_congr rfl fun d _ ↦ map_smul f _ _

end Cut
end BUFM.Control.FixedDepth
end
#print axioms BUFM.Control.FixedDepth.Cut.descend_linear

end


-- AnySplitFlags
section



/-! # Integral pullback and summation on both ordinary quotients -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 330000
noncomputable section
namespace BUFM.Control.FixedDepth
open IsLocalRing MonoidAlgebra Adeles
universe u
variable {O Δ Γ X Y A I : Type u} [CommRing O] [CommGroup Δ] [CommGroup Γ]
    [MulAction Δ Y] [MulAction Δ X] {q : Δ →* Γ}
    {R : Representatives A I} {S : Site R O Δ X} {T : Site R O Δ Y}
    [Finite Δ] [Finite Γ] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [IsLocalRing O] [IsNoetherianRing O] [Finite (ResidueField O)]
    [IsAdicComplete (maximalIdeal O) O]
    (L : GoodLabels I O)

omit [Finite Γ] in
theorem Site.cut_values (f : (X → O) →ₗ[O] (Y → O)) (hf : Equivariant Δ f)
    (he : ∀ x, T.H.projector L (f x) = f (S.H.projector L x)) (x : S.M L) :
    T.values L (BUFM.Control.cut ((S.equivariant L).converted S.free S.free)
      ((T.equivariant L).converted T.free T.free) (hf.converted S.free T.free) x) =
        f (S.values L x) := by
  apply (grid T.free).injective
  rw [T.grid_values]
  change (T.equivariant L).converted T.free T.free (hf.converted S.free T.free x.val) = _
  rw [← S.grid_values L x,on_functions,on_functions,he,S.values_fixed]

namespace Cut
variable (U : Cut S q) (V : Cut T q) {Z : Type u} [Fintype Z] (F : Fibres Δ X Y Z)

/-- The two geometric maps at the smaller retained group. The maps are
specified pointwise on quotient cosets, and agree with the maps before
taking coinvariants. The two splittings are over the retained group ring. -/
def AcrossQuotient : Prop :=
  ∃ (P : U.site.M L →ₗ[MonoidAlgebra O Γ] V.site.M L)
    (J : V.site.M L →ₗ[MonoidAlgebra O Γ] U.site.M L)
    (D : V.site.M L →ₗ[MonoidAlgebra O Γ] U.site.M L)
    (K : U.site.M L →ₗ[MonoidAlgebra O Γ] V.site.M L),
      (∀ f y, V.site.values L (P f) (V.orbit.π y) = U.site.values L f (U.orbit.π (F.π y))) ∧
      (∀ g x, U.site.values L (D g) (U.orbit.π x) =
        ∑ z : Z, V.site.values L g (V.orbit.π (F.b x z))) ∧
      (∀ f, P (U.sum L f) = V.sum L (F.P S.free T.free (S.equivariant L) (T.equivariant L) f)) ∧
      (∀ g, D (V.sum L g) = U.sum L (F.S S.free T.free (S.equivariant L) (T.equivariant L) g)) ∧
      Function.LeftInverse J P ∧ Function.RightInverse K D ∧
      Function.Injective P ∧ Function.Surjective D

theorem across_quotient {p : ℕ} [Fact p.Prime] [CharP (ResidueField O) p]
    (hq : Function.Surjective q) (hF : F.FixedFlags p) (z : Z)
    (hp : ∀ x, T.H.projector L (F.pull x) = F.pull (S.H.projector L x))
    (hs : ∀ x, S.H.projector L (F.summation x) = F.summation (T.H.projector L x)) :
    AcrossQuotient L U V F := by
  obtain ⟨w,hw⟩ := Fibres.choose_weights (O:=O) hF
  let a := S.equivariant L
  let b := T.equivariant L
  obtain ⟨P,hP,eP⟩ := descend_linear L U V hq (F.P S.free T.free a b)
  obtain ⟨J,hJ,_⟩ := descend_linear L V U hq (F.L S.free T.free a b z)
  obtain ⟨D,hD,eD⟩ := descend_linear L V U hq (F.S S.free T.free a b)
  obtain ⟨K,hK,_⟩ := descend_linear L U V hq (F.Y₀ S.free T.free a b w)
  have h₁ : Function.LeftInverse J P := by
    intro x
    apply U.injective L
    rw [hJ,hP]
    exact F.split (S.H.idempotent L) hp z _
  have h₂ : Function.RightInverse K D := by
    intro x
    apply U.injective L
    rw [hD,hK]
    exact F.onto (S.H.idempotent L) hs hw _
  refine ⟨P,J,D,K,?_,?_,eP,eD,h₁,h₂,h₁.injective,h₂.surjective⟩
  · intro f y
    have e : T.values L (V.back L (P f)) = F.pull (S.values L (U.back L f)) := by
      rw [hP]
      exact Site.cut_values L _ F.pull_equivariant hp _
    rw [V.values_back,U.values_back] at e
    exact congrFun e y
  intro g x
  have e : S.values L (U.back L (D g)) = F.summation (T.values L (V.back L g)) := by
    rw [hD]
    exact Site.cut_values L _ F.sum_equivariant hs _
  rw [U.values_back,V.values_back] at e
  exact congrFun e x

end Cut
end BUFM.Control.FixedDepth
end
#print axioms BUFM.Control.FixedDepth.Cut.across_quotient

end


-- AnyAuxFlags
section



/-! # The geometric flag trace commutes with all operators supported away from the flag variety -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 390000
noncomputable section
namespace BUFM.Control.FixedDepth.AnyAux
open Adeles Adeles.CompactPoints IsLocalRing
universe u
variable {A I X Y O Γ G Z : Type u} [CommRing O] [Group G] [MulAction G A]
    [CommGroup Γ] [MulAction Γ X] [MulAction Γ Y] {T : CompactPoints A} {e : T.Part G}
    {R : Representatives A I} {P : Level A X} {Q : Level A Y}
    {S : Site R O Γ X} {D : Site R O Γ Y} {p : ℕ}

structure FlagsOver (p : ℕ) (G : Type u) [Group G] [MulAction G A]
    (P : Level A X) (Q : Level A Y) (B : Fibres Γ X Y Z) : Prop where
  projection : P.Compatible Q B.π
  fixed : B.FixedFlags p
  base : Nonempty Z
  translated : ∃ s : Z → G, ∀ a : A, ∃ σ : Equiv.Perm Z,
    ∀ z, B.b (P.π a) (σ z) = Q.π (s z • a)

variable [Fintype Z] {B : Fibres Γ X Y Z}

theorem FlagsOver.trace (h : FlagsOver p G P Q B)
    (V : Translates A) (ho : Off e V)
    {x : Module.End O (X → O)} {y : Module.End O (Y → O)}
    (hx : Formula V P x) (hy : Formula V Q y) (f : Y → O) :
    B.summation (y f) = x (B.summation f) := by
  obtain ⟨s,hs⟩ := h.translated
  have he (k : Y → O) (a : A) : B.summation k (P.π a) = ∑ z, k (Q.π (s z • a)) := by
    obtain ⟨σ,hσ⟩ := hs a
    change (∑ z, k (B.b (P.π a) z)) = _
    exact Fintype.sum_equiv σ.symm _ _ fun z ↦ congrArg k (by rw [← hσ,σ.apply_symm_apply])
  funext a
  obtain ⟨b,rfl⟩ := P.onto a
  simp only [he,hx _ _,hy _ _,ho.comm]
  rw [Finset.sum_comm]

theorem FlagsOver.intertwines (h : FlagsOver p G S.P D.P B)
    (hp : Off e R.positive) (hg : ∀ i j, Off e (R.good i j)) :
    D.H.Intertwines S.H B.summation :=
  ⟨h.trace _ hp S.reads.ordinary D.reads.ordinary,
    fun i j ↦ h.trace _ (hg i j) (S.reads.spherical i j) (D.reads.spherical i j)⟩

end BUFM.Control.FixedDepth.AnyAux
end
#print axioms BUFM.Control.FixedDepth.AnyAux.FlagsOver.trace
#print axioms BUFM.Control.FixedDepth.AnyAux.FlagsOver.intertwines

end


-- AnyAuxAcross
section


/-! # Raw integral splittings and all localized ordinary splittings at once -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 390000
noncomputable section
namespace BUFM.Control.FixedDepth.AnyAux
open Adeles Adeles.CompactPoints IsLocalRing
universe u
variable {A I X Y O Γ G Z : Type u} [CommRing O] [Group G] [MulAction G A]
    [CommGroup Γ] [MulAction Γ X] [MulAction Γ Y] {T : CompactPoints A} {e : T.Part G}
    {R : Representatives A I} {P : Level A X} {Q : Level A Y}
    {S : Site R O Γ X} {D : Site R O Γ Y} {p : ℕ}

variable [Fintype Z] [Finite Γ] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [IsLocalRing O] [IsNoetherianRing O] [Finite (ResidueField O)]
    [IsAdicComplete (maximalIdeal O) O]

/-- `S` is hyperspecial, `D` is Iwahori. Both maps are on the actual
levels, including for any common specialization away from these places. -/
def SplitFlags (p : ℕ) (G Z : Type u) [Group G] [MulAction G A] [Fintype Z]
    (S : Site R O Γ X) (D : Site R O Γ Y) : Prop :=
  ∃ B : Fibres Γ X Y Z, FlagsOver p G S.P D.P B ∧
    (∃ (l : (Y → O) →ₗ[O] (X → O)) (r : (X → O) →ₗ[O] (Y → O)),
      Function.LeftInverse l B.pull ∧ Function.RightInverse r B.summation) ∧
    ∀ (L : GoodLabels I O) {Ξ : Type u} [CommGroup Ξ] [Finite Ξ]
      {q : Γ →* Ξ}, Function.Surjective q →
      ∀ (U : Cut S q) (V : Cut D q), Cut.AcrossQuotient L U V B

theorem FlagsOver.split [Fact p.Prime] [CharP (ResidueField O) p]
    {B : Fibres Γ X Y Z} (h : FlagsOver p G S.P D.P B)
    (hp : Off e R.positive) (hg : ∀ i j, Off e (R.good i j)) : SplitFlags p G Z S D := by
  obtain ⟨z⟩ := h.base
  obtain ⟨w,hw⟩ := Fibres.choose_weights (O:=O) h.fixed
  have hf : S.H.Intertwines D.H B.pull :=
    S.reads.intertwine D.reads h.projection
  have hs := h.intertwines hp hg
  refine ⟨B,h,⟨B.left z,B.right w,B.retract z,B.section_sum hw⟩,?_⟩
  intro L Ξ _ _ q hq U V
  exact Cut.across_quotient L U V B hq h.fixed z
    (fun x ↦ (hf.projector (S.H.selected L) (D.H.selected L) x).symm)
    (fun x ↦ (hs.projector (D.H.selected L) (S.H.selected L) x).symm)

end BUFM.Control.FixedDepth.AnyAux
end
#print axioms BUFM.Control.FixedDepth.AnyAux.FlagsOver.split

end


-- AnyAuxLabels
section



/-! # A representative-by-representative formula for the residual flag fibres -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 390000
noncomputable section
namespace BUFM.Control.FixedDepth.AnyAux
open Adeles Adeles.CompactPoints IsLocalRing
universe u
variable {A I X Y O Γ G Z : Type u} [CommRing O] [Group G] [MulAction G A]
    [CommGroup Γ] [MulAction Γ X] [MulAction Γ Y] {T : CompactPoints A} {e : T.Part G}
    {R : Representatives A I} {P : Level A X} {Q : Level A Y}
    {S : Site R O Γ X} {D : Site R O Γ Y} {p : ℕ}

variable {M : Type u} [MulAction G M] {H : Subgroup G} [MulAction H Z]
    {η : A → M}

theorem flags_of_local [Fact p.Prime] (B : FlagQuotient Γ H M X Y Z)
    (he : ∀ g : G, ∀ a, η (g • a) = g • η a)
    (hp : ∀ a, B.coarse (η a) = P.π a) (hq : ∀ a, B.fine (η a) = Q.π a)
    (hd : B.AtDepth p) :
    FlagsOver p G P Q B.fibres := by
  refine ⟨?_,FlagQuotient.AtDepth.fixed_flags B hd,⟨B.base⟩,?_⟩
  · intro a
    rw [← hq,← hp]
    exact B.compat _
  refine ⟨fun z ↦ ((B.s z)⁻¹).val,fun a ↦ ?_⟩
  obtain ⟨g,hg⟩ := (B.coarse_orbit (η a) (B.lift (P.π a))).mp
    (by rw [B.section_eq,hp])
  refine ⟨MulAction.toPerm g,fun z ↦ ?_⟩
  change B.above (B.lift (P.π a)) (g • z) = _
  rw [← hg,B.conjugate,← hq,he]
  rfl

end BUFM.Control.FixedDepth.AnyAux
end
#print axioms BUFM.Control.FixedDepth.AnyAux.flags_of_local

end


-- AnyAuxBound
section




/-! # A single fixed primary depth controls every smaller hyperspecial stabilizer -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 390000
noncomputable section
namespace BUFM.Control.FixedDepth.AnyAux
open Adeles Adeles.CompactPoints IsLocalRing
universe u
variable {A I X Y O Γ G Z : Type u} [CommRing O] [Group G] [MulAction G A]
    [CommGroup Γ] [MulAction Γ X] [MulAction Γ Y] {T : CompactPoints A} {e : T.Part G}
    {R : Representatives A I} {P : Level A X} {Q : Level A Y}
    {S : Site R O Γ X} {D : Site R O Γ Y} {p : ℕ}
open Common Panel
variable {J ι Γ₀ : Type u} [Fintype ι] [LinearOrder ι] [CommGroup Γ₀]
    [Fact p.Prime] {u₀ : ℕ} {L : J → Panel.Place.{u}} [MulAction (ProductGroup L ι) A]
    {q : T.Part (ProductGroup L ι)} {U₀ U V N : Subgroup T.H}
    {χ₀ : U₀ →* Γ₀} {χ : U →* Γ}
    {C : Grid.{u}} [MulAction C.GroupAt A] {c : T.Part C.GroupAt}

/-- The character at the initial depth need have no relation to the
character retained on the smaller compact open. Only the inclusion of
the two subgroups is needed for this stabilizer bound. -/
theorem arithmetic_below (h : T.DiagonalCoordinates p u₀ ι χ₀) (hi : N ≤ U₀)
    (l : T.At P N) (b : Box q N (hyperspecial L ι) V) (E : Outside q V)
    (hf : Nonempty J → ∀ g ∈ T.Γ, q.proj g = 1 → g = 1)
    (hd : ∀ k, p^u₀ ∣ Nat.card (L k).K - 1) :
    ArithmeticAt p 0 L ι E.M := by
  have hq : Panel.Projection T p 0 u₀ L ι E.q.π := by
    cases h with
    | @diagonal V' J' _ _ O' _ _ _ _ _ _ _ _ _ _ K' _ _ k d D _ hb he =>
      let i := Subgroup.inclusion hi
      exact .compact hb he l.compact E.q.onto q.proj b.restrict (fun _ ↦ rfl) hf
        (b.projection E) D.localMap D.faithful ((D.atP d.place).comp i)
        (fun x ↦ D.restricts (i x)) (fun x ↦ D.upper d.place (i x))
  exact hq.arithmetic (by simpa using hd)

end BUFM.Control.FixedDepth.AnyAux
end
#print axioms BUFM.Control.FixedDepth.AnyAux.arithmetic_below

end


-- AnyAuxGeometric
section


/-! # The flag fibres on the two given adelic orbit sets -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 390000
noncomputable section
namespace BUFM.Control.FixedDepth.AnyAux
open Adeles Adeles.CompactPoints IsLocalRing
universe u
variable {A I X Y O Γ G Z : Type u} [CommRing O] [Group G] [MulAction G A]
    [CommGroup Γ] [MulAction Γ X] [MulAction Γ Y] {T : CompactPoints A} {e : T.Part G}
    {R : Representatives A I} {P : Level A X} {Q : Level A Y}
    {S : Site R O Γ X} {D : Site R O Γ Y} {p : ℕ}
open Common Panel
variable {J ι Γ₀ : Type u} [Fintype ι] [LinearOrder ι] [CommGroup Γ₀]
    [Fact p.Prime] {u₀ : ℕ} {L : J → Panel.Place.{u}} [MulAction (ProductGroup L ι) A]
    {q : T.Part (ProductGroup L ι)} {U₀ U V N : Subgroup T.H}
    {χ₀ : U₀ →* Γ₀} {χ : U →* Γ}
    {C : Grid.{u}} [MulAction C.GroupAt A] {c : T.Part C.GroupAt}

theorem geometric
    (h : T.DiagonalCoordinates p u₀ ι χ₀) (hi : kernelGroup χ ≤ U₀)
    (b : Box q (kernelGroup χ) (hyperspecial L ι) V)
    (hf : Nonempty J → ∀ g ∈ T.Γ, q.proj g = 1 → g = 1)
    (hd : ∀ k, p^u₀ ∣ Nat.card (L k).K - 1)
    (l : T.At P (kernelGroup χ))
    (x : T.At Q (q.refineAt (kernelGroup χ) (iw L ι)))
    (u : Lifts q c χ R Q Q P) :
    ∃ B : Fibres Γ X Y (Panel.Flags L ι), FlagsOver p (ProductGroup L ι) P Q B := by
  obtain ⟨E⟩ := b.outside
  have d := arithmetic_below h hi l b E hf hd
  have f := b.narrow (iw_le _ _)
  have hv := u.together E x x l f f b rfl
  let B := Panel.quotient (f.cut_by E x) (b.cut_by E l) hv
  exact ⟨B.fibres,flags_of_local B E.equiv (b.cut_π E l) (f.cut_π E x) (d.atDepth B)⟩

end BUFM.Control.FixedDepth.AnyAux
end
#print axioms BUFM.Control.FixedDepth.AnyAux.geometric

end


-- AnyRawGeometric
section


/-! # Splittings of the flag trace on the two raw adelic permutation modules -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 390000
noncomputable section
namespace BUFM.Control.FixedDepth.AnyAux
open Adeles Adeles.CompactPoints IsLocalRing
universe u
variable {A I X Y O Γ G Z : Type u} [CommRing O] [Group G] [MulAction G A]
    [CommGroup Γ] [MulAction Γ X] [MulAction Γ Y] {T : CompactPoints A} {e : T.Part G}
    {R : Representatives A I} {P : Level A X} {Q : Level A Y}
    {S : Site R O Γ X} {D : Site R O Γ Y} {p : ℕ}
open Common Panel
variable {J ι Γ₀ : Type u} [Fintype ι] [LinearOrder ι] [CommGroup Γ₀]
    [Fact p.Prime] {u₀ : ℕ} {L : J → Panel.Place.{u}} [MulAction (ProductGroup L ι) A]
    {q : T.Part (ProductGroup L ι)} {U₀ U V N : Subgroup T.H}
    {χ₀ : U₀ →* Γ₀} {χ : U →* Γ}
    {C : Grid.{u}} [MulAction C.GroupAt A] {c : T.Part C.GroupAt}

local instance pointAction (M : Type u) : MulAction PUnit.{u+1} M where
  smul _ m := m
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- On all integral functions, before applying any Hecke idempotent.
The sum counts every flag, including multiplicities at an orbit. -/
def RawFlags (p : ℕ) (G Z : Type u) [Group G] [MulAction G A] [Fintype Z]
    (P : Level A X) (Q : Level A Y) : Prop :=
  ∃ B : Fibres PUnit.{u+1} X Y Z, FlagsOver p G P Q B ∧
    ∀ (O : Type u) [CommRing O] [IsLocalRing O] [CharP (ResidueField O) p],
      ∃ (l : (Y → O) →ₗ[O] (X → O)) (r : (X → O) →ₗ[O] (Y → O)),
        Function.LeftInverse l B.pull ∧ Function.RightInverse r B.summation ∧
        Function.Injective (B.pull (O:=O)) ∧ Function.Surjective (B.summation (O:=O))

theorem raw_geometric [Fintype J]
    (h : T.DiagonalCoordinates p u₀ ι χ₀) (hi : N ≤ U₀)
    (b : Box q N (hyperspecial L ι) V)
    (hf : Nonempty J → ∀ g ∈ T.Γ, q.proj g = 1 → g = 1)
    (hd : ∀ k, p^u₀ ∣ Nat.card (L k).K - 1)
    (l : T.At P N)
    (x : T.At Q (q.refineAt N (iw L ι))) :
    RawFlags p (ProductGroup L ι) (Panel.Flags L ι) P Q := by
  obtain ⟨E⟩ := b.outside
  have d := arithmetic_below h hi l b E hf hd
  have f := b.narrow (iw_le _ _)
  have hv : Panel.compatible L ι (f.cut E x) (b.cut E l) (f.cut E x) PUnit.{u+1} :=
    fun _ ↦ ⟨id,fun _ ↦ rfl,fun _ ↦ rfl,fun _ ↦ rfl,fun _ _ ↦ rfl⟩
  let B := Panel.quotient (f.cut_by E x) (b.cut_by E l) hv
  have hb := flags_of_local (P:=P) (Q:=Q) B E.equiv (b.cut_π E l) (f.cut_π E x) (d.atDepth B)
  refine ⟨B.fibres,hb,?_⟩
  intro O _ _ _
  obtain ⟨z⟩ := hb.base
  obtain ⟨w,hw⟩ := Fibres.choose_weights (O:=O) hb.fixed
  have h₁ : Function.LeftInverse (B.fibres.left (O:=O) z) B.fibres.pull := B.fibres.retract z
  have h₂ : Function.RightInverse (B.fibres.right w) B.fibres.summation := B.fibres.section_sum hw
  exact ⟨B.fibres.left z,B.fibres.right w,h₁,h₂,h₁.injective,h₂.surjective⟩

end BUFM.Control.FixedDepth.AnyAux
end
#print axioms BUFM.Control.FixedDepth.AnyAux.raw_geometric

end


-- AnySplitAuxiliary
section




/-! # Comparison on the actual Iwahori and hyperspecial sites -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 9300000
set_option synthInstance.maxHeartbeats 370000
noncomputable section
namespace BUFM.Control.Cover
open Diagonal Patch Patch.Coefficients IsLocalRing Iwahori Adeles FixedDepth
universe u
variable {p j a : ℕ} [Fact p.Prime] {O ι ιw J Ω A I X Y L Z W Γ : Type u}
    [CommGroup Ω] [CommRing O] [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    [Fintype ιw] [Fintype Ω] [Group W]
    [IsLocalRing O] [CharP (ResidueField O) p]
    [IsNoetherianRing O] [Finite (ResidueField O)] [IsAdicComplete (maximalIdeal O) O]
    [Fintype L] [DecidableEq L] [Fintype X] [DecidableEq X] [Fintype Z]
    [MulAction (Factors ιw Ω p a) X] [MulAction (Factors ιw Ω p a) Y]
    [MulAction (Factors ιw Ω p a) L] [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
    {R : Representatives A I} {QY : Level A Y}
    {Q : Cover (Factors ιw Ω p a) (GroupOf (J × ι) (p^(2*j))) X Y}
    {l : Length W} {C : Coweights p j l (J × ι) O}
    {t₀ : W → Module.End O (Y → O)} {r₁ : WeylGroup J ι →* W}
    {H : RawHecke I O (Y → O)}
    {S : Site R O (Factors ιw Ω p a) L} {T : Site R O (Factors ιw Ω p a) X}
    [CommGroup Γ] [Finite Γ] {q : Factors ιw Ω p a →* Γ}

/-- The ordinary projectors on the two chosen sites commute with the
geometric maps. This works for every common quotient away from Q. -/
theorem AuxiliaryQuotient.at_cuts
    (B : AuxiliaryQuotient R QY C t₀ r₁ Q L Z) (top : Formulas R QY H)
    (hx : T.P.Compatible QY Q.π) (hl : S.P.Compatible T.P B.level.forget)
    (labels : GoodLabels I O) (U : Cut S q) (V : Cut T q) (hq : Function.Surjective q) :
    Cut.AcrossQuotient labels U V B.level.fibres := by
  let B₀ := B.hyperspecial top
  have hp : S.H.Intertwines T.H B₀.fibres.pull := S.reads.intertwine T.reads hl
  have ht : T.H.Intertwines H Q.fibres.pull := T.reads.intertwine top hx
  have hinj : Function.Injective (B₀.fibres.pull (O:=O)) :=
    Function.LeftInverse.injective (B₀.fibres.retract B₀.level.base)
  have hs : T.H.Intertwines S.H B₀.fibres.summation :=
    hp.sum_of_norm hinj (fun f ↦ (B₀.pos.bruhat f).symm) (B₀.intertwine_cell ht)
  exact Cut.across_quotient labels U V B₀.fibres hq
    (FlagQuotient.AtDepth.fixed_flags B₀.level B₀.depth) B₀.level.base
    (fun x ↦ (hp.projector (S.H.selected labels) (T.H.selected labels) x).symm)
    (fun x ↦ (hs.projector (T.H.selected labels) (S.H.selected labels) x).symm)

end BUFM.Control.Cover
end
#print axioms BUFM.Control.Cover.AuxiliaryQuotient.at_cuts

end


-- UniformMarked
section




/-! # A single subsequence for all finite quotient tests

The cutoff in the selected sequence depends only on the order of the
finite target. Factorization includes local constancy and uniqueness.
-/
noncomputable section
namespace BUFM.Marked
open Filter Topology
set_option autoImplicit false
universe u v
variable {U : Type u} [Group U] [TopologicalSpace U]
    {H : Type*} [Group H] [TopologicalSpace H]
    {V : Type v} [Group V] {p : U →* H} {a : U →* V}

def Descends (p : U →* H) (a : U →* V) : Prop :=
  ∃! b : H →* V, IsLocallyConstant b ∧ b.comp p = a

theorem descends_iff (hp : IsQuotientMap p) (ha : IsLocallyConstant a) :
    Descends p a ↔ p.ker ≤ a.ker := by
  constructor
  · rintro ⟨b,⟨_,rfl⟩,_⟩ x hx
    exact (congrArg b (show p x = 1 from hx)).trans (map_one b)
  intro h
  let b := MonoidHom.liftOfSurjective p hp.surjective ⟨a,h⟩
  have he : b.comp p = a := congrArg Subtype.val
    ((MonoidHom.liftOfSurjective p hp.surjective).symm_apply_apply ⟨a,h⟩)
  have hl : IsLocallyConstant (b.comp p) := he.symm ▸ ha
  refine ⟨b,⟨fun s ↦ hp.isOpen_preimage.mp (hl s),he⟩,?_⟩
  rintro c ⟨_,hc⟩
  apply MonoidHom.ext
  intro y
  obtain ⟨x,rfl⟩ := hp.surjective y
  exact DFunLike.congr_fun (hc.trans he.symm) x

variable [IsTopologicalGroup U] {K : ℕ → Subgroup U} {σ : ℕ → ℕ}
    [∀ n, (K n).Normal]
local notation "pr" => QuotientGroup.mk' (limit K)

theorem descends_limit_iff (ha : IsLocallyConstant a) :
    Descends pr a ↔ limit K ≤ a.ker := by
  have hp : IsQuotientMap pr := QuotientGroup.isQuotientMap_mk _
  rw [descends_iff hp ha,QuotientGroup.ker_mk']

theorem Diagonal.uniform (h : Diagonal K σ) [Finite V]
    (ha : IsLocallyConstant a) {n : ℕ} (hn : Nat.card V ≤ n)
    (hp : IsQuotientMap p) (hk : p.ker = K (σ n)) :
    Descends p a ↔ Descends pr a := by
  rw [descends_iff hp ha,hk,descends_limit_iff ha,← Subgroup.map_eq_bot_iff,
    ← Subgroup.map_eq_bot_iff,same_image a ha hn (h.same n)]

theorem Diagonal.all_tests (h : Diagonal K σ) [Finite V]
    (ha : IsLocallyConstant a) {G : ℕ → Type u} [∀ n, Group (G n)]
    [∀ n, TopologicalSpace (G n)] (q : ∀ n, U →* G n)
    (hq : ∀ n, IsQuotientMap (q n)) (hk : ∀ n, (q n).ker = K n) :
    (Descends pr a ↔ ∀ᶠ n in atTop, Descends (q (σ n)) a) ∧
    (Descends pr a ↔ ∃ᶠ n in atTop, Descends (q (σ n)) a) := by
  have he : ∀ᶠ n in atTop, Descends (q (σ n)) a ↔ Descends pr a :=
    (eventually_ge_atTop (Nat.card V)).mono fun n hn ↦
      h.uniform ha hn (hq _) (hk _)
  have hi : Descends pr a → ∀ᶠ n in atTop, Descends (q (σ n)) a :=
    fun hd ↦ he.mono fun _ h' ↦ h'.mpr hd
  have hj : (∃ᶠ n in atTop, Descends (q (σ n)) a) → Descends pr a := by
    intro hf
    obtain ⟨n,h₁,h₂⟩ := (hf.and_eventually he).exists
    exact h₂.mp h₁
  exact ⟨⟨hi,fun h' ↦ hj h'.frequently⟩,⟨fun h' ↦ (hi h').frequently,hj⟩⟩

variable [CompactSpace U] [TotallyDisconnectedSpace U]

theorem limit_profinite : TotallyDisconnectedSpace (U ⧸ limit K) :=
  Relative.disconnected _ (closed K)

omit [CompactSpace U] [TotallyDisconnectedSpace U] in
theorem limit_generated {I : Type u} {w : I → U} (hw : Generates w) :
    Generates (pr ∘ w) := by
  have hp : IsQuotientMap pr := QuotientGroup.isQuotientMap_mk _
  intro y
  obtain ⟨x,rfl⟩ := hp.surjective y
  apply closure_mono _ (image_closure_subset_closure_image hp.continuous
    (Set.mem_image_of_mem pr (hw x)))
  rintro _ ⟨u,hu,rfl⟩
  exact (show Subgroup.closure (Set.range w) ≤
      (Subgroup.closure (Set.range (pr ∘ w))).comap pr from
    (Subgroup.closure_le _).mpr (by
      rintro _ ⟨i,rfl⟩
      exact Subgroup.subset_closure (Set.mem_range_self i))) hu

end BUFM.Marked

end
end


-- AfterInertia
section




/-! # The canonical topological quotient after killing the marked inertia -/
noncomputable section
namespace BUFM.Marked
open Topology
set_option autoImplicit false
universe u
variable {U H : Type u} [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
    [Group H] [TopologicalSpace H] [T2Space H] {v : U →* H} {N : Subgroup U} [N.Normal]
    {J : Type u} {τ : J → U}

abbrev killed (τ : J → U) : Subgroup U := addInertia ⊥ τ

theorem killed_eq (τ : J → U) :
    killed τ = (Subgroup.normalClosure (Set.range τ)).topologicalClosure := by
  unfold killed addInertia
  rw [bot_sup_eq]

omit [IsTopologicalGroup U] in
theorem identify {W : Subgroup U} [W.Normal] [CompactSpace U] (hc : Continuous v)
    (ho : Function.Surjective v) (hw : v.ker = W) :
    ∃! e : (U ⧸ W) ≃* H,
      Continuous e ∧ Continuous e.symm ∧ ∀ x, e (QuotientGroup.mk' W x) = v x := by
  subst W
  let e := QuotientGroup.quotientKerEquivOfSurjective v ho
  have h : Continuous e := (QuotientGroup.isQuotientMap_mk v.ker).continuous_iff.mpr hc
  have he : Continuous e.toEquiv := h
  refine ⟨e,⟨h,he.continuous_symm_of_equiv_compact_to_t2,fun _ ↦ rfl⟩,?_⟩
  rintro e' ⟨_,_,hv⟩
  apply MulEquiv.ext
  intro x
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective v.ker x
  exact hv u

local notation "q" => QuotientGroup.mk' N

theorem unmarked_map (hc : Continuous v) (ho : Function.Surjective v)
    (hv : v.ker = addInertia N τ) :
    ∃ f : U ⧸ N →* H, Continuous f ∧ Function.Surjective f ∧
      (∀ x, f (q x) = v x) ∧ f.ker = killed (q ∘ τ) := by
  have hcl : IsClosed (v.ker : Set U) := isClosed_singleton.preimage hc
  obtain ⟨hn,hτ⟩ := (add_le (τ := τ) (A := N) hcl).mp hv.ge
  let f := QuotientGroup.lift N v hn
  have hq : IsQuotientMap q := QuotientGroup.isQuotientMap_mk _
  have hf : Continuous f := hq.continuous_iff.mpr hc
  have hs : Function.Surjective f := fun y ↦ by
    obtain ⟨x,rfl⟩ := ho y
    exact ⟨q x,rfl⟩
  refine ⟨f,hf,hs,fun _ ↦ rfl,le_antisymm ?_ ?_⟩
  · let W := killed (q ∘ τ)
    have hw : IsClosed (W : Set (U ⧸ N)) := Subgroup.isClosed_topologicalClosure _
    have hW : addInertia N τ ≤ W.comap q := by
      have hclosed : IsClosed (W.comap q : Set U) := hw.preimage hq.continuous
      apply (add_le hclosed).mpr
      constructor
      · intro x hx
        change q x ∈ W
        rw [show q x = 1 from (QuotientGroup.eq_one_iff x).mpr hx]
        exact W.one_mem
      · intro j
        exact ((add_le (A := ⊥) (τ := q ∘ τ) hw).mp le_rfl).2 j
    intro y hy
    obtain ⟨x,rfl⟩ := hq.surjective y
    exact hW (hv ▸ (show x ∈ v.ker from hy))
  · exact (add_le (show IsClosed (f.ker : Set (U ⧸ N)) from isClosed_singleton.preimage hf)).mpr
      ⟨bot_le,fun j ↦ hτ j⟩

theorem original_after_inertia [CompactSpace U] (hc : Continuous v) (ho : Function.Surjective v)
    (hv : v.ker = addInertia N τ) :
    ∃! e : ((U ⧸ N) ⧸ killed (q ∘ τ)) ≃* H, Continuous e ∧ Continuous e.symm ∧
        ∀ x, e (QuotientGroup.mk' _ (q x)) = v x := by
  obtain ⟨f,hf,hs,he,hk⟩ := unmarked_map hc ho hv
  obtain ⟨e,⟨hc',hs',hm⟩,hu⟩ := identify hf hs hk
  refine ⟨e,⟨hc',hs',fun x ↦ (hm _).trans (he x)⟩,?_⟩
  rintro g ⟨hg,hg',ht⟩
  apply hu
  refine ⟨hg,hg',fun y ↦ ?_⟩
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective N y
  exact (ht x).trans (he x).symm

end BUFM.Marked


end
end


-- FixedPlaceLimit
section


/-! # Continuous decomposition group maps from fixed words -/
noncomputable section
namespace BUFM.Marked
open Filter Topology
set_option autoImplicit false
universe u
variable {U : Type u} [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
    {K : ℕ → Subgroup U} [∀ n, (K n).Normal]
    {G : ℕ → Type u} [∀ n, Group (G n)] [∀ n, TopologicalSpace (G n)]
    {q : ∀ n, U →* G n}
local notation "pr" => QuotientGroup.mk' (limit K)

theorem equal_at_limit (hk : ∀ n, (q n).ker = K n)
    {x y : U} (he : ∀ n, q n x = q n y) : pr x = pr y := by
  have hl : x * y⁻¹ ∈ limit K := by
    apply local_relation
    apply Eventually.of_forall
    intro n
    rw [← hk,MonoidHom.mem_ker,map_mul,map_inv,he,mul_inv_cancel]
  rwa [← QuotientGroup.ker_mk' (limit K),MonoidHom.mem_ker,map_mul,map_inv,mul_inv_eq_one] at hl

variable [CompactSpace U] [TotallyDisconnectedSpace U]
    {L : Type u} [Group L] [TopologicalSpace L] {s : L → U}

theorem fixed_place (hq : ∀ n, IsQuotientMap (q n)) (hk : ∀ n, (q n).ker = K n)
    (hs : ∀ n, ∃ f : L →* G n, Continuous f ∧ ∀ x, q n (s x) = f x) :
    ∃! f : L →* U ⧸ limit K, Continuous f ∧ ∀ x, f x = pr (s x) := by
  choose a ha he using hs
  let f : L →* U ⧸ limit K :=
    { toFun := fun x ↦ pr (s x)
      map_one' := by
        rw [← map_one pr]
        apply equal_at_limit hk
        intro n
        rw [he,map_one,map_one]
      map_mul' := by
        intro x y
        rw [← map_mul]
        apply equal_at_limit hk
        intro n
        rw [he,map_mul,map_mul,he,he] }
  refine ⟨f,⟨?_,fun _ ↦ rfl⟩,?_⟩
  · haveI := limit_profinite (K := K)
    apply continuous_iff_continuousAt.mpr
    intro x
    apply tendsto_nhds.mpr
    intro V hV hx
    obtain ⟨N,hN⟩ := separates hV hx
    haveI := Subgroup.quotient_finite_of_isOpen N.toSubgroup N.toOpenSubgroup.isOpen'
    let b := QuotientGroup.mk' N.toSubgroup
    have hb : IsLocallyConstant b := lc_quot N.toOpenSubgroup.isOpen'
    have hp : IsQuotientMap pr := QuotientGroup.isQuotientMap_mk _
    have hbp : IsLocallyConstant (b.comp pr) := hb.comp_continuous hp.continuous
    have hker : limit K ≤ (b.comp pr).ker := by
      intro z hz
      change b (pr z) = 1
      rw [show pr z = 1 from (QuotientGroup.eq_one_iff z).mpr hz,map_one]
    obtain ⟨n,hn⟩ := ((through K _ hbp).mp hker).exists
    obtain ⟨c,⟨hc,hc'⟩,_⟩ := (descends_iff (hq n) hbp).mpr ((hk n).le.trans hn)
    have eq (y : L) : c (a n y) = b (f y) := by
      rw [← he n y]
      exact DFunLike.congr_fun hc' (s y)
    exact ((hc.comp_continuous (ha n)).eventually_eq x).mono fun y hy ↦
      hN (f y) ((eq y).symm.trans (hy.trans (eq x)))
  · rintro f' ⟨_,h⟩
    exact MonoidHom.ext h

end BUFM.Marked

end
end


-- TraceOnLimit
section





/-! # The trace test on the actual quotient

The test quotient is fixed before the auxiliary words and before the
coefficients. We obtain the required normal generation on the kernel,
including the case of additional markings.
-/
noncomputable section
namespace BUFM.Marked
open Dual Matrix Polynomial IsLocalRing Polar
set_option autoImplicit false
universe u
variable {G Δ Γ J : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [Group Δ] [Group Γ] {b : G →* Γ} {q : G →* Δ}
    {τ : J → q.ker}

theorem conjugate_kernel [CompactSpace q.ker]
    (hk : b.ker ≤ killed (fun j ↦ (τ j).val)) :
    (restrictH q b).ker ≤ (Subgroup.closure (Set.range fun z : G × J ↦
      conjH q z.1 (τ z.2))).topologicalClosure := by
  let s := fun z : G × J ↦ conjH q z.1 (τ z.2)
  let T := (Subgroup.closure (Set.range s)).topologicalClosure
  let B := T.map q.ker.subtype
  have hb : IsClosed (B : Set G) :=
    ((Subgroup.isClosed_topologicalClosure _).isCompact.image
      (show Continuous q.ker.subtype from continuous_subtype_val)).isClosed
  have hs (z) : s z ∈ T :=
    Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (Set.mem_range_self _))
  have hB : killed (fun j ↦ (τ j).val) ≤ B := by
    rw [killed_eq]
    apply Subgroup.topologicalClosure_minimal _ _ hb
    apply (Subgroup.closure_le B).mpr
    intro g hg
    obtain ⟨_,⟨i,rfl⟩,h⟩ := Group.mem_conjugatesOfSet_iff.mp hg
    obtain ⟨x,hx⟩ := isConj_iff.mp h
    exact ⟨s (x,i),hs _,hx⟩
  intro x hx
  obtain ⟨y,hy,he⟩ := hB (hk (show x.val ∈ b.ker from hx))
  exact (Subtype.ext he : y = x) ▸ hy

variable {ι Z : Type u} [Group Z] [Fintype ι] [DecidableEq ι]
    {P : ι → ι → Prop} {d : Symmetry P Z} {p : ℕ} [Fact p.Prime]
    {F : FixedBase d p} {β : G →* F.Γ}
local notation "δ" => F.q.comp β
local notation "H" => MonoidHom.ker (F.q.comp β)

omit [Fintype ι] [DecidableEq ι] in
theorem marked_test [CompactSpace H] (hc : Continuous β) (ho : Function.Surjective β)
    (φ τ : J → H) (hk : β.ker ≤ killed (fun j ↦ (τ j).val))
    (hm : F.Hits (fun j ↦ β (φ j).val)) :
    Dual.Marked p (2 * Nat.card ι ^ 2) δ β F.q F.retract φ τ where
  control := F.control
  split := ⟨ho,fun _ ↦ rfl,F.lift,F.neutral,F.inside⟩
  unramified := hc
  sectionMap := F.cont
  kernel := conjugate_kernel hk
  covers := fun x ↦ hm ⟨β x.val,x.property⟩

omit [Fintype ι] [DecidableEq ι] in
theorem augmented [CompactSpace H] (hc : Continuous β) (ho : Function.Surjective β)
    (φ τ : J → H) (hk : β.ker ≤ killed (fun j ↦ (τ j).val))
    (hm : F.Hits (fun j ↦ β (φ j).val)) {J' : Type u} (φ' τ' : J' → H) :
    Dual.Marked p (2 * Nat.card ι ^ 2) δ β F.q F.retract
      (Sum.elim φ φ') (Sum.elim τ τ') := by
  apply marked_test hc ho
  · apply hk.trans
    rw [killed_eq,killed_eq]
    apply Subgroup.topologicalClosure_minimal _ _ (Subgroup.isClosed_topologicalClosure _)
    refine le_trans ?_ (Subgroup.le_topologicalClosure _)
    apply Subgroup.normalClosure_mono
    rintro _ ⟨j,rfl⟩
    exact ⟨.inl j,rfl⟩
  · intro x
    obtain ⟨i,hi⟩ := hm x
    exact ⟨.inl i,hi⟩

end BUFM.Marked



end
end


-- BothTraceTests
section


/-! # One finite test for the two trace identities and extra markings -/
noncomputable section
namespace BUFM.Marked
open Dual Matrix Polynomial IsLocalRing Polar
set_option autoImplicit false
universe u
variable {G J : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] {ι Z : Type u} [Group Z] [Fintype ι] [DecidableEq ι]
    {P : ι → ι → Prop} {d : Symmetry P Z} {p : ℕ} [Fact p.Prime]
    {F : FixedBase d p} {β : G →* F.Γ}

def PatternTests (F : FixedBase d p) (β : G →* F.Γ)
    (φ τ : J → (F.q.comp β).ker) : Prop :=
  ∀ (R : Type u) [CommRing R] [IsLocalRing R] [Finite R] [CharP (ResidueField R) p]
    (Q : ι → ι → Prop) (r : (F.q.comp β).ker →* Mat ι R) (A : G →* Module.End R (Mat ι R))
    (y : G → Form ι R) (π : R) (f : J → R[X]),
    maximalIdeal R = Ideal.span {π} →
    Dual.KernelAction Q (F.q.comp β) r A → Dual.Cocycle Q A y →
    (∀ x, IsOpen {u | r u = r x}) → (∀ x, IsOpen {g | y g = y x}) →
    (∀ g, Dual.Plus Q (F.q.comp β) r A g ∨ Dual.Minus Q (F.q.comp β) r A g) →
    (∀ g, β g ∈ F.O → Dual.Plus Q (F.q.comp β) r A g) →
    (∀ j k, (f j).coeff k ∈ maximalIdeal R) →
    (∀ j, r (τ j) = 1 + aeval (r (φ j)) (f j)) →
    (∀ j, Dual.Orthogonal Q r (Dual.restrict (F.q.comp β) y) (φ j) (τ j) (f j)) →
    ∀ x : (F.q.comp β).ker, y x.val (r x) = 0

def ProjectorTests (F : FixedBase d p) (β : G →* F.Γ)
    (φ τ : J → (F.q.comp β).ker) : Prop :=
  ∀ (R : Type u) [CommRing R] [IsLocalRing R] [Finite R] [CharP (ResidueField R) p]
    (Q : SubDual.Projector ι R) (r : (F.q.comp β).ker →* Mat ι R) (A : G →* Module.End R (Mat ι R))
    (y : G → Form ι R) (π : R) (f : J → R[X]),
    maximalIdeal R = Ideal.span {π} →
    SubDual.KernelAction Q (F.q.comp β) r A → SubDual.Cocycle Q A y →
    (∀ x, IsOpen {u | r u = r x}) → (∀ x, IsOpen {g | y g = y x}) →
    (∀ g, SubDual.Plus Q (F.q.comp β) r A g ∨ SubDual.Minus Q (F.q.comp β) r A g) →
    (∀ g, β g ∈ F.O → SubDual.Plus Q (F.q.comp β) r A g) →
    (∀ j k, (f j).coeff k ∈ maximalIdeal R) →
    (∀ j, r (τ j) = 1 + aeval (r (φ j)) (f j)) →
    (∀ j, SubDual.Orthogonal Q r (SubDual.restrict (F.q.comp β) y) (φ j) (τ j) (f j)) →
    ∀ x : (F.q.comp β).ker, y x.val (r x) = 0

variable {φ τ : J → (F.q.comp β).ker}

set_option maxHeartbeats 500000
set_option Elab.async false

theorem both_tests [CompactSpace (F.q.comp β).ker]
    (m : Dual.Marked p (2 * Nat.card ι ^ 2) (F.q.comp β) β F.q F.retract φ τ)
    (hc : ∀ j, Commute (φ j) (τ j)) :
    PatternTests F β φ τ ∧ ProjectorTests F β φ τ := by
  constructor
  · intro R _ _ _ _ Q r A y π f hp ha hy hr hyo hg ho coeff poly horth
    exact Dual.finite_test (P := Q) (r := r) (y := y) (A := A) hp m ha hy hr hyo hg ho
      (f := f) (fun j ↦ ⟨coeff j,poly j,(hc j).symm.map r,horth j⟩)
  · intro R _ _ _ _ Q r A y π f hp ha hy hr hyo hg ho coeff poly horth
    exact SubDual.finite_test (P := Q) (r := r) (y := y) (A := A) hp m ha hy hr hyo hg ho
      (f := f) (fun j ↦ ⟨coeff j,poly j,(hc j).symm.map r,horth j⟩)

structure AllTests (F : FixedBase d p) (β : G →* F.Γ)
    (φ τ : J → (F.q.comp β).ker) : Prop where
  ordinary : PatternTests F β φ τ
  subspace : ProjectorTests F β φ τ
  extra : ∀ (J' : Type u) (φ' τ' : J' → (F.q.comp β).ker),
    (∀ j, Commute (φ' j) (τ' j)) →
    PatternTests F β (Sum.elim φ φ') (Sum.elim τ τ') ∧
    ProjectorTests F β (Sum.elim φ φ') (Sum.elim τ τ')

theorem all_tests [CompactSpace G] (hc : Continuous β) (ho : Function.Surjective β)
    (hk : β.ker ≤ killed (fun j ↦ (τ j).val))
    (hm : F.Hits (fun j ↦ β (φ j).val))
    (he : ∀ j, Commute (φ j) (τ j)) : AllTests F β φ τ := by
  have h : IsClosed ((F.q.comp β).ker : Set G) := isClosed_singleton.preimage (F.continuous.comp hc)
  haveI : CompactSpace (F.q.comp β).ker := isCompact_iff_compactSpace.mp h.isCompact
  obtain ⟨h₀,h₁⟩ := both_tests (marked_test hc ho φ τ hk hm) he
  refine ⟨h₀,h₁,fun J' φ' τ' he' ↦ ?_⟩
  apply both_tests (augmented hc ho φ τ hk hm φ' τ')
  rintro (i|i)
  · exact he i
  · exact he' i

end BUFM.Marked

#print axioms BUFM.Marked.both_tests
#print axioms BUFM.Marked.all_tests



end
end


-- MarkedPlaces
section





/-! # The local groups, conjugation and the auxiliary words in the arithmetic limit -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Primes
open Filter Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
open Pattern IsLocalRing Matrix Topology
universe u
variable {K : Type u} [Field K] {p : ℕ} [Fact p.Prime] {ι Z T : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)} {A : Set ℕ}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [DecidableEq ι]
    {L : Catalogue S T} {ρ : GK K →* Point d ν}
    [NumberField K] [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ]
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {ω : Z →* Λˣ}
open Catalogue Presentation
namespace Marking
variable (N : Marking L p ρ C hS A) {t : GK K →* Point e ω}
    {v : N.M.G →* Point e ω}
set_option maxHeartbeats 1700000


abbrev limitGroup := N.words.B.U ⧸ limit N.run.seq.kernels

abbrev toLimit : N.words.B.U →* N.limitGroup :=
  QuotientGroup.mk' (limit N.run.seq.kernels)

abbrev levelMap (n : ℕ) := (N.run.seq.free n).a

theorem local_at_level (n : ℕ) (i : T) :
    ∃ b : L.oldGroup i →* (N.run.seq.U n).M.D,
      Continuous b ∧ ∀ x, N.levelMap n (N.words.m.localWord i x) = b x := by
  let D := N.run.seq.U n
  refine ⟨D.M.r.comp (N.G.O.fixed D.D.π i),?_,(N.run.seq.free n).reads.at_old i⟩
  exact D.M.onto.continuous.comp (D.D.restricted.quotient.continuous.comp (N.G.O.cont i))

theorem local_at_limit (i : T) :
    ∃! b : L.oldGroup i →* N.limitGroup,
      Continuous b ∧ ∀ x, b x = N.toLimit (N.words.m.localWord i x) :=
  Marked.fixed_place (q := N.levelMap) (fun n ↦ (N.run.seq.free n).onto)
    (fun _ ↦ rfl) (fun n ↦ N.local_at_level n i)

theorem conjugation_at_limit :
    N.toLimit N.words.real * N.toLimit N.words.real = 1 := by
  let Y := fun n ↦ (N.run.seq.U n).level (N.run.seq.free n) N.data.points
  refine (map_mul N.toLimit _ _).symm.trans ((QuotientGroup.eq_one_iff _).mpr ?_)
  apply Marked.local_relation
  apply Eventually.of_forall
  intro n
  let M := Y n
  have sq := (M.real M.arch).square
  let a := M.q₁.comp (M.Ω.i (infinity M.arch))
  have hh : a (M.real M.arch).c * a (M.real M.arch).c = 1 :=
    (map_mul a _ _).symm.trans ((congrArg a sq).trans (map_one a))
  exact (map_mul M.p₀ N.words.real N.words.real).trans
    ((congrArg₂ (· * ·) M.word M.word).trans hh)

theorem commute_at_limit (j : N.J) :
    Commute (N.toLimit (N.words.m.frob j)) (N.toLimit (N.words.m.inertia j)) := by
  let Y := fun n ↦ (N.run.seq.U n).level (N.run.seq.free n) N.data.points
  have h := commute_level (H₀ := N.M.a.ker) (N.M.finite.isClosed_fiber 1) Y
    (fun n ↦ (N.run.seq.free n).fixed) (fun n ↦ (N.run.seq.U n).M.kernel.ge) j
  rw [← QuotientGroup.ker_mk' (limit N.run.seq.kernels),MonoidHom.mem_ker,map_mul,
    map_inv,mul_inv_eq_one,map_mul,map_mul] at h
  exact h

end Marking
end BUFM.Primes


end
end


-- MarkedArithmetic
section



/-! # One arithmetic marking, its unramified quotient and the fixed trace test -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Primes
open Filter Polar Induction CompactSupport Relative Marked PrimeBase PadicInt
open Pattern IsLocalRing Matrix Topology
universe u
variable {K : Type u} [Field K] {p : ℕ} [Fact p.Prime] {ι Z T : Type u} [Group Z]
    {P : ι → ι → Prop} {d : Symmetry P Z} {S : Set (Place K)} {A : Set ℕ}
    {R : Type u} [Field R] {ν : Z →* Rˣ} [Fintype ι] [DecidableEq ι]
    {L : Catalogue S T} {ρ : GK K →* Point d ν}
    [NumberField K] [Fintype T] {C : ClassicalPrimes K p} {hS : S.Finite}
    {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ]
    {Q : ι → ι → Prop} {e : Symmetry Q Z} {ω : Z →* Λˣ}
open Catalogue Presentation
namespace Marking
variable (N : Marking L p ρ C hS A) {t : GK K →* Point e ω}
    {v : N.M.G →* Point e ω}
set_option Elab.async false
set_option maxHeartbeats 2300000




structure StableAt (N : Marking L p ρ C hS A) (σ : ℕ → ℕ) : Prop where
  diagonal : Diagonal N.run.seq.kernels σ
  finite : Finite N.letters
  free : FreeOn N.words.B.w
  generated : Generates (N.toLimit ∘ N.words.B.w)
  profinite : TotallyDisconnectedSpace N.limitGroup
  levels : ∀ n, IsQuotientMap (N.levelMap n)
  quotient : IsQuotientMap N.toLimit
  all : ∀ (V : Type u) [Group V] [Finite V] (a : N.words.B.U →* V), IsLocallyConstant a →
    (∀ n, Nat.card V ≤ n → (Descends (N.levelMap (σ n)) a ↔ Descends N.toLimit a)) ∧
    (Descends N.toLimit a ↔ ∀ᶠ n in atTop, Descends (N.levelMap (σ n)) a) ∧
    (Descends N.toLimit a ↔ ∃ᶠ n in atTop, Descends (N.levelMap (σ n)) a)

theorem stableAt {σ : ℕ → ℕ} (h : Diagonal N.run.seq.kernels σ) : N.StableAt σ := by
  have hq (n : ℕ) : IsQuotientMap (N.levelMap n) := (N.run.seq.free n).onto
  refine ⟨h,inferInstance,N.words.B.free,limit_generated N.words.B.free.dense,
    limit_profinite,hq,QuotientGroup.isQuotientMap_mk _,?_⟩
  intro V _ _ a ha
  exact ⟨fun n hn ↦ h.uniform ha hn (hq _) rfl,h.all_tests ha N.levelMap hq (fun _ ↦ rfl)⟩

structure Identifies (N : Marking L p ρ C hS A)
    (β : N.limitGroup →* N.M.G) : Prop where
  continuous : Continuous β
  onto : Function.Surjective β
  induced : ∀ x, β (N.toLimit x) = N.run.v x
  inertia : β.ker = killed (N.toLimit ∘ N.words.m.inertia)
  isomorphism : ∃! e : (N.limitGroup ⧸ killed (N.toLimit ∘ N.words.m.inertia)) ≃* N.M.G,
    Continuous e ∧ Continuous e.symm ∧ ∀ x, e (QuotientGroup.mk' _ x) = β x
  frobenius : ∀ j, β (N.toLimit (N.words.m.frob j)) = N.y j
  infinity : β (N.toLimit N.words.real) = N.M.π (arch L)
  square : N.toLimit N.words.real * N.toLimit N.words.real = 1
  commutes : ∀ j, Commute (N.toLimit (N.words.m.frob j)) (N.toLimit (N.words.m.inertia j))
  old : ∀ i, ∃! b : L.oldGroup i →* N.limitGroup,
    Continuous b ∧ (∀ x, b x = N.toLimit (N.words.m.localWord i x)) ∧
    ∀ x, β (b x) = N.M.π x.val
  subgroup : ((N.base.q.comp N.run.v).ker.map N.toLimit) = (N.base.q.comp β).ker

theorem identifies : ∃! β, N.Identifies β := by
  let M := N.run.tower N.data.points
  have hc := M.move.continuous_limit N.words.B.free.dense
  have ho := M.move.onto_limit N.words.B.free.dense
  letI : Fintype N.letters := Fintype.ofFinite _
  have hker := M.unmarked N.words.B.free.dense
  obtain ⟨β,hβ,hs,he,hk⟩ := unmarked_map hc ho hker
  refine ⟨β,⟨hβ,hs,he,hk,identify hβ hs hk,fun j ↦ (he _).trans (N.run.words.at_frob j),
    (he _).trans N.run.real,N.conjugation_at_limit,N.commute_at_limit,?_,?_⟩,?_⟩
  · intro i
    obtain ⟨b,⟨hb,hw⟩,hu⟩ := N.local_at_limit i
    refine ⟨b,⟨hb,hw,fun x ↦ ?_⟩,fun b' h ↦ hu b' ⟨h.1,h.2.1⟩⟩
    exact (congrArg β (hw x)).trans ((he _).trans (N.run.on_old i x))
  · apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact (congrArg N.base.q (he x)).trans hx
    intro y hy
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (limit N.run.seq.kernels) y
    exact ⟨x,(congrArg N.base.q (he x)).symm.trans hy,rfl⟩
  · intro β' h'
    apply MonoidHom.ext
    intro y
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (limit N.run.seq.kernels) y
    exact (h'.induced x).trans (he x).symm

end Marking
end BUFM.Primes

end
end
