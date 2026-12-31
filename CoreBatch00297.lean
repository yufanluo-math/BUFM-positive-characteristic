import CoreBatch00286
import CoreBatch00283
import CoreBatch00284
import CoreBatch00281
import CoreBatch00253
import Mathlib.Topology.Algebra.Ring.Compact
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import BUFM.FixedPower
import Mathlib.RingTheory.DedekindDomain.Ideal
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import CoreBatch00248
import CoreBatch00198
import CoreBatch00202


-- Positive.GridTower
section







/-! # Local matrix conditions on the finite adelic quotients -/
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

variable {α : I → E → ℕ → K}

inductive GridTower (T₀ : CompactPoints M₀) (C₀ : Grid.{u}) [MulAction C₀.GroupAt M₀] (p j a : ℕ) [Fact p.Prime] (ιw Ω : Type u)
    [Fintype ιw] [DecidableEq ιw] [CommGroup Ω] [Fintype Ω]
    (Z₁ : Panel.MarkedSet p J) (P₀ : Alcove.Parameters J O p j) (u₀ : ℕ) (deep : ∀ k, p^(3*j+u₀) ∣ P₀.q k - 1)
    (R₀ : Representatives M₀ I) (base : Level M₀ X₀) (D : GoodLabels I O) (φ : I → G)
    {J₀ : Type u} (P₁ : (Factors ιw Ω p a →* K) → (G →* Matrix ι ι K) → (J₀ → K) → Prop)
    (At : J → G → G → Prop) : Prop
  | levels {L₀ L X Y E : Type u} [Fintype J] [LinearOrder ι]
      [MulAction (Factors ιw Ω p a) L] [MulAction (Factors ιw Ω p a) X]
      [MulAction (Factors ιw Ω p a) Y] [MulAction (GroupOf (J × ι) (p^(2*j))) Y]
      [Fintype L₀] [DecidableEq L₀] [Fintype L] [DecidableEq L]
      [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
      {T : E → Type u} [∀ e, Fintype (T e)] [∀ e, DecidableEq (T e)]
      {QY : Level M₀ Y} {QX : Level M₀ X} {QL : Level M₀ L} {QL₀ : Level M₀ L₀}
      {V₀ : ∀ i, (Y → O) →ₗ[O] (T i → K)} {α : I → E → ℕ → K}
      (A₀ : PanelQuotient (a:=a) (ι:=ι) T₀ R₀ QY Z₁ P₀ u₀ deep QX QL ιw Ω)
      (R : CompactDeck T₀ p ι (Factors ιw Ω p a) QL₀ QL)
      {W₁ W₂ : C₀.Shape}
      (hY : Grid.AtLevel W₁ R₀ QY)
      (ex : Grid.AtLevel W₁ R₀ QX) (el : Grid.AtLevel W₁ R₀ QL)
      (e₀ : Grid.AtLevel W₂ R₀ QL₀)
      (ep : C₀.Diamonds R₀ QY (Factors ιw Ω p a))
      (d : C₀.Path R₀ base QL₀)
      (hd : ∀ x, (∀ i, V₀ i x = 0) → x = 0)
      (ht : ∀ z i k x, V₀ i ((R₀.good z k).op QY x) = α z i k • V₀ i x)
      {U₀ : J₀ → Translates M₀}
      (hu : C₀.Columns U₀) {B : ∀ i, J₀ → Module.End K (T i → K)}
      (hb : ∀ i k x, B i k (V₀ i x) = V₀ i ((U₀ k).op QY x))
      (ho : OrderedConstituents A₀ D φ V₀ α P₁ At B)

end Cover
end BUFM.Control

end
end


-- Positive.TowerAtGrid
section


/-! # Constructing the quotient tower from local matrix levels -/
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

variable {α : I → E → ℕ → K}


variable {J₀ : Type u} {C₀ : Grid.{u}} [MulAction C₀.GroupAt M₀]
    {P₁ : (Factors ιw Ω p a →* K) → (G →* Matrix ι ι K) → (J₀ → K) → Prop}

omit [Fintype J] [IsLocalRing O] [IsNoetherianRing O] [Finite (ResidueField O)]
    [IsAdicComplete (maximalIdeal O) O] in
theorem GridTower.quotient {T₀ : CompactPoints M₀}
    {Z₁ : Panel.MarkedSet p J} {P₀ : Alcove.Parameters J O p j} {u₀ : ℕ} {deep : ∀ k, p^(3*j+u₀) ∣ P₀.q k - 1}
    (hΩ : IsPGroup p Ω)
    (hp : Lists (allFactors C₀.N) C₀.s R₀.positive) (hs : R₀.Separate C₀.GroupAt)
    (h : GridTower T₀ C₀ p j a ιw Ω Z₁ P₀ u₀ deep R₀ base D φ P₁ At) :
    QuotientTower p j a ιw Ω R₀ base D φ P₁ At := by
  cases h with
  | levels A C hY ex el e₀ ep d hd ht hu hb ho =>
    obtain ⟨R,q₀⟩ := C.cover (factors_pgroup hΩ)
    exact .levels A.auxiliary R (hY.effective hp) A.fine_map A.coarse_map q₀ (ex.effective hp)
      (el.effective hp) (e₀.effective hp) (hY.diamonds hp hs ep) (d.lower hp)
      hd ht (hY.operators hp hu) hb ho.columns

end Cover
end BUFM.Control

end
end


-- Positive.CompletedPlaceRing
section





/-! # The integral completion as the closure in a product of finite quotients -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

/-- The coefficient quotients are given the discrete topology. -/
def Jet (I : Ideal R) (n : ℕ) := R ⧸ I^n

instance : CommRing (Jet I n) := inferInstanceAs (CommRing (R ⧸ I^n))
instance : TopologicalSpace (Jet I n) := ⊥
instance : DiscreteTopology (Jet I n) := ⟨rfl⟩

def reduce (I : Ideal R) (n : ℕ) : R →+* Jet I n := Ideal.Quotient.mk (I^n)

def jets (I : Ideal R) : R →+* ∀ n, Jet I n := Pi.ringHom (reduce I)

def complete (I : Ideal R) : Subring (∀ n, Jet I n) := (jets I).range.topologicalClosure

def incl (I : Ideal R) : R →+* complete I :=
  (jets I).codRestrict (complete I) fun x ↦ (jets I).range.le_topologicalClosure ⟨x,rfl⟩

def eval (I : Ideal R) (n : ℕ) : complete I →+* Jet I n :=
  (Pi.evalRingHom _ n).comp (complete I).subtype

theorem eval_incl (x : R) : eval I n (incl I x) = reduce I n x := rfl

theorem eval_continuous : Continuous (eval I n) :=
  (continuous_apply n).comp continuous_subtype_val

theorem eval_lc : IsLocallyConstant (eval I n) :=
  (IsLocallyConstant.iff_continuous _).mpr eval_continuous

theorem compact (h : ∀ n : ℕ, Finite (R ⧸ I^n)) : CompactSpace (complete I) := by
  haveI (n : ℕ) : Finite (Jet I n) := h n
  exact isCompact_iff_compactSpace.mp (jets I).range.isClosed_topologicalClosure.isCompact

theorem eq {x y : complete I} (h : ∀ n, eval I n x = eval I n y) : x = y :=
  Subtype.ext (funext h)

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.ClosedPlaceIdeal
section




/-! # Closedness of the extended ideals and exact reduction kernels -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

theorem dense (I : Ideal R) : DenseRange (incl I) := by
  intro x
  apply closure_subtype.mpr
  exact closure_mono
    (show Set.range (jets I) ⊆ Subtype.val '' Set.range (incl I) from by
      rintro z ⟨a,rfl⟩
      exact ⟨incl I a,Set.mem_range_self _,rfl⟩) x.prop

open scoped Pointwise
theorem compact_ideal [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R]
    (h : I.FG) : IsCompact (I : Set R) := by
  refine Submodule.fg_induction R R (fun J ↦ IsCompact (J : Set R)) ?_ ?_ I h
  · intro x
    have he : (Ideal.span {x} : Set R) = Set.range (fun a ↦ x * a) := by
      ext y
      rw [SetLike.mem_coe,Ideal.mem_span_singleton]
      exact exists_congr fun _ ↦ eq_comm
    rw [show (↑(Submodule.span R {x}) : Set R) = _ from he]
    exact isCompact_range (continuous_const.mul continuous_id)
  intro V W hv hw
  have he : (↑(V ⊔ W) : Set R) = (V : Set R) + (W : Set R) := by
    ext x
    exact Submodule.mem_sup
  rw [he]
  exact hv.add hw

theorem kernel [IsNoetherianRing R] [CompactSpace (complete I)] (n : ℕ) :
    RingHom.ker (eval I n) = (I.map (incl I))^n := by
  rw [← Ideal.map_pow]
  apply le_antisymm
  · have hc := compact_ideal ((isNoetherianRing_iff_ideal_fg R).mp inferInstance (I^n) |>.map (incl I))
    intro x hx
    by_contra hn
    have ho := (eval_lc (I:=I) (n:=n)).isOpen_fiber 0
    obtain ⟨a,ha,hn'⟩ := (dense I).exists_mem_open (ho.inter hc.isClosed.isOpen_compl)
      ⟨x,hx,hn⟩
    exact hn' (Ideal.mem_map_of_mem _ (Ideal.Quotient.eq_zero_iff_mem.mp ha))
  exact Ideal.map_le_iff_le_comap.mpr fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr hx

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.PlaceRingComplete
section


/-! # Adic completeness from compactness and the coordinate kernels -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

variable [IsNoetherianRing R] [CompactSpace (complete I)]

theorem congruent (n : ℕ) (x y : complete I) :
    x ≡ y [SMOD ((I.map (incl I))^n • ⊤ : Ideal (complete I))] ↔
      eval I n x = eval I n y := by
  rw [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top,← kernel,
    RingHom.mem_ker,map_sub,sub_eq_zero]

theorem adic (I : Ideal R) [CompactSpace (complete I)] :
    IsAdicComplete (I.map (incl I)) (complete I) := by
  refine @IsAdicComplete.mk _ _ _ _ _ _ ?_ ?_
  · constructor
    intro x hx
    exact eq (fun n ↦ (congruent n x 0).mp (hx n))
  constructor
  intro f hf
  let V (n : ℕ) := {x : complete I | eval I n x = eval I n (f n)}
  have hc (n) : IsClosed (V n) := eval_lc.isClosed_fiber _
  have hi (u : Finset ℕ) : (Set.univ ∩ ⋂ i ∈ u, V i).Nonempty := by
    refine ⟨f (u.sup id),Set.mem_univ _,Set.mem_iInter₂.mpr ?_⟩
    intro i hu
    exact ((congruent _ _ _).mp (hf (Finset.le_sup (f := id) hu))).symm
  obtain ⟨x,_,hx⟩ := isCompact_univ.inter_iInter_nonempty V hc hi
  exact ⟨x,fun n ↦ (congruent _ _ _).mpr (Eq.symm (Set.mem_iInter.mp hx n))⟩

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.PlaceRingResidue
section



/-! # The maximal ideal and residue field of the completed local ring -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

def first (I : Ideal R) : complete I →+* R ⧸ I :=
  (Ideal.quotEquivOfEq (pow_one I)).toRingHom.comp (eval I 1)

theorem first_incl (x : R) : first I (incl I x) = Ideal.Quotient.mk I x :=
  Ideal.quotEquivOfEq_mk (pow_one I) x

theorem first_onto (I : Ideal R) : Function.Surjective (first I) := by
  intro x
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨incl I y,first_incl _⟩

variable [IsNoetherianRing R] [CompactSpace (complete I)] [I.IsMaximal]

omit [I.IsMaximal] in
theorem first_ker : RingHom.ker (first I) = I.map (incl I) := by
  have he : RingHom.ker (first I) = RingHom.ker (eval I 1) := by
    ext x
    rw [RingHom.mem_ker,RingHom.mem_ker]
    change Ideal.quotEquivOfEq (pow_one I) (eval I 1 x) = 0 ↔ _
    rw [map_eq_zero_iff _ (Ideal.quotEquivOfEq (pow_one I)).injective]
  rw [he,kernel,pow_one]

theorem maximal : (I.map (incl I)).IsMaximal := by
  letI := Ideal.Quotient.field I
  rw [← first_ker]
  exact RingHom.ker_isMaximal_of_surjective (first I) (first_onto I)

theorem local_ring : IsLocalRing (complete I) := by
  haveI := adic I
  apply IsLocalRing.of_unique_max_ideal
  refine ⟨_,maximal,?_⟩
  intro J hj
  symm
  apply (maximal (I:=I)).eq_of_le hj.ne_top
  exact (IsAdicComplete.le_jacobson_bot _).trans (sInf_le ⟨bot_le,hj⟩)

theorem kernel_max [IsLocalRing (complete I)] :
    RingHom.ker (first I) = maximalIdeal (complete I) := by
  rw [first_ker]
  exact IsLocalRing.eq_maximalIdeal maximal

theorem complete_local [IsLocalRing (complete I)] :
    IsAdicComplete (maximalIdeal (complete I)) (complete I) := by
  rw [← kernel_max,first_ker]
  exact adic I

def residueIso (I : Ideal R) [CompactSpace (complete I)] [I.IsMaximal] [IsLocalRing (complete I)] :
    ResidueField (complete I) ≃+* R ⧸ I :=
  (Ideal.quotEquivOfEq kernel_max.symm).trans
    (RingHom.quotientKerEquivOfSurjective (first_onto I))

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.CompletedIntegers
section



/-! # The ring of integers completed at a nonzero prime -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Primes Reduction NumberField
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {p : ℕ}

scoped instance ok_noetherian (K : Type u) [Field K] [NumberField K] :
    IsNoetherianRing (OK K) := inferInstanceAs (IsNoetherianRing (𝓞 K))

abbrev O (v : Place K) := complete v.val

theorem jets_finite (v : Place K) (n : ℕ) : Finite (OK K ⧸ v.val^n) := by
  apply Ideal.finiteQuotientOfFreeOfNeBot (S := 𝓞 K)
  exact pow_ne_zero n v.prop.2

scoped instance compact_O (v : Place K) : CompactSpace (O v) :=
  compact (jets_finite v)

scoped instance local_O (v : Place K) : IsLocalRing (O v) :=
  haveI := res_max v
  local_ring (I := v.val)

scoped instance adic_O (v : Place K) :
    IsAdicComplete (maximalIdeal (O v)) (O v) :=
  haveI := res_max v
  complete_local

def residue_at (v : Place K) : ResidueField (O v) ≃+* residueAt v :=
  haveI := res_max v
  residueIso v.val

scoped instance residue_finite (v : Place K) : Finite (ResidueField (O v)) :=
  haveI := res_finite v
  Finite.of_injective _ (residue_at v).injective

theorem residue_char (v : Place K) (h : Primes.below v = p) :
    CharP (ResidueField (O v)) p := by
  subst p
  constructor
  intro n
  rw [← (residue_at v).injective.eq_iff,map_natCast,map_zero]
  exact CharP.cast_eq_zero_iff (residueAt v) (ringChar (residueAt v)) n

theorem residue_first (v : Place K) (x : O v) :
    residue_at v (residue (O v) x) = first v.val x := by
  rfl

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.AdicUniformizer
section



/-! # A uniformizer at a completed nonzero prime -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

theorem incl_injective [IsNoetherianRing R] [IsDomain R] (h : I ≠ ⊤) :
    Function.Injective (incl I) := by
  intro x y he
  have ha : x - y ∈ ⨅ n : ℕ, I^n := by
    apply (Submodule.mem_iInf _).mpr
    intro n
    exact Ideal.Quotient.eq.mp (congrArg (eval I n) he : reduce I n x = reduce I n y)
  rwa [Ideal.iInf_pow_eq_bot_of_isDomain I h,Ideal.mem_bot,sub_eq_zero] at ha

variable [IsDedekindDomain R] [I.IsMaximal]

theorem mod_square (h : I ≠ ⊥) :
    ∃ x : R, x ≠ 0 ∧ Ideal.span {x} ⊔ I^2 = I := by
  obtain ⟨x,hx,hx'⟩ := Ideal.exists_mem_pow_not_mem_pow_succ I h (Ideal.IsPrime.ne_top inferInstance) 1
  refine ⟨x,fun e ↦ hx' (e.symm ▸ Ideal.zero_mem _),?_⟩
  have hle : Ideal.span {x} ⊔ I^2 ≤ I^1 :=
    sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hx) (Ideal.pow_le_pow_right (by decide))
  have hlt : I^(1+1) < Ideal.span {x} ⊔ I^2 :=
    lt_of_le_of_ne le_sup_right (fun he ↦ hx' ((Ideal.span_singleton_le_iff_mem _).mp
      (le_sup_left.trans he.ge)))
  exact (Ideal.eq_prime_pow_of_succ_lt_of_le h hlt hle).trans (pow_one _)

theorem principal [CompactSpace (complete I)] [IsLocalRing (complete I)] (h : I ≠ ⊥) :
    ∃ x : R, x ≠ 0 ∧ Ideal.span {incl I x} = maximalIdeal (complete I) := by
  obtain ⟨x,hx,he⟩ := mod_square h
  have hm : I.map (incl I) = maximalIdeal (complete I) := first_ker.symm.trans kernel_max
  have ha := congrArg (Ideal.map (incl I)) he
  rw [Ideal.map_sup,Ideal.map_span,Set.image_singleton,Ideal.map_pow,hm,pow_two] at ha
  haveI := complete_local (I:=I)
  refine ⟨x,hx,le_antisymm (le_sup_left.trans ha.le) ?_⟩
  apply Submodule.le_of_le_smul_of_le_jacobson_bot _
    (IsAdicComplete.le_jacobson_bot (maximalIdeal (complete I))) ha.ge
  rw [← hm]
  exact Ideal.FG.map (IsNoetherian.noetherian _) _

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.SeparatedPrincipal
section



/-! # A separated local ring with a principal maximal ideal -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

variable [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R] {π : R}

theorem associated_power (h : Ideal.span {π} = maximalIdeal R) {x : R} (hx : x ≠ 0) :
    ∃ (n : ℕ) (u : Rˣ), x = π^n * u.val := by
  classical
  have hm : ∃ n : ℕ, x ∉ maximalIdeal R ^ n := by
    by_contra! hn
    apply hx
    apply IsHausdorff.haus (I:=maximalIdeal R) (inferInstance : IsHausdorff _ R)
    intro n
    rw [SModEq.zero]
    change x ∈ maximalIdeal R^n * (⊤ : Ideal R)
    rw [Ideal.mul_top]
    exact hn n
  obtain ⟨n,hn⟩ := hm
  induction n with
  | zero => simp at hn
  | succ n ih =>
    by_cases ha : x ∈ maximalIdeal R ^ n
    · rw [← h,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at ha
      obtain ⟨a,rfl⟩ := ha
      have hu : IsUnit a := by
        by_contra hu
        apply hn
        rw [pow_succ]
        apply Ideal.mul_mem_mul _ (show a ∈ maximalIdeal R from hu)
        rw [← h,Ideal.span_singleton_pow]
        exact Ideal.subset_span rfl
      exact ⟨n,hu.unit,rfl⟩
    exact ih ha

theorem domain (h : Ideal.span {π} = maximalIdeal R) (hn : ∀ n : ℕ, π^n ≠ 0) :
    IsDomain R := by
  refine (isDomain_iff_noZeroDivisors_and_nontrivial R).mpr ⟨⟨?_⟩,inferInstance⟩
  intro x y he
  by_contra! hne
  obtain ⟨m,u,rfl⟩ := associated_power h hne.1
  obtain ⟨n,v,rfl⟩ := associated_power h hne.2
  rw [mul_mul_mul_comm,← pow_add] at he
  exact hn (m+n) (((u.isUnit.mul v.isUnit).mul_left_inj).mp (he.trans (zero_mul _).symm))

theorem principal_ring (h : Ideal.span {π} = maximalIdeal R) : IsPrincipalIdealRing R := by
  classical
  constructor
  intro J
  by_cases hj : J = ⊥
  · subst J; infer_instance
  have he : ∃ n : ℕ, π^n ∈ J := by
    obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hj
    obtain ⟨n,u,rfl⟩ := associated_power h hne
    exact ⟨n,(J.mul_unit_mem_iff_mem u.isUnit).mp hx⟩
  refine ⟨π^Nat.find he,le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem J).mpr (Nat.find_spec he))⟩
  intro x hx
  by_cases hx' : x = 0
  · rw [hx']; exact Ideal.zero_mem _
  obtain ⟨n,u,rfl⟩ := associated_power h hx'
  apply Ideal.mem_span_singleton.mpr
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.find_min' he
    ((J.mul_unit_mem_iff_mem u.isUnit).mp hx))) _

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.CompleteDiscreteValuation
section


/-! # Completed integers as a mixed-characteristic discrete valuation ring -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Primes Reduction NumberField
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {p : ℕ}

theorem integers_injective (v : Place K) : Function.Injective (incl v.val) :=
  incl_injective v.prop.1.ne_top

scoped instance char_zero (v : Place K) : CharZero (O v) where
  cast_injective a b he := by
    have ht : (a : OK K) = b :=
      integers_injective v (by rw [map_natCast,map_natCast]; exact he)
    exact Nat.cast_injective ht

theorem parameter (v : Place K) :
    ∃ π : O v, (∀ n : ℕ, π^n ≠ 0) ∧ Ideal.span {π} = maximalIdeal (O v) := by
  haveI := res_max v
  haveI : IsDedekindDomain (OK K) := inferInstanceAs (IsDedekindDomain (𝓞 K))
  obtain ⟨x,hx,he⟩ := principal v.prop.2
  refine ⟨_,fun n ↦ ?_,he⟩
  rw [← map_pow,Ne,map_eq_zero_iff _ (integers_injective v)]
  exact pow_ne_zero _ hx

scoped instance integers_domain (v : Place K) : IsDomain (O v) := by
  obtain ⟨π,hπ,h⟩ := parameter v
  exact domain h hπ

scoped instance dvr (v : Place K) : IsDiscreteValuationRing (O v) := by
  obtain ⟨π,hπ,h⟩ := parameter v
  haveI := principal_ring h
  exact ⟨by rw [← h,Ne,Ideal.span_singleton_eq_bot]; simpa only [pow_one] using hπ 1⟩

def π (v : Place K) : O v := (parameter v).choose

theorem π_irreducible (v : Place K) : Irreducible (π v) :=
  IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal _
    (by simpa only [pow_one] using (parameter v).choose_spec.1 1) (parameter v).choose_spec.2.symm

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.FractionPlace
section



/-! # The integral subring of the local field and reduction to the finite field -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
open Control.Panel IsDiscreteValuationRing
variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {z : R}

abbrev into (R : Type u) [CommRing R] [IsDomain R] := algebraMap R (FractionRing R)

omit [IsDiscreteValuationRing R] in
theorem into_inj : Function.Injective (into R) := IsFractionRing.injective _ _

def integralCopy (R : Type u) [CommRing R] [IsDomain R] :
    R ≃+* (into R).range :=
  RingEquiv.ofBijective (into R).rangeRestrict
    ⟨fun _ _ he ↦ into_inj (congrArg Subtype.val he),fun y ↦ by
      obtain ⟨x,hx⟩ := y.prop
      exact ⟨x,Subtype.ext hx⟩⟩

variable [Finite (ResidueField R)]

def atFraction (h : Irreducible z) : Control.Panel.Place.{u} where
  F := FractionRing R
  O := (into R).range
  π := into R z
  nonzero := (map_ne_zero_iff _ into_inj).mpr h.ne_zero
  integral := ⟨z,rfl⟩
  K := ResidueField R
  fin := Fintype.ofFinite _
  red := (residue R).comp (integralCopy R).symm.toRingHom
  onto := residue_surjective.comp (integralCopy R).symm.surjective
  unit r hr := by
    have hj := (residue_ne_zero_iff_isUnit ((integralCopy R).symm r)).mp hr
    simpa using hj.map (integralCopy R)
  kernel r := by
    obtain ⟨x,rfl⟩ := (integralCopy R).surjective r
    change residue R ((integralCopy R).symm (integralCopy R x)) = 0 ↔
      ∃ a : (into R).range, into R x = into R z * a.val
    rw [RingEquiv.symm_apply_apply,residue_eq_zero_iff,
      (irreducible_iff_uniformizer _).mp h,Ideal.mem_span_singleton]
    constructor
    · rintro ⟨b,rfl⟩
      exact ⟨integralCopy R b,map_mul _ _ _⟩
    rintro ⟨a,ha⟩
    obtain ⟨b,rfl⟩ := (integralCopy R).surjective a
    exact ⟨b,into_inj (ha.trans (map_mul _ _ _).symm)⟩

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.FractionDecomposition
section


/-! # Uniformizer expansions in the fraction field -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
open Control.Panel IsDiscreteValuationRing
variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {z : R}

namespace Local
variable {P : Control.Panel.Place.{u}} {x y : P.F} {n m : ℤ}

def Factors (P : Control.Panel.Place.{u}) : Prop :=
  ∀ x : P.F, x ≠ 0 → ∃ n : ℤ, ∃ u : P.Oˣ, x = P.π ^ n * u.val.val

theorem factors [Finite (ResidueField R)] (h : Irreducible z) : Factors (atFraction h) := by
  change ∀ x : FractionRing R, x ≠ 0 → ∃ n : ℤ, ∃ u : (into R).rangeˣ,
    x = into R z ^ n * u.val.val
  intro x hx
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective (A:=R) x
  have ha : a ≠ 0 := by
    intro e
    subst a
    exact hx (by rw [map_zero,zero_div])
  obtain ⟨n,u,rfl⟩ := eq_unit_mul_pow_irreducible ha h
  obtain ⟨m,v,rfl⟩ := eq_unit_mul_pow_irreducible (nonZeroDivisors.ne_zero hb) h
  let w := Units.map (integralCopy R).toRingHom.toMonoidHom (u/v)
  refine ⟨(n : ℤ) - m,w,?_⟩
  change into R _ / into R _ = into R z ^ ((n:ℤ)-m) * into R ((u/v : Rˣ) : R)
  have hz := (map_ne_zero_iff (into R) into_inj).mpr h.ne_zero
  have hw : into R ((u / v : Rˣ) : R) = into R u.val / into R v.val := by
    have he := map_div (Units.map (into R).toMonoidHom) u v
    rw [div_eq_mul_inv] at he
    rw [div_eq_mul_inv]
    exact (congrArg Units.val he).trans (by
      rw [div_eq_mul_inv,Units.val_mul,Units.val_inv_eq_inv_val,← div_eq_mul_inv]; rfl)
  rw [hw,map_mul,map_pow,map_mul,map_pow,zpow_sub₀ hz,zpow_natCast,zpow_natCast,
    div_mul_div_comm,mul_comm (into R z ^ n),mul_comm (into R z ^ m)]

theorem clear (h : Factors P) (x : P.F) : ∃ m : ℕ, P.π^m * x ∈ P.O := by
  by_cases hx : x = 0
  · exact ⟨0,by rw [hx,mul_zero]; exact P.O.zero_mem⟩
  obtain ⟨n,u,rfl⟩ := h _ hx
  refine ⟨(-n).toNat,(P.layer_plain _).mp ?_⟩
  rw [← zpow_natCast,← mul_assoc,← zpow_add₀ P.nonzero]
  exact Control.Panel.Place.layer_mono
    (by omega : (0 : ℤ) ≤ ((-n).toNat:ℤ) + n) ⟨u.val,rfl⟩

end Local

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.LayerOrder
section


/-! # The integer order determined by the uniformizer layers -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
open Control.Panel IsDiscreteValuationRing
variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {z : R}

namespace Local
variable {P : Control.Panel.Place.{u}} {x y : P.F} {n m : ℤ}

theorem unit_layer_iff (u : P.Oˣ) :
    P.layer m (P.π ^ n * u.val.val) ↔ m ≤ n := by
  refine ⟨fun hm ↦ ?_,fun h ↦ Control.Panel.Place.layer_mono h ⟨u.val,rfl⟩⟩
  by_contra! ht
  have he := (P.layer_succ n u.val).mp
    (Control.Panel.Place.layer_mono (show n+1 ≤ m by omega) hm)
  exact (u.isUnit.map P.red).ne_zero he

variable (h : Factors P)
include h

def ord (h : Factors P) (x : P.Fˣ) := (h x x.ne_zero).choose

theorem layer_iff (x : P.Fˣ) : P.layer m x.val ↔ m ≤ ord h x := by
  obtain ⟨u,hu⟩ := (h x x.ne_zero).choose_spec
  conv_lhs => rw [hu]
  exact unit_layer_iff u

theorem read_ord {x : P.Fˣ} {u : P.Oˣ} (he : x.val = P.π ^ n * u.val.val) :
    ord h x = n := by
  have hh (m : ℤ) : m ≤ ord h x ↔ m ≤ n := by
    rw [← layer_iff h,he,unit_layer_iff]
  exact le_antisymm ((hh _).mp le_rfl) ((hh _).mpr le_rfl)

def order (h : Factors P) : P.Valuation where
  order := ord h
  uniformizer := read_ord h (u:=1) (by rw [zpow_one,Units.val_one]; exact (mul_one _).symm)
  mul x y := by
    obtain ⟨a,ha⟩ := (h x x.ne_zero).choose_spec
    obtain ⟨b,hb⟩ := (h y y.ne_zero).choose_spec
    apply read_ord h (u:=a*b)
    rw [Units.val_mul,ha,hb,mul_mul_mul_comm,← zpow_add₀ P.nonzero]
    rfl
  integral_iff x := (P.layer_plain _).symm.trans (layer_iff h x)

end Local

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.PlacePanel
section


/-! # The matrix calculation over a number field at a finite place -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Primes Reduction NumberField
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {p : ℕ}

def panel (v : Place K) : Control.Panel.Place.{u} := atFraction (π_irreducible v)

theorem panel_factors (v : Place K) : Local.Factors (panel v) :=
  Local.factors (π_irreducible v)

def panelVal (v : Place K) : (panel v).Valuation := Local.order (panel_factors v)

theorem denominators (v : Place K) (x : (panel v).F) :
    ∃ m : ℕ, (panel v).π^m * x ∈ (panel v).O := Local.clear (panel_factors v) x

def panelCopy (v : Place K) : O v ≃+* (panel v).O := integralCopy (O v)

def residueCopy (v : Place K) : (panel v).K ≃+* residueAt v := residue_at v

theorem size (v : Place K) : Fintype.card (panel v).K = Primes.norm v :=
  Nat.card_eq_fintype_card.symm.trans (Nat.card_congr (residueCopy v).toEquiv)

theorem panel_red (v : Place K) (a : O v) :
    residueCopy v ((panel v).red (panelCopy v a)) = first v.val a :=
  congrArg (residue_at v ∘ residue (O v)) ((integralCopy (O v)).symm_apply_apply a)

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.CompletionRamification
section




/-! # Ramification index and powers of the local maximal ideal -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Primes Reduction NumberField
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {v : Place K} {w : Place L} {p : ℕ}

open Sites Completions Control
set_option synthInstance.maxHeartbeats 120000

abbrev ram (v : Place K) :=
  Ideal.ramificationIdx (algebraMap ℤ (𝓞 K)) (rational (Primes.below v)) (idealOf v)

theorem ram_positive (v : Place K) : 0 < ram v :=
  Nat.pos_of_mul_pos_right (show 0 < ram v * _ from degree_positive v)

theorem eval_kernel (v : Place K) (n : ℕ) :
    RingHom.ker (eval v.val n) = maximalIdeal (O v)^n := by
  haveI := res_max v
  rw [kernel,← kernel_max (I:=v.val),first_ker]

theorem ram_test (v : Place K) (p n : ℕ) :
    extendsTo K p ≤ idealOf v ^ n ↔ modulus p (O v) ≤ maximalIdeal (O v)^n := by
  rw [extendsTo,rational,Ideal.map_span,Set.image_singleton,map_natCast,
    Ideal.span_singleton_le_iff_mem,modulus,Ideal.span_singleton_le_iff_mem,
    ← eval_kernel,RingHom.mem_ker,← map_natCast (incl v.val),eval_incl]
  exact Ideal.Quotient.eq_zero_iff_mem.symm

theorem modulus_exact (v : Place K) (h : Primes.below v = p) :
    modulus p (O v) = maximalIdeal (O v)^ram v := by
  subst p
  have hp : (Primes.below v : O v) ≠ 0 := Nat.cast_ne_zero.mpr (RationalSet.prime v).ne_zero
  obtain ⟨n,u,hu⟩ := associated_power (parameter v).choose_spec.2 hp
  have he : modulus (Primes.below v) (O v) = maximalIdeal (O v)^n := by
    rw [modulus,hu,Ideal.span_singleton_mul_right_unit u.isUnit,
      ← Ideal.span_singleton_pow,(parameter v).choose_spec.2]
  have hm : ram v = n := by
    apply Ideal.ramificationIdx_spec
    · exact (ram_test v _ _).mpr he.le
    rw [ram_test,he]
    exact not_le_of_gt (Ideal.pow_succ_lt_pow (IsDiscreteValuationRing.not_a_field (O v)) n)
  exact hm.symm ▸ he

end PlaceRing
end BUFM.PositiveBG

end
end
