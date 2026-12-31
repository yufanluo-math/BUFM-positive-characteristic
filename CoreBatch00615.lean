import RadicalHaar
import CoreBatch00595
import CoreBatch00597
import Mathlib.Algebra.Group.Pi.Lemmas
import CoreBatch00280
import CoreBatch00113
import BUFM.UnipotentExhaustion
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import CoreBatch00366
import CoreBatch00357
import DiagonalSequence
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Quotient.Defs
import CoreBatch00118
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Unramified.Finite
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Analysis.Calculus.Deriv.Slope


-- HaarChamber
section



/-! # From Weyl invariance of normalized Haar integrals to the finite coefficient test -/

noncomputable section
open MeasureTheory TopologicalSpace
open scoped Classical ENNReal
namespace BUFM.PositiveBG.SignedSatake
universe u
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 310000

open BUFM.Control.Adeles.SphericalHecke
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Subgroup G} {ι : Type}


/-- Use the second integral in Haines–Rostami (9.2.2), on each double coset. -/
structure HaarChamber (ho : IsOpen (L : Set G)) (hc : IsCompact (L : Set G)) (ι : Type) where
  A : Chart L ι
  U : FibreData A
  closed : IsClosed (U.N : Set G)
  weyl : ∀ x y z, orbit y z → U.satake ho hc closed x y = U.satake ho hc closed x z
  matrix : IntegralModel U

namespace HaarChamber
variable {ho : IsOpen (L : Set G)} {hc : IsCompact (L : Set G)} (w : HaarChamber ho hc ι)

theorem symmetry (x y z : Weight ι) (h : orbit y z) :
    w.U.integralValue x y = w.U.integralValue x z := by
  apply Complex.ofReal_injective
  rw [← w.U.satake_eq ho hc w.closed,← w.U.satake_eq ho hc w.closed]
  exact w.weyl x y z h

def data : IntegralChamber L ι where
  A := w.A
  U := w.U
  symmetry := w.symmetry
  matrix := w.matrix

end HaarChamber

end BUFM.PositiveBG.SignedSatake
end

end


-- OrbitSlots
section



/-! # Orbits for one factor in a finite direct product -/

noncomputable section
namespace BUFM.Jacquet.Factors
open Module
open scoped Classical
universe u
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000
set_option linter.unusedSectionVars false
variable {F V H : Type u} [Field F] [AddCommGroup V] [Module F V] [Group H]
  {r : H →* End F V} {x y : V}
variable {I : Type u} [DecidableEq I] {G : I → Type u} [∀ i, Group (G i)]
    {R : (∀ i, G i) →* End F V}

def slot (R : (∀ i, G i) →* End F V) (i : I) : G i →* End F V :=
  R.comp (MonoidHom.mulSingle G i)

def rest (i : I) (g : ∀ i, G i) := Function.update g i 1

@[simp] theorem rest_self (i : I) (g : ∀ i, G i) : rest i g i = 1 :=
  Function.update_self .. 

theorem decompose (i : I) (g : ∀ i, G i) :
    rest i g * Pi.mulSingle i (g i) = g := by
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [rest, h, Pi.mulSingle_eq_of_ne h]

theorem decompose_apply (R : (∀ i, G i) →* End F V) (i : I) (g : ∀ i, G i) (v : V) :
    R (rest i g) (slot R i (g i) v) = R g v := by
  change R (rest i g) (R (Pi.mulSingle i (g i)) v) = _
  rw [← End.mul_apply,← map_mul,decompose]

theorem other (R : (∀ i, G i) →* End F V) {i : I} {g : ∀ i, G i} (hg : g i = 1) :
    Central (slot R i) (R g) := by
  intro a v
  have h : g * Pi.mulSingle i a = Pi.mulSingle i a * g := by
    funext j
    by_cases e : j = i
    · subst j; simp [hg]
    · simp [Pi.mulSingle_eq_of_ne e]
  change R g (R (Pi.mulSingle i a) v) = R (Pi.mulSingle i a) (R g v)
  rw [← End.mul_apply,← map_mul,h,map_mul,End.mul_apply]

theorem other_slot (R : (∀ i, G i) →* End F V) {i j : I} (h : j ≠ i) (a : G i) :
    Central (slot R j) (slot R i a) :=
  other R (Pi.mulSingle_eq_of_ne h a)

theorem Simple.spans (h : Simple R) (hx : x ≠ 0) (i : I) {U : Submodule F V}
    (hu : ∀ g : ∀ i, G i, g i = 1 → ∀ y ∈ orbit (slot R i) x, R g y ∈ U) :
    U = ⊤ := by
  have l : orbit R x ≤ U := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨g,rfl⟩
    change R g x ∈ U
    rw [← decompose_apply R i g x]
    exact hu _ (rest_self i _) _ (move _ _ _)
  exact top_unique ((h.cyclic hx) ▸ l)

def fixed (R : (∀ i, G i) →* End F V) (K : ∀ i, Subgroup (G i)) : Submodule F V where
  carrier := {w | ∀ i, ∀ a ∈ K i, slot R i a w = w}
  zero_mem' := fun _ _ _ ↦ map_zero _
  add_mem' := fun hv hw i a ha ↦ by rw [map_add,hv i a ha,hw i a ha]
  smul_mem' := fun c _ hv i a ha ↦ by rw [map_smul,hv i a ha]

theorem fixed_others {K : ∀ i, Subgroup (G i)} (hx : x ∈ fixed R K) {i : I}
    (hy : y ∈ orbit (slot R i) x) (hf : ∀ a ∈ K i, slot R i a y = y) :
    y ∈ fixed R K := by
  intro j a ha
  by_cases h : j = i
  · subst j; exact hf a ha
  clear hf
  induction hy using Submodule.span_induction with
  | mem _ he =>
    obtain ⟨b,rfl⟩ := he
    exact (other_slot R (Ne.symm h) a b x).trans (congrArg (slot R i b) (hx j a ha))
  | zero => exact map_zero _
  | add _ _ _ _ hv hw => rw [map_add,hv,hw]
  | smul _ _ _ hv => rw [map_smul,hv]

end BUFM.Jacquet.Factors
end

end


-- DetectSlot
section




/-! # Every nonzero cyclic space for one factor has nonzero compact invariants -/

noncomputable section
namespace BUFM.Jacquet.Factors
open Module
open scoped Classical
universe u
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000
set_option linter.unusedSectionVars false
variable {F V H : Type u} [Field F] [AddCommGroup V] [Module F V] [Group H]
  {r : H →* End F V} {x y : V}
variable {I : Type u} [DecidableEq I] {G : I → Type u} [∀ i, Group (G i)]
    {R : (∀ i, G i) →* End F V}

variable [CharZero F]

theorem nonzero_average (hr : Smooth r) {U : Submodule F V} (hs : Preserved r U)
    (hu : ¬ U ≤ differences r) :
    ∃ x ∈ U, x ≠ (0:V) ∧ ∀ g, r g x = x := by
  obtain ⟨y,hy,hn⟩ := Set.not_subset.mp hu
  have h : Smooth hs.subaction := by
    intro w
    obtain ⟨L,hL,f⟩ := hr w.val
    exact ⟨L,hL,fun b hb ↦ Subtype.ext (f b hb)⟩
  obtain ⟨z,hz,he⟩ := average_mod h (⟨y,hy⟩ : U)
  refine ⟨z.val,z.property,fun e ↦ hn ?_,fun g ↦ congrArg Subtype.val (hz g)⟩
  have hh := maps_differences (s:=r) U.subtype (fun g v ↦ rfl) he
  simpa only [map_sub,Submodule.subtype_apply,e,sub_zero] using hh

variable {K : ∀ i, Subgroup (G i)}

theorem Simple.detect (hs : Simple R) (i : I)
    (hr : Smooth ((slot R i).comp (K i).subtype))
    (hv : x ∈ fixed R K) (hn : x ≠ 0) {y : V} (hy : y ≠ 0) :
    ∃ z ∈ orbit (slot R i) y, z ≠ (0:V) ∧ ∀ a ∈ K i, slot R i a z = z := by
  let a := (slot R i).comp (K i).subtype
  have hd : ¬ orbit (slot R i) y ≤ differences a := by
    intro he
    have hh : differences a = ⊤ := by
      apply hs.spans hy i
      intro g hg z hz
      exact maps_differences (r:=a) (s:=a) (R g) (fun b ↦ other R hg b.val) (he hz)
    exact hn (fixed_injective hr (show x ∈ differences a by rw [hh]; trivial)
      (fun b ↦ hv i b.val b.property))
  obtain ⟨z,hz,hne,hf⟩ := nonzero_average hr
    (U:=orbit (slot R i) y) (fun b ↦ stable _ _ b.val) hd
  exact ⟨z,hz,hne,fun b hb ↦ hf ⟨b,hb⟩⟩

end BUFM.Jacquet.Factors
end

end


-- CompactReadings
section





/-! # Finiteness modulo a compact subgroup and scalars -/

noncomputable section
namespace BUFM.Jacquet.Factors
open Module
open scoped Classical
universe u
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000
set_option linter.unusedSectionVars false
variable {F V H : Type u} [Field F] [AddCommGroup V] [Module F V] [Group H]
  {r : H →* End F V} {x y : V}
variable {I : Type u} [DecidableEq I] {G : I → Type u} [∀ i, Group (G i)]
    {R : (∀ i, G i) →* End F V}

def FiniteClasses (r : H →* End F V) (K : Subgroup H) (x : V) : Prop :=
  ∃ S : Set H, S.Finite ∧ ∀ g : H, ∃ a ∈ S, ∃ c : F, r g x - c • r a x ∈ coinvKer r K

theorem FiniteClasses.bound [CharZero F] {K : Subgroup H}
    (h : FiniteClasses r K x) (hs : Simple r) (hn : x ≠ 0) (hr : Smooth (r.comp K.subtype))
    {D : Submodule F V} (hd : ∀ z ∈ D, ∀ g ∈ K, r g z = z) :
    FiniteDimensional F D := by
  obtain ⟨S,hS,he⟩ := h
  let q := (coinvKer r K).mkQ
  let A := (fun a ↦ q (r a x)) '' S
  let E := Submodule.span F A
  haveI : FiniteDimensional F E := Module.Finite.span_of_finite _ (hS.image _)
  have hgen : orbit r x ≤ E.comap q := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    obtain ⟨a,ha,c,hc⟩ := he g
    have hq : q (r g x) = q (c • r a x) := (Submodule.Quotient.eq _).mpr hc
    change q (r g x) ∈ E
    rw [hq,map_smul]
    exact E.smul_mem _ (Submodule.subset_span ⟨a,ha,rfl⟩)
  let p : D →ₗ[F] E := (q.comp D.subtype).codRestrict E (fun y ↦ hgen (hs.all hn y.val))
  apply FiniteDimensional.of_injective p
  intro a b eq
  have eq' : q a.val = q b.val := congrArg (fun t : E ↦ t.val) eq
  apply Subtype.ext
  apply sub_eq_zero.mp
  exact fixed_injective hr ((Submodule.Quotient.eq _).mp eq')
    (fun g ↦ hd _ (D.sub_mem a.prop b.prop) g.val g.prop)

variable {K : ∀ i, Subgroup (G i)}
abbrev rectangle (K : ∀ i, Subgroup (G i)) := Subgroup.pi Set.univ K

theorem fix_rectangle [Fintype I] (hx : x ∈ fixed R K) (g : ∀ i, G i) (hg : g ∈ rectangle K) :
    R g x = x := by
  have go (s : Finset I) (a : ∀ i, G i) (ha : a ∈ rectangle K)
      (he : ∀ i ∉ s, a i = 1) : R a x = x := by
    induction s using Finset.induction_on generalizing a with
    | empty =>
      have e : a = 1 := funext fun i ↦ he i (by simp)
      rw [e,map_one,End.one_apply]
    | @insert i s _ ih =>
      rw [← decompose_apply R i a x,hx i (a i) ((Subgroup.mem_pi _).mp ha i (Set.mem_univ _))]
      apply ih
      · apply (Subgroup.mem_pi _).mpr
        intro j _
        by_cases h : j = i
        · subst j; rw [rest_self]; exact (K i).one_mem
        rw [rest,Function.update_of_ne h]
        exact (Subgroup.mem_pi _).mp ha j (Set.mem_univ _)
      intro j hj
      by_cases h : j = i
      · subst j; exact rest_self _ _
      rw [rest,Function.update_of_ne h,he j (by simp [h,hj])]
  exact go Finset.univ g hg (by simp)

theorem slot_differences (i : I) :
    coinvKer (slot R i) (K i) ≤ coinvKer R (rectangle K) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨g,z,rfl⟩
  have h : Pi.mulSingle i g.val ∈ rectangle K := by
    apply (Subgroup.mem_pi _).mpr
    intro j _
    by_cases e : j = i
    · subst j; rw [Pi.mulSingle_eq_same]; exact g.prop
    rw [Pi.mulSingle_eq_of_ne e]
    exact (K j).one_mem
  exact Submodule.subset_span ⟨⟨_,h⟩,z,rfl⟩

end BUFM.Jacquet.Factors
end

end


-- CommonVector
section



/-! # A single generator with simple orbit space under each factor -/

noncomputable section
namespace BUFM.Jacquet.Factors
open Module
open scoped Classical
universe u
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000
set_option linter.unusedSectionVars false
variable {F V H : Type u} [Field F] [AddCommGroup V] [Module F V] [Group H]
  {r : H →* End F V} {x y : V}
variable {I : Type u} [DecidableEq I] {G : I → Type u} [∀ i, Group (G i)]
    {R : (∀ i, G i) →* End F V}

variable [CharZero F] {K : ∀ i, Subgroup (G i)}

theorem Simple.refine (hs : Simple R) (i : I)
    (hr : Smooth ((slot R i).comp (K i).subtype))
    (hf : FiniteDimensional F (fixed R K))
    (hx : x ∈ fixed R K) (hn : x ≠ 0) :
    ∃ y ∈ orbit (slot R i) x, y ∈ fixed R K ∧ y ≠ (0:V) ∧ Minimal (slot R i) y := by
  let s := slot R i
  let D := fixed R K
  let L (z : V) : Submodule F V := orbit s z ⊓ D
  let P (d : ℕ) := ∃ y ∈ orbit s x, y ∈ D ∧ y ≠ (0:V) ∧ finrank F (L y) = d
  have ex : ∃ d, P d := ⟨_,x,here _ _,hx,hn,rfl⟩
  obtain ⟨y,hy,hD,hn',hm⟩ := Nat.find_spec ex
  refine ⟨y,hy,hD,hn',?_⟩
  intro z hz hne
  obtain ⟨w,hw,hw0,hf'⟩ := hs.detect i hr hx hn hne
  have zy : orbit s z ≤ orbit s y := (stable s y).le hz
  have wz : orbit s w ≤ orbit s z := (stable s z).le hw
  have hwd : w ∈ D := fixed_others hD (zy hw) hf'
  have mn := Nat.find_min' ex (m:=finrank F (L w))
    ⟨w,(stable s x).le hy (zy hw),hwd,hw0,rfl⟩
  haveI : FiniteDimensional F (L y) :=
    Submodule.finiteDimensional_of_le (show L y ≤ fixed R K from inf_le_right)
  have e : L w = L y := Submodule.eq_of_le_of_finrank_le
    (inf_le_inf_right _ (wz.trans zy)) (hm.le.trans mn)
  have wy : y ∈ L w := e.symm ▸ (show y ∈ L y from ⟨here _ _,hD⟩)
  exact wz wy.1

theorem Simple.simultaneous [Fintype I] (hs : Simple R)
    (hr : ∀ i, Smooth ((slot R i).comp (K i).subtype))
    (hf : FiniteDimensional F (fixed R K)) (hx : x ∈ fixed R K) (hn : x ≠ 0) :
    ∃ y ∈ fixed R K, y ≠ (0:V) ∧ ∀ i, Minimal (slot R i) y := by
  have go (t : Finset I) : ∃ y ∈ fixed R K, y ≠ (0:V) ∧ ∀ i ∈ t, Minimal (slot R i) y := by
    induction t using Finset.induction_on with
    | empty => exact ⟨x,hx,hn,by simp⟩
    | @insert i t _ ih =>
      obtain ⟨y,hy,hny,hmin⟩ := ih
      obtain ⟨z,hz,hz',hnz,hs'⟩ := hs.refine i (hr i) hf hy hny
      refine ⟨z,hz',hnz,?_⟩
      intro j hj
      by_cases he : j = i
      · subst j; exact hs'
      exact (hmin j ((Finset.mem_insert.mp hj).resolve_left he)).commuting
        (other_slot R he) hz
  obtain ⟨y,hy,hny,hmin⟩ := go Finset.univ
  exact ⟨y,hy,hny,fun i ↦ hmin i (Finset.mem_univ _)⟩

end BUFM.Jacquet.Factors
end

end


-- SlotModels
section



/-! # Absolute simplicity of the cyclic spaces for individual factors -/

noncomputable section
namespace BUFM.Jacquet.Factors
open Module
open scoped Classical
universe u
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000
set_option linter.unusedSectionVars false
variable {F V H : Type u} [Field F] [AddCommGroup V] [Module F V] [Group H]
  {r : H →* End F V} {x y : V}
variable {I : Type u} [DecidableEq I] {G : I → Type u} [∀ i, Group (G i)]
    {R : (∀ i, G i) →* End F V}

open UnitaryForm

theorem Minimal.part (h : Minimal r x) (hx : x ≠ 0) : SimplePart r (orbit r x) := by
  refine ⟨(Submodule.ne_bot_iff _).mpr ⟨x,here _ _,hx⟩,BUFM.Jacquet.Factors.stable r x,?_⟩
  intro U hl hs
  by_cases he : U = ⊥
  · exact .inl he
  obtain ⟨y,hy,hn⟩ := (Submodule.ne_bot_iff _).mp he
  exact .inr (le_antisymm hl (h.stable hs (hl hy) hy hn))

def inSlot (R : (∀ i, G i) →* End F V) (x : V) (i : I) :
    Preserved (slot R i) (orbit (slot R i) x) := stable _ _

def origin (R : (∀ i, G i) →* End F V) (x : V) (i : I) :
    orbit (slot R i) x := ⟨x,here _ _⟩

theorem origin_ne (R : (∀ i, G i) →* End F V) (hx : x ≠ 0) (i : I) :
    origin R x i ≠ 0 := fun he ↦ hx (congrArg Subtype.val he)

theorem slot_absolute [IsAlgClosed F] {K : ∀ i, Subgroup (G i)}
    (hf : FiniteDimensional F (fixed R K))
    (hx : x ∈ fixed R K) (hn : x ≠ 0) {i : I} (h : Minimal (slot R i) x) :
    ProductFactor.Absolute (inSlot R x i).subaction := by
  let U := orbit (slot R i) x
  let J := FixSpace ((inSlot R x i).subaction.comp (K i).subtype)
  refine ProductFactor.Absolute.by_fixed (Selector.intrinsic (h.part hn)) (K i) ?_ ?_
  · exact (Submodule.ne_bot_iff _).mpr ⟨origin R x i,
      fun a ↦ Subtype.ext (hx i a.val a.property),origin_ne R hn i⟩
  let p : J →ₗ[F] fixed R K :=
    (U.subtype.comp J.subtype).codRestrict _ (fun y ↦ fixed_others hx y.val.property
      (fun a ha ↦ congrArg Subtype.val (y.property ⟨a,ha⟩)))
  exact FiniteDimensional.of_injective p
    (by
      intro a b e
      have he : (a.val.val : V) = b.val.val := congrArg (fun w : fixed R K ↦ w.val) e
      exact Subtype.ext (Subtype.ext he))

def slotModel (R : (∀ i, G i) →* End F V) (x : V) (hn : x ≠ 0)
    (hs : ∀ i, ProductFactor.Absolute (inSlot R x i).subaction)
    (i : I) : ProductFactor.Model F (G i) where
  W := orbit (slot R i) x
  r := (inSlot R x i).subaction
  irreducible := (hs i).simple
  scalar := (hs i).scalar
  w := origin R x i
  nonzero := origin_ne R hn i

end BUFM.Jacquet.Factors
end

end


-- FactorSplitting
section



/-! # Split coordinate summands and descent of unipotent coinvariants -/

noncomputable section
namespace BUFM.Jacquet.Factors
open Module
open scoped Classical
universe u
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000
set_option linter.unusedSectionVars false
variable {F V H : Type u} [Field F] [AddCommGroup V] [Module F V] [Group H]
  {r : H →* End F V} {x y : V}
variable {I : Type u} [DecidableEq I] {G : I → Type u} [∀ i, Group (G i)]
    {R : (∀ i, G i) →* End F V}

def projection (G : I → Type u) [∀ i, Group (G i)] (i : I) :
    Selector (∀ j, G j) (G i) where
  inl := MonoidHom.mulSingle G i
  out := ⟨⟨fun g ↦ g i,rfl⟩,fun _ _ ↦ rfl⟩
  left := fun a ↦ Pi.mulSingle_eq_same i a
  apart := by
    intro a g hg
    change g i = 1 at hg
    show Pi.mulSingle i a * g = g * Pi.mulSingle i a
    funext j
    by_cases h : j = i
    · subst j; simp [hg]
    · simp [Pi.mulSingle_eq_of_ne h]

theorem splits (h : Simple R) (hn : x ≠ 0)
    (hs : ∀ i, ProductFactor.Absolute (inSlot R x i).subaction) (i : I) :
    ∃ p : V →ₗ[F] orbit (slot R i) x, (∀ y : orbit (slot R i) x, p y.val = y) ∧
       ∀ g z, p (slot R i g z) = (inSlot R x i).subaction g (p z) := by
  let M := slotModel R x hn hs i
  let U := orbit (slot R i) x
  let a := (inSlot R x i).subaction
  have he (g) (v : U) : U.subtype (a g v) = slot R i g (U.subtype v) := rfl
  have ha : M.Appears (R.comp (projection G i).inl) := ⟨U.subtype,U.subtype_injective,he⟩
  obtain ⟨c⟩ := ProductFactor.Model.copies (projection G i) h ha
  obtain ⟨D,hc,hd⟩ := (Preserved.range_of_map (r:=a) (s:=slot R i)
    (f:=U.subtype) he).supplement c (hs i).simple
  exact Preserved.retract (s:=slot R i) (t:=a) (e:=U.subtype) he U.subtype_injective hc hd

theorem descend {W : Type u} [AddCommGroup W] [Module F W] {s : H →* End F W}
    (p : V →ₗ[F] W) (hp : Function.Surjective p)
    (he : ∀ g v, p (r g v) = s g (p v))
    (N : Subgroup H) (hc : Subsingleton (V ⧸ coinvKer r N)) :
    Subsingleton (W ⧸ coinvKer s N) := by
  have hz (z : W ⧸ coinvKer s N) : z = 0 := by
    obtain ⟨w,rfl⟩ := (coinvKer s N).mkQ_surjective z
    obtain ⟨v,rfl⟩ := hp w
    have hv : v ∈ coinvKer r N :=
      (Submodule.Quotient.mk_eq_zero _).mp (hc.elim _ _)
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (maps_differences (s:=s.comp N.subtype) (r:=r.comp N.subtype) p (fun g ↦ he g.val) hv)
  exact ⟨fun z w ↦ (hz z).trans (hz w).symm⟩

end BUFM.Jacquet.Factors
end

end


-- ConjugationBlocks
section



/-! # The block projection from a weakly increasing sequence of torus weights -/

noncomputable section
namespace BUFM.PositiveBG.SignedSatake.Reflection
open scoped Classical
open Matrix Topology Filter
universe u v w
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K : Subgroup G} {E : Type v} [NormedField E] {J : Type w} [Fintype J]

variable [LinearOrder J]

/-- The weights are constant precisely on the diagonal blocks. -/
structure Slopes (ρ : G →* Matrix J J E) (a : G) (d : J → E) (wt : J → ℤ) : Prop where
  diagonalize : ρ a = diagonal d
  nonzero : ∀ i, d i ≠ 0
  tied : ∀ i j, wt i = wt j → d i = d j
  increase : ∀ i j, wt i < wt j → ‖d i‖ < ‖d j‖
  order : Monotone wt

def keep (wt : J → ℤ) (A : Matrix J J E) : Matrix J J E :=
  Matrix.of fun i j ↦ if wt i = wt j then A i j else 0

theorem keep_commutes {wt : J → ℤ} {t : J → E}
    (h : ∀ i j, wt i = wt j → t i = t j) (A : Matrix J J E) :
    diagonal t * keep wt A = keep wt A * diagonal t := by
  ext i j
  rw [diagonal_mul,mul_diagonal]
  by_cases he : wt i = wt j
  · rw [h i j he,mul_comm]
  simp [keep,he]

namespace Slopes
variable {ρ : G →* Matrix J J E} {a : G} {d : J → E} {wt : J → ℤ}
    (D : Slopes ρ a d wt)
include D

theorem collapse (g : G) (hg : (ρ g).BlockTriangular id) :
    Tendsto (fun k : ℕ ↦ ρ (MulAut.conj (a^k) g)) atTop (𝓝 (keep wt (ρ g))) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  simp only [keep,of_apply,diag_sequence D.diagonalize D.nonzero]
  rcases lt_trichotomy (wt i) (wt j) with h|h|h
  · have hr : ‖d i / d j‖ < 1 := by
      rw [norm_div,div_lt_one (norm_pos_iff.mpr (D.nonzero j))]
      exact D.increase i j h
    rw [if_neg h.ne]
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hr).mul_const (ρ g i j)
  · simp only [if_pos h,D.tied i j h,div_self (D.nonzero j),one_pow,one_mul]
    exact tendsto_const_nhds
  · have hji : j < i := lt_of_not_ge (fun e ↦ not_le_of_gt h (D.order e))
    simp only [if_neg h.ne',hg (show id j < id i from hji),mul_zero]
    exact tendsto_const_nhds

theorem inside (co : Continuous ρ) (g : G)
    (h : Tendsto (fun k : ℕ ↦ MulAut.conj (a^k) g) atTop (𝓝 1)) :
    (ρ g).BlockTriangular id := by
  intro i j hji
  have hl := diag_tendsto D.diagonalize D.nonzero co h i j
  rw [map_one,one_apply_ne (ne_of_gt (show j < i from hji))] at hl
  apply geom_reflect hl
  rw [norm_div,one_le_div (norm_pos_iff.mpr (D.nonzero j))]
  rcases (D.order (show j ≤ i from le_of_lt hji)).eq_or_lt with h|h
  · rw [D.tied j i h]
  exact (D.increase j i h).le

theorem realize [IsUltrametricDist E] (hc : IsCompact (K : Set G))
    (co : Continuous ρ) (inj : Function.Injective ρ)
    (detect : ∀ g, HalfCuts.integral (ρ g) → HalfCuts.integral (ρ (g⁻¹)) → g ∈ K)
    (g : G) (hg : (ρ g).BlockTriangular id) (hi : (ρ (g⁻¹)).BlockTriangular id) :
    ∃ x, Tendsto (fun k : ℕ ↦ MulAut.conj (a^k) g) atTop (𝓝 x) ∧
      ρ x = keep wt (ρ g) := by
  have ht := D.collapse g⁻¹ hi
  simp only [map_inv] at ht
  exact matrix_lift hc co inj detect (D.collapse g hg) ht

end Slopes

end BUFM.PositiveBG.SignedSatake.Reflection
end

end


-- FiniteSubgroupGenerators
section



/-! # A simple quotient above a prescribed proper invariant subspace -/

noncomputable section
namespace BUFM.Jacquet.Factors
open Module
open scoped Classical
universe u
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000
set_option linter.unusedSectionVars false
variable {F V H : Type u} [Field F] [AddCommGroup V] [Module F V] [Group H]
  {r : H →* End F V} {x y : V}

def GeneratedByFinite (r : H →* End F V) : Prop :=
  ∃ s : Set V, s.Finite ∧ ∀ U : Submodule F V, Stable r U → s ⊆ U → U = ⊤

theorem Simple.restrict (h : Simple r) (hx : x ≠ 0) (B : Subgroup H) (K : Set H)
    (hf : (Set.image (fun g ↦ r g x) K).Finite)
    (hi : ∀ g : H, ∃ p : B, ∃ k ∈ K, p.val * k = g) :
    GeneratedByFinite (r.comp B.subtype) := by
  refine ⟨_,hf,fun U hu he ↦ ?_⟩
  apply top_unique
  rw [← h.cyclic hx]
  apply Submodule.span_le.mpr
  rintro _ ⟨g,rfl⟩
  obtain ⟨p,k,hk,rfl⟩ := hi g
  change r (p.val * k) x ∈ U
  rw [map_mul,End.mul_apply]
  exact hu p _ (he ⟨k,hk,rfl⟩)

theorem chain_contains {s : Set V} (hs : s.Finite)
    {C : Set (Submodule F V)} (hne : C.Nonempty)
    (hC : DirectedOn (· ≤ ·) C) (hc : s ⊆ (↑(sSup C) : Set V)) :
    ∃ M ∈ C, s ⊆ (M : Set V) := by
  induction s,hs using Set.Finite.induction_on with
  | empty =>
    obtain ⟨M,hM⟩ := hne
    exact ⟨M,hM,Set.empty_subset _⟩
  | @insert v s _ _ ih =>
    obtain ⟨a,ha⟩ := Set.insert_subset_iff.mp hc
    obtain ⟨M,hM,hm⟩ := (Submodule.mem_sSup_of_directed hne hC).mp a
    obtain ⟨N,hN,hn⟩ := ih ha
    obtain ⟨U,hU,h₁,h₂⟩ := hC M hM N hN
    exact ⟨U,hU,Set.insert_subset_iff.mpr ⟨h₁ hm,fun z hz ↦ h₂ (hn hz)⟩⟩

theorem GeneratedByFinite.above (hf : GeneratedByFinite r)
    {B : Submodule F V} (hB : Stable r B) (hne : B ≠ ⊤) :
    ∃ M : Submodule F V, B ≤ M ∧ Maximal (fun M ↦ Stable r M ∧ M ≠ ⊤) M := by
  obtain ⟨s,hs,hg⟩ := hf
  let P := {M | Stable r M ∧ M ≠ ⊤}
  apply zorn_le_nonempty₀ P _ B ⟨hB,hne⟩
  intro C hC hc a ha
  refine ⟨sSup C,⟨?_,?_⟩,fun _ hm ↦ le_sSup hm⟩
  · intro g x hx
    obtain ⟨M,hM,hm⟩ := (Submodule.mem_sSup_of_directed ⟨a,ha⟩ hc.directedOn).mp hx
    exact le_sSup hM ((hC hM).1 g _ hm)
  · intro e
    obtain ⟨M,hM,hm⟩ := chain_contains hs ⟨a,ha⟩ hc.directedOn
      (by rw [e]; exact fun _ _ ↦ Submodule.mem_top)
    exact (hC hM).2 (hg _ (hC hM).1 hm)

end BUFM.Jacquet.Factors
end

end


-- NormalizedQuotient
section



/-! # Normalized action on a quotient by a maximal invariant subspace -/

noncomputable section
namespace BUFM.Jacquet.Factors
open Module
open scoped Classical
universe u
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000
set_option linter.unusedSectionVars false
variable {F V H : Type u} [Field F] [AddCommGroup V] [Module F V] [Group H]
  {r : H →* End F V} {x y : V}

variable {M : Submodule F V}

def quotient (h : Stable r M) : H →* End F (V ⧸ M) where
  toFun g := M.mapQ M (r g) (fun _ hx ↦ h g _ hx)
  map_one' := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := M.mkQ_surjective y
    change M.mkQ (r 1 x) = _
    rw [map_one,End.one_apply]
    rfl
  map_mul' a b := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := M.mkQ_surjective y
    change M.mkQ (r (a*b) x) = _
    rw [map_mul,End.mul_apply]
    rfl

theorem quotient_simple (h : Maximal (fun M ↦ Stable r M ∧ M ≠ ⊤) M) :
    Simple (quotient h.1.1) := by
  intro U hu
  let N := U.comap M.mkQ
  have hs : Stable r N := fun g x hx ↦ hu g (M.mkQ x) hx
  have hle : M ≤ N := by
    intro x hx
    change M.mkQ x ∈ U
    rw [show M.mkQ x = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hx]
    exact U.zero_mem
  by_cases e : N = ⊤
  · right
    apply top_unique
    intro y _
    obtain ⟨x,rfl⟩ := M.mkQ_surjective y
    exact (show x ∈ N by rw [e]; trivial)
  · left
    apply eq_bot_iff.mpr
    intro y hy
    obtain ⟨x,rfl⟩ := M.mkQ_surjective y
    exact (Submodule.mem_bot _).mpr ((Submodule.Quotient.mk_eq_zero M).mpr
      (h.2 ⟨hs,e⟩ hle (show x ∈ N from hy)))

theorem proper (hne : M ≠ ⊤) : Nontrivial (V ⧸ M) := by
  by_contra hh
  apply hne
  apply top_unique
  intro x _
  exact (Submodule.Quotient.mk_eq_zero _).mp ((not_nontrivial_iff_subsingleton.mp hh).elim _ _)

variable {J : Type u} [Group J]

def normalize (r : H →* End F V) (j : J →* H) (χ : H →* Fˣ) : J →* End F V where
  toFun g := ((χ (j g))⁻¹ : Fˣ).val • r (j g)
  map_one' := by simp
  map_mul' a b := by
    apply LinearMap.ext
    intro y
    simp only [map_mul,mul_inv_rev,Units.val_mul,LinearMap.smul_apply,End.mul_apply,map_smul]
    rw [smul_smul,mul_comm]

theorem unscale (r : H →* End F V) (j : J →* H) (χ : H →* Fˣ) (g : J) (x : V) :
    r (j g) x = (χ (j g)).val • normalize r j χ g x := by
  change _ = _ • (((χ (j g))⁻¹ : Fˣ).val • r (j g) x)
  rw [smul_smul,Units.mul_inv,one_smul]

theorem normalized_simple (h : Simple r) (j : J →* H) (χ : H →* Fˣ) (L : H →* J)
    (he : ∀ p x, r p x = r (j (L p)) x) : Simple (normalize r j χ) := by
  intro U hu
  apply h
  intro g x hx
  rw [he,unscale r j χ]
  exact U.smul_mem _ (hu _ x hx)

end BUFM.Jacquet.Factors
end

end


-- LeviQuotient
section



/-! # A normalized simple quotient for a split projection with nonzero coinvariants -/

noncomputable section
namespace BUFM.Jacquet.Factors
open Module
open scoped Classical
universe u
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000
set_option linter.unusedSectionVars false
variable {F V H : Type u} [Field F] [AddCommGroup V] [Module F V] [Group H]
  {r : H →* End F V} {x y : V}

variable {J : Type u} [Group J] {M : Submodule F V}

theorem quotient_descend (hM : Stable r M) (L : H →* J) (h : coinvKer r L.ker ≤ M)
    (a b : H) (he : L a = L b) (y : V ⧸ M) : quotient hM a y = quotient hM b y := by
  obtain ⟨x,rfl⟩ := M.mkQ_surjective y
  have hm : a*b⁻¹ ∈ L.ker := MonoidHom.mem_ker.mpr (by rw [map_mul,map_inv,he,mul_inv_cancel])
  change M.mkQ (r a x) = M.mkQ (r b x)
  refine (Submodule.Quotient.eq M).mpr (h (Submodule.subset_span ⟨⟨a*b⁻¹,hm⟩,r b x,?_⟩))
  change _ = r (a*b⁻¹) (r b x) - r b x
  rw [← End.mul_apply,← map_mul,inv_mul_cancel_right]

theorem simple_piece (hf : GeneratedByFinite r) (L : H →* J)
    (j : J →* H) (hj : ∀ g, L (j g) = g)
    (χ : H →* Fˣ) (hχ : ∀ g, χ (j (L g)) = χ g)
    (hne : coinvKer r L.ker ≠ ⊤) :
    ∃ M : Submodule F V, Nontrivial (V ⧸ M) ∧ ∃ s : J →* End F (V ⧸ M),
      Simple s ∧ ∀ g v, M.mkQ (r g v) = (χ g).val • s (L g) (M.mkQ v) := by
  have hs : Stable r (coinvKer r L.ker) := by
    intro g v hv
    exact Torus.stable (by rw [Subgroup.normalizer_eq_top]; trivial) hv
  obtain ⟨M,hle,hm⟩ := hf.above hs hne
  let t := quotient hm.1.1
  have ht (g w) : t g w = t (j (L g)) w :=
    quotient_descend hm.1.1 L hle _ _ (hj _).symm w
  refine ⟨M,proper hm.1.2,normalize t j χ,normalized_simple (quotient_simple hm) j χ L ht,?_⟩
  intro g v
  change t g (M.mkQ v) = _
  rw [ht,unscale t j χ,hχ]

end BUFM.Jacquet.Factors
end

end


-- SpecialLinearDifferential
section






/-! # Reading the nilpotent operator from the upper unipotent differential -/
noncomputable section
namespace BUFM.PositiveBG.DeligneSL
open Matrix
universe u
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 380000
abbrev Two := Matrix.SpecialLinearGroup (Fin 2) ℂ

def upper (z : ℂ) : Two := ⟨!![1,z;0,1],by simp [Matrix.det_fin_two]⟩
def torus (a : ℂˣ) : Two := ⟨!![a.val,0;0,a.inv],by simp [Matrix.det_fin_two]⟩

variable {G H : Type u} [Group G] [Group H] {n : ℕ}
    {φ : G × Two →* Matrix.GeneralLinearGroup (Fin n) ℂ} {ψ : H × Two →* Matrix.GeneralLinearGroup (Fin n) ℂ}
    {N M : Matrix (Fin n) (Fin n) ℂ}

def Differential (φ : G × Two →* Matrix.GeneralLinearGroup (Fin n) ℂ) (N : Matrix (Fin n) (Fin n) ℂ) :=
  ∀ i j, HasDerivAt (fun z : ℂ ↦ (φ (1, upper z)).val i j) (N i j) 0

theorem nilpotent_map (hφ : Differential φ N) (hψ : Differential ψ M)
    (S : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (he : ∀ t, φ (1,t) * S = S * ψ (1,t)) : N * S.val = S.val * M := by
  apply Matrix.ext
  intro i j
  have hl : HasDerivAt (fun z : ℂ ↦ ((φ (1,upper z)).val * S.val) i j) ((N * S.val) i j) 0 := by
    simp only [Matrix.mul_apply]
    exact HasDerivAt.sum fun k _ ↦ (hφ i k).mul_const _
  have hr : HasDerivAt (fun z : ℂ ↦ (S.val * (ψ (1,upper z)).val) i j) ((S.val * M) i j) 0 := by
    simp only [Matrix.mul_apply]
    exact HasDerivAt.sum fun k _ ↦ (hψ k j).const_mul _
  have hf : (fun z : ℂ ↦ ((φ (1,upper z)).val * S.val) i j) =
      (fun z : ℂ ↦ (S.val * (ψ (1,upper z)).val) i j) :=
    funext fun z ↦ congrArg (fun w : Matrix.GeneralLinearGroup (Fin n) ℂ ↦ w.val i j) (he (upper z))
  rw [hf] at hl
  exact hl.unique hr

end BUFM.PositiveBG.DeligneSL
end
end


-- DeligneGenerators
section






/-! # Two tests for the algebraic factor of a Weil parameter
A polynomial action that intertwines the integral upper generator
intertwines its powers. Together with the Weyl element the whole
upper root subgroup generates the special linear group. -/
noncomputable section
namespace BUFM.PositiveBG.DeligneSL
open Matrix
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 395000

def reflection : Two := ⟨!![0,-1;1,0],by simp [Matrix.det_fin_two]⟩

theorem upper_sum (x y : ℂ) : upper (x+y) = upper x * upper y := by
  apply Subtype.ext
  change !![(1:ℂ),x+y;0,1] = !![1,x;0,1] * !![1,y;0,1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,add_comm]

theorem upper_nat (a : ℕ) : upper (a:ℂ) = upper 1 ^ a := by
  induction a with
  | zero =>
    rw [Nat.cast_zero,pow_zero]
    apply Subtype.ext
    change !![(1:ℂ),0;0,1] = (1 : Matrix (Fin 2) (Fin 2) ℂ)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]
  | succ a h => rw [Nat.cast_succ,upper_sum,h,pow_succ]

theorem cell (A : Two) (hc : A.val 1 0 ≠ 0) :
    A = upper ((A.val 0 0 + 1) / A.val 1 0) * reflection *
       upper (A.val 1 0) * reflection * upper ((A.val 1 1 + 1) / A.val 1 0) := by
  have hd := A.prop
  rw [Matrix.det_fin_two] at hd
  apply Subtype.ext
  change A.val =
    !![(1:ℂ),(A.val 0 0 + 1) / A.val 1 0;0,1] * !![0,-1;1,0] *
    !![1,A.val 1 0;0,1] * !![0,-1;1,0] * !![1,(A.val 1 1 + 1) / A.val 1 0;0,1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
  all_goals field_simp
  all_goals first | ring1 | linear_combination -hd | linear_combination hd

theorem by_generators {B : Type*} [Group B] (f g : Two →* B) (S : B)
    (hu : ∀ z, f (upper z) * S = S * g (upper z))
    (hw : f reflection * S = S * g reflection) :
    ∀ A, f A * S = S * g A := by
  have mul : ∀ {a b}, f a * S = S * g a → f b * S = S * g b →
      f (a*b) * S = S * g (a*b) := by
    intro a b ha hb
    rw [map_mul,map_mul,mul_assoc,hb,← mul_assoc,ha,mul_assoc]
  have openCell (a : Two) (h : a.val 1 0 ≠ 0) : f a * S = S * g a := by
    rw [cell a h]
    exact mul (mul (mul (mul (hu _) hw) (hu _)) hw) (hu _)
  intro A
  by_cases hc : A.val 1 0 = 0
  · have h : (reflection * A).val 1 0 ≠ 0 := by
      change (!![(0:ℂ),-1;1,0] * A.val) 1 0 ≠ 0
      simp only [Matrix.mul_apply,Fin.sum_univ_two]
      have hd := A.prop
      rw [Matrix.det_fin_two,hc,mul_zero,sub_zero] at hd
      have hn : A.val 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hd
      simpa using hn
    have e := openCell _ h
    rw [map_mul,map_mul,mul_assoc,← mul_assoc S,← hw,mul_assoc] at e
    exact mul_left_cancel e
  exact openCell A hc

end BUFM.PositiveBG.DeligneSL
end

end


-- DelignePolynomial
section




/-! # Polynomial continuation of the integral unipotent test -/

noncomputable section
namespace BUFM.PositiveBG.DeligneSL
open Matrix Polynomial
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 455000

theorem upper_entry (i : Fin 2 × Fin 2) :
    ∃ q : ℂ[X], ∀ z : ℂ, q.eval z = (upper z).val i.1 i.2 := by
  obtain ⟨i,j⟩ := i
  fin_cases i <;> fin_cases j
  · exact ⟨1,fun _ ↦ eval_one⟩
  · exact ⟨X,fun _ ↦ eval_X⟩
  · exact ⟨0,fun _ ↦ eval_zero⟩
  · exact ⟨1,fun _ ↦ eval_one⟩

theorem upper_polynomial (p : MvPolynomial (Fin 2 × Fin 2) ℂ) :
    ∃ q : ℂ[X], ∀ z : ℂ, q.eval z =
      MvPolynomial.eval (fun i ↦ (upper z).val i.1 i.2) p := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨C a,fun z ↦ by rw [eval_C,MvPolynomial.eval_C]⟩
  | add p q hp hq =>
      obtain ⟨u,hu⟩ := hp
      obtain ⟨v,hv⟩ := hq
      exact ⟨u+v,fun z ↦ by rw [eval_add,hu,hv,map_add]⟩
  | mul_X p i hp =>
      obtain ⟨u,hu⟩ := hp
      obtain ⟨v,hv⟩ := upper_entry i
      exact ⟨u*v,fun z ↦ by rw [eval_mul,hu,hv,map_mul,MvPolynomial.eval_X]⟩

theorem continue_nat (P Q : ℂ[X]) (h : ∀ a : ℕ, P.eval (a:ℂ) = Q.eval (a:ℂ)) :
    ∀ z : ℂ, P.eval z = Q.eval z := by
  have hinf := Set.infinite_range_of_injective (Nat.cast_injective (R:=ℂ))
  have he := P.eq_of_infinite_eval_eq Q (hinf.mono (by
    rintro _ ⟨a,rfl⟩
    exact h a))
  rw [he]
  exact fun _ ↦ rfl

variable {n : ℕ} {G H : Type*} [Group G] [Group H]

def factor (φ : G × Two →* GL (Fin n) ℂ) : Two →* GL (Fin n) ℂ where
  toFun t := φ (1,t)
  map_one' := map_one φ
  map_mul' a b := by rw [← map_mul]; simp

def regular (f : Two →* GL (Fin n) ℂ) : Prop :=
  ∀ i j, ∃ p : MvPolynomial (Fin 2 × Fin 2) ℂ, ∀ t : Two,
    (f t).val i j = MvPolynomial.eval (fun k ↦ t.val k.1 k.2) p

theorem along {f : Two →* GL (Fin n) ℂ} (hf : regular f) (i j : Fin n) :
    ∃ p : ℂ[X], ∀ z : ℂ, p.eval z = (f (upper z)).val i j := by
  obtain ⟨q,hq⟩ := hf i j
  obtain ⟨p,hp⟩ := upper_polynomial q
  exact ⟨p,fun z ↦ (hp z).trans (hq _).symm⟩

theorem all_upper {f g : Two →* GL (Fin n) ℂ} (hf : regular f) (hg : regular g)
    (S : GL (Fin n) ℂ) (h : f (upper 1) * S = S * g (upper 1)) :
    ∀ z : ℂ, f (upper z) * S = S * g (upper z) := by
  have hn : ∀ a : ℕ, f (upper (a:ℂ)) * S = S * g (upper (a:ℂ)) := by
    intro a
    rw [upper_nat,map_pow,map_pow]
    induction a with
    | zero => rw [pow_zero,pow_zero,one_mul,mul_one]
    | succ a ih => rw [pow_succ,pow_succ,mul_assoc,h,← mul_assoc,ih,mul_assoc]
  intro z
  apply Units.ext
  apply Matrix.ext
  intro i j
  choose P hP using fun k ↦ along hf i k
  choose Q hQ using fun k ↦ along hg k j
  let A : ℂ[X] := ∑ k, P k * C (S.val k j)
  let B : ℂ[X] := ∑ k, C (S.val i k) * Q k
  have ha (x : ℂ) : A.eval x = (f (upper x) * S).val i j := by
    simp only [A,eval_finset_sum,eval_mul,eval_C,hP,Units.val_mul,Matrix.mul_apply]
  have hb (x : ℂ) : B.eval x = (S * g (upper x)).val i j := by
    simp only [B,eval_finset_sum,eval_mul,eval_C,hQ,Units.val_mul,Matrix.mul_apply]
  rw [← ha,← hb]
  exact continue_nat A B (fun a ↦ by rw [ha,hb,hn]) z

theorem two_tests {φ : G × Two →* GL (Fin n) ℂ} {ψ : H × Two →* GL (Fin n) ℂ}
    (hφ : regular (factor φ)) (hψ : regular (factor ψ)) (S : GL (Fin n) ℂ)
    (hu : φ (1,upper 1) * S = S * ψ (1,upper 1))
    (hw : φ (1,reflection) * S = S * ψ (1,reflection)) :
    ∀ t, φ (1,t) * S = S * ψ (1,t) :=
  by_generators _ _ S (all_upper hφ hψ S hu) hw

end BUFM.PositiveBG.DeligneSL
end

end


-- EtaleDiagonal
section




/-! # One finite expression for the diagonal of a finite unramified algebra -/
noncomputable section
namespace BUFM.OpenLine
open Set Topology Filter 
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 390000
open scoped TensorProduct
variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]

structure Diagonal (R : Type u) (A : Type v) [CommRing R] [CommRing A] [Algebra R A] where
  pairs : Finset (A × A)
  unit : ∑ q ∈ pairs, q.1 * q.2 = 1
  annihilate : ∀ a : A, ((1:A) ⊗ₜ[R] a - a ⊗ₜ[R] (1:A)) *
    (∑ q ∈ pairs, q.1 ⊗ₜ[R] q.2) = 0

theorem diagonal (R : Type u) (A : Type v) [CommRing R] [CommRing A] [Algebra R A]
    [Module.Finite R A] [Algebra.FormallyUnramified R A] : Nonempty (Diagonal R A) := by
  obtain ⟨t,h,k⟩ := Algebra.FormallyUnramified.iff_exists_tensorProduct.mp
    (inferInstance : Algebra.FormallyUnramified R A)
  obtain ⟨s,rfl⟩ := TensorProduct.exists_finset t
  exact ⟨s,by simpa only [map_sum,Algebra.TensorProduct.lmul'_apply_tmul] using k,h⟩

namespace Diagonal
variable (D : Diagonal R A) {B : Type w} [CommRing B]

def value (x y : A →+* B) : B := ∑ q ∈ D.pairs, x q.1 * y q.2

theorem same (x : A →+* B) : D.value x x = 1 := by
  simpa only [value,map_sum,map_mul,map_one] using congrArg x D.unit

theorem relation (x y : A →+* B)
    (h : ∀ r : R, x (algebraMap R A r) = y (algebraMap R A r)) (a : A) :
    (y a - x a) * D.value x y = 0 := by
  letI := (x.comp (algebraMap R A)).toAlgebra
  let f : A →ₐ[R] B := ⟨x,fun _ ↦ rfl⟩
  let g : A →ₐ[R] B := ⟨y,fun r ↦ (h r).symm⟩
  let φ := Algebra.TensorProduct.lift f g fun _ _ ↦ Commute.all _ _
  have ha := congrArg φ (D.annihilate a)
  simp only [φ,map_mul,map_sub,map_zero,Algebra.TensorProduct.lift_tmul,map_one,map_sum,
    one_mul,mul_one] at ha
  exact ha

theorem diff {x y : A →+* ℂ}
    (h : ∀ r : R, x (algebraMap R A r) = y (algebraMap R A r)) (hne : x ≠ y) :
    D.value x y = 0 := by
  by_contra hn
  apply hne
  exact RingHom.ext fun a ↦ (sub_eq_zero.mp ((mul_eq_zero.mp (D.relation x y h a)).resolve_right hn)).symm

theorem continuous {X : Type w} [TopologicalSpace X] (f : X → A →+* ℂ)
    (hc : ∀ a, Continuous fun x ↦ f x a) :
    Continuous (fun z : X × X ↦ D.value (f z.1) (f z.2)) :=
  continuous_finset_sum _ fun q _ ↦ ((hc q.1).comp continuous_fst).mul ((hc q.2).comp continuous_snd)

include D in
theorem local_inj {X Y : Type*} [TopologicalSpace X] (p : X → Y) (f : X → A →+* ℂ)
    (hf : Function.Injective f) (hc : ∀ a, Continuous fun x ↦ f x a)
    (he : ∀ x y, p x = p y → ∀ r, f x (algebraMap R A r) = f y (algebraMap R A r)) (x : X) :
    ∃ U ∈ 𝓝 x, InjOn p U := by
  have hs : ∀ᶠ z : X × X in 𝓝 (x,x), D.value (f z.1) (f z.2) ≠ 0 :=
    (D.continuous f hc).continuousAt.eventually_ne (by exact (D.same _).trans_ne one_ne_zero)
  rw [nhds_prod_eq] at hs
  obtain ⟨U,hU,V,hV,hw⟩ := mem_prod_iff.mp hs
  refine ⟨U ∩ V,inter_mem hU hV,fun {a} ha {b} hb hab ↦ hf ?_⟩
  by_contra hn
  exact hw (show (a,b) ∈ U ×ˢ V from ⟨ha.1,hb.2⟩) (D.diff (he a b hab) hn)
end Diagonal

end BUFM.OpenLine
end

end


-- EtaleDifferences
section




/-! # Divided differences of algebraic functions in a continuous branch -/
noncomputable section
namespace BUFM.OpenLine
open Set Topology Filter 
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 390000
variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]

namespace Diagonal
variable (D : Diagonal R A)

theorem map {B S : Type*} [CommRing B] [CommRing S] (x y : A →+* B) (f : B →+* S) :
    f (D.value x y) = D.value (f.comp x) (f.comp y) := by
  simp only [value,map_sum,map_mul,RingHom.comp_apply]

theorem divided {B : Type*} [CommRing B] (x y : A →+* B)
    (δ : B) (h : ∀ r : R, δ ∣ y (algebraMap R A r) - x (algebraMap R A r)) (a : A) :
    δ ∣ (y a - x a) * D.value x y := by
  let J : Ideal B := Ideal.span {δ}
  let q := Ideal.Quotient.mk J
  have he : ∀ r, q.comp x (algebraMap R A r) = q.comp y (algebraMap R A r) :=
    fun r ↦ (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (h r))).symm
  apply Ideal.mem_span_singleton.mp
  apply (Ideal.Quotient.eq_zero_iff_mem (I:=J)).mp
  rw [map_mul,map_sub,D.map]
  exact D.relation _ _ he a

variable {X : Type w} [TopologicalSpace X] (P : C(X,ℂ)) (F : A →+* C(X,ℂ))

def atPoint (x : X) : A →+* ℂ := (ContinuousMap.evalAlgHom ℂ ℂ x).toRingHom.comp F

def scalar (z : ℂ) : C(X,ℂ) := algebraMap ℂ C(X,ℂ) z

include D in
theorem factor (x : X)
    (h : ∀ r, P - scalar (P x) ∣ F (algebraMap R A r) - scalar (F (algebraMap R A r) x))
    (a : A) : ∃ g u : C(X,ℂ), u x = 1 ∧
      ∀ y, (F a y - F a x) * u y = (P y - P x) * g y := by
  let c := (algebraMap ℂ C(X,ℂ)).comp (atPoint F x)
  obtain ⟨g,hg⟩ := D.divided c F (P - scalar (P x)) h a
  refine ⟨g,D.value c F,?_,fun y ↦ DFunLike.congr_fun hg y⟩
  let ev := (ContinuousMap.evalAlgHom ℂ ℂ x).toRingHom
  exact (D.map c F ev).trans (D.same (atPoint F x))

include D in
theorem analytic {z : ℂ} {σ : ℂ → X} (hs : ContinuousAt σ z)
    (hp : ∀ᶠ w in 𝓝 z, P (σ w) = w)
    (h : ∀ r, P - scalar (P (σ z)) ∣
      F (algebraMap R A r) - scalar (F (algebraMap R A r) (σ z))) (a : A) :
    DifferentiableAt ℂ (fun w ↦ F a (σ w)) z := by
  obtain ⟨g,u,hu,he⟩ := D.factor P F (σ z) h a
  have ug : ContinuousAt (u ∘ σ) z := u.continuous.continuousAt.comp hs
  have uh : (u ∘ σ) z ≠ 0 := hu.trans_ne one_ne_zero
  refine (show HasDerivAt (fun w ↦ F a (σ w)) (g (σ z) / u (σ z)) z from ?_).differentiableAt
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply Tendsto.congr' _ (((g.continuous.continuousAt.comp hs).div ug uh).continuousWithinAt
    (s:={z}ᶜ))
  filter_upwards [self_mem_nhdsWithin,hp.filter_mono nhdsWithin_le_nhds,
    (ug.eventually_ne uh).filter_mono nhdsWithin_le_nhds] with w hw h₁ h₂
  rw [slope_def_field]
  apply (div_eq_div_iff h₂ (sub_ne_zero.mpr hw)).mpr
  rw [mul_comm,mul_comm (F a (σ w) - _)]
  have H := he (σ w)
  rw [h₁,hp.self_of_nhds] at H
  exact H.symm.trans (mul_comm _ _)
end Diagonal

end BUFM.OpenLine
end

end
