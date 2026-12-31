import CoreBatch10884
import CoreBatch10362
import CoreBatch00615


-- AllWeilPowers
section


/-! # Common powers modulo the image of inertia at every Weil element -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open Matrix Module Reduction Primes Completions
open PlaceRing PlaceRing.LocalWeil Isobaric LocalComparison.WD.SingleLift
open Isobaric.FrobeniusPart
open scoped Classical
universe u v
set_option maxHeartbeats 5100000
set_option synthInstance.maxHeartbeats 600000
namespace Parameter
variable {K : Type u} [Field K] [NumberField K] {z : Frobenius K}
    {R₁ : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity R₁}
    {n : ℕ} {D : Parameter z n}


theorem degree_lift (g : group z) :
    ∃ a : ℤ, ∀ m : ℕ, ∃ i : inertia z.w,
      LocalWeil.incl z i = (g^m)⁻¹ * (((frob z)⁻¹)^a)^m := by
  let I := (LocalWeil.incl z).range
  letI : I.Normal := by
    constructor
    rintro _ ⟨x,rfl⟩ h
    exact conjugate_inertia h x
  let q := QuotientGroup.mk' I
  let H := (Subgroup.zpowers (q (frob z)⁻¹)).comap q
  have hs : g ∈ H := by
    apply generated
    · intro i
      change q (LocalWeil.incl z i) ∈ Subgroup.zpowers _
      have hi : q (LocalWeil.incl z i) = 1 := QuotientGroup.eq_one_iff _ |>.mpr ⟨i,rfl⟩
      rw [hi]
      exact one_mem _
    exact Subgroup.mem_zpowers _
  obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp
    (show q g ∈ Subgroup.zpowers (q (frob z)⁻¹) from hs)
  refine ⟨k,fun m ↦ ?_⟩
  change (g ^ m)⁻¹ * (((frob z)⁻¹)^k)^m ∈ I
  apply (QuotientGroup.eq_one_iff _).mp
  change q _ = 1
  rw [map_mul,map_inv,map_pow,map_pow,map_zpow,hk,inv_mul_cancel]

theorem finite_inertia (D : Parameter z n) :
    (Set.range (D.r.comp (LocalWeil.incl z))).Finite := by
  letI : CompactSpace (inertia z.w) := compact_inertia _
  exact D.lc.range_finite

theorem commensurate (D : Parameter z n) (g : group z) :
    ∃ (a : ℤ) (m : ℕ), m ≠ 0 ∧ (D.r g)^m = (D.r ((frob z)⁻¹ ^ a))^m := by
  obtain ⟨a,ha⟩ := degree_lift g
  refine ⟨a,common_power (D.finite_inertia.subset ?_)⟩
  rintro _ ⟨m,rfl⟩
  obtain ⟨i,hi⟩ := ha m
  exact ⟨i,by rw [MonoidHom.comp_apply,hi,map_mul,map_inv,map_pow,map_pow]⟩

end Parameter
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
end

end


-- AllWeilSemisimple
section


/-! # Semisimplicity at all elements of the Weil group -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open Matrix Module Reduction Primes Completions
open PlaceRing PlaceRing.LocalWeil Isobaric LocalComparison.WD.SingleLift
open Isobaric.FrobeniusPart
open scoped Classical
universe u v
set_option maxHeartbeats 5100000
set_option synthInstance.maxHeartbeats 600000
namespace Parameter
variable {K : Type u} [Field K] [NumberField K] {z : Frobenius K}
    {R₁ : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity R₁}
    {n : ℕ} {D : Parameter z n}


section Cyclic
variable {F : Type v} {G : Type u} [Field F] [CharZero F] [Group G]
    {r : G →* Matrix (Fin n) (Fin n) F} {t : G}

theorem inverse_semisimple (ht : Module.End.IsSemisimple (toLin' (r t))) :
    Module.End.IsSemisimple (toLin' (r t⁻¹)) := by
  let e := Matrix.toLinAlgEquiv' (R:=F) (n:=Fin n)
  let A := Algebra.adjoin F ({e (r t)} : Set (Module.End F (Fin n → F)))
  let x : A := ⟨e (r t),Algebra.self_mem_adjoin_singleton _ _⟩
  let f := LinearMap.mul F A x
  have he (y : A) : e (r t⁻¹) * (f y).val = y.val := by
    change e (r t⁻¹) * (e (r t) * y.val) = y.val
    rw [← mul_assoc,← map_mul,← map_mul,inv_mul_cancel,map_one,map_one,one_mul]
  have hi : Function.Injective f := by
    intro y w h
    apply Subtype.ext
    rw [← he y,h,he]
  obtain ⟨y,hy⟩ := LinearMap.surjective_of_injective (f:=f) hi (1 : A)
  have h := he y
  rw [hy] at h
  change e (r t⁻¹) * 1 = y.val at h
  rw [mul_one] at h
  exact ht.of_mem_adjoin_singleton (show e (r t⁻¹) ∈ A by rw [h]; exact y.property)

theorem cyclic_semisimple (ht : Module.End.IsSemisimple (toLin' (r t))) (a : ℤ) :
    Module.End.IsSemisimple (toLin' (r (t^a))) := by
  let e := Matrix.toLinAlgEquiv' (R:=F) (n:=Fin n)
  change Module.End.IsSemisimple (e (r (t ^ a)))
  cases a with
  | ofNat i =>
    rw [Int.ofNat_eq_coe,zpow_natCast,map_pow,map_pow]
    exact ht.pow _
  | negSucc i =>
    rw [Int.negSucc_eq,_root_.zpow_neg,← Nat.cast_one (R:=ℤ),← Nat.cast_add,zpow_natCast,← inv_pow,map_pow,map_pow]
    exact (inverse_semisimple ht).pow _
end Cyclic

theorem every_semisimple (hd : D.FrobeniusSemisimple) (g : group z) :
    Module.End.IsSemisimple (toLin' (D.r g).val) := by
  let r := (Units.coeHom _).comp D.r
  obtain ⟨a,m,hm,he⟩ := D.commensurate g
  let e := Matrix.toLinAlgEquiv' (R:=ℂ) (n:=Fin n)
  let X := Units.map e.toMonoidHom (D.r g)
  apply semisimple_root X hm
  change Module.End.IsSemisimple ((e (D.r g).val)^m)
  rw [← map_pow,← Units.val_pow_eq_pow_val,he,Units.val_pow_eq_pow_val,map_pow]
  exact (cyclic_semisimple (r:=r) (t:=(frob z)⁻¹) hd a).pow m

theorem semisimple_iff_every (D : Parameter z n) :
    D.FrobeniusSemisimple ↔ ∀ g, Module.End.IsSemisimple (toLin' (D.r g).val) :=
  ⟨fun h ↦ every_semisimple h,fun h ↦ h (frob z)⁻¹⟩

end Parameter
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
end

end


-- WeilCovariance
section


/-! # The full Weil–Deligne covariance and the published parameter space -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open Matrix Module Reduction Primes Completions
open PlaceRing PlaceRing.LocalWeil Isobaric LocalComparison.WD.SingleLift
open Isobaric.FrobeniusPart
open scoped Classical
universe u v
set_option maxHeartbeats 5100000
set_option synthInstance.maxHeartbeats 600000
namespace Parameter
variable {K : Type u} [Field K] [NumberField K] {z : Frobenius K}
    {R₁ : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity R₁}
    {n : ℕ} {D : Parameter z n}


def degreeScalar (R : LocalWeil.Reciprocity R₁) (z : Frobenius K) :
    group z →* ℂˣ where
  toFun g := (Units.mk0 (Primes.norm z.v : ℂ) (by
    exact_mod_cast (Nat.zero_lt_of_lt (positive_norm z.v)).ne')) ^ exponentAt R z g
  map_one' := by
    have h : exponentAt R z 1 = 0 := by rw [exponentAt,map_one,(panelVal z.v).one]
    rw [h,zpow_zero]
  map_mul' g h := by rw [exponentAt_mul,_root_.zpow_add]

def covariant (D : Parameter z n) (q : group z →* ℂˣ) : Subgroup (group z) where
  carrier := {g | D.N * (D.r g).val = (q g).val • ((D.r g).val * D.N)}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh
    simp only [Set.mem_setOf_eq,map_mul,Units.val_mul] at *
    rw [← Matrix.mul_assoc,hg,Matrix.smul_mul,Matrix.mul_assoc,hh,
      Matrix.mul_smul,smul_smul,Matrix.mul_assoc]
  inv_mem' := by
    intro g hg
    change D.N * (D.r g).val = (q g).val • ((D.r g).val * D.N) at hg
    have eq := congrArg (fun A ↦ (D.r g).inv * A * (D.r g).inv) hg
    dsimp only at eq
    rw [Matrix.mul_assoc,Matrix.mul_assoc,Units.val_inv,Matrix.mul_one,
      Matrix.mul_smul,← Matrix.mul_assoc,Units.inv_val,Matrix.one_mul,Matrix.smul_mul] at eq
    change D.N * (D.r g⁻¹).val = (q g⁻¹).val • ((D.r g⁻¹).val * D.N)
    rw [map_inv,map_inv]
    change D.N * (D.r g).inv = (q g).inv • ((D.r g).inv * D.N)
    rw [eq,smul_smul,Units.inv_val,one_smul]

theorem at_every_element (D : Parameter z n) (R : LocalWeil.Reciprocity R₁)
    (g : group z) : D.N * (D.r g).val =
      (degreeScalar R z g).val • ((D.r g).val * D.N) := by
  change g ∈ D.covariant (degreeScalar R z)
  apply generated
  · intro i
    have hu : degreeScalar R z (LocalWeil.incl z i) = 1 := by
      simp only [degreeScalar,MonoidHom.coe_mk,OneHom.coe_mk,exponentAt_inertia,zpow_zero]
    change D.N * _ = (degreeScalar R z (LocalWeil.incl z i)).val • _
    rw [hu,Units.val_one,one_smul]
    exact (D.onInertia i).eq.symm
  have he : (degreeScalar R z (frob z)⁻¹).val = (Primes.norm z.v : ℂ) := by
    simp [degreeScalar,exponentAt_geometric]
  change D.N * _ = (degreeScalar R z (frob z)⁻¹).val • _
  rw [he]
  exact LocalWD.Family.geometric_relation D D.onInertia z.frob

theorem conjugation (D : Parameter z n) (R : LocalWeil.Reciprocity R₁)
    (g : group z) : (D.r g).val * D.N * (D.r g).inv =
      (Primes.norm z.v : ℂ) ^ (-exponentAt R z g) • D.N := by
  let q := degreeScalar R z g
  have he : D.N * (D.r g).val = q.val • ((D.r g).val * D.N) :=
    D.at_every_element R g
  have ht : (D.r g).val * D.N = q.inv • (D.N * (D.r g).val) := by
    rw [he,smul_smul,q.inv_val,one_smul]
  rw [ht,Matrix.smul_mul,Matrix.mul_assoc,Units.val_inv,Matrix.mul_one,_root_.zpow_neg]
  change (q⁻¹).val • D.N = _
  simp [q,degreeScalar,Units.val_zpow_eq_zpow_val]

def Standard (R : LocalWeil.Reciprocity R₁) (D : Parameter z n) : Prop :=
  (Set.range (D.r.comp (LocalWeil.incl z))).Finite ∧
    IsNilpotent D.N ∧
    (∀ g, (D.r g).val * D.N * (D.r g).inv =
      (Primes.norm z.v : ℂ) ^ (-exponentAt R z g) • D.N) ∧
    ∀ g, Module.End.IsSemisimple (toLin' (D.r g).val)

theorem standard_iff (R : LocalWeil.Reciprocity R₁) (D : Parameter z n) (hn : 0 < n) :
    Standard R D ↔ D.FrobeniusSemisimple :=
  ⟨fun h ↦ (semisimple_iff_every D).mpr h.2.2.2,fun h ↦
    ⟨D.finite_inertia,⟨n,D.nil hn⟩,D.conjugation R,(semisimple_iff_every D).mp h⟩⟩

end Parameter
end BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
end

end


-- SmoothDetAction
section


/-! # A smooth character of the local multiplicative group on the determinant -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module Reduction PositiveBG PlaceRing
open LocalWeil SinglePlace.BaseChange.Satake.Cuspidal
open scoped Classical
universe u
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 650000
namespace LocalIndices.Roster.CMFactors
namespace FullComponents.LocalFactors.LocalSupport
open LocalSpace Jacquet.Parabolic LocalWD SupportMatching Control.Steinberg Jacquet.Rect
open LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous Constituents
open SinglePlace.Induction SinglePlace.Induction.FiniteUnits Infinity
variable {N : Type u} [Field N] [NumberField N] {b : Place N}
    {R₁ : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity R₁}
    {ι : Type u} [Fintype ι] [LinearOrder ι] {n : ℕ}


open SinglePlace.OrdinaryGrading
namespace LocalCharacter

def Smooth (b : Place N) (χ : (panel b).Fˣ →* ℂˣ) : Prop :=
  letI := (placeTopology b).top
  IsLocallyConstant χ

theorem from_class (b : Place N) (C : ClassChar N) :
    Smooth b (C.fin.comp (slot b)) := by
  letI := (placeTopology b).top
  letI := (placeTopology b).ring
  apply ScalarInertia.lc_from_open (DirectArtin.toField b) (DirectArtin.openUnits b)
  have e : ⇑((C.fin.comp (slot b)).comp (DirectArtin.toField b)) =
      C.fin ∘ (fun u : (O b)ˣ ↦ single b (onUnits b u)) := by
    funext u
    change C.fin (slot b ((panel b).unitEmbed (unitsCopy b u))) = _
    rw [slot_unit]
    rfl
  rw [e]
  exact C.smooth.comp_continuous (ScalarInertia.smooth_units_slot b)

def valuation (b : Place N) (a : ℂˣ) : (panel b).Fˣ →* ℂˣ where
  toFun x := a ^ (panelVal b).order x
  map_one' := by rw [(panelVal b).one,zpow_zero]
  map_mul' x y := by rw [(panelVal b).mul,_root_.zpow_add]

theorem unramified (b : Place N) (a : ℂˣ) : Smooth b (valuation b a) := by
  letI := (placeTopology b).top
  letI := (placeTopology b).ring
  apply ScalarInertia.lc_from_open (DirectArtin.toField b) (DirectArtin.openUnits b)
  have eq : ⇑((valuation b a).comp (DirectArtin.toField b)) = fun _ ↦ (1 : ℂˣ) := by
    funext u
    change a ^ (panelVal b).order ((panel b).unitEmbed (unitsCopy b u)) = _
    rw [Control.Panel.Place.Valuation.zero_units,zpow_zero]
  rw [eq]
  exact IsLocallyConstant.const _

variable (χ : (panel b).Fˣ →* ℂˣ)

def onDet (ι : Type u) [Fintype ι] [LinearOrder ι] :
    GL ι (panel b).F →* (ULift.{u} ℂ)ˣ :=
  (Units.map complexLift.toMonoidHom).comp (χ.comp GeneralLinearGroup.det)

theorem open_kernel (hχ : Smooth b χ) :
    letI := (placeTopology b).top
    letI := (placeTopology b).ring
    IsOpen ((onDet χ ι).ker : Set (GL ι (panel b).F)) := by
  letI := (placeTopology b).top
  letI := (placeTopology b).ring
  have hc : Continuous (GeneralLinearGroup.det : GL ι (panel b).F → (panel b).Fˣ) := by
    apply Units.continuous_iff.mpr
    have hd : Continuous (fun g : GL ι (panel b).F ↦ g.val.det) :=
      Units.continuous_val.matrix_det
    refine ⟨hd,?_⟩
    simp only [← map_inv]
    exact hd.comp continuous_inv
  exact ((IsLocallyConstant.comp_continuous hχ hc).comp
    (Units.map complexLift.toMonoidHom)).isOpen_fiber 1

def action (V : LocalSpace (panel b) ι) :
    GL ι (panel b).F →* Module.End (ULift.{u} ℂ) V.space where
  toFun g := (onDet χ ι g).val • V.r g
  map_one' := by rw [map_one,Units.val_one,one_smul,map_one]
  map_mul' g h := by
    rw [map_mul,map_mul,Units.val_mul,smul_mul_assoc,mul_smul_comm,smul_smul]

def tensor (V : LocalSpace (panel b) ι) : LocalSpace (panel b) ι :=
  ⟨V.space,action χ V⟩

theorem simple (hχ : Smooth b χ) {V : LocalSpace (panel b) ι} (hv : V.simple) :
    (tensor χ V).simple := by
  letI := (placeTopology b).top
  letI := (placeTopology b).ring
  refine ⟨hv.nonzero,?_,?_⟩
  · intro x
    obtain ⟨U,hU⟩ := hv.smooth x
    let H : OpenSubgroup (GL ι (panel b).F) :=
      ⟨(onDet χ ι).ker,open_kernel χ hχ⟩
    refine ⟨U ⊓ H,?_⟩
    intro g hg
    change (onDet χ ι g).val • V.r g x = x
    rw [show onDet χ ι g = 1 from hg.2,Units.val_one,one_smul,hU g hg.1]
  · intro A hA
    apply hv.simple
    intro g y hy
    have he := A.smul_mem ((onDet χ ι g)⁻¹).val (hA g y hy)
    change ((onDet χ ι g)⁻¹).val • (onDet χ ι g).val • V.r g y ∈ A at he
    rwa [smul_smul,← Units.val_mul,inv_mul_cancel,Units.val_one,one_smul] at he

end LocalCharacter

end FullComponents.LocalFactors.LocalSupport
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- OneLocalFormula
section


/-! # A single determinant twist formula on the forward local correspondence -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module Reduction PositiveBG PlaceRing
open LocalWeil SinglePlace.BaseChange.Satake.Cuspidal
open scoped Classical
universe u
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 650000
namespace LocalIndices.Roster.CMFactors
namespace FullComponents.LocalFactors.LocalSupport
open LocalSpace Jacquet.Parabolic LocalWD SupportMatching Control.Steinberg Jacquet.Rect
open LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous Constituents
open SinglePlace.Induction SinglePlace.Induction.FiniteUnits Infinity
variable {N : Type u} [Field N] [NumberField N] {b : Place N}
    {R₁ : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity R₁}
    {ι : Type u} [Fintype ι] [LinearOrder ι] {n : ℕ}


namespace LocalCharacter

def Law (R : LocalWeil.Reciprocity R₁) (A : SmoothAssignment b R) : Prop :=
  ∀ {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (V : LocalSpace (panel b) ι) (h : V.simple)
    (χ : (panel b).Fˣ →* ℂˣ) (hχ : Smooth b χ),
    let D := A.param V h
    let E := A.param (tensor χ V) (simple χ hχ h)
    ∃ S : GL (Fin (Fintype.card ι)) ℂ,
      (∀ g, (E.r g).val * S.val =
        S.val * ((χ ((R.atFrob (reference b)).toUnits g)).val • (D.r g).val)) ∧
      E.N * S.val = S.val * D.N

structure Forward (b : Place N) (R : LocalWeil.Reciprocity R₁)
    extends WeilAssignment b R where
  onto : ∀ {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (D : Parameter (reference b) (Fintype.card ι)), D.FrobeniusSemisimple →
      ∃ (V : LocalSpace (panel b) ι) (h : V.simple), (param V h).label = D.label
  injective : ∀ {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (V W : LocalSpace (panel b) ι) (h : V.simple) (h' : W.simple),
    (param V h).label = (param W h').label →
      ∃ e : V.space ≃ₗ[ULift.{u} ℂ] W.space, ∀ g x, e (V.r g x) = W.r g (e x)
  spherical : ∀ {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (V : LocalSpace (panel b) ι) (h : V.simple),
    HasFixed V.compact.act ↔ Parameter.LocalClass.spherical (param V h).label
  flags : ∀ (ι : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι],
    ∃ h : (ordinaryFlags b ι).simple,
      noSummand (param (ordinaryFlags b ι) h)
  character : Law R toWeilAssignment.smooth

theorem Law.shift {A : SmoothAssignment b R} (t : Law R A) [Nonempty ι]
    (V : LocalSpace (panel b) ι) (hV : V.simple) (a : ℂˣ) :
    (A.param (changeScalar V a) (changeScalar_simple hV a)).label =
      (unramShift R a (A.param V hV)).label := by
  obtain ⟨S,hS,hN⟩ := t V hV (valuation b a) (unramified b a)
  exact Parameter.same_label.mpr ⟨S,fun g ↦ Units.ext (hS g),hN⟩

def Forward.localDictionary (L : Forward b R) : LocalDictionary b R where
  toWeilAssignment := L.toWeilAssignment
  onto := L.onto
  injective := L.injective
  spherical := L.spherical
  flags := L.flags
  twist := fun V h a ↦ Law.shift (A:=L.toWeilAssignment.smooth) L.character V h a

structure Family.{a} {R₀ : ReciprocitySystem.{a}} (R₂ : LocalWeil.Reciprocity R₀) where
  atPlace : ∀ {F : Type a} [Field F] [NumberField F] (b : Place F), Forward b R₂

def Family.systems (D : Family R) : LocalDictionaries R where
  atPlace v := (D.atPlace v).localDictionary

def Compatible (T : Bijections R) : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] (v : Place F), Law R (T.atPlace v).toSmoothAssignment

theorem Family.compatible (D : Family R) : Compatible D.systems.flags.bijections :=
  fun v ↦ (D.atPlace v).character

end LocalCharacter

end FullComponents.LocalFactors.LocalSupport
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- LocalLanglandsClasses
section



/-! # The isomorphism classes in the local correspondence -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module Reduction PositiveBG PlaceRing
open LocalWeil SinglePlace.BaseChange.Satake.Cuspidal
open scoped Classical
universe u
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 650000
namespace LocalIndices.Roster.CMFactors
namespace FullComponents.LocalFactors.LocalSupport
open LocalSpace Jacquet.Parabolic LocalWD SupportMatching Control.Steinberg Jacquet.Rect
open LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous Constituents
open SinglePlace.Induction SinglePlace.Induction.FiniteUnits Infinity
variable {N : Type u} [Field N] [NumberField N] {b : Place N}
    {R₁ : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity R₁}
    {ι : Type u} [Fintype ι] [LinearOrder ι] {n : ℕ}


namespace LocalLanglands
open DefiniteCatalogue.Intrinsic.Spherical

abbrev Irreps (b : Place N) (ι : Type u) [Fintype ι] [LinearOrder ι] :=
  {V : LocalSpace (panel b) ι // V.simple}

def intertwining (b : Place N) (ι : Type u) [Fintype ι] [LinearOrder ι] :
    Setoid (Irreps b ι) where
  r V W := linkedSpaces (v:=b) V.val W.val
  iseqv := by
    constructor
    · intro V
      exact ⟨LinearEquiv.refl _ _,fun _ _ ↦ rfl⟩
    · rintro V W ⟨e,h⟩
      refine ⟨e.symm,fun g x ↦ ?_⟩
      apply e.injective
      rw [LinearEquiv.apply_symm_apply,h,LinearEquiv.apply_symm_apply]
    · rintro V W X ⟨e,h⟩ ⟨f,k⟩
      exact ⟨e.trans f,fun g x ↦ by
        simp only [LinearEquiv.trans_apply,h,k]⟩

abbrev Source (b : Place N) (ι : Type u) [Fintype ι] [LinearOrder ι] :=
  Quotient (intertwining b ι)

def source (b : Place N) (V : LocalSpace (panel b) ι) (h : V.simple) : Source b ι :=
  Quotient.mk _ ⟨V,h⟩

abbrev Target (R : LocalWeil.Reciprocity R₁) (b : Place N) (n : ℕ) :=
  {d : Parameter.LocalClass (reference b) n //
    ∃ D : Parameter (reference b) n, D.label = d ∧ Parameter.Standard R D}

structure At (R : LocalWeil.Reciprocity R₁) (b : Place N) where
  iso : ∀ (ι : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι],
    Source b ι ≃ Target R b (Fintype.card ι)

namespace At
variable (L : At R b) [Nonempty ι]

def param (V : LocalSpace (panel b) ι) (h : V.simple) :
    Parameter (reference b) (Fintype.card ι) :=
  (L.iso ι (source b V h)).property.choose

theorem label (V : LocalSpace (panel b) ι) (h : V.simple) :
    (L.param V h).label = (L.iso ι (source b V h)).val :=
  (L.iso ι (source b V h)).property.choose_spec.1

theorem normal (V : LocalSpace (panel b) ι) (h : V.simple) :
    (L.param V h).FrobeniusSemisimple :=
  (Parameter.standard_iff R _ Fintype.card_pos).mp
    (L.iso ι (source b V h)).property.choose_spec.2

theorem bijective (V W : LocalSpace (panel b) ι) (h : V.simple) (k : W.simple) :
    (L.param V h).label = (L.param W k).label ↔ linkedSpaces (v:=b) V W := by
  rw [L.label,L.label,← Subtype.ext_iff,Equiv.apply_eq_iff_eq]
  exact Quotient.eq

theorem exists_space (D : Parameter (reference b) (Fintype.card ι)) (h : D.FrobeniusSemisimple) :
    ∃ (V : LocalSpace (panel b) ι) (v : V.simple), (L.param V v).label = D.label := by
  let p : Target R b (Fintype.card ι) :=
    ⟨D.label,D,rfl,(Parameter.standard_iff R D Fintype.card_pos).mpr h⟩
  obtain ⟨V,hV⟩ := (L.iso ι).surjective p
  obtain ⟨⟨W,hw⟩,rfl⟩ := Quotient.exists_rep V
  exact ⟨W,hw,(L.label W hw).trans (congrArg Subtype.val hV)⟩

end At
end LocalLanglands

end FullComponents.LocalFactors.LocalSupport
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- LocalClassProperties
section


/-! # The support, central character, and flag properties on isomorphism classes -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module Reduction PositiveBG PlaceRing
open LocalWeil SinglePlace.BaseChange.Satake.Cuspidal
open scoped Classical
universe u
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 650000
namespace LocalIndices.Roster.CMFactors
namespace FullComponents.LocalFactors.LocalSupport
open LocalSpace Jacquet.Parabolic LocalWD SupportMatching Control.Steinberg Jacquet.Rect
open LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous Constituents
open SinglePlace.Induction SinglePlace.Induction.FiniteUnits Infinity
variable {N : Type u} [Field N] [NumberField N] {b : Place N}
    {R₁ : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity R₁}
    {ι : Type u} [Fintype ι] [LinearOrder ι] {n : ℕ}


namespace LocalLanglands
open DefiniteCatalogue.Intrinsic.Spherical

structure Properties (L : At R b) : Prop where
  cusp : ∀ {τ : Type u} [Fintype τ] [LinearOrder τ] [Nonempty τ]
    (V : LocalSpace (panel b) τ) (h : V.isCuspidal), Irreducible (L.param V h.1).r
  centre : ∀ {τ : Type u} [Fintype τ] [LinearOrder τ] [Nonempty τ]
    (V : LocalSpace (panel b) τ) (h : V.isCuspidal)
    (χ : (panel b).Fˣ →* ℂ), V.centralAction χ →
    ∀ g, ((L.param V h.1).r g).val.det = χ ((R.atFrob (reference b)).toUnits g)
  support : ∀ {τ : Type u} [Fintype τ] [LinearOrder τ] [Nonempty τ]
    (V : LocalSpace (panel b) τ) (h : V.simple) (S : CuspidalSeries b τ),
    subquotient S.blocks 0 S.reps V →
    ∃ e, Identifies (L.param V h).r
      (fun i : Fin (Fintype.card S.indices) ↦
        (L.param (S.reps _) (S.cusps ((Fintype.equivFin S.indices).symm i)).1).r) e
  spherical : ∀ {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (V : LocalSpace (panel b) ι) (h : V.simple),
    HasFixed V.compact.act ↔ Parameter.LocalClass.spherical (L.param V h).label
  flags : ∀ (ι : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι],
    ∃ h : (ordinaryFlags b ι).simple,
      noSummand (L.param (ordinaryFlags b ι) h)

def Properties.assignment {L : At R b} (P : Properties L) : WeilAssignment b R where
  param := L.param
  normal := L.normal
  cusp := P.cusp
  centre := P.centre
  support := P.support

structure Data (R : LocalWeil.Reciprocity R₁) (b : Place N) where
  classes : At R b
  properties : Properties classes
  character : LocalCharacter.Law R properties.assignment.smooth

def Data.forward (L : Data R b) : LocalCharacter.Forward b R where
  toWeilAssignment := L.properties.assignment
  onto := fun D h ↦ L.classes.exists_space D h
  injective := fun V W h h' e ↦ (L.classes.bijective V W h h').mp e
  spherical := L.properties.spherical
  flags := L.properties.flags
  character := L.character

structure Family.{a} {R₀ : ReciprocitySystem.{a}} (R₂ : LocalWeil.Reciprocity R₀) where
  atPlace : ∀ {F : Type a} [Field F] [NumberField F] (b : Place F), Data R₂ b

def Family.forward (L : Family R) : LocalCharacter.Family R where
  atPlace b := (L.atPlace b).forward

theorem Family.respects (L : Family R) :
    respectsIsomorphisms L.forward.systems.flags.bijections := by
  intro K _ _ v ι _ _ _ V W h k e
  exact ((L.atPlace v).classes.bijective V W h k).mpr e

end LocalLanglands

end FullComponents.LocalFactors.LocalSupport
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- SmoothContragredient
section


/-! # The smooth contragredient on open-stabilizer linear forms -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module Reduction PositiveBG PlaceRing
open LocalWeil SinglePlace.BaseChange.Satake.Cuspidal
open scoped Classical
universe u
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 650000
namespace LocalIndices.Roster.CMFactors
namespace FullComponents.LocalFactors.LocalSupport
open LocalSpace Jacquet.Parabolic LocalWD SupportMatching Control.Steinberg Jacquet.Rect
open LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous Constituents
open SinglePlace.Induction SinglePlace.Induction.FiniteUnits Infinity
variable {N : Type u} [Field N] [NumberField N] {b : Place N}
    {R₁ : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity R₁}
    {ι : Type u} [Fintype ι] [LinearOrder ι] {n : ℕ}


namespace LocalLanglands.SmoothDual
open Filter Topology

section General
variable {G F E : Type u} [Group G] [Field F] [AddCommGroup E] [Module F E]
    [TopologicalSpace G] [IsTopologicalGroup G] (r : G →* Module.End F E)

def full : G →* Module.End F (Module.Dual F E) where
  toFun g := (r g⁻¹).dualMap
  map_one' := by
    ext l x
    change l (r (1 : G)⁻¹ x) = l x
    rw [inv_one,map_one]
    rfl
  map_mul' g h := by
    ext l x
    change l (r (g*h)⁻¹ x) = l (r h⁻¹ (r g⁻¹ x))
    rw [_root_.mul_inv_rev,map_mul]
    rfl

def vectors : Submodule F (Module.Dual F E) where
  carrier := {l | ∀ᶠ g in 𝓝 (1 : G), full r g l = l}
  zero_mem' := Eventually.of_forall fun g ↦ map_zero _
  add_mem' := by
    intro l m hl hm
    filter_upwards [hl,hm] with g hg hg'
    rw [map_add,hg,hg']
  smul_mem' := by
    intro a l hl
    filter_upwards [hl] with g hg
    rw [map_smul,hg]

theorem stable (g : G) (l : Module.Dual F E) (h : l ∈ vectors r) :
    full r g l ∈ vectors r := by
  have ht : Tendsto (fun a ↦ g⁻¹*a*g) (𝓝 (1:G)) (𝓝 1) := by
    simpa using ((continuous_const (y:=g⁻¹) |>.mul continuous_id).mul
      (continuous_const (y:=g))).tendsto 1
  change ∀ᶠ a in 𝓝 (1 : G), full r a (full r g l) = full r g l
  filter_upwards [ht.eventually h] with a ha
  have eq : a * g = g * (g⁻¹ * a * g) := by group
  change (full r a * full r g) l = _
  rw [← map_mul,eq,map_mul]
  exact congrArg (full r g) ha

def action : G →* Module.End F (vectors r) where
  toFun g := (full r g).restrict (stable r g)
  map_one' := LinearMap.ext fun x ↦ Subtype.ext (by
    change full r 1 x.val = x.val
    rw [map_one]
    rfl)
  map_mul' g h := LinearMap.ext fun x ↦ Subtype.ext (by
    change full r (g*h) x.val = full r g (full r h x.val)
    rw [map_mul]
    rfl)

end General

def model (V : LocalSpace (panel b) ι) : LocalSpace (panel b) ι :=
  letI := (placeTopology b).top
  letI := (placeTopology b).ring
  ⟨vectors V.r,action V.r⟩

end LocalLanglands.SmoothDual

end FullComponents.LocalFactors.LocalSupport
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- GelfandKazhdanComparison
section


/-! # The inner conjugation in the Gel'fand–Kazhdan theorem -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module Reduction PositiveBG PlaceRing
open LocalWeil SinglePlace.BaseChange.Satake.Cuspidal
open scoped Classical
universe u
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 650000
namespace LocalIndices.Roster.CMFactors
namespace FullComponents.LocalFactors.LocalSupport
open LocalSpace Jacquet.Parabolic LocalWD SupportMatching Control.Steinberg Jacquet.Rect
open LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous Constituents
open SinglePlace.Induction SinglePlace.Induction.FiniteUnits Infinity
variable {N : Type u} [Field N] [NumberField N] {b : Place N}
    {R₁ : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity R₁}
    {ι : Type u} [Fintype ι] [LinearOrder ι] {n : ℕ}


namespace LocalLanglands.SmoothDual
open DefiniteCatalogue.Intrinsic.Spherical

theorem transfer_simple {V W : LocalSpace (panel b) ι} (h : V.simple)
    (t : linkedSpaces (v:=b) V W) : W.simple := by
  letI := (placeTopology b).top
  letI := (placeTopology b).ring
  obtain ⟨e,he⟩ := t
  letI : Nontrivial V.space := h.nonzero
  refine ⟨e.injective.nontrivial,?_,?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    obtain ⟨U,hU⟩ := h.smooth x
    exact ⟨U,fun g hg ↦ (he g x).symm.trans (congrArg e (hU g hg))⟩
  · intro Y hY
    let X := Y.comap e.toLinearMap
    have ho : ∀ g, ∀ v ∈ X, V.r g v ∈ X := by
      intro g v hv
      change e (V.r g v) ∈ Y
      rw [he]
      exact hY g _ hv
    rcases h.simple X ho with hX|hX
    · left
      apply eq_bot_iff.mpr
      intro y hy
      obtain ⟨x,rfl⟩ := e.surjective y
      have hx : x ∈ X := hy
      rw [hX,Submodule.mem_bot] at hx
      rw [hx,map_zero]
      exact zero_mem _
    · right
      apply eq_top_iff.mpr
      intro y _
      obtain ⟨x,rfl⟩ := e.surjective y
      exact show x ∈ X by rw [hX]; exact Submodule.mem_top

def act (V : LocalSpace (panel b) ι) (s : GL ι (panel b).F) :
    V.space ≃ₗ[ULift.{u} ℂ] V.space where
  toLinearMap := V.r s
  invFun := V.r s⁻¹
  left_inv x := by
    change (V.r s⁻¹ * V.r s) x = x
    rw [← map_mul,inv_mul_cancel,map_one]
    rfl
  right_inv x := by
    change (V.r s * V.r s⁻¹) x = x
    rw [← map_mul,mul_inv_cancel,map_one]
    rfl

def GelfandKazhdan.{a} : Prop :=
  ∀ {F : Type a} [Field F] [NumberField F] {b : Place F} {ι : Type a}
    [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (V : LocalSpace (panel b) ι), V.simple →
    ∃ (s : GL ι (panel b).F) (e : V.space ≃ₗ[ULift.{a} ℂ] (model V).space),
      ∀ g x, e (V.r (s * inverseTranspose b ι g * s⁻¹) x) = (model V).r g (e x)

theorem inner [Nonempty ι] (h : GelfandKazhdan.{u}) (V : LocalSpace (panel b) ι)
    (hv : V.simple) : linkedSpaces (v:=b) (contragredientModel V) (model V) := by
  obtain ⟨s,e,he⟩ := h V hv
  refine ⟨(act V s).trans e,fun g x ↦ ?_⟩
  change e (V.r s (V.r (inverseTranspose b ι g) x)) = (model V).r g (e (V.r s x))
  rw [← he]
  change e ((V.r s * V.r (inverseTranspose b ι g)) x) =
    e ((V.r (s * inverseTranspose b ι g * s⁻¹) * V.r s) x)
  rw [← map_mul,← map_mul,inv_mul_cancel_right]

def DualLaw (T : Bijections R) : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {b : Place F} {ι : Type u}
    [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (V : LocalSpace (panel b) ι) (h : V.simple) (k : (model V).simple),
    ((T.atPlace b).param (model V) k).label =
      (SplitPair.dual ((T.atPlace b).param V h)).label

theorem comparison (T : Bijections R) (ht : respectsIsomorphisms T)
    (hG : GelfandKazhdan.{u}) (hD : DualLaw T) : dualCompatibility T := by
  intro F _ _ b ι _ _ _ V hv
  have e := inner hG V hv
  have hu := contragredientModel_simple hv
  have hs := transfer_simple hu e
  exact (ht hu hs e).trans (hD V hv hs)

end LocalLanglands.SmoothDual

end FullComponents.LocalFactors.LocalSupport
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- PrincipalLocalLevel
section


/-! # Positive principal congruence levels for smooth local representations -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module Reduction PositiveBG PlaceRing
open LocalWeil SinglePlace.BaseChange.Satake.Cuspidal
open scoped Classical
universe u
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 650000
namespace LocalIndices.Roster.CMFactors
namespace FullComponents.LocalFactors.LocalSupport
open LocalSpace Jacquet.Parabolic LocalWD SupportMatching Control.Steinberg Jacquet.Rect
open LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous Constituents
open SinglePlace.Induction SinglePlace.Induction.FiniteUnits Infinity
variable {N : Type u} [Field N] [NumberField N] {b : Place N}
    {R₁ : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity R₁}
    {ι : Type u} [Fintype ι] [LinearOrder ι] {n : ℕ}


namespace LocalLanglands.Level
open Topology Filter Patch IsLocalRing

def reduceAt (b : Place N) (r : ℕ) : O b →+* O b ⧸ maximalIdeal (O b) ^ r :=
  Ideal.Quotient.mk _

def principal (b : Place N) (ι : Type u) [Fintype ι] [LinearOrder ι] (r : ℕ) :
    Subgroup (GL ι (panel b).F) :=
  ((GeneralLinearGroup.map (n:=ι)
    (reduceAt b r)).ker).map
      (GeneralLinearGroup.map (into (O b)))

theorem of_reduction {r : ℕ} {x : GL ι (O b)}
    (hx : GeneralLinearGroup.map (reduceAt b r) x = 1)
    (i j : ι) : x.val i j - (1 : Matrix ι ι (O b)) i j ∈ maximalIdeal (O b) ^ r := by
  apply Ideal.Quotient.eq.mp
  have h := hx.trans (map_one
    (GeneralLinearGroup.map (n:=ι) (reduceAt b r))).symm
  exact congrArg (fun t ↦ t.val i j) h

theorem tends_to_one (x : ℕ → GL ι (O b))
    (hx : ∀ r, GeneralLinearGroup.map (reduceAt b (r+1)) (x r) = 1)
    {u : GL ι (O b)} (hu : Tendsto x track (𝓝 u)) : u = 1 := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  have hc : Continuous (fun w : GL ι (O b) ↦ w.val i j) :=
    by
      have hv : Continuous (fun w : GL ι (O b) ↦ w.val) := Units.continuous_val
      exact hv.matrix_elem i j
  have ht : u.val i j - (1 : Matrix ι ι (O b)) i j ∈
      ⨅ k : ℕ, maximalIdeal (O b) ^ k := by
    rw [Ideal.mem_iInf]
    intro k
    have hh : IsClosed (((maximalIdeal (O b) ^ k) : Ideal (O b)) : Set (O b)) := by
      obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible (O b)
      rw [hπ.maximalIdeal_eq]
      exact closed_principal π k
    apply hh.mem_of_tendsto (((hc.tendsto _).comp hu).sub tendsto_const_nhds)
    filter_upwards [(eventually_ge_atTop k).filter_mono track_le] with m hm
    exact Ideal.pow_le_pow_right (show k ≤ m+1 by omega) (of_reduction (hx m) i j)
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal (O b)).ne_top,
    Ideal.mem_bot, sub_eq_zero] at ht
  exact ht

theorem basis (H : Subgroup (GL ι (panel b).F))
    (ho : letI := (placeTopology b).top
          IsOpen (H : Set (GL ι (panel b).F))) :
    ∃ r : ℕ, 0 < r ∧ principal b ι r ≤ H := by
  letI := (placeTopology b).top
  letI := (placeTopology b).ring
  by_contra! hh
  have hbad (m : ℕ) : ∃ x : GL ι (O b),
      GeneralLinearGroup.map (reduceAt b (m+1)) x = 1 ∧
      GeneralLinearGroup.map (into (O b)) x ∉ H := by
    obtain ⟨g,hg,hn⟩ := Set.not_subset.mp (hh (m+1) (by omega))
    obtain ⟨x,hx,rfl⟩ := hg
    exact ⟨x,hx,hn⟩
  choose x hx hn using hbad
  haveI : CompactSpace (GL ι (O b)) := integral_gl_compact
  obtain ⟨u,hu⟩ := Marked.compact_limit x
  have he := tends_to_one x hx hu
  subst u
  have hc : Continuous (GeneralLinearGroup.map (n:=ι) (into (O b))) :=
    map_gl_continuous (into_continuous b)
  obtain ⟨m,hm⟩ := (((hc.tendsto 1).comp hu).eventually (ho.mem_nhds
    (by rw [map_one]; exact H.one_mem))).exists
  exact hn m hm

def HasVector (V : LocalSpace (panel b) ι) (r : ℕ) : Prop :=
  ∃ x : V.space, x ≠ 0 ∧ ∀ g ∈ principal b ι r, V.r g x = x

theorem level {V : LocalSpace (panel b) ι} (h : V.simple) :
    ∃ r : ℕ, 0 < r ∧ HasVector V r := by
  letI := (placeTopology b).top
  letI := (placeTopology b).ring
  letI : Nontrivial V.space := h.nonzero
  obtain ⟨x,hx⟩ := exists_ne (0 : V.space)
  obtain ⟨U,hU⟩ := h.smooth x
  obtain ⟨r,hr,hle⟩ := basis U.toSubgroup U.isOpen
  exact ⟨r,hr,x,hx,fun g hg ↦ hU g (hle hg)⟩

end LocalLanglands.Level

end FullComponents.LocalFactors.LocalSupport
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- PrincipalCompactOpen
section



/-! # Compactness and openness at positive congruence level -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module Reduction PositiveBG PlaceRing
open LocalWeil SinglePlace.BaseChange.Satake.Cuspidal
open scoped Classical
universe u
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 650000
namespace LocalIndices.Roster.CMFactors
namespace FullComponents.LocalFactors.LocalSupport
open LocalSpace Jacquet.Parabolic LocalWD SupportMatching Control.Steinberg Jacquet.Rect
open LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous Constituents
open SinglePlace.Induction SinglePlace.Induction.FiniteUnits Infinity
variable {N : Type u} [Field N] [NumberField N] {b : Place N}
    {R₁ : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity R₁}
    {ι : Type u} [Fintype ι] [LinearOrder ι] {n : ℕ}

namespace LocalLanglands.Level
open Topology Filter Patch IsLocalRing PlaceRing.DirectArtin
open DefiniteCatalogue.Intrinsic.Spherical
variable {F L : Type u} [Field F] [Field L] [NumberField F] [NumberField L]
    {x : Place F} {y : Place L} {d : FractionRing (O y) ≃+* FractionRing (O x)}


theorem kernel_open (b : Place N) (ι : Type u) [Fintype ι] [LinearOrder ι] (r : ℕ) :
    IsOpen ((GeneralLinearGroup.map (n:=ι) (reduceAt b r)).ker : Set (GL ι (O b))) := by
  apply Subgroup.isOpen_of_mem_nhds _ (g:=1)
  have hs : ∀ᶠ w : GL ι (O b) in 𝓝 1, ∀ i j : ι,
      w.val i j - (1 : Matrix ι ι (O b)) i j ∈ maximalIdeal (O b) ^ r := by
    refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
    have hc : Continuous fun w : GL ι (O b) ↦ w.val i j - (1 : Matrix ι ι (O b)) i j :=
      (Units.continuous_val.matrix_elem i j).sub continuous_const
    apply hc.continuousAt.preimage_mem_nhds
    change (↑(maximalIdeal (O b) ^ r) : Set (O b)) ∈ 𝓝
      ((1 : Matrix ι ι (O b)) i j - (1 : Matrix ι ι (O b)) i j)
    rw [sub_self]
    exact power_neighborhood b r
  filter_upwards [hs] with w hw
  apply MonoidHom.mem_ker.mpr
  apply Eq.trans _ (map_one (GeneralLinearGroup.map (n:=ι) (reduceAt b r)))
  exact Units.ext (Matrix.ext (fun i j ↦ Ideal.Quotient.eq.mpr (hw i j)))

theorem compact_open (b : Place N) (ι : Type u) [Fintype ι] [LinearOrder ι] (r : ℕ) :
    letI := (placeTopology b).top
    IsCompact (principal b ι r : Set (GL ι (panel b).F)) ∧
      IsOpen (principal b ι r : Set (GL ι (panel b).F)) := by
  letI := (placeTopology b).top
  haveI : CompactSpace (GL ι (O b)) := integral_gl_compact
  have h := kernel_open b ι r
  have hc := (Subgroup.isClosed_of_isOpen _ h).isCompact
  have hi := map_gl_open (ι:=ι) (into_openEmbedding b)
  exact ⟨hc.image hi.continuous,hi.isOpenMap _ h⟩

end LocalLanglands.Level

end FullComponents.LocalFactors.LocalSupport
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- DeligneParameterComparison
section



/-! # Normalized Jacobson–Morozov parameters in the geometric convention -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module Reduction PositiveBG PlaceRing
open LocalWeil SinglePlace.BaseChange.Satake.Cuspidal
open scoped Classical
universe u
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 650000
namespace LocalIndices.Roster.CMFactors
namespace FullComponents.LocalFactors.LocalSupport
open LocalSpace Jacquet.Parabolic LocalWD SupportMatching Control.Steinberg Jacquet.Rect
open LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous Constituents
open SinglePlace.Induction SinglePlace.Induction.FiniteUnits Infinity
variable {N : Type u} [Field N] [NumberField N] {b : Place N}
    {R₁ : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity R₁}
    {ι : Type u} [Fintype ι] [LinearOrder ι] {n : ℕ}

namespace LocalLanglands.Level
open Topology Filter Patch IsLocalRing PlaceRing.DirectArtin
open DefiniteCatalogue.Intrinsic.Spherical
variable {F L : Type u} [Field F] [Field L] [NumberField F] [NumberField L]
    {x : Place F} {y : Place L} {d : FractionRing (O y) ≃+* FractionRing (O x)}

open DeligneSL CuspidalBlocks

variable {σ : group (reference y) ≃* group (reference x)}

theorem half_norm (R : LocalWeil.Reciprocity R₁) (hn : Primes.norm y = Primes.norm x)
    (hi : ∃ b : Primes.inertia (reference y).w ≃ₜ Primes.inertia (reference x).w,
      ∀ i, σ (LocalWeil.incl (reference y) i) = LocalWeil.incl (reference x) (b i))
    (hf : IsFrobenius (reference x).w x (σ (LocalWeil.frob (reference y))).val)
    (g : group (reference y)) :
    LocalWD.weight R (reference x) 2 (σ g) = LocalWD.weight R (reference y) 2 g := by
  suffices he : (LocalWD.weight R (reference x) 2).comp σ.toMonoidHom = LocalWD.weight R (reference y) 2 from
    DFunLike.congr_fun he g
  apply LocalWeil.hom_ext (reference y) (reference y).frob
  · change LocalWD.weight R (reference x) 2 (σ (LocalWeil.frob (reference y))⁻¹) =
      LocalWD.weight R (reference y) 2 (geometricLift (reference y) (reference y).frob)
    rw [map_inv]
    have he : (σ (LocalWeil.frob (reference y)))⁻¹ = geometricLift (reference x) hf := rfl
    rw [he,LocalWD.weight_lift,LocalWD.weight_lift]
    have heq : sqrtNorm x = sqrtNorm y := by
      apply Units.ext
      change ((Real.sqrt (Primes.norm x) : ℝ) : ℂ) = ((Real.sqrt (Primes.norm y) : ℝ) : ℂ)
      rw [hn]
    exact congrArg (fun t : ℂˣ ↦ t ^ (2-1 : ℕ)) heq
  · obtain ⟨b,hb⟩ := hi
    intro i
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hb,LocalWD.weight_inertia,LocalWD.weight_inertia]

abbrev Phi (x : Place F) (n : ℕ) :=
  group (reference x) × Two →* GL (Fin n) ℂ

def RegularSL (φ : Phi x n) : Prop :=
  ∀ i j, ∃ p : MvPolynomial (Fin 2 × Fin 2) ℂ, ∀ t : Two,
    (φ (1,t)).val i j = MvPolynomial.eval (fun k ↦ t.val k.1 k.2) p

def JM (R : LocalWeil.Reciprocity R₁) (φ : Phi x n) (D : Parameter (reference x) n) : Prop :=
  RegularSL φ ∧
  (∀ g, D.r g = φ (g,DeligneSL.torus ((LocalWD.weight R (reference x) 2 g)⁻¹))) ∧
  Differential φ D.N

def JMExistence (R : LocalWeil.Reciprocity R₁) : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {x : Place F} {n : ℕ}, 0 < n →
    ∀ D : Parameter (reference x) n, D.Standard R → ∃ φ : Phi x n, JM R φ D

theorem wd_comparison (hn : Primes.norm y = Primes.norm x)
    (hi : ∃ b : Primes.inertia (reference y).w ≃ₜ Primes.inertia (reference x).w,
      ∀ i, σ (LocalWeil.incl (reference y) i) = LocalWeil.incl (reference x) (b i))
    (hf : IsFrobenius (reference x).w x (σ (LocalWeil.frob (reference y))).val)
    {D : Parameter (reference y) n} {P : Parameter (reference x) n}
    {φ : Phi y n} {ψ : Phi x n} (hφ : JM R φ D) (hψ : JM R ψ P)
    (S : GL (Fin n) ℂ) (he : ∀ g t, φ (g,t) * S = S * ψ (σ g,t)) :
    (∀ g, D.r g * S = S * P.r (σ g)) ∧ D.N * S.val = S.val * P.N := by
  constructor
  · intro g
    rw [hφ.2.1,hψ.2.1,half_norm R hn hi hf]
    exact he _ _
  · exact nilpotent_map hφ.2.2 hψ.2.2 S fun t ↦ by simpa only [map_one] using he 1 t

end LocalLanglands.Level

end FullComponents.LocalFactors.LocalSupport
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- ForwardToModels
section


/-! # Twisting the inverse parameter of a smooth irreducible representation -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module Reduction PositiveBG PlaceRing
open LocalWeil SinglePlace.BaseChange.Satake.Cuspidal
open scoped Classical
universe u
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 650000
namespace LocalIndices.Roster.CMFactors
namespace FullComponents.LocalFactors.LocalSupport
open LocalSpace Jacquet.Parabolic LocalWD SupportMatching Control.Steinberg Jacquet.Rect
open LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous Constituents
open SinglePlace.Induction SinglePlace.Induction.FiniteUnits Infinity
variable {N : Type u} [Field N] [NumberField N] {b : Place N}
    {R₁ : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity R₁}
    {ι : Type u} [Fintype ι] [LinearOrder ι] {n : ℕ}


namespace LocalCharacter
open Parameter.LocalClass DefiniteCatalogue.Intrinsic.Spherical
variable {T : Bijections R}

theorem operator_formula (h : Compatible T) [Nonempty ι]
    (V : LocalSpace (panel b) ι) (hv : V.simple) (C : ClassChar N) :
    parameterCode ((T.atPlace b).param (tensor (C.fin.comp (slot b)) V)
      (simple _ (from_class b C) hv)) =
      Scaling.automorphism (operatorCharacter R C.fin b)
        (parameterCode ((T.atPlace b).param V hv)) := by
  obtain ⟨S,hS,hN⟩ := h b V hv _ (from_class b C)
  apply equal.mpr
  refine EquiAction.iff_matrix.mpr ⟨S,?_⟩
  rintro (_|g)
  · change _ = S.val * ((1 : ℂ) • ((T.atPlace b).param V hv).N)
    rw [one_smul]
    exact hN
  · exact hS g

theorem chosen_parameter (T : Bijections R) (B : LocalTheorems.{u}) [Nonempty ι]
    (D : Parameter (reference b) (Fintype.card ι)) (hd : D.FrobeniusSemisimple) :
    let V := (T.inverse.all B).models.space (ι:=ι) b D.label
    ∃ h : V.simple, parameterCode ((T.atPlace b).param V h) = parameterCode D := by
  let q := Parameter.LocalClass.normalized R D.label
  obtain ⟨h,hq⟩ := (T.atPlace b).rep_spec (ι:=ι) q
  exact ⟨h,code_of_label (hq.trans (remains R D.label ⟨D,rfl,hd⟩))⟩

theorem at_rank (h : Compatible T) (B : LocalTheorems.{u}) [Nonempty ι]
    (C : ClassChar N) (D : Parameter (reference b) n) (hd : D.FrobeniusSemisimple)
    (e : n = Fintype.card ι) :
    let M := (T.inverse.all B).models
    ∃ E : Parameter (reference b) n, E.FrobeniusSemisimple ∧
      smoothTwist C.fin (M.space (ι:=ι) b (cardChange e D.label))
        (M.space (ι:=ι) b (cardChange e E.label)) ∧
      parameterCode E = Scaling.automorphism (operatorCharacter R C.fin b) (parameterCode D) := by
  subst n
  let V := (T.inverse.all B).models.space (ι:=ι) b D.label
  obtain ⟨hv,he⟩ := chosen_parameter T B D hd (ι:=ι)
  let W := tensor (C.fin.comp (slot b)) V
  have hw : W.simple := simple _ (from_class b C) hv
  let E := (T.atPlace b).param W hw
  refine ⟨E,(T.atPlace b).normal W hw,?_,?_⟩
  · obtain ⟨f,hf⟩ := inverse_at_forward T B W hw E.label rfl
    refine ⟨f.symm,fun g x ↦ ?_⟩
    apply f.injective
    exact (hf g (f.symm x)).trans (by
      rw [LinearEquiv.apply_symm_apply,map_smul]
      exact congrArg (fun y : W.space ↦ (onDet (C.fin.comp (slot b)) ι g).val • y)
        (f.apply_symm_apply (V.r g x)).symm)
  · exact (operator_formula (T:=T) h V hv C).trans (congrArg
      (Scaling.automorphism (operatorCharacter R C.fin b)) he)

theorem inverse_formula (h : Compatible T) (B : LocalTheorems.{u})
    (b : Place N) (C : ClassChar N) :
    discreteCharacter (T.inverse.all B).models R b C.fin := by
  intro n hn D hd _
  letI : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0,hn⟩⟩⟩
  exact at_rank (T:=T) (ι:=ULift.{u} (Fin n)) h B C D hd (by simp)

end LocalCharacter

end FullComponents.LocalFactors.LocalSupport
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

end


-- JrLLCTypes
section


/-! # Fixed vectors and the trivial inertial type -/
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module Reduction PositiveBG PlaceRing
open LocalWeil SinglePlace.BaseChange.Satake.Cuspidal
open scoped Classical
universe u
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 650000
namespace LocalIndices.Roster.CMFactors
namespace FullComponents.LocalFactors.LocalSupport
open LocalSpace Jacquet.Parabolic LocalWD SupportMatching Control.Steinberg Jacquet.Rect
open LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous Constituents
open SinglePlace.Induction SinglePlace.Induction.FiniteUnits Infinity
variable {N : Type u} [Field N] [NumberField N] {b : Place N}
    {R₁ : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity R₁}
    {ι : Type u} [Fintype ι] [LinearOrder ι] {n : ℕ}


namespace LocalLanglands
open DefiniteCatalogue.Intrinsic.Spherical

namespace Journal

/-- A copy of the trivial type, written as an injective intertwiner. -/
def trivialType (V : LocalSpace (panel b) ι) : Prop :=
  ∃ f : ULift.{u} ℂ →ₗ[ULift.{u} ℂ] V.space, Function.Injective f ∧
    ∀ g t, V.compact.act g (f t) = f t

theorem trivialType_iff (V : LocalSpace (panel b) ι) :
    trivialType V ↔ HasFixed V.compact.act := by
  constructor
  · rintro ⟨f,h,hf⟩
    exact ⟨f 1,fun e ↦ one_ne_zero (h (e.trans (map_zero f).symm)),fun g ↦ hf g 1⟩
  · rintro ⟨v,hv,h⟩
    refine ⟨(LinearMap.id : ULift.{u} ℂ →ₗ[ULift.{u} ℂ] ULift.{u} ℂ).smulRight v,
      ?_,fun g t ↦ ?_⟩
    · intro s t e
      change s • v = t • v at e
      exact smul_left_injective _ hv e
    · change V.compact.act g (t • v) = t • v
      rw [map_smul,h]

/-- Being isomorphic on inertia to a sum of trivial characters, with
zero monodromy. This does not require a distinguished inertia frame. -/
def trivialInertia (D : Parameter (reference b) n) : Prop :=
  (∃ S : GL (Fin n) ℂ, ∀ g, D.r (LocalWeil.incl (reference b) g) * S = S * 1) ∧ D.N = 0

theorem trivialInertia_iff (D : Parameter (reference b) n) :
    trivialInertia D ↔ D.unramified := by
  constructor
  · rintro ⟨⟨S,h⟩,hN⟩
    refine ⟨hN,MonoidHom.ext fun g ↦ ?_⟩
    change D.r (LocalWeil.incl (reference b) g) = 1
    exact mul_right_cancel ((h g).trans ((mul_one _).trans (one_mul _).symm))
  · rintro ⟨hN,h⟩
    refine ⟨⟨1,fun g ↦ ?_⟩,hN⟩
    have h' := DFunLike.congr_fun h g
    change D.r (LocalWeil.incl (reference b) g) = 1 at h'
    rw [h']

/-- The usual target of the local Langlands correspondence. -/
abbrev Classes (b : Place N) (n : ℕ) :=
  {c : Parameter.LocalClass (reference b) n //
    ∃ D : Parameter (reference b) n, D.label = c ∧ D.FrobeniusSemisimple}

structure Correspondence (b : Place N) where
  iso : ∀ (ι : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι],
    Source b ι ≃ Classes b (Fintype.card ι)

def normalizations (R : LocalWeil.Reciprocity R₁) (b : Place N) (n : ℕ) (hn : 0 < n) :
    Classes b n ≃ Target R b n where
  toFun d := ⟨d.val,by
    obtain ⟨D,hd,hD⟩ := d.property
    exact ⟨D,hd,(Parameter.standard_iff R D hn).mpr hD⟩⟩
  invFun d := ⟨d.val,by
    obtain ⟨D,hd,hD⟩ := d.property
    exact ⟨D,hd,(Parameter.standard_iff R D hn).mp hD⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

def Correspondence.atPlace (C : Correspondence b) (R : LocalWeil.Reciprocity R₁) : At R b where
  iso ι _ _ _ := (C.iso ι).trans (normalizations R b _ Fintype.card_pos)

variable [Nonempty ι]
def Matches (C : Correspondence b) (V : LocalSpace (panel b) ι) (h : V.simple)
    (D : Parameter (reference b) (Fintype.card ι)) : Prop :=
  D.label = (C.iso ι (source b V h)).val ∧ D.FrobeniusSemisimple

theorem Correspondence.matches_param (C : Correspondence b) (R : LocalWeil.Reciprocity R₁)
    (V : LocalSpace (panel b) ι) (h : V.simple) :
    Matches C V h ((C.atPlace R).param V h) :=
  ⟨(C.atPlace R).label V h,(C.atPlace R).normal V h⟩

/-- Caraiani–Emerton–Gee–Geraghty–Paškūnas–Shin, Cambridge Journal
of Mathematics 4 (2016), Theorem 3.7 and Remark 4.29, for the sum of
trivial inertial characters. The coefficient identification is §1.8. -/
def CEGGPS (C : Correspondence b) : Prop :=
  ∀ {ι : Type u} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (V : LocalSpace (panel b) ι) (h : V.simple) (D : Parameter (reference b) (Fintype.card ι)),
    Matches C V h D → (trivialType V ↔ trivialInertia D)

theorem CEGGPS.spherical {C : Correspondence b} (H : CEGGPS C)
    (R : LocalWeil.Reciprocity R₁) (V : LocalSpace (panel b) ι) (h : V.simple) :
    HasFixed V.compact.act ↔ Parameter.LocalClass.spherical ((C.atPlace R).param V h).label :=
  (trivialType_iff V).symm.trans
    ((H V h _ (C.matches_param R V h)).trans (trivialInertia_iff _))

end Journal
end LocalLanglands
end FullComponents.LocalFactors.LocalSupport
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end

end
