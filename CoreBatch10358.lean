import CoreBatch10293
import CoreBatch10309
import BUFM.LocalAlphabet
import CoreBatch00746
import CoreBatch10310
import BUFM.IntegralCyclotomy
import CoreBatch10319
import CoreBatch10308


-- Positive.AbsoluteLocalGeneration
section




/-! # Transport of topological finite generation from p-adic fields -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Matrix Module IsLocalRing Primes NormSymbol Reduction
universe u
set_option maxHeartbeats 2850000
set_option synthInstance.maxHeartbeats 250000
namespace AlgebraicUnits
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}

open Polynomial IntermediateField
open scoped Classical

open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading

theorem transfer_generators {G H Y : Type u} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] {l : Y → G}
    (e : G ≃ₜ* H) (h : Marked.Generates l) : Marked.Generates (e ∘ l) := by
  let f := e.toMulEquiv.toMonoidHom
  have hd : Dense (f '' (Subgroup.closure (Set.range l) : Set G)) :=
    e.surjective.denseRange.dense_image e.continuous h
  change Dense (↑((Subgroup.closure (Set.range l)).map f) : Set H) at hd
  rw [MonoidHom.map_closure, ← Set.range_comp] at hd
  exact hd

def LocalFinite.{a} : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : Type a) [Field F] [Algebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F],
    ∃ (Y : Type a), Finite Y ∧ ∃ l : Y → GK F, Marked.Generates l

theorem LocalFinite.generates (h : LocalFinite.{u}) (K : Type u) [Field K] [NumberField K] :
    LocalGeneration K := by
  intro v w hw
  obtain ⟨C⟩ := chart_exists hw
  let p := Primes.below v
  haveI : Fact p.Prime := ⟨RationalSet.prime v⟩
  let t : PointAt K p := ⟨v,w,rfl,hw⟩
  letI := structureMap t
  haveI := SinglePlace.OrdinaryGrading.finite t
  obtain ⟨Y,hY,l,hl⟩ := h p (localField t)
  exact ⟨Y,hY,_,transfer_generators (C.onto hw) hl⟩

end AlgebraicUnits
end BUFM.PositiveBG.PlaceRing.DirectArtin

end
end


-- Positive.LabuteOnCompletions
section




/-! # Demuškin presentations on the actual local field and their transport to the chosen prime -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Ordinary
namespace AtCoefficient.Demushkin
open Primes PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading Primary
open scoped Classical

set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 260000
variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
    {v : Place K} {w : RootIdeal K}

omit [Fact p.Prime] in
theorem primitive_local (C : Chart v w) (hw : Above w v)
    (h : ∃ z : AlgebraicClosure K, IsPrimitiveRoot z (p^2) ∧ ∀ g ∈ decomp w, actOn g z = z) :
    ∃ a : FractionRing (O v), IsPrimitiveRoot a (p^2) := by
  obtain ⟨z,hz,hf⟩ := h
  have hm : C.i z ∈ (⊥ : IntermediateField (FractionRing (O v)) (Ω v)) := by
    rw [← InfiniteGalois.fixedField_bot, IntermediateField.mem_fixedField_iff]
    intro α _
    rw [C.compatibility hw,hf _ (C.onto hw α).property]
  obtain ⟨a,ha⟩ := IntermediateField.mem_bot.mp hm
  refine ⟨a,IsPrimitiveRoot.of_map_of_injective ?_
    (algebraMap (FractionRing (O v)) (Ω v)).injective⟩
  rw [ha]
  exact hz.map_of_injective C.i.injective

/-- The consequence of Labute's Theorem 7 used here, on finite p-group targets. -/
def Labute.{a} : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : Type a) [Field F] [Algebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F],
    (∃ z : F, IsPrimitiveRoot z (p^2)) →
    ∃ (H : Type a) (_ : Fintype H) (_ : Nonempty H) (q : ℕ) (x : Letters H → GK F),
      Fintype.card H * 2 = finrank ℚ_[p] F ∧ (∃ m : ℕ, q ∣ p^m) ∧ Relator p (relation H q) x

theorem Labute.on_decomposition (h : Labute.{u}) : DemushkinTheorem.{u} := by
  intro K _ _ p _ v w hw hp hz
  let t : PointAt K p := ⟨v,w,(not_iff_not.mp Primes.below_ne).mpr hp,hw⟩
  letI := structureMap t
  haveI := SinglePlace.OrdinaryGrading.finite t
  obtain ⟨C⟩ := chart_exists hw
  obtain ⟨H,hH,hne,q,x,hd,hq,hx⟩ := h p (localField t) (primitive_local C hw hz)
  exact ⟨H,hH,hne,q,_,hd.trans (local_degree t),hq,Relator.transport (C.onto hw) hx⟩

end AtCoefficient.Demushkin
end BUFM.PositiveBG

end
end


-- Positive.OneAlgebraicClosureForTheLocalPeriods
section




/-! # Realizing the algebraic closure of any completion over the rational local field -/
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational
open Primes Reduction IsLocalRing Matrix Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u v
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 480000
variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

/-- The image of the completed field and its integers in a single
algebraic closure of the rational local field. -/
structure Identification (v : PointAt K p) where
  e : Ω v.v ≃+* A p
  F : IntermediateField ℚ_[p] (A p)
  finite : FiniteDimensional ℚ_[p] F
  image : ∀ y : A p, y ∈ F ↔ ∃ x : localField v, e (algebraMap (localField v) (Ω v.v) x) = y
  integral : ∀ x : Ω v.v, IsIntegral (PlaceRing.O v.v) x ↔ IsIntegral ℤ_[p] (e x)

/-- First work abstractly, so the scalar towers are fixed before
choosing an equivalence of the two closures. -/
theorem realize (R L E : Type u) [CommRing R] [Field L] [Field E]
    [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R] [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L]
    [Algebra L E] [IsAlgClosure L E] [Algebra R E] [Algebra ℤ_[p] E]
    [Algebra ℚ_[p] E] [IsScalarTower ℤ_[p] R E] [IsScalarTower ℤ_[p] ℚ_[p] E]
    [IsScalarTower ℚ_[p] L E] :
    ∃ (e : E ≃+* A p) (F : IntermediateField ℚ_[p] (A p)), FiniteDimensional ℚ_[p] F ∧
      (∀ y : A p, y ∈ F ↔ ∃ x : L, e (algebraMap L E x) = y) ∧
      (∀ x : E, IsIntegral R x ↔ IsIntegral ℤ_[p] (e x)) := by
  haveI := IsAlgClosure.ofAlgebraic ℚ_[p] L E
  let e := IsAlgClosure.equiv ℚ_[p] E (A p)
  let f := e.toAlgHom.comp (IsScalarTower.toAlgHom ℚ_[p] L E)
  refine ⟨e.toRingEquiv,f.fieldRange,?_,fun _ ↦ Iff.rfl,?_⟩
  · exact Module.Finite.equiv (AlgEquiv.ofInjectiveField f).toLinearEquiv
  intro x
  constructor
  · intro hx
    exact IsIntegral.map (e.restrictScalars ℤ_[p])
      (isIntegral_trans (R:=ℤ_[p]) (A:=R) x hx)
  · intro hx
    have h := IsIntegral.map (e.symm.restrictScalars ℤ_[p]) hx
    change IsIntegral ℤ_[p] (e.symm (e x)) at h
    rw [e.symm_apply_apply] at h
    exact h.tower_top (A:=R)

theorem atValuation {V : Curves.Valuation.{u} p} [CharZero V.D] (κ : ℤ_[p] →+* V.D) :
    ∃ (e : Coefficient.Closure V.D ≃+* A p) (F : IntermediateField ℚ_[p] (A p)),
      FiniteDimensional ℚ_[p] F ∧
      (∀ y : A p, y ∈ F ↔ ∃ x : FractionRing V.D,
        e (algebraMap (FractionRing V.D) (Coefficient.Closure V.D) x) = y) ∧
      (∀ x, IsIntegral V.D x ↔ IsIntegral ℤ_[p] (e x)) := by
  letI := (rationalScalar κ).toAlgebra
  letI := κ.toAlgebra
  haveI : IsScalarTower ℤ_[p] ℚ_[p] (FractionRing V.D) :=
    IsScalarTower.of_algebraMap_eq (R:=ℤ_[p]) (S:=ℚ_[p]) (A:=FractionRing V.D) fun x ↦
      (IsFractionRing.lift_algebraMap (g:=(algebraMap V.D (FractionRing V.D)).comp κ)
        ((IsFractionRing.injective V.D (FractionRing V.D)).comp (Coefficient.injective κ)) x).symm
  haveI : Module.Finite ℤ_[p] V.D := Coefficient.finite_scalar_map κ
  haveI := finite_extension κ
  haveI : IsScalarTower ℤ_[p] V.D (Coefficient.Closure V.D) := by
    apply IsScalarTower.of_algebraMap_eq (R:=ℤ_[p]) (S:=V.D) (A:=Coefficient.Closure V.D)
    intro x
    rw [IsScalarTower.algebraMap_apply ℤ_[p] (FractionRing V.D) (Coefficient.Closure V.D),
      IsScalarTower.algebraMap_apply V.D (FractionRing V.D) (Coefficient.Closure V.D)]
    rfl
  exact realize (p:=p) V.D (FractionRing V.D) (Coefficient.Closure V.D)

def identify (v : PointAt K p) : Identification v := by
  apply Classical.choice
  obtain ⟨e,F,hf,he,hi⟩ := atValuation (V:=integral v) (scalar v)
  exact ⟨⟨e,F,hf,he,hi⟩⟩

end BUFM.PositiveBG.Crystalline.Rational

end
end


-- Positive.TheRationalGaloisActionAtACompletion
section


/-! # The Galois group of the completion as the stabilizer of a finite subfield -/
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational
open Primes Reduction IsLocalRing Matrix Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u v
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 480000
variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

namespace Identification
open Chart
variable {v : PointAt K p} (i : Identification v)

def push : Loc v.v →* G p where
  toFun g := AlgEquiv.ofRingEquiv (f:=(i.e.symm.trans g.toRingEquiv).trans i.e) (by
    intro a
    obtain ⟨x,hx⟩ := (i.image _).mp (i.F.algebraMap_mem a)
    change i.e (g (i.e.symm _)) = _
    rw [← hx,i.e.symm_apply_apply,g.commutes])
  map_one' := by
    ext x
    exact i.e.apply_symm_apply x
  map_mul' g h := by
    ext x
    change i.e (g (h (i.e.symm x))) =
      i.e (g (i.e.symm (i.e (h (i.e.symm x)))))
    rw [i.e.symm_apply_apply]

theorem push_apply (g : Loc v.v) (a : Ω v.v) :
    i.push g (i.e a) = i.e (g a) :=
  congrArg (fun z ↦ i.e (g z)) (i.e.symm_apply_apply a)

theorem push_fixed (g : Loc v.v) (a : i.F) : i.push g a.val = a.val := by
  obtain ⟨x,hx⟩ := (i.image a.val).mp a.property
  rw [← hx,i.push_apply,g.commutes]

theorem push_onto (s : G p) (hs : ∀ x : i.F, s x.val = x.val) :
    ∃ g : Loc v.v, i.push g = s := by
  let g : Loc v.v := AlgEquiv.ofRingEquiv (f:=(i.e.trans s.toRingEquiv).trans i.e.symm) (by
    intro a
    change i.e.symm (s (i.e _)) = _
    rw [hs ⟨_,(i.image _).mpr ⟨a,rfl⟩⟩,i.e.symm_apply_apply])
  refine ⟨g,?_⟩
  ext a
  obtain ⟨x,rfl⟩ := i.e.surjective a
  rw [i.push_apply]
  exact i.e.apply_symm_apply _

end Identification

end BUFM.PositiveBG.Crystalline.Rational

end
end


-- Positive.TheRationalInertiaTestOnIntegralElements
section


/-! # Inertia is the intersection with rational inertia -/
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational
open Primes Reduction IsLocalRing Matrix Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u v
set_option maxHeartbeats 940000
set_option synthInstance.maxHeartbeats 480000
variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

namespace Identification
open Chart
variable {v : PointAt K p} (i : Identification v)

def integers : D v.v ≃+* Inertial.O p where
  toFun x := ⟨i.e x.val,(i.integral x.val).mp x.property⟩
  invFun y := ⟨i.e.symm y.val,(i.integral _).mpr (by
    rw [i.e.apply_symm_apply]
    exact y.property)⟩
  left_inv x := Subtype.ext (i.e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (i.e.apply_symm_apply y.val)
  map_add' x y := Subtype.ext (map_add i.e x.val y.val)
  map_mul' x y := Subtype.ext (map_mul i.e x.val y.val)

theorem maximal (x : D v.v) : i.integers x ∈ maximalIdeal (Inertial.O p) ↔
    x ∈ maximalIdeal (D v.v) := by
  change ¬ IsUnit (i.integers x) ↔ ¬ IsUnit x
  exact not_congr (isUnit_map_iff i.integers x)

theorem residue_test {R : Type u} [CommRing R] [IsLocalRing R] (a b : R) :
    residue R a = residue R b ^ 1 ↔ a - b ∈ maximalIdeal R := by
  rw [pow_one,← sub_eq_zero,← map_sub,residue_eq_zero_iff]

theorem trivial_iff (s : Loc v.v) : PowerAt v.v s 1 ↔ Inertia (i.push s) := by
  have eqn (x : D v.v) : (i.integers (integralAction s x - x)).val =
      i.push s (i.integers x).val - (i.integers x).val := by
    change i.e (s x.val - x.val) = i.push s (i.e x.val) - i.e x.val
    rw [map_sub,i.push_apply]
  have localTest (x : D v.v) :
      residue (D v.v) (integralAction s x) = residue (D v.v) x ^ 1 ↔
        i.integers (integralAction s x - x) ∈ maximalIdeal (Inertial.O p) := by
    exact (residue_test _ _).trans (i.maximal _).symm
  change (∀ x : D v.v, residue (D v.v) (integralAction s x) = residue (D v.v) x ^ 1) ↔ _
  constructor
  · intro h y
    obtain ⟨x,rfl⟩ := i.integers.surjective y
    exact ⟨_,(localTest x).mp (h x),eqn x⟩
  · intro h x
    obtain ⟨y,hy,he⟩ := h (i.integers x)
    have e : i.integers (integralAction s x - x) = y := Subtype.ext ((eqn x).trans he.symm)
    exact (localTest x).mpr (e.symm ▸ hy)

theorem inertia_iff (C : Chart v.v v.w) (g : decomp v.w) :
    Inertia (i.push ((C.onto v.above).symm g)) ↔ InertiaAt v.w g.val :=
  (i.trivial_iff _).symm.trans (C.inertia_back v.above _)

end Identification

end BUFM.PositiveBG.Crystalline.Rational

end
end


-- Positive.CyclotomicActionInTheRationalClosure
section



/-! # Restriction to global roots of unity in the rational closure -/
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational
open Primes Reduction IsLocalRing Matrix Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u v
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 480000
variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

/-- Two compatible descriptions of the same prolongation. -/
structure Position (v : PointAt K p) where
  i : Identification v
  C : Chart v.v v.w

def position (v : PointAt K p) : Position v :=
  ⟨identify v,Classical.choice (chart_exists v.above)⟩

namespace Position
variable {v : PointAt K p} (d : Position v)

def lift : decomp v.w →* G p :=
  d.i.push.comp (d.C.onto v.above).symm.toMonoidHom

def globalMap : AlgebraicClosure K →+* A p :=
  d.i.e.toRingHom.comp d.C.i

theorem onGlobal (g : decomp v.w) (z : AlgebraicClosure K) :
    d.lift g (d.globalMap z) = d.globalMap (actOn g.val z) := by
  change d.i.push ((d.C.onto v.above).symm g) (d.i.e (d.C.i z)) = d.i.e (d.C.i (actOn g.val z))
  rw [d.i.push_apply,d.C.compatibility v.above,ContinuousMulEquiv.apply_symm_apply]

theorem fixed (g : decomp v.w) (a : d.i.F) : d.lift g a.val = a.val :=
  d.i.push_fixed _ _

theorem onto (s : G p) (hs : ∀ a : d.i.F, s a.val = a.val) :
    ∃ g : decomp v.w, d.lift g = s := by
  obtain ⟨t,rfl⟩ := d.i.push_onto s hs
  refine ⟨d.C.onto v.above t,?_⟩
  change d.i.push ((d.C.onto v.above).symm _) = _
  rw [ContinuousMulEquiv.symm_apply_apply]

theorem inertial (g : decomp v.w) :
    Inertia (d.lift g) ↔ InertiaAt v.w g.val :=
  d.i.inertia_iff d.C g

open PadicInt in
theorem cyclotomic (g : decomp v.w) : χ (d.lift g) = epsilon K p g.val := by
  apply Units.ext
  apply ext_of_toZModPow.mp
  intro n
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) (p^n)
  have hr := hz.map_of_injective d.globalMap.injective
  have h₁ : d.lift g (d.globalMap z) =
      d.globalMap z ^ (toZModPow n (χ (d.lift g)).val).val :=
    CyclotomicCharacter.spec p (d.lift g).toRingEquiv _ (n:=n) hr.pow_eq_one
  have h₂ : actOn g.val z = z ^ (toZModPow n (epsilon K p g.val).val).val :=
    CyclotomicCharacter.spec p (actOn g.val).toRingEquiv z (n:=n) hz.pow_eq_one
  rw [d.onGlobal,h₂,map_pow] at h₁
  exact ZMod.val_injective _ (hr.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h₁.symm)

end Position

end BUFM.PositiveBG.Crystalline.Rational

end
end


-- Positive.OpenSubgroupsTestedOnFiniteRationalFields
section



/-! # Testing arbitrary open subgroups by finite extensions of the rational field -/
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational
open Primes Reduction IsLocalRing Matrix Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u v
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 480000
variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

namespace Position
variable {v : PointAt K p} (d : Position v)

open IntermediateField

/-- Fixing a sufficiently large finite extension on the rational
side forces membership in the given open subgroup of inertia. -/
theorem finite_test (U : OpenSubgroup (inertia v.w)) :
    ∃ T : IntermediateField ℚ_[p] (A p), FiniteDimensional ℚ_[p] T ∧
      ∀ s : G p, (∀ z : T, s z.val = z.val) → Inertia s →
        ∃ g ∈ U, d.lift (AtCoefficient.incl v.w g) = s := by
  obtain ⟨B,hB,he⟩ := isOpen_induced_iff.mp U.isOpen
  have h₁ : (1 : GK K) ∈ B := by
    change (1 : inertia v.w) ∈ Subtype.val ⁻¹' B
    rw [he]
    exact U.one_mem
  obtain ⟨E,hE,hfix⟩ :=
    (krullTopology_mem_nhds_one_iff K (AlgebraicClosure K) B).mp (hB.mem_nhds h₁)
  obtain ⟨b,hb⟩ := hE.1
  let S := (fun x : E ↦ d.globalMap x) '' (b : Set E)
  haveI : Finite S := (b.finite_toSet.image _).to_subtype
  let L := IntermediateField.adjoin ℚ_[p] S
  haveI : FiniteDimensional ℚ_[p] L := IntermediateField.finiteDimensional_adjoin
    (fun x _ ↦ Algebra.IsIntegral.isIntegral x)
  haveI := d.i.finite
  refine ⟨d.i.F ⊔ L,inferInstance,?_⟩
  intro s hs hi
  obtain ⟨g,rfl⟩ := d.onto s (fun x ↦ hs ⟨x.val,(show d.i.F ≤ d.i.F ⊔ L from le_sup_left) x.property⟩)
  refine ⟨⟨g.val,(d.inertial g).mp hi⟩,?_,rfl⟩
  change _ ∈ (U : Set (inertia v.w))
  rw [← he]
  apply hfix
  apply (IntermediateField.mem_fixingSubgroup_iff E g.val).mpr
  have hx : (actOn g.val).toLinearMap.comp E.val.toLinearMap = E.val.toLinearMap := by
    apply LinearMap.ext_on hb
    intro a ha
    apply d.globalMap.injective
    change d.globalMap (actOn g.val a) = d.globalMap a
    rw [← d.onGlobal]
    exact hs ⟨_,(show L ≤ d.i.F ⊔ L from le_sup_right) (IntermediateField.subset_adjoin ℚ_[p] S ⟨a,ha,rfl⟩)⟩
  exact fun x h ↦ LinearMap.congr_fun hx ⟨x,h⟩

end Position

end BUFM.PositiveBG.Crystalline.Rational

end
end


-- Positive.CrystallineFixedFieldsAtFinitePlaces
section



/-! # Crystalline fixed fields for decomposition groups at all prolongations -/
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational
open Primes Reduction IsLocalRing Matrix Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u v
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 480000
variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

def copy (k R : Type) [Field k] [CommRing R] [Algebra k R] :
    ULift.{u} R ≃ₐ[k] R :=
  AlgEquiv.ofRingEquiv (f:=ULift.ringEquiv) fun _ ↦ rfl

def action (B : Model p) : G p →* (ULift.{u} B.R ≃ₐ[ℚ_[p]] ULift.{u} B.R) where
  toFun g := ((copy ℚ_[p] B.R).trans (B.σ g)).trans (copy ℚ_[p] B.R).symm
  map_one' := by
    rw [map_one]
    rfl
  map_mul' g h := by
    rw [map_mul]
    rfl

variable {v : PointAt K p} {B : Model p}

def onField (B : Model p) (d : Position v) :
    ULift.{u} (unramified d.i.F) →ₐ[ℚ_[p]] ULift.{u} B.R :=
  (copy ℚ_[p] B.R).symm.toAlgHom.comp
    (B.j.comp ((intoUnramified d.i.F).comp (copy ℚ_[p] (unramified d.i.F)).toAlgHom))

theorem fixed_field (h : Laws B) (d : Position v) (x : ULift.{u} B.R) :
    (∀ g : decomp v.w, action B (d.lift g) x = x) ↔ ∃ y, onField B d y = x := by
  constructor
  · intro hx
    obtain ⟨a,ha⟩ := (h.fixed d.i.F d.i.finite x.down).mp (by
      intro s hs
      obtain ⟨g,rfl⟩ := d.onto s hs
      exact congrArg ULift.down (hx g))
    exact ⟨ULift.up a,ULift.ext _ _ ha⟩
  · rintro ⟨a,ha⟩ g
    exact ULift.ext _ _ ((h.fixed d.i.F d.i.finite x.down).mpr
      ⟨a.down,congrArg ULift.down ha⟩ _ (d.fixed g))

def localPeriods (h : Laws B) (d : Position v) : RationalPeriods ℚ_[p] (decomp v.w) where
  R := ULift.{u} B.R
  σ := (action B).comp d.lift
  F := ULift.{u} (unramified d.i.F)
  finite := by
    haveI := finite_unramified d.i.F d.i.finite
    exact Module.Finite.equiv (copy ℚ_[p] (unramified d.i.F)).symm.toLinearEquiv
  j := onField B d
  fixed := fixed_field h d

def theory (B : Models) (h : Valid B) : RationalTheory.{u} where
  atPlace {p} _ {K} _ _ z w hw :=
    let t : PointAt K p := ⟨z.val,w,(not_iff_not.mp Primes.below_ne).mpr z.property,hw⟩
    localPeriods (h p) (position t)

end BUFM.PositiveBG.Crystalline.Rational

end
end


-- Positive.FixedPeriodsAtEveryOpenSubgroupOfInertia
section


/-! # The same inertia invariants and the same cyclotomic period at all places -/
noncomputable section
namespace BUFM.PositiveBG.Crystalline.Rational
open Primes Reduction IsLocalRing Matrix Module
open SinglePlace SinglePlace.Induction SinglePlace.OrdinaryGrading
open SinglePlace.Hodge.TateFixed Inertial
open PlaceRing PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open scoped Classical
universe u v
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 480000
variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

variable {v : PointAt K p} {B : Model p}

theorem inertial_test (h : Laws B) (d : Position v)
    (U : OpenSubgroup (inertia v.w)) (x : ULift.{u} B.R) :
    (∀ g ∈ U, action B (d.lift (AtCoefficient.incl v.w g)) x = x) ↔
      ∀ s : G p, Inertia s → B.σ s x.down = x.down := by
  constructor
  · intro hx
    obtain ⟨T,hT,ht⟩ := d.finite_test U
    apply h.inertia T hT
    intro s hs hi
    obtain ⟨g,hg,rfl⟩ := ht s hs hi
    exact congrArg ULift.down (hx g hg)
  · intro hx g _
    have hi : Inertia (d.lift (AtCoefficient.incl v.w g)) :=
      (d.inertial _).mpr g.property
    exact ULift.ext _ _ (hx _ hi)

theorem period_at (h : Laws B) (d : Position v) :
    ∃ t : (ULift.{u} B.R)ˣ, ∀ g : inertia v.w,
      action B (d.lift (AtCoefficient.incl v.w g)) t.val =
        algebraMap ℚ_[p] (ULift.{u} B.R) (rationalEpsilon v g).val * t.val := by
  obtain ⟨t,ht⟩ := h.period
  refine ⟨Units.map (copy ℚ_[p] B.R).symm.toRingEquiv.toRingHom.toMonoidHom t,?_⟩
  intro g
  have he := ht (d.lift (AtCoefficient.incl v.w g))
  rw [d.cyclotomic] at he
  exact ULift.ext _ _ he

theorem at_all_places (B : Models) (h : Valid B) :
    InertiaPeriods (theory.{u} B h) where
  fixed {_} _ _ {p} _ v := by
    refine ⟨{x : ULift.{u} (B p).R | ∀ s : G p, Inertia s → (B p).σ s x.down = x.down},?_⟩
    exact inertial_test (h p) (position v)
  period {_} _ _ {p} _ v := period_at (h p) (position v)

end BUFM.PositiveBG.Crystalline.Rational

end
end


-- Positive.ContinuityOfOrbitsInTheCompletedAlgebraicClosure
section



/-! # The Galois orbits in the completed algebraic closure are continuous -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial
open Matrix Module Primes Reduction
open scoped Classical
universe u v
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
variable {p : ℕ} [Fact p.Prime] {B : Cp.{0} p}
    {L : IntermediateField ℚ_[p] (A p)}
    {I F E : Type u} [Group I] [Field F] [Field E]

namespace RationalSen

theorem preserves_norm (D : Cp.{0} p) (g : G p) (x : D.C) :
    ‖operation D g x‖ = ‖x‖ := by
  refine (dense D).induction_on x (p:=fun y ↦ ‖operation D g y‖ = ‖y‖)
    (isClosed_eq (action_cont D g).norm continuous_norm) ?_
  intro z
  change ‖action D g (emb D z)‖ = _
  rw [on_base]
  let h := Transport.inverse_on_base (upAction.{0} g) (fixed g)
  let D' : Cp.{0} p := Transport.completion (upAction g).symm h D.algebraic D
  exact D'.compare_norm D (ULift.up z)

theorem preserves_distance (D : Cp.{0} p) (g : G p) (x y : D.C) :
    dist (operation D g x) (operation D g y) = dist x y := by
  rw [dist_eq_norm,dist_eq_norm,← map_sub,preserves_norm]

theorem orbit (D : Cp.{0} p) (x : D.C) : Continuous (fun g : G p ↦ operation D g x) := by
  apply continuous_iff_continuousAt.mpr
  intro g
  apply Metric.continuousAt_iff'.mpr
  intro ε hε
  obtain ⟨z,hz⟩ := (dense D).exists_dist_lt x (half_pos hε)
  let E := IntermediateField.adjoin ℚ_[p] ({z} : Set (A p))
  haveI : FiniteDimensional ℚ_[p] E :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral z)
  have ho := E.fixingSubgroup_isOpen.leftCoset g
  filter_upwards [ho.eventually_mem ⟨1,E.fixingSubgroup.one_mem,mul_one g⟩]
  rintro _ ⟨s,hs,rfl⟩
  have hfix := (E.mem_fixingSubgroup_iff _).mp hs z
    (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _))
  have he : operation D (g*s) (emb D z) = operation D g (emb D z) := by
    change action D (g*s) _ = action D g _
    rw [on_base,on_base,AlgEquiv.mul_apply,hfix]
  change dist (operation D (g*s) x) (operation D g x) < ε
  refine lt_of_le_of_lt (dist_triangle _ (operation D (g*s) (emb D z)) _) ?_
  rw [preserves_distance,he,preserves_distance,dist_comm (emb D z)]
  exact (add_lt_add hz hz).trans_eq (add_halves ε)

end RationalSen
end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial

end
end


-- Positive.TheRationalAdmissibilityCriterionOnInertia
section


/-! # Sen's criterion on the underlying rational representation -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial
open Matrix Module Primes Reduction
open scoped Classical
universe u v
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
variable {p : ℕ} [Fact p.Prime] {B : Cp.{0} p}
    {L : IntermediateField ℚ_[p] (A p)}
    {I F E : Type u} [Group I] [Field F] [Field E]

namespace RationalSen

abbrev group (M : IntermediateField ℚ_[p] (A p)) : Subgroup (G p) :=
  subgroup p ⊓ M.fixingSubgroup

/-- The dual has a full set of invariant linear forms after scalar
extension. All forms refer to the same rational representation. -/
def admissible (B : Cp.{0} p) (M L : IntermediateField ℚ_[p] (A p))
    (r : group M →* Module.End ℚ_[p] L) : Prop :=
  letI := ((emb B).comp (algebraMap ℚ_[p] (A p))).toAlgebra
  ∃ f : Basis (L →ₐ[ℚ_[p]] A p) B.C (L →ₗ[ℚ_[p]] B.C),
    ∀ (g : group M) i v, f i (r g v) = operation B g.val (f i v)

/-- Fontaine, Exposé III, §3.2, over the base of §5.1.5. Use the
criterion for the rational dual. The topology on the finite rational
space L is given by its inclusion into the completed closure. -/
def criterion (B : Cp.{0} p) : Prop :=
  ∀ (M L : IntermediateField ℚ_[p] (A p)) [FiniteDimensional ℚ_[p] M]
    [FiniteDimensional ℚ_[p] L] (r : group M →* Module.End ℚ_[p] L),
    (∀ v : L, Continuous (fun g : group M ↦ emb B (r g v).val)) →
    admissible B M L r → (Set.range r).Finite

variable {M : IntermediateField ℚ_[p] (A p)}

def restriction (a : group M →* L) : group M →* Module.End ℚ_[p] L :=
  (Algebra.lmul ℚ_[p] L).toMonoidHom.comp a

/-- A weight zero period for every embedding. -/
def split (B : Cp.{0} p) (a : group M →* L) : Prop :=
  ∀ σ : L →ₐ[ℚ_[p]] A p, σ.fieldRange ≤ M ∧ ∃ x : B.C, x ≠ 0 ∧
    ∀ g : group M, emb B (σ (a g)) * operation B g.val x = x

theorem split.continuous {a : group M →* L} (h : split B a) (v : L) :
    Continuous (fun g : group M ↦ emb B (restriction a g v).val) := by
  obtain ⟨_,x,hx,he⟩ := h L.val
  have ho : Continuous (fun g : group M ↦ operation B g.val x) :=
    (orbit B x).comp continuous_subtype_val
  have hn (g : group M) : operation B g.val x ≠ 0 :=
    (map_ne_zero_iff _ (operation B g.val).injective).mpr hx
  refine ((continuous_const (y:=x) |>.div ho hn).mul
    (continuous_const (y:=emb B v.val))).congr (fun g ↦ ?_)
  change x / operation B g.val x * emb B v.val = emb B ((a g).val * v.val)
  rw [map_mul,(div_eq_iff (hn g)).mpr (he g).symm]
  rfl

end RationalSen
end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial

end
end


-- Positive.ARationalInvariantBasisFromAllCoefficientPeriods
section


/-! # A full invariant basis for the rational dual from all the embeddings -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial
open Matrix Module Primes Reduction
open scoped Classical
universe u v
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
variable {p : ℕ} [Fact p.Prime] {B : Cp.{0} p}
    {L : IntermediateField ℚ_[p] (A p)}
    {I F E : Type u} [Group I] [Field F] [Field E]

namespace RationalSen
variable {M : IntermediateField ℚ_[p] (A p)} [FiniteDimensional ℚ_[p] L]

theorem split.basis {a : group M →* L} (h : split B a) :
    admissible B M L (restriction a) := by
  letI := ((emb B).comp (algebraMap ℚ_[p] (A p))).toAlgebra
  let ι : A p →ₐ[ℚ_[p]] B.C := ⟨emb B,fun _ ↦ rfl⟩
  let ext := fun σ : L →ₐ[ℚ_[p]] A p ↦ ι.comp σ
  have hinj : Function.Injective ext := by
    intro σ τ e
    exact AlgHom.ext fun z ↦ ι.injective (DFunLike.congr_fun e z)
  choose x hx he using fun σ ↦ (h σ).2
  let u := fun σ ↦ (Units.mk0 (x σ) (hx σ))⁻¹
  have hlin := ((linearIndependent_algHom_toLinearMap ℚ_[p] L B.C).comp ext hinj).units_smul u
  haveI : Nonempty (L →ₐ[ℚ_[p]] A p) := ⟨L.val⟩
  have hdim : Fintype.card (L →ₐ[ℚ_[p]] A p) = finrank B.C (L →ₗ[ℚ_[p]] B.C) := by
    rw [AlgHom.card,Module.finrank_linearMap,Module.finrank_self,mul_one]
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hlin hdim,?_⟩
  intro g σ v
  rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  change (x σ)⁻¹ * emb B (σ (a g * v)) =
    operation B g.val ((x σ)⁻¹ * emb B (σ v))
  have hfix := (M.mem_fixingSubgroup_iff g.val).mp g.property.2 (σ v)
    ((h σ).1 (show σ v ∈ σ.fieldRange from ⟨v,rfl⟩))
  have hval : operation B g.val (emb B (σ v)) = emb B (σ v) :=
    (on_base _ _ _).trans (congrArg (emb B) hfix)
  rw [map_mul,map_mul,map_mul (operation B g.val),map_inv₀,hval,← mul_assoc]
  congr 1
  apply eq_inv_of_mul_eq_one_left
  rw [mul_assoc,he σ g,inv_mul_cancel₀ (hx σ)]

theorem split.finite [FiniteDimensional ℚ_[p] M] (H : criterion B)
    {a : group M →* L} (h : split B a) : (Set.range a).Finite := by
  have hf := H M L (restriction a) h.continuous h.basis
  refine (hf.image (fun f ↦ f 1)).subset ?_
  rintro _ ⟨g,rfl⟩
  exact ⟨restriction a g,Set.mem_range_self _,mul_one _⟩

end RationalSen
end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial

end
end


-- Positive.TheCharacterDeterminedBySimultaneousPeriods
section


/-! # The character determined by a common family of periods -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial
open Matrix Module Primes Reduction
open scoped Classical
universe u v
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
variable {p : ℕ} [Fact p.Prime] {B : Cp.{0} p}
    {L : IntermediateField ℚ_[p] (A p)}
    {I F E : Type u} [Group I] [Field F] [Field E]

namespace RationalSen
variable {M : IntermediateField ℚ_[p] (A p)}

def relation (B : Cp.{0} p) (x : (L →ₐ[ℚ_[p]] A p) → B.C)
    (g : group M) (b : L) : Prop :=
  ∀ σ : L →ₐ[ℚ_[p]] A p, emb B (σ b) * operation B g.val (x σ) = x σ

variable {x : (L →ₐ[ℚ_[p]] A p) → B.C} {g k : group M} {a b : L}

theorem relation.unique (h : relation B x g a) (h' : relation B x g b)
    (hx : x L.val ≠ 0) : a = b :=
  L.val.injective ((emb B).injective (mul_right_cancel₀
    ((map_ne_zero_iff _ (operation B g.val).injective).mpr hx)
    ((h L.val).trans (h' L.val).symm)))

theorem relation.one (x : (L →ₐ[ℚ_[p]] A p) → B.C) : relation B x (1 : group M) 1 := by
  intro σ
  rw [map_one,map_one,one_mul,Subgroup.coe_one,map_one]
  rfl

theorem relation.mul (h : relation B x g a) (h' : relation B x k b)
    (hM : ∀ σ : L →ₐ[ℚ_[p]] A p, σ.fieldRange ≤ M) :
    relation B x (g*k) (a*b) := by
  intro σ
  have hfix := (M.mem_fixingSubgroup_iff g.val).mp g.property.2 (σ b)
    (hM σ (show σ b ∈ σ.fieldRange from ⟨b,rfl⟩))
  have hz : operation B g.val (emb B (σ b)) = emb B (σ b) :=
    (on_base _ _ _).trans (congrArg (emb B) hfix)
  rw [map_mul,map_mul,mul_assoc,Subgroup.coe_mul,map_mul]
  change emb B (σ a) * (emb B (σ b) * operation B g.val (operation B k.val (x σ))) = x σ
  rw [← hz,← map_mul,h' σ,h σ]

theorem finite_values [FiniteDimensional ℚ_[p] M] [FiniteDimensional ℚ_[p] L]
    (H : criterion B) (hM : ∀ σ : L →ₐ[ℚ_[p]] A p, σ.fieldRange ≤ M)
    (hx : ∀ σ, x σ ≠ 0) (he : ∀ g : group M, ∃ b, relation B x g b) :
    Set.Finite {b : L | ∃ g : group M, relation B x g b} := by
  choose f hf using he
  let a : group M →* L := {
    toFun := f
    map_one' := (hf 1).unique (relation.one x) (hx _)
    map_mul' := fun g k ↦ (hf _).unique ((hf g).mul (hf k) hM) (hx _) }
  have hs : split B a := fun σ ↦ ⟨hM σ,x σ,hx σ,fun g ↦ hf g σ⟩
  refine (hs.finite H).subset ?_
  rintro b ⟨g,hg⟩
  exact ⟨g,(hf g).unique hg (hx _)⟩

end RationalSen
end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial

end
end


-- Positive.SenForLinesAboveTheMaximalUnramifiedField
section


/-! # Rational admissibility and the special case of rational multipliers -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial
open Matrix Module Primes Reduction
open scoped Classical
universe u v
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
variable {p : ℕ} [Fact p.Prime] {B : Cp.{0} p}
    {L : IntermediateField ℚ_[p] (A p)}
    {I F E : Type u} [Group I] [Field F] [Field E]

def stablyGenerated (B : Cp.{0} p) (L : IntermediateField ℚ_[p] (A p)) (x : B.C) :=
  ∀ g ∈ L.fixingSubgroup, Inertia g → ∃ a : L, operation B g x = emb B a.val * x

open RationalSen

/-- The external theorem concerns the entire rational representation. -/
def senRational : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∃ B : Cp.{0} p, criterion B

/-- In dimension one over the prime field, there is only one embedding. -/
def finiteOrbits (B : Cp.{0} p) : Prop :=
  ∀ x : B.C, x ≠ 0 → stablyGenerated B ⊥ x →
    Set.Finite {y | ∃ g : G p, Inertia g ∧ operation B g x = y}

theorem rational_embedding (σ : (⊥ : IntermediateField ℚ_[p] (A p)) →ₐ[ℚ_[p]] A p)
    (b : (⊥ : IntermediateField ℚ_[p] (A p))) : σ b = b.val := by
  obtain ⟨c,hc⟩ := IntermediateField.mem_bot.mp b.property
  have e : b = algebraMap ℚ_[p] _ c := Subtype.ext hc.symm
  exact (congrArg σ e).trans ((σ.commutes c).trans hc)

theorem senRational.orbits (h : senRational) (p : ℕ) [Fact p.Prime] :
    ∃ B : Cp.{0} p, finiteOrbits B := by
  obtain ⟨D,hD⟩ := h p
  refine ⟨D,?_⟩
  intro x hx hs
  let L : IntermediateField ℚ_[p] (A p) := ⊥
  let y : (L →ₐ[ℚ_[p]] A p) → D.C := fun _ ↦ x
  have hm (σ : L →ₐ[ℚ_[p]] A p) : σ.fieldRange ≤ L := by
    rintro _ ⟨b,rfl⟩
    change σ b ∈ L
    rw [rational_embedding σ b]
    exact b.property
  have he (g : group L) : ∃ a, relation D y g a := by
    obtain ⟨a,ha⟩ := hs g.val g.property.2 g.property.1
    have hn : emb D a.val ≠ 0 := left_ne_zero_of_mul
      (ha ▸ (map_ne_zero_iff _ (operation D g.val).injective).mpr hx)
    refine ⟨a⁻¹,fun σ ↦ ?_⟩
    rw [rational_embedding σ]
    change emb D a.val⁻¹ * operation D g.val x = x
    rw [ha,map_inv₀,inv_mul_cancel_left₀ hn]
  have hf := finite_values hD hm (x:=y) (fun _ ↦ hx) he
  refine (hf.image (fun a ↦ x / emb D a.val)).subset ?_
  rintro _ ⟨g,hg,rfl⟩
  have hL : g ∈ L.fixingSubgroup := by
    rw [show L = ⊥ from rfl,IntermediateField.fixingSubgroup_bot]
    trivial
  let s : group L := ⟨g,hg,hL⟩
  obtain ⟨a,ha⟩ := he s
  have hu : emb D a.val * operation D g x = x := ha L.val
  refine ⟨a,⟨s,ha⟩,(div_eq_iff (left_ne_zero_of_mul (hu.symm ▸ hx))).mpr ?_⟩
  rw [mul_comm,hu]
  
end BUFM.PositiveBG.SinglePlace.Hodge.TateFixed.Inertial

end
end
