import CoreBatch10293
import CoreBatch10317
import CoreBatch00350
import CoreBatch00362
import CoreBatch00364
import CoreBatch00348
import CoreBatch00330
import CoreBatch10278
import BUFM.ReadTameMatrix
import CoreBatch00332
import BUFM.CompleteAdjoining
import CoreBatch00353
import Mathlib.FieldTheory.Galois.Infinite


-- Positive.GeometricOnFixedRoots
section



/-! # The geometric Artin map on decomposition-invariant roots and its inertial representatives -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Matrix Module IsLocalRing Primes NormSymbol Reduction
universe u
set_option maxHeartbeats 2850000
set_option synthInstance.maxHeartbeats 250000
namespace AlgebraicUnits
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}

namespace Chart
variable (C : Chart v w)

def unit : fixedRoots w →* (O v)ˣ where
  toFun x := (C.exists_unit x).choose
  map_one' := by
    apply Units.ext
    apply Coefficient.closure_injective (O v)
    rw [(C.exists_unit 1).choose_spec]
    exact (map_one C.i).trans (map_one _).symm
  map_mul' x y := by
    apply Units.ext
    apply Coefficient.closure_injective (O v)
    rw [Units.val_mul,map_mul,(C.exists_unit x).choose_spec,(C.exists_unit y).choose_spec,
      (C.exists_unit (x*y)).choose_spec]
    exact map_mul C.i x.val.val y.val.val

theorem unit_value (x : fixedRoots w) :
    algebraMap (O v) (Ω v) (C.unit x).val = C.i x.val.val :=
  (C.exists_unit x).choose_spec

theorem unit_injective : Function.Injective C.unit := by
  intro x y h
  apply Subtype.ext
  apply Units.ext
  apply C.i.injective
  rw [← C.unit_value,← C.unit_value,h]

def geometric (A : Symbol v w) : fixedRoots w →* ab w :=
  (A.recMap.comp (toField v)).comp C.unit

theorem inertial (A : Symbol v w) (x : fixedRoots w) :
    C.geometric A x ∈ (onInertia w).range := by
  rw [← A.units]
  exact ⟨C.unit x,rfl⟩

def arithmetic (A : Symbol v w) : NormSymbol.Reciprocity w where
  art := (C.geometric A)⁻¹
  units x := by
    obtain ⟨i,hi⟩ := (onInertia w).range.inv_mem (C.inertial A x)
    exact ⟨AtCoefficient.incl w i,i.property,hi⟩

theorem art_value (A : Symbol v w) (x : fixedRoots w) :
    (C.arithmetic A).art x = (A.recMap (toField v (C.unit x)))⁻¹ := rfl
end Chart

end AlgebraicUnits
end BUFM.PositiveBG.PlaceRing.DirectArtin

end
end


-- Positive.IntrinsicRootUnit
section


/-! # The map on fixed roots is intrinsic to the prolongation -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Matrix Module IsLocalRing Primes NormSymbol Reduction
universe u
set_option maxHeartbeats 2850000
set_option synthInstance.maxHeartbeats 250000
namespace AlgebraicUnits
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}

namespace Chart
variable (C C' : Chart v w)

theorem compare :
    ∃ g : decomp w, ∀ x, C.i (actOn g.val x) = C'.i x := by
  letI := C.i.toAlgebra
  letI := (ground v).toAlgebra
  letI : IsScalarTower K (AlgebraicClosure K) (Ω v) :=
    IsScalarTower.of_algebraMap_eq (fun x ↦ (C.onK x).symm)
  let f : AlgebraicClosure K →ₐ[K] Ω v := {C'.i with commutes' := C'.onK}
  let g : GK K := f.restrictNormal' (AlgebraicClosure K)
  have hg (x) : C.i (actOn g x) = C'.i x :=
    f.restrictNormal_commutes (AlgebraicClosure K) x
  refine ⟨⟨g,?_⟩,hg⟩
  intro x
  have h : onInt C.i (applyInt g x) = onInt C'.i x := Subtype.ext (hg x.val)
  exact (C.place (applyInt g x)).symm.trans (h.symm ▸ C'.place x)

theorem unit_eq : C.unit = C'.unit := by
  obtain ⟨g,hg⟩ := C.compare C'
  apply MonoidHom.ext
  intro x
  apply Units.ext
  apply Coefficient.closure_injective (O v)
  rw [C.unit_value,C'.unit_value,← hg,x.property.2 g]

end Chart

def rootUnit (v : Place K) (w : RootIdeal K) (hw : Above w v) :
    fixedRoots w →* (O v)ˣ := (chart_exists hw).some.unit

theorem rootUnit_value (hw : Above w v) (C : Chart v w) (x : fixedRoots w) :
    algebraMap (O v) (Ω v) (rootUnit v w hw x).val = C.i x.val.val := by
  rw [rootUnit, Chart.unit_eq _ C]
  exact C.unit_value x

end AlgebraicUnits
end BUFM.PositiveBG.PlaceRing.DirectArtin

end
end


-- Positive.GeometricBrauerPairing
section



/-! # The class formation pairing in the geometric convention and the integral connecting cocycle -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Matrix Module IsLocalRing Primes NormSymbol Reduction
universe u
set_option maxHeartbeats 2850000
set_option synthInstance.maxHeartbeats 250000
namespace AlgebraicUnits
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {w : RootIdeal K}

open CompactSupport.Segment

/-- Evaluation of the local invariant on the cup of a multiplicative element
and the integral connecting class of a finite character. The direct local
symbol sends a uniformizer to geometric Frobenius. -/
def ClassPairing (A : Symbol v w) (φ : Invariant (decomp w).subtype) : Prop :=
  ∀ (C : Chart v w) (u : (AlgebraicClosure K)ˣ) (hu : ∀ g : decomp w, actOn g.val u.val = u.val)
    (a : (panel v).Fˣ), algebraMap (FractionRing (O v)) (Ω v) a.val = C.i u.val →
    ∀ (n : ℕ) [NeZero n] (χ : decomp w → ZMod n) (hc : IsLocallyConstant χ)
      (e : ∀ g h, χ (g*h) = χ g + χ h)
      (ψ : ab w →* Multiplicative (ZMod n)), (∀ g, (ψ (proj w g)).toAdd = χ g) →
      φ (qTwo _ (cyclic (decomp w).subtype u hu χ hc e)) =
        -fraction n (ψ (A.recMap a)).toAdd

omit [NumberField K] in
theorem on_abelianization {n : ℕ} (χ : decomp w → ZMod n) (hc : IsLocallyConstant χ)
    (e : ∀ g h, χ (g*h) = χ g + χ h) :
    ∃ ψ : ab w →* Multiplicative (ZMod n), ∀ g, (ψ (proj w g)).toAdd = χ g := by
  let f : decomp w →* Multiplicative (ZMod n) :=
    { toFun := fun g ↦ Multiplicative.ofAdd (χ g)
      map_one' := by
        change χ 1 = 0
        have h := e 1 1
        rw [one_mul] at h
        exact add_left_cancel (h.symm.trans (add_zero (χ 1)).symm)
      map_mul' := e }
  have hf : IsLocallyConstant f := hc.comp Multiplicative.ofAdd
  have hk : (commutator (decomp w)).topologicalClosure ≤ f.ker :=
    Subgroup.topologicalClosure_minimal _ (Abelianization.commutator_subset_ker f)
      (hf.isClosed_fiber 1)
  exact ⟨QuotientGroup.lift _ f hk,fun _ ↦ rfl⟩

theorem normalize {A : Symbol v w} {φ : Invariant (decomp w).subtype}
    (h : ClassPairing A φ) (hw : Above w v) :
    Normalized φ ((chart_exists hw).some.arithmetic A) := by
  intro u x hx n hn χ hc e
  obtain ⟨ψ,hψ⟩ := on_abelianization χ hc e
  let C := (chart_exists hw).some
  let a := toField v (rootUnit v w hw u)
  have he : algebraMap (FractionRing (O v)) (Ω v) a.val = C.i u.val.val :=
    rootUnit_value hw C u
  have hx' : proj w x = (A.recMap a)⁻¹ := hx
  rw [h C u.val u.property.2 a he n χ hc e ψ hψ,← hψ x,hx',map_inv]
  exact (map_neg (fraction n) (ψ (A.recMap a)).toAdd).symm

end AlgebraicUnits
end BUFM.PositiveBG.PlaceRing.DirectArtin

end
end


-- Positive.PresentationOnCompletedField
section




/-! # The full tame quotient of a complete discrete valuation field -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin.AlgebraicUnits
open IsLocalRing Primes Tame Topology Chart
universe u
set_option maxHeartbeats 2350000
set_option synthInstance.maxHeartbeats 250000
open scoped Classical

structure FullTame (ℓ q : ℕ) {G : Type u} [Group G] [TopologicalSpace G]
    (inertial : G → Prop) (φ : G) where
  H : Type u
  [group : Group H]
  [top : TopologicalSpace H]
  [cont : IsTopologicalGroup H]
  [compact : CompactSpace H]
  β : G →* H
  quotient : IsQuotientMap β
  wild : ProResidue ℓ β.ker
  inside : ∀ x ∈ β.ker, inertial x
  τ : G
  inert : inertial τ
  generated : ∀ x, inertial x → β x ∈ closure (Subgroup.zpowers (β τ) : Set H)
  presentation : FullRelation q (β φ) (β τ)

attribute [instance] FullTame.group FullTame.top FullTame.cont FullTame.compact

/-- The profinite presentation of the tame quotient with arithmetic Frobenius. -/
def LocalTameTheorem.{a} : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (R : Type a) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)] [CharP (ResidueField R) ℓ]
    [CharZero R] (φ : LocalGroup R), ResiduePower R φ (Nat.card (ResidueField R)) →
    Nonempty (FullTame ℓ (Nat.card (ResidueField R)) (fun α ↦ ResiduePower R α 1) φ)

end BUFM.PositiveBG.PlaceRing.DirectArtin.AlgebraicUnits

end
end


-- Positive.TamePresentationAtAProlongation
section



/-! # Reading the complete tame quotient at a chosen arithmetic Frobenius lift -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin.AlgebraicUnits
open IsLocalRing Primes Tame Topology Chart
universe u
set_option maxHeartbeats 2350000
set_option synthInstance.maxHeartbeats 250000
open scoped Classical

open Reduction
variable {K : Type u} [Field K] [NumberField K] {p ℓ : ℕ}

theorem FullTame.at_prime (z : Frobenius K) (hp : p.Prime)
    (hℓ : ℓ.Coprime p) (hq : (Primes.norm z.v).Coprime p)
    {G : Type u} [Group G] [TopologicalSpace G] {I : G → Prop}
    (e : decomp z.w ≃ₜ* G)
    (hi : ∀ x : decomp z.w, I (e x) ↔ InertiaAt z.w x.val)
    (A : FullTame ℓ (Primes.norm z.v) I (e ⟨z.φ,frob_decomp z.frob⟩)) :
    Nonempty (TameQuotient p z) := by
  let f := A.β.comp e.toMulEquiv.toMonoidHom
  let τ := e.symm A.τ
  have he : f τ = A.β A.τ := congrArg A.β (e.apply_symm_apply A.τ)
  refine ⟨{ H := A.H
            β := f
            onto := A.quotient.comp e.toHomeomorph.isQuotientMap
            ker := pro_residue_pullback e A.β A.wild hℓ
            inertia := fun x hx ↦ (hi x).mp (A.inside (e x) hx)
            τ := τ
            inert := (hi τ).mp ?_
            generated := ?_
            coordinates := ?_ }⟩
  · change I (e (e.symm A.τ))
    rw [e.apply_symm_apply]
    exact A.inert
  · intro x hx
    rw [he]
    exact A.generated (e x) ((hi x).mpr hx)
  · rw [he]
    exact A.presentation.coordinates hq hp.ne_zero

end BUFM.PositiveBG.PlaceRing.DirectArtin.AlgebraicUnits

end
end


-- Positive.FullTameFields
section




/-! # Deriving the marked tame coordinates from the full local presentation -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin.AlgebraicUnits
open IsLocalRing Primes Tame Topology Chart
universe u
set_option maxHeartbeats 2350000
set_option synthInstance.maxHeartbeats 250000
open scoped Classical

open Reduction
variable {K : Type u} [Field K] [NumberField K] {p : ℕ}

theorem LocalTameTheorem.quotients (h : LocalTameTheorem.{u}) (K : Type u)
    [Field K] [NumberField K] (p : ℕ) (hp : p.Prime) : SemidirectTame K p := by
  intro z hz
  obtain ⟨C⟩ := chart_exists z.frob.1
  let ℓ := Primes.below z.v
  have hℓ := RationalSet.prime z.v
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  haveI : CharP (ResidueField (O z.v)) ℓ := residue_char z.v rfl
  have he : Nat.card (ResidueField (O z.v)) = Primes.norm z.v :=
    Nat.card_congr (residue_at z.v).toEquiv
  have hc : ℓ.Coprime p := (Nat.coprime_primes hℓ hp).mpr hz
  have hq : (Primes.norm z.v).Coprime p := by
    rw [norm_count]
    exact hc.pow_left _
  let e := (C.onto z.frob.1).symm
  let φ : decomp z.w := ⟨z.φ,frob_decomp z.frob⟩
  have ht := h ℓ (O z.v) (e φ)
  rw [he] at ht
  obtain ⟨A⟩ := ht ((C.frobenius_back z.frob.1 φ).mpr z.frob)
  exact FullTame.at_prime z hp hc hq e (C.inertia_back z.frob.1) A

end BUFM.PositiveBG.PlaceRing.DirectArtin.AlgebraicUnits

end
end


-- Positive.ResidueUnitQuotientOfTameInertia
section





/-! # The cyclic residue-unit quotient of the full tame group -/
noncomputable section
namespace BUFM.TameGeometry.MatrixTheorem
open Matrix IsLocalRing Tame PositiveBG.PlaceRing.DirectArtin.AlgebraicUnits Topology
open scoped Classical
universe u
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 270000

variable {A R F G : Type u} [CommRing A] [CommRing R] [Field F] [Finite F]
    [Group G] [TopologicalSpace G] {ι : Type u} [Fintype ι] [DecidableEq ι]
    {p ℓ q : ℕ} {I : G → Prop} {φ : G} {g : Fˣ}
    {χ : ι → Fˣ →* Aˣ} {f : AmbientRing ι A →+* R} {l : A →+* R}


/-- A coordinate in the cyclic quotient of order q − 1. The
unramified lift is normalized to have trivial coordinate. -/
structure ResidueCoordinate (T : FullTame ℓ q I φ) (g : Fˣ) where
  d : T.H →* Fˣ
  lc : IsLocallyConstant d
  unramified : d (T.β φ) = 1
  at_tau : d (T.β T.τ) = g

theorem residue_coordinate (T : FullTame ℓ q I φ) (g : Fˣ) (h : Nat.card F = q) :
    Nonempty (ResidueCoordinate T g) := by
  let e : Fˣ ≃* Shrink.{0} Fˣ := Shrink.mulEquiv.symm
  haveI : Finite (Shrink.{0} Fˣ) := Finite.of_equiv Fˣ e.toEquiv
  have eg : g ^ q = g := by
    apply Units.ext
    letI := Fintype.ofFinite F
    rw [Units.val_pow_eq_pow_val,← h,Nat.card_eq_fintype_card,FiniteField.pow_card]
  have er : 1 * e g = (e g)^q * 1 := by rw [one_mul,mul_one,← map_pow,eg]
  obtain ⟨b,hb,h₁,h₂⟩ := T.presentation.maps _ 1 (e g) er
  exact ⟨⟨e.symm.toMonoidHom.comp b,hb.comp e.symm,
    by change e.symm (b _) = _; rw [h₁,map_one],
    by change e.symm (b _) = _; rw [h₂,e.symm_apply_apply]⟩⟩

theorem wild_prime_to (T : FullTame ℓ q I φ) (hl : ℓ.Coprime p) :
    PrimeTo p T.β.ker :=
  pro_residue_pullback (ContinuousMulEquiv.refl G) T.β T.wild hl

theorem local_relation (T : FullTame ℓ q I φ) (hl : ℓ.Coprime p)
    (hq : q.Coprime p) (hp : p ≠ 0) : LocalPair p q φ T.τ :=
  local_pair T.quotient (wild_prime_to T hl) T.presentation.action
    (fun F _ _ ↦ (T.presentation.coordinates hq hp).presentation F)

end BUFM.TameGeometry.MatrixTheorem

end
end


-- Positive.SimultaneousPowersAtEachInertialElement
section


/-! # An inertial element is a common nonnegative power in both finite quotients -/
noncomputable section
namespace BUFM.TameGeometry.MatrixTheorem
open Matrix IsLocalRing Tame PositiveBG.PlaceRing.DirectArtin.AlgebraicUnits Topology
open scoped Classical
universe u
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 270000

variable {A R F G : Type u} [CommRing A] [CommRing R] [Field F] [Finite F]
    [Group G] [TopologicalSpace G] {ι : Type u} [Fintype ι] [DecidableEq ι]
    {p ℓ q : ℕ} {I : G → Prop} {φ : G} {g : Fˣ}
    {χ : ι → Fˣ →* Aˣ} {f : AmbientRing ι A →+* R} {l : A →+* R}


theorem positive_exponent {D : Type u} [Group D] [Finite D] {x y : D}
    (h : x ∈ Subgroup.zpowers y) : ∃ n : ℕ, y^n = x := by
  obtain ⟨m,rfl⟩ := Subgroup.mem_zpowers_iff.mp h
  refine ⟨(m % (orderOf y : ℤ)).toNat,?_⟩
  rw [← zpow_natCast,Int.toNat_of_nonneg
    (Int.emod_nonneg _ (by exact_mod_cast (orderOf_pos y).ne')),zpow_mod_orderOf]

theorem simultaneous_inertia {D : Type u} [Group D] [Finite D]
    {T : FullTame ℓ q I φ} (d : ResidueCoordinate T g)
    (hl : ℓ.Coprime p) (hD : IsPGroup p D) {t : G →* D}
    (ht : IsLocallyConstant t) (x : G) (hx : I x) :
    ∃ m : ℕ, t x = t T.τ ^ m ∧ d.d (T.β x) = g ^ m := by
  obtain ⟨a,ha,he⟩ := descend_map T.quotient t (open_iff.mpr ht) (fun y hy ↦
    (wild_prime_to T hl).kills hD (f := t.comp T.β.ker.subtype)
      (ht.comp_continuous continuous_subtype_val) ⟨y,hy⟩)
  have hc := (open_iff.mp ha).prodMk d.lc
  let b := a.prod d.d
  obtain ⟨z,hz,hz'⟩ := mem_closure_iff.mp (T.generated x hx) _
    (hc.isOpen_fiber (b (T.β x))) rfl
  change b z = b (T.β x) at hz
  have hm : b (T.β x) ∈ Subgroup.zpowers (b (T.β T.τ)) := by
    obtain ⟨m,hm⟩ := Subgroup.mem_zpowers_iff.mp hz'
    exact Subgroup.mem_zpowers_iff.mpr ⟨m, by rw [← map_zpow,hm,hz]⟩
  obtain ⟨m,hm⟩ := positive_exponent hm
  rw [← map_pow] at hm
  have h₁ : a (T.β T.τ ^ m) = a (T.β x) := congrArg Prod.fst hm
  have h₂ : d.d (T.β T.τ ^ m) = d.d (T.β x) := congrArg Prod.snd hm
  rw [map_pow,he,he] at h₁
  rw [map_pow,d.at_tau] at h₂
  exact ⟨m,h₁.symm,h₂.symm⟩

end BUFM.TameGeometry.MatrixTheorem

end
end


-- Positive.CharacteristicPolynomialOnAllOfInertia
section


/-! # The characteristic polynomial condition on the full inertia group -/
noncomputable section
namespace BUFM.TameGeometry.MatrixTheorem
open Matrix IsLocalRing Tame PositiveBG.PlaceRing.DirectArtin.AlgebraicUnits Topology
open scoped Classical
universe u
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 270000

variable {A R F G : Type u} [CommRing A] [CommRing R] [Field F] [Finite F]
    [Group G] [TopologicalSpace G] {ι : Type u} [Fintype ι] [DecidableEq ι]
    {p ℓ q : ℕ} {I : G → Prop} {φ : G} {g : Fˣ}
    {χ : ι → Fˣ →* Aˣ} {f : AmbientRing ι A →+* R} {l : A →+* R}


def prescribed (l : A →+* R) (χ : ι → Fˣ →* Aˣ) (g : Fˣ) : Polynomial R :=
  typePolynomial (fun i ↦ l (value g (χ i)))

omit [Finite F] in
theorem prescribed_power {M : Matrix ι ι R} (h : M.charpoly = prescribed l χ g) (m : ℕ) :
    (M^m).charpoly = prescribed l χ (g^m) := by
  let D := diagonal (fun i ↦ l (value g (χ i)))
  have hd : M.charpoly = D.charpoly := by simp only [h,prescribed,typePolynomial,D,LocalBasis.diagonal_poly]
  rw [power_charpoly hd m]
  simp only [D,diagonal_pow,LocalBasis.diagonal_poly,prescribed,typePolynomial,value_pow,map_pow,Pi.pow_apply]

variable [IsLocalRing R] [Finite R] [Fact p.Prime] [CharP (ResidueField R) p]
    {T : FullTame ℓ q I φ} {t : G →* GL ι R}

/-- Framed lifts of the trivial representation, with the polynomial
prescribed on every inertial element. -/
structure IsLift {T : FullTame ℓ q I φ} (d : ResidueCoordinate T g)
    (l : A →+* R) (χ : ι → Fˣ →* Aˣ) (t : G →* GL ι R) : Prop where
  continuous : IsLocallyConstant t
  trivial : ∀ x, t x ∈ congruence ι R
  polynomial : ∀ x, I x → (t x).val.charpoly = prescribed l χ (d.d (T.β x))

theorem lift_from_generator (d : ResidueCoordinate T g) (hl : ℓ.Coprime p)
    (ht : IsLocallyConstant t) (hr : ∀ x, t x ∈ congruence ι R)
    (hm : (t T.τ).val.charpoly = prescribed l χ g) : IsLift d l χ t := by
  refine ⟨ht,hr,?_⟩
  intro x hx
  let s := t.codRestrict (congruence ι R) hr
  have hs : IsLocallyConstant s := by
    rw [IsLocallyConstant.iff_isOpen_fiber_apply]
    intro z
    change IsOpen {y | s y = s z}
    simpa only [s,MonoidHom.codRestrict_apply,Subtype.mk.injEq] using ht.isOpen_fiber (t z)
  obtain ⟨m,e,w⟩ := simultaneous_inertia d hl (congruence_p R) hs x hx
  have ex : t x = (t T.τ)^m := congrArg Subtype.val e
  rw [w,ex,Units.val_pow_eq_pow_val]
  exact prescribed_power hm m

end BUFM.TameGeometry.MatrixTheorem

end
end


-- Positive.MatrixMapsAndTameResidueConditions
section


/-! # The two evaluated matrices at a test ring -/
noncomputable section
namespace BUFM.TameGeometry.MatrixTheorem
open Matrix IsLocalRing Tame PositiveBG.PlaceRing.DirectArtin.AlgebraicUnits Topology
open scoped Classical
universe u
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 270000

variable {A R F G : Type u} [CommRing A] [CommRing R] [Field F] [Finite F]
    [Group G] [TopologicalSpace G] {ι : Type u} [Fintype ι] [DecidableEq ι]
    {p ℓ q : ℕ} {I : G → Prop} {φ : G} {g : Fˣ}
    {χ : ι → Fˣ →* Aˣ} {f : AmbientRing ι A →+* R} {l : A →+* R}


open Series
abbrev ev (f : AmbientRing ι A →+* R) (b : Bool) := TameGeometry.value f b

omit [Finite F] in
theorem evaluates_equations (hl : f.comp (base ι A) = l) :
    characterEquations q g χ ≤ RingHom.ker f ↔
      (ev f true).charpoly = prescribed l χ g ∧
      ev f false * ev f true = ev f true ^ q * ev f false := by
  rw [characterEquations_eq (α := fun i ↦ value g (χ i)) q (fun _ ↦ rfl),
    all_distinct,splitType,type_equations,tame,← hl]
  simp only [typePolynomial,Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,
    Polynomial.map_C,Function.comp_apply,RingHom.comp_apply,prescribed,ev,TameGeometry.value]

variable [IsLocalRing A] [IsLocalRing R] [Finite R]

theorem ev_reduction (f : AmbientRing ι A →+* R) (b : Bool) :
    (residue R).mapMatrix (ev f b) = 1 := by
  haveI : Finite (ResidueField R) := Finite.of_surjective _ residue_surjective
  haveI := toward_finite f
  rw [ev,TameGeometry.value,map_add,map_one,add_eq_left]
  apply Matrix.ext
  exact fun i j ↦ (residue_eq_zero_iff _).mpr (map_nonunit f _ (variable_mem (b,i,j)))

theorem ev_invertible (f : AmbientRing ι A →+* R) (b : Bool) :
    ∃ M : GL ι R, M ∈ congruence ι R ∧ M.val = ev f b := by
  have h : IsUnit (ev f b) := by
    rw [Matrix.isUnit_iff_isUnit_det,← residue_ne_zero_iff_isUnit,
      RingHom.map_det,ev_reduction,det_one]
    exact one_ne_zero
  exact ⟨h.unit,Units.ext (ev_reduction f b),h.unit_spec⟩

end BUFM.TameGeometry.MatrixTheorem

end
end


-- Positive.ContinuousLiftsFromMapsOfTheAmbientRing
section


/-! # Framed lifts with prescribed type from homomorphisms of the matrix ring -/
noncomputable section
namespace BUFM.TameGeometry.MatrixTheorem
open Matrix IsLocalRing Tame PositiveBG.PlaceRing.DirectArtin.AlgebraicUnits Topology
open scoped Classical
universe u
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 270000

variable {A R F G : Type u} [CommRing A] [CommRing R] [Field F] [Finite F]
    [Group G] [TopologicalSpace G] {ι : Type u} [Fintype ι] [DecidableEq ι]
    {p ℓ q : ℕ} {I : G → Prop} {φ : G} {g : Fˣ}
    {χ : ι → Fˣ →* Aˣ} {f : AmbientRing ι A →+* R} {l : A →+* R}


variable [IsLocalRing A] [IsLocalRing R] [Finite R] [Fact p.Prime] [CharP (ResidueField R) p]
    {T : FullTame ℓ q I φ} {t : G →* GL ι R}

theorem lift_from_map (d : ResidueCoordinate T g) (hl : ℓ.Coprime p) (hq : q.Coprime p)
    (he : f.comp (base ι A) = l) (hf : characterEquations q g χ ≤ RingHom.ker f) :
    ∃! t : G →* GL ι R, IsLift d l χ t ∧
      (t φ).val = ev f false ∧ (t T.τ).val = ev f true := by
  obtain ⟨hc,hr⟩ := (evaluates_equations he).mp hf
  obtain ⟨X,hX,eX⟩ := ev_invertible f false
  obtain ⟨Y,hY,eY⟩ := ev_invertible f true
  have hXY : X * Y = Y^q * X := by
    apply Units.ext
    rw [Units.val_mul,Units.val_mul,Units.val_pow_eq_pow_val,eX,eY,hr]
  have hp := congruence_p (p := p) (ι := ι) R
  have h := local_relation T hl hq (Fact.out : p.Prime).ne_zero
  obtain ⟨t,ht,ht',hφ,hτ⟩ := h.realize hp hX hY hXY
  rw [← hφ] at eX
  rw [← hτ] at eY
  refine ⟨t,⟨lift_from_generator d hl ht ht' (by rw [eY,hc]),eX,eY⟩,?_⟩
  rintro s ⟨hs,s₁,s₂⟩
  exact h.determine hp hs.continuous ht hs.trivial ht'
    (Units.ext (s₁.trans eX.symm)) (Units.ext (s₂.trans eY.symm))

end BUFM.TameGeometry.MatrixTheorem

end
end


-- Positive.TheUniqueHomomorphismAttachedToALocalLift
section


/-! # Reconstructing the homomorphism attached to an arbitrary lift -/
noncomputable section
namespace BUFM.TameGeometry.MatrixTheorem
open Matrix IsLocalRing Tame PositiveBG.PlaceRing.DirectArtin.AlgebraicUnits Topology
open scoped Classical
universe u
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 270000

variable {A R F G : Type u} [CommRing A] [CommRing R] [Field F] [Finite F]
    [Group G] [TopologicalSpace G] {ι : Type u} [Fintype ι] [DecidableEq ι]
    {p ℓ q : ℕ} {I : G → Prop} {φ : G} {g : Fˣ}
    {χ : ι → Fˣ →* Aˣ} {f : AmbientRing ι A →+* R} {l : A →+* R}


variable [IsLocalRing A] [IsLocalRing R] [Finite R] [IsAdicComplete (maximalIdeal R) R]
    [Fact p.Prime] [CharP (ResidueField R) p]
    {T : FullTame ℓ q I φ} {d : ResidueCoordinate T g} {t : G →* GL ι R}

omit [Finite F] in
theorem map_from_lift (hl : ℓ.Coprime p) (hq : q.Coprime p) (ht : IsLift d l χ t) :
    ∃! f : AmbientRing ι A →+* R, f.comp (base ι A) = l ∧
      characterEquations q g χ ≤ RingHom.ker f ∧
      (t φ).val = ev f false ∧ (t T.τ).val = ev f true := by
  haveI : Finite (ResidueField R) := Finite.of_surjective _ residue_surjective
  let U (b : Bool) := t (if b then T.τ else φ)
  have hu (b) : (residue R).mapMatrix (U b).val = 1 := congrArg Units.val (ht.trivial _)
  obtain ⟨f,hf,he⟩ := pair_exists l (fun b ↦ (U b).val) hu
  have eφ : ev f false = (t φ).val := he false
  have eτ : ev f true = (t T.τ).val := he true
  refine ⟨f,⟨hf,?_,eφ.symm,eτ.symm⟩,?_⟩
  · rw [evaluates_equations hf,eφ,eτ]
    have hc := ht.polynomial T.τ T.inert
    rw [d.at_tau] at hc
    have hp := congruence_p (p := p) (ι := ι) R
    have h := local_relation T hl hq (Fact.out : p.Prime).ne_zero
    have hr := congrArg Units.val (h.relation hp ht.continuous ht.trivial)
    rw [Units.val_mul,Units.val_mul,Units.val_pow_eq_pow_val] at hr
    exact ⟨hc,hr⟩
  rintro v ⟨hv,_,v₁,v₂⟩
  exact pair_unique (hv.trans hf.symm) (by
    rintro (_|_)
    · exact v₁.symm.trans eφ.symm
    · exact v₂.symm.trans eτ.symm)

end BUFM.TameGeometry.MatrixTheorem

end
end


-- Positive.CompletenessOfTheTameCoefficientAlgebra
section




/-! # The local coefficient algebra of the tame quotient -/
noncomputable section
namespace BUFM.TameGeometry.MatrixTheorem
open Matrix IsLocalRing Tame PositiveBG.PlaceRing.DirectArtin.AlgebraicUnits Topology
open scoped Classical
universe u
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 270000

variable {A R F G : Type u} [CommRing A] [CommRing R] [Field F] [Finite F]
    [Group G] [TopologicalSpace G] {ι : Type u} [Fintype ι] [DecidableEq ι]
    {p ℓ q : ℕ} {I : G → Prop} {φ : G} {g : Fˣ}
    {χ : ι → Fˣ →* Aˣ} {f : AmbientRing ι A →+* R} {l : A →+* R}


open Series

abbrev ringOf (q : ℕ) (g : Fˣ) (χ : ι → Fˣ →* Aˣ) := AmbientRing ι A ⧸ characterEquations q g χ
abbrev proj (q : ℕ) (g : Fˣ) (χ : ι → Fˣ →* Aˣ) := Ideal.Quotient.mk (characterEquations q g χ)
abbrev coeff (q : ℕ) (g : Fˣ) (χ : ι → Fˣ →* Aˣ) := (proj q g χ).comp (base ι A)

variable [IsLocalRing A]

omit [Finite F] in
theorem proper_equations (q : ℕ) (g : Fˣ) (h : ∀ i z, residue A (χ i z) = 1) :
    characterEquations q g χ ≠ ⊤ := by
  let r := (residue A).comp (MvPowerSeries.constantCoeff (Cells ι) A)
  have hr : r.comp (base ι A) = residue A := by
    ext a
    simp [r,base]
  have e (b : Bool) : ev r b = 1 := by
    rw [ev,TameGeometry.value,add_eq_left]
    ext i j
    change residue A (MvPowerSeries.constantCoeff _ _ (MvPowerSeries.X _)) = 0
    rw [MvPowerSeries.constantCoeff_X,map_zero]
  have hc (i) : residue A (value g (χ i)) = 1 := by
    rw [value,← map_inv (χ i),h]
  refine ne_top_of_le_ne_top (RingHom.ker_ne_top r) ?_
  rw [evaluates_equations hr,e,e,one_pow]
  refine ⟨?_,rfl⟩
  have he : diagonal (fun i ↦ residue A (value g (χ i))) = (1 : Matrix ι ι (ResidueField A)) := by
    simp only [hc,diagonal_one]
  rw [← he,LocalBasis.diagonal_poly]
  rfl

omit [Finite F] in
theorem coefficient_algebra [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A]
    [Finite (ResidueField A)] (q : ℕ) (g : Fˣ) (h : ∀ i z, residue A (χ i z) = 1) :
    ∃ _ : IsLocalRing (ringOf q g χ), OverRing (coeff q g χ) := by
  have ho : OverRing (base ι A) := by
    refine ⟨Filtration.series_noetherian,Filtration.series_complete,Polar.residue_series,?_⟩
    obtain ⟨j,hj,he⟩ := Polar.Presentation.residue_base A (Cells ι)
    intro y
    obtain ⟨x,rfl⟩ := residue_surjective y
    exact ⟨MvPowerSeries.constantCoeff _ _ x,by rw [RingHom.comp_apply,base,← hj,he]⟩
  haveI := Ideal.Quotient.nontrivial (proper_equations q g h)
  haveI := IsLocalRing.of_surjective' (proj q g χ) Ideal.Quotient.mk_surjective
  exact ⟨inferInstance,ho.quotient (s := proj q g χ) Ideal.Quotient.mk_surjective⟩

end BUFM.TameGeometry.MatrixTheorem

end
end


-- Positive.FixedIntegralElementsOfTheAbsoluteLocalGroup
section




/-! # The locally constant action on the integral closure and its fixed elements -/
noncomputable section
namespace BUFM.TameGeometry.MatrixTheorem
open Matrix IsLocalRing Tame PositiveBG.PlaceRing.DirectArtin.AlgebraicUnits Topology
open scoped Classical
universe u
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 270000

variable {A R F G : Type u} [CommRing A] [CommRing R] [Field F] [Finite F]
    [Group G] [TopologicalSpace G] {ι : Type u} [Fintype ι] [DecidableEq ι]
    {p ℓ q : ℕ} {I : G → Prop} {φ : G} {g : Fˣ}
    {χ : ι → Fˣ →* Aˣ} {f : AmbientRing ι A →+* R} {l : A →+* R}


open PositiveBG

def localAction (A : Type u) [CommRing A] [IsDomain A] :
    RootAction.Action (LocalGroup A) (ValRing A) where
  act := integralAction
  one x := rfl
  mul _ _ _ := rfl
  lc x := by
    refine (IsLocallyConstant.iff_exists_open _).mpr fun σ ↦ ?_
    let E := IntermediateField.adjoin (FractionRing A) ({x.val} : Set (Coefficient.Closure A))
    haveI := IntermediateField.adjoin.finiteDimensional
      (Algebra.IsIntegral.isIntegral (R := FractionRing A) x.val)
    refine ⟨_,E.fixingSubgroup_isOpen.leftCoset σ,
      ⟨1,E.fixingSubgroup.one_mem',mul_one σ⟩,?_⟩
    rintro _ ⟨h,hh,rfl⟩
    have hx := (E.mem_fixingSubgroup_iff h).mp hh x.val
      (IntermediateField.mem_adjoin_simple_self (FractionRing A) x.val)
    exact Subtype.ext (congrArg σ hx)

theorem local_fixed [IsDomain A] [IsIntegrallyClosed A] [CharZero A]
    (x : ValRing A) (h : ∀ σ, (localAction A).act σ x = x) :
    ∃ a : A, algebraMap A (ValRing A) a = x := by
  have hf : x.val ∈ (⊥ : IntermediateField (FractionRing A) (Coefficient.Closure A)) := by
    rw [← InfiniteGalois.fixedField_bot,IntermediateField.mem_fixedField_iff]
    exact fun σ _ ↦ congrArg Subtype.val (h σ)
  obtain ⟨z,hz⟩ := IntermediateField.mem_bot.mp hf
  have hz' : IsIntegral A z := by
    rw [← isIntegral_algebraMap_iff (algebraMap (FractionRing A)
      (Coefficient.Closure A)).injective,hz]
    exact x.property
  obtain ⟨a,rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hz'
  refine ⟨a,Subtype.ext ?_⟩
  rw [← IsScalarTower.algebraMap_apply] at hz
  exact hz

end BUFM.TameGeometry.MatrixTheorem

end
end


-- Positive.TheGraphOfAFramedLiftingFunctor
section


/-! # Graph formulation of a natural bijection on local test algebras -/
noncomputable section
namespace BUFM.TameGeometry.MatrixTheorem
open Matrix IsLocalRing Tame PositiveBG.PlaceRing.DirectArtin.AlgebraicUnits Topology
open scoped Classical
universe u
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 270000

variable {A R F G : Type u} [CommRing A] [CommRing R] [Field F] [Finite F]
    [Group G] [TopologicalSpace G] {ι : Type u} [Fintype ι] [DecidableEq ι]
    {p ℓ q : ℕ} {I : G → Prop} {φ : G} {g : Fˣ}
    {χ : ι → Fˣ →* Aˣ} {f : AmbientRing ι A →+* R} {l : A →+* R}


variable {B S : Type u} [CommRing B] [CommRing S] {T : FullTame ℓ q I φ}

/-- The lifting functor is represented in the framed coordinates.
The maps of test algebras need not be surjective. -/
structure Prorepresents (p : ℕ) (d : ResidueCoordinate T g) (χ : ι → Fˣ →* Aˣ)
    (c : A →+* B) (X Y : Matrix ι ι B) : Prop where
  toLift : ∀ {R : Type u} [CommRing R] [IsLocalRing R] [Finite R]
    [CharP (ResidueField R) p] [IsAdicComplete (maximalIdeal R) R] (v : B →+* R),
    ∃! t : G →* GL ι R, IsLift d (v.comp c) χ t ∧
      (t φ).val = v.mapMatrix X ∧ (t T.τ).val = v.mapMatrix Y
  toMap : ∀ {R : Type u} [CommRing R] [IsLocalRing R] [Finite R]
    [CharP (ResidueField R) p] [IsAdicComplete (maximalIdeal R) R]
    (l : A →+* R) (t : G →* GL ι R), IsLift d l χ t →
      ∃! v : B →+* R, v.comp c = l ∧ (t φ).val = v.mapMatrix X ∧ (t T.τ).val = v.mapMatrix Y
  natural : ∀ {R S : Type u} [CommRing R] [IsLocalRing R] [Finite R]
    [CommRing S] [IsLocalRing S] [Finite S] (v : B →+* R) (w : R →+* S)
    (t : G →* GL ι R), IsLift d (v.comp c) χ t →
      (t φ).val = v.mapMatrix X → (t T.τ).val = v.mapMatrix Y →
      let u := (GeneralLinearGroup.map w).comp t
      IsLift d ((w.comp v).comp c) χ u ∧
        (u φ).val = (w.comp v).mapMatrix X ∧ (u T.τ).val = (w.comp v).mapMatrix Y

omit [Finite F] in
theorem IsLift.change [IsLocalRing R] [IsLocalRing S] [Finite S]
    {d : ResidueCoordinate T g} {t : G →* GL ι R} (ht : IsLift d l χ t) (w : R →+* S) :
    IsLift d (w.comp l) χ ((GeneralLinearGroup.map w).comp t) := by
  haveI : Finite (ResidueField S) := Finite.of_surjective _ residue_surjective
  haveI := Series.toward_finite w
  refine ⟨ht.continuous.comp (GeneralLinearGroup.map w),fun x ↦ small_map w (ht.trivial x),?_⟩
  intro x hx
  change (w.mapMatrix (t x).val).charpoly = _
  rw [RingHom.mapMatrix_apply,Matrix.charpoly_map,ht.polynomial x hx]
  simp only [prescribed,typePolynomial,Polynomial.map_prod,Polynomial.map_sub,
    Polynomial.map_X,Polynomial.map_C,RingHom.comp_apply]

end BUFM.TameGeometry.MatrixTheorem

end
end


-- Positive.ExistenceOfArithmeticFrobeniusOnTheCompletedField
section


/-! # Lifting the Frobenius of the residue field via conjugate reductions -/
noncomputable section
namespace BUFM.TameGeometry.MatrixTheorem
open Matrix IsLocalRing Tame PositiveBG.PlaceRing.DirectArtin.AlgebraicUnits Topology
open scoped Classical
universe u
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 270000

variable {A R F G : Type u} [CommRing A] [CommRing R] [Field F] [Finite F]
    [Group G] [TopologicalSpace G] {ι : Type u} [Fintype ι] [DecidableEq ι]
    {p ℓ q : ℕ} {I : G → Prop} {φ : G} {g : Fˣ}
    {χ : ι → Fˣ →* Aˣ} {f : AmbientRing ι A →+* R} {l : A →+* R}


theorem arithmetic_lift [IsDomain A] [IsDiscreteValuationRing A]
    [IsAdicComplete (maximalIdeal A) A] [CharZero A] [Finite (ResidueField A)]
    (ℓ : ℕ) [Fact ℓ.Prime] [CharP (ResidueField A) ℓ] :
    ∃ φ : LocalGroup A, ResiduePower A φ (Nat.card (ResidueField A)) := by
  letI := integral_local A (ValRing A)
  let j := algebraMap A (ValRing A)
  have hj : (maximalIdeal (ValRing A)).comap j = maximalIdeal A :=
    eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _)
  haveI : IsLocalHom j := by
    refine ⟨fun a h ↦ ?_⟩
    by_contra hn
    have h' : a ∈ maximalIdeal A := hn
    rw [← hj] at h'
    exact (show ¬ IsUnit (j a) from h') h
  let k := ResidueField.map j
  haveI : CharP (ResidueField (ValRing A)) ℓ := charP_of_injective_ringHom k.injective ℓ
  letI := Fintype.ofFinite (ResidueField A)
  let q := Nat.card (ResidueField A)
  obtain ⟨n,_,hn⟩ := FiniteField.card (ResidueField A) ℓ
  have he : q = ℓ^n.val := Nat.card_eq_fintype_card.trans hn
  let F : ResidueField (ValRing A) →+* ResidueField (ValRing A) :=
    { toFun := fun z ↦ z^q
      map_zero' := zero_pow (by rw [he];exact pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero)
      map_one' := one_pow _
      map_add' := fun x y ↦ by rw [he,add_pow_char_pow]
      map_mul' := fun x y ↦ mul_pow x y q }
  let r := residue (ValRing A)
  apply (localAction A).lift (f := r) (g := F.comp r)
  intro x hx
  obtain ⟨a,rfl⟩ := local_fixed x hx
  change residue (ValRing A) (j a) = residue (ValRing A) (j a) ^ Nat.card (ResidueField A)
  rw [← ResidueField.map_residue,← map_pow,Nat.card_eq_fintype_card,FiniteField.pow_card]

end BUFM.TameGeometry.MatrixTheorem

end
end
