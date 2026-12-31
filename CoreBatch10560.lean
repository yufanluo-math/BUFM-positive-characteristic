import RedGNagataPositive
import RedGUnrestrictedSeries
import CoreBatch10421
import CoreBatch10225
import CoreBatch10536
import CoreBatch00349
import CoreBatch00474
import CoreBatch10492
import CoreBatch10549
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.FieldTheory.Finite.Basic
import CoreBatch10541
import Mathlib.GroupTheory.GroupAction.ConjAct
import BUFM.FiniteSeparation


-- RedGFullNagata
section

/-! # Finite normalization of complete Noetherian local domains without residue restrictions -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.FullNagata
open Module IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 290000
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {k K : Type u} [Field k] [Field K] {p m n : ℕ}

open scoped TensorProduct
open Arbitrary FiniteResidueNormalization TameGeometry.TensorCompletion
variable {E L : Type u} [Field E] [Field L]

attribute [local instance] Arbitrary.seriesDomain Arbitrary.seriesClosed

theorem extension [IsDomain A] [IsNoetherianRing A] [IsDomain R]
    (f : A →+* R) (hi : Function.Injective f) (hf : f.Finite)
    (hbase : ∀ [Algebra A (FractionRing R)] [Algebra (FractionRing A) (FractionRing R)]
      [IsScalarTower A (FractionRing A) (FractionRing R)]
      [Module.Finite (FractionRing A) (FractionRing R)],
      Module.Finite A (integralClosure A (FractionRing R))) :
    Module.Finite R (Canonical.closure R) := by
  let K := FractionRing A
  let L := FractionRing R
  letI := f.toAlgebra
  haveI : IsScalarTower A R L := inferInstance
  have hj : Function.Injective (algebraMap A L) := (IsFractionRing.injective R L).comp hi
  letI := (IsFractionRing.lift (K:=K) hj).toAlgebra
  haveI : IsScalarTower A K L :=
    IsScalarTower.of_algebraMap_eq (fun a ↦ (IsFractionRing.lift_algebraMap (K:=K) hj a).symm)
  haveI : Module.Finite A R := hf
  haveI : Module.Finite K L := fraction_finite (A:=A) (R:=R)
  haveI : Module.Finite A (integralClosure A L) := hbase
  let C := Canonical.closure R
  let D := integralClosure A L
  let ι : C →+* D := C.val.toRingHom.codRestrict D.toSubring fun x ↦
    isIntegral_trans (R:=A) x.val (show IsIntegral R x.val from x.property)
  letI : Algebra A C := ((algebraMap R C).comp f).toAlgebra
  have h : Module.Finite A C := finite_source ι (fun _ _ he ↦ Subtype.ext (congrArg (fun d : D ↦ d.val) he))
    (show (algebraMap A D).Finite from finite_algebraMap_iff.mpr inferInstance)
  exact finite_algebraMap_iff.mp (RingHom.Finite.of_comp_finite
    (f:=f) (g:=algebraMap R C) (finite_algebraMap_iff.mpr h))

theorem nagata : Canonical.Nagata.{u} := by
  intro R _ _ _ _ _
  obtain ⟨p,hp⟩ := CharP.exists R
  rcases CharP.char_is_prime_or_zero R p with hp'|rfl
  · haveI : Fact p.Prime := ⟨hp'⟩
    obtain ⟨k,_,_,n,g,hg,hf⟩ := CoefficientSubring.positive_chart (R:=R) p
    haveI := Series.Variables.noetherian (A:=k) (σ:=ULift.{u} (Fin n))
    refine extension g hg hf ?_
    intro _ _ _ _
    exact positive (K:=FractionRing (MvPowerSeries (ULift.{u} (Fin n)) k)) p
  haveI := CharP.charP_to_charZero R
  obtain ⟨B,_,_,_,_,_,g,hr,hg,hf⟩ := CoefficientSubring.has_base (R:=R)
  haveI : CharZero B := ⟨fun m n he ↦ Nat.cast_injective (R:=R)
    (by rw [← map_natCast g,← map_natCast g,he])⟩
  haveI := (RegularAscent.normal hr).2.2
  refine extension g hg hf ?_
  intro _ _ _ _
  exact IsIntegralClosure.finite B (FractionRing B) (FractionRing R) _

theorem normalizations : Normalizations.{u} := nagata.normalizations

#print axioms nagata
#print axioms normalizations

end BUFM.Geometry.FullNagata
end


end


-- BridgeDimension
section



/-! # Dimension of a generically finite component over a complete local base -/
noncomputable section
namespace BUFM.Incidence.Completion.Dim.Unrestricted
open Geometry Geometry.Parameters Geometry.Parameters.Punctured
open Geometry.Parameters.HeightBound IsLocalRing
open scoped Classical
universe u
set_option maxHeartbeats 2500000
variable {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    {I P Q : Ideal R} {J : Ideal S} {f : R →+* S}
    {a : R →+* A} {b : R →+* B} {n : ℕ}

theorem ordinary_dimension [IsNoetherianRing A] [IsLocalRing A] {y : Fin n → A} (h : Sequence y) :
    ∃ d : ℕ, ringKrullDim (A ⧸ equations y) = d ∧ ringKrullDim A = ↑(d+n) := by
  haveI := Ideal.Quotient.nontrivial h.1
  haveI := IsLocalRing.of_surjective' (Ideal.Quotient.mk (equations y)) Ideal.Quotient.mk_surjective
  obtain ⟨d,hd⟩ := HeightBound.finite_dimension (R:=A ⧸ equations y)
  obtain ⟨a,ha⟩ := FlatCut.lift h.1 hd
  refine ⟨d,hd,le_antisymm ?_ ?_⟩
  · have hh := HeightBound.height _ a _ ha
    rw [localization_max _ le_rfl,Nat.add_comm n d] at hh
    exact hh
  · rw [Nat.cast_add,← hd]
    exact FlatCut.lower h

section
variable [IsNoetherianRing R] [IsNoetherianRing S] [IsLocalRing S] [IsDomain S]
    [IsAdicComplete (maximalIdeal S) S] [P.IsPrime]

theorem flat_dimension_minimal (C : DimensionTheorems.{u}) {d : ℕ}
    (hf : Flat f) (hp : P.map f ≤ maximalIdeal S)
    (hs : ringKrullDim S = ↑(n+d)) (ht : ringKrullDim (Localization.AtPrime P) = n) :
    ringKrullDim (S ⧸ P.map f) = d := by
  refine dimension_on_branches ⟨_,inferInstanceAs (maximalIdeal S).IsPrime,hp⟩ ?_
  intro Q hQ h
  obtain ⟨J,hm,hj⟩ := Ideal.exists_minimalPrimes_le h
  refine ⟨J,hm.1.2,hj,?_⟩
  haveI : J.IsPrime := hm.1.1
  haveI : IsLocalRing (S ⧸ J) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  obtain ⟨m,he⟩ := HeightBound.finite_dimension (R:=S ⧸ J)
  have t := C.complete J
  rw [hs,flat_height_minimal hf hm,ht,he] at t
  have e : n + d = n + m := by exact_mod_cast t
  rw [he,Nat.add_left_cancel e]
end

section
open TameGeometry Series
variable {σ : Type u} [Fintype σ] {M N : Ideal (MvPolynomial σ R)}

variable [IsNoetherianRing R] [IsLocalRing R]

theorem series_size {d : ℕ} (hr : ringKrullDim R = d) :
    ringKrullDim (MvPowerSeries σ R) = ↑(Fintype.card σ + d) := by
  letI := Variables.noetherian (σ:=σ) (A:=R)
  let e := (Fintype.equivFin σ).symm
  obtain ⟨a,ha,h⟩ := ordinary_dimension
    (Variables.regular (A:=R) e)
  rw [← Variables.augmentation_eq e,Variables.augmentation,
    ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective Variables.constant_onto),
    hr] at ha
  have hh : d = a := by exact_mod_cast ha
  rw [Nat.add_comm,hh,h]

variable [IsDomain R] [IsAdicComplete (maximalIdeal R) R] [M.IsPrime] [N.IsPrime]

theorem origin_dimension (C : DimensionTheorems.{u})
    (hm : M.comap MvPolynomial.C = maximalIdeal R) (hx : ∀ i, MvPolynomial.X i ∈ M)
    (hi : N ≤ M) (ht : ringKrullDim (Localization.AtPrime N) = ↑(Fintype.card σ)) :
    ringKrullDim (layer N M) = ringKrullDim R := by
  letI := Variables.noetherian (σ:=σ) (A:=R)
  letI := Filtration.series_complete (σ:=σ) (A:=R)
  haveI : IsDomain (MvPowerSeries σ R) := NoZeroDivisors.to_isDomain _
  obtain ⟨d,hd⟩ := HeightBound.finite_dimension (R:=R)
  have he := comap_origin hm hx
  rw [← dimensions Variables.inclusion_flat he (closed_origin hm hx) hi,hd]
  exact flat_dimension_minimal C Variables.inclusion_flat
    (Ideal.map_le_iff_le_comap.mpr (hi.trans he.ge)) (series_size hd) ht
end

section
open MvPolynomial
variable [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    [IsDomain R] [IsDomain S] [J.IsMaximal]

theorem domain_dimension (H : DimensionTheorems.{u}) (hf : f.FiniteType)
    (hi : Function.Injective f) (h : J.comap f = maximalIdeal R)
    (ha : ∀ x : S, ∃ p : Polynomial R, p ≠ 0 ∧ p.eval₂ f x = 0) :
    ringKrullDim (layer ⊥ J) = ringKrullDim R := by
  obtain ⟨w,hw,he,hg⟩ := coordinates_inside hf h
  let z := fun i : w ↦ i.val
  let g := eval₂Hom f z
  have hx (i : w) : X i ∈ J.comap g := by
    rw [Ideal.mem_comap,show g (X i) = i.val from eval₂Hom_X' _ _ _]
    exact hw i.2
  have hj : J ≤ (J.comap g).map g := by
    refine he.ge.trans (Ideal.span_le.mpr ?_)
    intro x hh
    let i : w := ⟨x,hh⟩
    have hh' := Ideal.mem_map_of_mem g (hx i)
    rwa [show g (X i) = x from eval₂Hom_X' _ _ _] at hh'
  have hc : (J.comap g).comap C = maximalIdeal R := by
    rw [Ideal.comap_comap,show g.comp C = f from RingHom.ext (eval₂Hom_C _ _),h]
  haveI := RingHom.ker_isPrime g
  have hle : RingHom.ker g ≤ J.comap g := by
    rw [RingHom.ker_eq_comap_bot]
    exact Ideal.comap_mono bot_le
  rw [dimension_unique_point hg hj]
  exact origin_dimension H hc hx hle (evaluation_height hi (fun i ↦ ha (z i)))
end

theorem finite_type (H : DimensionTheorems.{u}) : Incidence.FiniteTypeDimension.{u} := by
  intro R S _ _ _ _ _ f hf p q hq h hle hres
  haveI : q.asIdeal.IsMaximal := hq
  obtain ⟨J,hJ,he,hd⟩ := point_on_component (I:=p.asIdeal) (Q:=q.asIdeal) hle
  let t := Ideal.Quotient.mk p.asIdeal
  let k := Ideal.Quotient.mk (p.asIdeal.comap f)
  let j := Ideal.quotientMap p.asIdeal f (le_refl _)
  obtain ⟨hl,hc⟩ := Patch.CompleteAlgebra.complete_finite k
    (RingHom.Finite.of_surjective k Ideal.Quotient.mk_surjective)
  have hi : Function.Injective j := Ideal.quotientMap_injective
  have e : j.comp k = t.comp f := rfl
  have ht : j.FiniteType := RingHom.FiniteType.of_comp_finiteType (f:=k) (by
    rw [e]
    exact (RingHom.FiniteType.of_surjective t Ideal.Quotient.mk_surjective).comp hf)
  have hmax : J.comap j = maximalIdeal _ := by
    apply Ideal.comap_injective_of_surjective k Ideal.Quotient.mk_surjective
    rw [Ideal.comap_comap,e,← Ideal.comap_comap,show J.comap t = q.asIdeal from he,h]
    exact (eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective k
      Ideal.Quotient.mk_surjective)).symm
  rw [hd]
  apply domain_dimension H ht hi hmax
  apply algebraic_elements hi
  apply change_residue (f:=k)
  exact hres


#print axioms finite_type
end BUFM.Incidence.Completion.Dim.Unrestricted
end

end


-- BridgeDirect
section







/-! # Geometry for unrestricted residue fields and the prime-order transvection law -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.Geometry.Bridge
open Module IsLocalRing Parameters Fibres
universe u

def PowerSeriesMaps.{a} : Prop :=
  ∀ {A : Type a} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    [IsAdicComplete (maximalIdeal A) A] (σ : Type a) [Fintype σ],
      Geometric (MvPowerSeries.C σ A)

def DirectMaps.{a} : Prop := NormalAscent.{a} ∧ PowerSeriesMaps.{a}

theorem maps : DirectMaps.{u} :=
  ⟨Change.ascent RegularAscent.normal_maps, fun _ ↦ Arbitrary.geometric⟩

theorem DirectMaps.apply (h : DirectMaps.{u}) : NormalAscent.{u} ∧ PowerSeriesMaps.{u} := h

theorem power_series {A : Type u} [CommRing A] (h : PowerSeriesMaps.{u})
    [IsNoetherianRing A] [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A]
    (σ : Type u) [Fintype σ] : Geometric (MvPowerSeries.C σ A) := h σ

theorem pass (d : DimensionTheorems.{u}) : DimensionTheorems.{u} := d

theorem connected (_ _ : DimensionTheorems.{u}) : Connectedness.{u} :=
  PrincipalConnected.Unrestricted.all

#print axioms maps
#print axioms connected
end BUFM.Geometry.Bridge

namespace BUFM.Dwork.Pencils
universe u

def Dyadic : Prop :=
  ∀ (ι k : Type u) [Fintype ι] [DecidableEq ι] [Field k] [Finite k] [CharP k 2], Kantor ι k
theorem Dyadic.keep (d : Dyadic.{u}) : Dyadic.{u} := d
theorem Dyadic.laws (d : Dyadic.{u}) : TransvectionLaws.{u} :=
  ⟨d,fun _ _ _ _ _ _ _ _ _ ↦ prime_case⟩

#print axioms Dyadic.laws
end BUFM.Dwork.Pencils
end

end


-- BridgePencil
section


/-! # Transvection laws with only the characteristic two case as input -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Dwork.Pencils
universe u
variable {k ι : Type u} [Field k] [Fintype ι] [DecidableEq ι] {p : ℕ} [Finite k]
theorem Dyadic.prime (_ : Dyadic.{u}) [Fact p.Prime] [CharP k p] :
    PrimeKantor ι k p := prime_case

theorem Dyadic.dyadic (t : Dyadic.{u}) [CharP k 2] : Kantor ι k := t ι k

#print axioms Dyadic.prime
end BUFM.Dwork.Pencils
end

end


-- RedETriangle
section


/-! # Pairings from squared pairings in one orbit -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Transvection
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open LinearMap
open scoped MatrixGroups
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]

namespace Form
variable {F : Form k V} {H : Subgroup (V ≃ₗ[k] V)} {x y z u v : V} {g h : V ≃ₗ[k] V}

variable [Fintype k] [NeZero (2:k)]

variable {L : Subfield k}

theorem Family.square (t : F.Family H u) (hq : Fintype.card (F.scalars H u) ≠ 3)
    (hx : x ∈ directions H u) (hy : y ∈ directions H u) : F.B x y ^ 2 ∈ F.scalars H u := by
  by_cases he : F.B x y = 0
  · rw [he,zero_pow (by decide : 2 ≠ 0)]; exact (F.scalars H u).zero_mem
  have h := (pair he (t.member hx) (t.member hy)).2.2
  rw [t.constant hx] at h
  exact h hq

theorem Family.nine (t : F.Family H u) (hq : Fintype.card (F.scalars H u) = 3)
    (hx : x ∈ directions H u) (hy : y ∈ directions H u) : F.B x y ^ 9 = F.B x y := by
  by_cases he : F.B x y = 0
  · rw [he,zero_pow (by decide : 9 ≠ 0)]
  have h := (pair he (t.member hx) (t.member hy)).2.1
  rw [t.constant hx] at h
  rw [show 9 = 8+1 by decide,pow_succ,(h hq).2,one_mul]

theorem Family.parameters (t : F.Family H u) :
    ∃ L : Subfield k, ∀ x, x ∈ L ↔ x ∈ F.scalars H u := by
  obtain ⟨v,hv,he⟩ := t.spans _ t.nz
  have hs := (pair he t.meridian (t.member hv)).1
  exact ⟨fieldOfSquares _ t.meridian hs,fun _ ↦ Iff.rfl⟩

theorem Family.triangle (t : F.Family H u)
    (sq : ∀ x ∈ directions H u, ∀ y ∈ directions H u, F.B x y ^ 2 ∈ L)
    (hx : x ∈ directions H u) (hy : y ∈ directions H u) (hz : z ∈ directions H u) :
    F.B x z * F.B y z * F.B x y ∈ L := by
  let a := F.B x z * F.B y z * F.B x y
  have ha : a+a ∈ L := by
    have hg := sq _ hx _ (move (t.member hy) hz)
    rw [tau_apply,one_mul,BilinForm.add_right,BilinForm.smul_right] at hg
    have hh := L.sub_mem (L.sub_mem hg (sq _ hx _ hz))
      (L.mul_mem (sq _ hy _ hz) (sq _ hx _ hy))
    convert hh using 1
    dsimp [a]
    ring
  exact cancel_two_mem L.toAddSubgroup ha

theorem Family.step (t : F.Family H u)
    (sq : ∀ x ∈ directions H u, ∀ y ∈ directions H u, F.B x y ^ 2 ∈ L)
    {a b : V} (ha : a ∈ directions H u) (hb : b ∈ directions H u)
    (h : F.B a b ∈ L ∧ ∀ w ∈ directions H u, F.B a w * F.B b w ∈ L)
    (hv : v ∈ directions H u) (s : k) (hs : s = 1 ∨ s = -1) :
    F.B a (F.tau v s b) ∈ L ∧
      ∀ w ∈ directions H u, F.B a w * F.B (F.tau v s b) w ∈ L := by
  have hsL : s ∈ L := by rcases hs with rfl|rfl; exact L.one_mem; exact L.neg_mem L.one_mem
  have hm : F.tau v s ∈ H := by
    rcases hs with rfl|rfl
    · exact t.member hv
    · rw [← tau_inv]; exact H.inv_mem (t.member hv)
  have hprod : F.B v b * F.B a v ∈ L := by
    rw [F.skew v b,neg_mul,mul_comm]
    exact L.neg_mem (h.2 v hv)
  constructor
  · rw [tau_apply,BilinForm.add_right,BilinForm.smul_right,mul_assoc]
    exact L.add_mem h.1 (L.mul_mem hsL hprod)
  intro w hw
  by_cases hn : F.B a v = 0
  · let f := F.tau v s
    have fixed : f a = a := by simp [f,F.skew v a,hn]
    obtain ⟨w,rfl⟩ := f.surjective w
    have he : w ∈ directions H u := by
      have ht : f⁻¹ (f w) ∈ directions H u := move (H.inv_mem hm) hw
      exact (show f⁻¹ (f w) = w from f.symm_apply_apply w) ▸ ht
    have iso : F.Iso f := F.tau_iso v s
    change F.B a (f w) * F.B (f b) (f w) ∈ L
    rw [iso b w,← fixed,iso a w]
    exact h.2 w he
  · have ht := t.triangle sq ha hv hw
    have hh : F.B a w * F.B v w * F.B v b ∈ L := by
      convert L.div_mem (L.mul_mem ht hprod) (sq _ ha _ hv) using 1
      field_simp
      ring
    rw [tau_apply,BilinForm.add_left,BilinForm.smul_left,mul_add]
    refine L.add_mem (h.2 w hw) ?_
    convert L.mul_mem hsL hh using 1
    ring

theorem Family.pairings (t : F.Family H u)
    (sq : ∀ x ∈ directions H u, ∀ y ∈ directions H u, F.B x y ^ 2 ∈ L)
    (hx : x ∈ directions H u) (hy : y ∈ directions H u) :
    F.B x y ∈ L := by
  have ha : ∀ z ∈ directions H u, F.B u z ∈ L := by
    intro z hz
    let P : V → Prop := fun b ↦ F.B u b ∈ L ∧
      ∀ w ∈ directions H u, F.B u w * F.B b w ∈ L
    have hp : P u := by
      refine ⟨by rw [F.self]; exact L.zero_mem,fun w hw ↦ ?_⟩
      rw [← pow_two]
      exact sq _ (start _ _) _ hw
    exact (t.chain (P:=P) hp
      (fun _ hv _ hb h ↦ t.step sq (start _ _) hb h hv) hz).1
  obtain ⟨g,hg,rfl⟩ := hx
  obtain ⟨y,rfl⟩ := g.surjective y
  rw [t.iso hg u y]
  apply ha
  have ht : g⁻¹ (g y) ∈ directions H u := move (H.inv_mem hg) hy
  exact (show g⁻¹ (g y) = y from g.symm_apply_apply y) ▸ ht

end Form

end BUFM.PositiveBG.RealCohomology.Transvection
end

end


-- RedEException
section



/-! # Excluding the exceptional plane for a unipotent neighbor of order five -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Transvection
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open LinearMap
open scoped MatrixGroups
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]

namespace Form
variable {F : Form k V} {H : Subgroup (V ≃ₗ[k] V)} {x y z u v : V} {g h : V ≃ₗ[k] V}

variable [Fintype k] [NeZero (2:k)]

open RankTwo
variable {A B : V ≃ₗ[k] V}

theorem line_fixed (hBA : B = F.tau u 1 * A) (hn : ∀ x, B x = x → x = 0)
    (hv : F.B u v = 0) (ha : A v = v) : v = 0 :=
  hn v (by rw [hBA,LinearEquiv.mul_apply,ha,tau_apply,hv,mul_zero,zero_smul,add_zero])

theorem Family.no_three (t : F.Family H u) (ha : A ∈ H)
    (hBA : B = F.tau u 1 * A) (hn : ∀ x, B x = x → x = 0)
    (hb : B^5 = 1) (hu : ∀ x, A (A x - x) = A x - x) :
    Fintype.card (F.scalars H u) ≠ 3 := by
  let v := A u - u
  let s := F.B u v
  have hs : s ≠ 0 := by
    intro h
    have hv : v = 0 := line_fixed hBA hn h (hu u)
    exact t.nz (line_fixed hBA hn (F.self _) (sub_eq_zero.mp hv))
  let w := s⁻¹ • v
  have hw : F.B u w = 1 := by rw [show w = _ from rfl,BilinForm.smul_right]; exact inv_mul_cancel₀ hs
  have hu' : A u = u + s • w := by
    rw [show w = _ from rfl,smul_smul,mul_inv_cancel₀ hs,one_smul]
    dsimp only [v]
    abel
  have hw' : A w = w := by
    dsimp only [w,v]
    rw [map_smul,hu]
  have hp : F.OnPlane u w A (lower s) := by
    constructor
    · simpa [lower] using hu'
    · simpa [lower] using hw'
    · intro x hx hy
      have h₁ := t.iso ha w x
      rw [hw',hy] at h₁
      have h₂ := t.iso ha u x
      rw [hu',BilinForm.add_left,BilinForm.smul_left,h₁,mul_zero,add_zero] at h₂
      apply sub_eq_zero.mp
      exact line_fixed hBA hn (by rw [BilinForm.sub_right,h₂,sub_self]) (hu x)
  have hb₀ : (upper 1 * lower s) ^ 5 = 1 := by
    have e := ((plane_upper hw 1).mul hp).pow 5
    rw [← hBA,hb] at e
    exact OnPlane.read hw e (.one _ _ _)
  rw [← signed_params hw]
  exact unipotent_five (signed_neg _) ((signed_upper hw).mpr t.meridian)
    hs (signed_mem ⟨A,ha,hp⟩) hb₀

end Form

end BUFM.PositiveBG.RealCohomology.Transvection
end

end


-- RedEFieldTrace
section




/-! # The field of values of traces and characteristic polynomials -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Transvection
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open LinearMap
open scoped MatrixGroups
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]

namespace Form
variable {F : Form k V} {H : Subgroup (V ≃ₗ[k] V)} {x y z u v : V} {g h : V ≃ₗ[k] V}

open Module
variable {ι : Type w} [Fintype ι] (b : Basis ι k V)
    (hb : ∀ i, b i ∈ directions H u) (σ : k →+* k)
    (hs : ∀ x ∈ directions H u, ∀ y ∈ directions H u, σ (F.B x y) = F.B x y)

include hb hs in
theorem Family.coordinates (t : F.Family H u) (hx : x ∈ directions H u) (i : ι) :
    σ (b.repr x i) = b.repr x i := by
  let y : V := ∑ j, σ (b.repr x j) • b j
  have hh : ∀ v ∈ directions H u, F.B v y = F.B v x := by
    intro v hv
    have h₁ : ∑ j, b.repr x j * F.B v (b j) = F.B v x := by
      simpa only [map_sum,BilinForm.smul_right] using congrArg (F.B v) (b.sum_repr x)
    have h₂ := congrArg σ h₁
    rw [map_sum,hs _ hv _ hx] at h₂
    dsimp only [y]
    rw [map_sum]
    refine Eq.trans ?_ h₂
    exact sum_congr rfl (fun j _ ↦ by rw [map_mul,hs _ hv _ (hb j),BilinForm.smul_right])
  have hy : y = x := by
    by_contra h
    obtain ⟨v,hv,hv'⟩ := t.spans _ (sub_ne_zero.mpr h)
    exact nonzero hv' (by rw [BilinForm.sub_right,hh _ hv,sub_self])
  have hi : b.repr y i = σ (b.repr x i) := by
    simp [y,map_sum,b.repr_self,Finsupp.finset_sum_apply,Finsupp.single_apply]
  exact hi.symm.trans (congrArg (fun z ↦ b.repr z i) hy)

include hs in
theorem Family.charpoly [FiniteDimensional k V] (t : F.Family H u)
    (hg : g ∈ H) :
    Polynomial.map σ g.toLinearMap.charpoly = g.toLinearMap.charpoly := by
  let h : ⊤ ≤ Submodule.span k (directions H u) := t.span_eq_top.ge
  let b := Basis.ofSpan h
  have hb : ∀ i, b i ∈ directions H u := fun i ↦ Basis.ofSpan_subset h ⟨i,rfl⟩
  letI := Fintype.ofFinite (↥((linearIndepOn_empty k (@id V)).extend (Set.empty_subset (directions H u))))
  have he : (LinearMap.toMatrix b b g.toLinearMap).map σ = LinearMap.toMatrix b b g.toLinearMap := by
    ext i j
    rw [Matrix.map_apply,LinearMap.toMatrix_apply]
    exact t.coordinates b hb σ hs (move hg (hb j)) i
  rw [← LinearMap.charpoly_toMatrix _ b,← Matrix.charpoly_map,he]

include hs in
theorem Family.trace [FiniteDimensional k V] (t : F.Family H u)
    (hg : g ∈ H) :
    σ (LinearMap.trace k V g.toLinearMap) = LinearMap.trace k V g.toLinearMap := by
  let h : ⊤ ≤ Submodule.span k (directions H u) := t.span_eq_top.ge
  let b := Basis.ofSpan h
  have hb : ∀ i, b i ∈ directions H u := fun i ↦ Basis.ofSpan_subset h ⟨i,rfl⟩
  letI := Fintype.ofFinite (↥((linearIndepOn_empty k (@id V)).extend (Set.empty_subset (directions H u))))
  rw [LinearMap.trace_eq_matrix_trace k b,Matrix.trace,map_sum]
  refine sum_congr rfl (fun i _ ↦ ?_)
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply]
  exact t.coordinates b hb σ hs (move hg (hb i)) i

end Form

end BUFM.PositiveBG.RealCohomology.Transvection
end

end


-- RedERigid
section



/-! # A field-of-definition criterion for symplectic generation -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Transvection
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open LinearMap
open scoped MatrixGroups
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]

namespace Form
variable {F : Form k V} {H : Subgroup (V ≃ₗ[k] V)} {x y z u v : V} {g h : V ≃ₗ[k] V}

variable [Fintype k] [NeZero (2:k)]

open Module
variable [FiniteDimensional k V] {p : ℕ} [Fact p.Prime] [CharP k p]
  {A B : V ≃ₗ[k] V}

def RationalAt (p : ℕ) [Fact p.Prime] [CharP k p] (B : V ≃ₗ[k] V) (r : ℕ) : Prop :=
  ∀ i : ℕ, _root_.iterateFrobenius k p r (LinearMap.trace k V (B^i).toLinearMap) =
    LinearMap.trace k V (B^i).toLinearMap

theorem Family.rational (t : F.Family H u) (hb : B ∈ H) (r : ℕ)
    (h : ∀ x ∈ directions H u, ∀ y ∈ directions H u, F.B x y ^ (p^r) = F.B x y) :
    RationalAt p B r := fun i ↦ t.trace (_root_.iterateFrobenius k p r) h (H.pow_mem hb i)

theorem Family.critical (t : F.Family H u) (hb : B ∈ H)
    (hq : Fintype.card (F.scalars H u) = 3) :
    p = 3 ∧ RationalAt p B 2 := by
  obtain ⟨v,hv,he⟩ := t.spans _ t.nz
  have hc := ((pair he t.meridian (t.member hv)).2.1 hq).1
  have hd : p ∣ 3 := (CharP.cast_eq_zero_iff k p 3).mp (by simpa using hc)
  have hp := (Nat.prime_three.eq_one_or_self_of_dvd _ hd).resolve_left (Fact.out : p.Prime).ne_one
  refine ⟨hp,t.rational hb _ ?_⟩
  intro x hx y hy
  rw [hp]
  exact t.nine hq hx hy

theorem all_of_power {L : Subfield k} (h : ∀ x : k, x ^ Fintype.card L = x) :
    ∀ x : k, x ∈ L := by
  have he : FiniteField.frobeniusAlgHom L k = 1 :=
    DFunLike.ext _ _ fun x ↦ h x
  have h₁ : finrank L k = 1 := by
    rw [← FiniteField.orderOf_frobeniusAlgHom,he,orderOf_one]
  have h₂ : Fintype.card k = Fintype.card L := by
    rw [Module.card_eq_pow_finrank (K:=↥L) (V:=k),h₁,pow_one]
  have h₃ := (Fintype.bijective_iff_injective_and_card (fun x : L ↦ x.val)).mpr
    ⟨Subtype.val_injective,h₂.symm⟩
  intro x
  obtain ⟨a,rfl⟩ := h₃.2 x
  exact a.property

theorem Family.rigid (t : F.Family H u) (hb : B ∈ H)
    (hq : Fintype.card (F.scalars H u) ≠ 3)
    (fixed : ∀ r, RationalAt p B r → ∀ x : k, x ^ (p^r) = x) : F.Full H u := by
  obtain ⟨L,hL⟩ := t.parameters
  have ht : ∀ x ∈ directions H u, ∀ y ∈ directions H u, F.B x y ^ 2 ∈ L :=
    fun _ hx _ hy ↦ (hL _).mpr (t.square hq hx hy)
  haveI : CharP L p := (Algebra.charP_iff L k p).mpr inferInstance
  obtain ⟨r,_,hr⟩ := FiniteField.card L p
  have hf : RationalAt p B r := by
    apply t.rational hb
    intro x hx y hy
    rw [← hr]
    let a : L := ⟨F.B x y,t.pairings ht hx hy⟩
    exact congrArg Subtype.val (FiniteField.pow_card a)
  have hi : ∀ x : k, x ^ Fintype.card L = x := by rw [hr]; exact fixed _ hf
  exact fun x ↦ (hL x).mp (all_of_power hi x)

theorem Family.surject [Finite V] (t : F.Family H u) (ha : A ∈ H)
    (hBA : B = F.tau u 1 * A) (hn : ∀ x, B x = x → x = 0)
    (fixed : ∀ r, RationalAt p B r → ∀ x : k, x ^ (p^r) = x)
    (small : p = 3 → RationalAt p B 2 → B^5 = 1 ∧ ∀ x, A (A x - x) = A x - x) :
    F.symplectic ≤ H := by
  have hb : B ∈ H := hBA ▸ H.mul_mem t.meridian ha
  have hq : Fintype.card (F.scalars H u) ≠ 3 := by
    intro h
    obtain ⟨hp,hf⟩ := t.critical (p:=p) hb h
    obtain ⟨hb₀,hu⟩ := small hp hf
    exact t.no_three ha hBA hn hb₀ hu h
  have h₁ : 3 < Fintype.card k := by
    have hlow : 3 ≤ Fintype.card (F.scalars H u) := by
      obtain ⟨v,hv,he⟩ := t.spans _ t.nz
      obtain ⟨hw,hu,_⟩ := signed_opposite he t.meridian (t.member hv)
      have hh := RankTwo.params_low hu
      rwa [signed_params hw] at hh
    have hh := Fintype.card_subtype_le (fun x ↦ x ∈ F.scalars H u)
    omega
  exact fun _ hg ↦ t.generate (t.full h₁ (t.rigid hb hq fixed)) hg

#print axioms Family.surject

end Form

end BUFM.PositiveBG.RealCohomology.Transvection
end

end


-- RedENormal
section


/-! # Recovering the deck rotation from the meridians -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Transvection
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

variable {G : Type u} [Group G] {n m : ℕ} {A B C : G}

def meridians (B C : G) : Subgroup G := Subgroup.closure
  (Set.range fun j : ℕ ↦ B^j * C * (B^j)⁻¹)

theorem meridian_mem (B C : G) (j : ℕ) :
    B^j * C * (B^j)⁻¹ ∈ meridians B C :=
  Subgroup.subset_closure ⟨j,rfl⟩

theorem base_mem (B C : G) : C ∈ meridians B C := by simpa using meridian_mem B C 0

theorem coprime_power {H : Subgroup G} (hb : B^m = 1) (hn : B^n ∈ H)
    (hc : n.Coprime m) : B ∈ H := by
  have he := Nat.gcd_eq_gcd_ab n m
  rw [hc.gcd_eq_one,Int.natCast_one] at he
  have hh : B = (B^n)^(n.gcdA m) := by
    calc
      B = B ^ (1:ℤ) := (zpow_one B).symm
      _ = _ := by rw [he,zpow_add,zpow_mul,zpow_mul,zpow_natCast,zpow_natCast,hb,
        one_zpow,mul_one]
  exact hh.symm ▸ H.zpow_mem hn _

theorem normal_product (h : B = C * A) (n : ℕ) :
    A^n * (B^n)⁻¹ ∈ meridians B C := by
  induction n with
  | zero => simp [Subgroup.one_mem]
  | succ n ih =>
    have hA : A = C⁻¹ * B := by rw [h,inv_mul_cancel_left]
    have hh : A^(n+1) * (B^(n+1))⁻¹ =
        (A^n * (B^n)⁻¹) * (B^n * C * (B^n)⁻¹)⁻¹ := by
      rw [pow_succ,pow_succ,show A^n * A = A^n * (C⁻¹*B) by rw [← hA]]
      simp only [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left,inv_mul_cancel_left]
    rw [hh]
    exact (meridians B C).mul_mem ih ((meridians B C).inv_mem (meridian_mem _ _ _))

theorem deck_mem (h : B = C * A) (ha : A^n = 1) (hb : B^m = 1) (hc : n.Coprime m) :
    B ∈ meridians B C := by
  have ht := normal_product h n
  rw [ha,one_mul] at ht
  exact coprime_power hb ((meridians B C).inv_mem_iff.mp ht) hc

theorem distinct_meridian (h : B = C * A) (ha : A^n = 1) (hb : B^m = 1)
    (hc : n.Coprime m) (hne : B ≠ 1) : C ≠ 1 := by
  intro he
  rw [he,one_mul] at h
  have h₀ : B^n ∈ (⊥ : Subgroup G) := Subgroup.mem_bot.mpr (h.symm ▸ ha)
  exact hne (Subgroup.mem_bot.mp (coprime_power hb h₀ hc))

end BUFM.PositiveBG.RealCohomology.Transvection
end

end


-- RedEMeridian
section


/-! # A transvection orbit with no common fixed vector -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Transvection
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open LinearMap
open scoped MatrixGroups
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]

namespace Form
variable {F : Form k V} {H : Subgroup (V ≃ₗ[k] V)} {x y z u v : V} {g h : V ≃ₗ[k] V}

variable {A B C : V ≃ₗ[k] V}

theorem fixed_by_roots (hx : ∀ v ∈ directions H u, F.B x v = 0)
    (hg : g ∈ Subgroup.closure (F.roots (directions H u))) : g x = x := by
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨v,hv,rfl⟩ := hg
    rw [tau_apply,F.skew v x,hx _ hv,neg_zero,mul_zero,zero_smul,add_zero]
  | one => rfl
  | mul a b _ _ ha hb => rw [LinearEquiv.mul_apply,hb,ha]
  | inv a _ ha =>
    exact (congrArg a.symm ha.symm).trans (a.symm_apply_apply x)

theorem meridian_family (hu : u ≠ 0) (hc : C = F.tau u 1) (hb : F.Iso B)
    (he : B ∈ meridians B C) (hn : ∀ x, B x = x → x = 0) :
    F.Family (meridians B C) u := by
  have hm : B ∈ F.symplectic := hb
  have hf : C ∈ F.symplectic := by rw [hc]; exact F.tau_iso _ _
  have sub : meridians B C ≤ F.symplectic := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    exact F.symplectic.mul_mem (F.symplectic.mul_mem (F.symplectic.pow_mem hm i) hf)
      (F.symplectic.inv_mem (F.symplectic.pow_mem hm i))
  have gen : meridians B C ≤ Subgroup.closure (F.roots (directions (meridians B C) u)) := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    have hi : F.Iso (B^i) := F.symplectic.pow_mem hm i
    refine Subgroup.subset_closure ⟨(B^i) u,⟨B^i,(meridians B C).pow_mem he i,rfl⟩,?_⟩
    rw [hi.conj,hc]
  refine ⟨hu,sub,by rw [← hc]; exact base_mem _ _,?_,gen⟩
  intro x hx
  by_contra! ht
  exact hx (hn _ (fixed_by_roots ht (gen he)))

theorem power_unipotent [Nontrivial V] {p : ℕ} [Fact p.Prime] [CharP k p]
    {n : ℕ} (ha : (A.toLinearMap-1)^n = 0) : A^(p^n) = 1 := by
  haveI : CharP (Module.End k V) p := charP_of_injective_algebraMap' k (Module.End k V) p
  have he := pow_eq_zero_of_le (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le ha
  rw [sub_pow_char_pow_of_commute p n (Commute.one_right _),one_pow,sub_eq_zero] at he
  apply LinearEquiv.ext
  intro x
  rw [LinearEquiv.pow_apply,← LinearEquiv.coe_toLinearMap,← Module.End.pow_apply,he]
  rfl

end Form

end BUFM.PositiveBG.RealCohomology.Transvection
end

end


-- RedEVariation
section


/-! # A rank-one symplectic variation is a normalized transvection -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Transvection
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open LinearMap
open scoped MatrixGroups
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]

namespace Form
variable {F : Form k V} {H : Subgroup (V ≃ₗ[k] V)} {x y z u v : V} {g h : V ≃ₗ[k] V}

def rescale (F : Form k V) (c : k) (hc : c ≠ 0) : Form k V where
  B := c • F.B
  alt := F.alt.smul c
  nd := by
    intro x hx
    apply F.nd x
    intro y
    exact (mul_eq_zero.mp (show c * F.B x y = 0 from hx y)).resolve_left hc

theorem same (F : Form k V) (c : k) (hc : c ≠ 0) :
    (F.rescale c hc).symplectic = F.symplectic := by
  ext g
  change (∀ x y, c * F.B (g x) (g y) = c * F.B x y) ↔ F.Iso g
  simp only [mul_right_inj' hc,Iso]

def OneLine (g : V ≃ₗ[k] V) : Prop :=
  ∀ x y, g x ≠ x → ∃ s : k, g y - y = s • (g x - x)

theorem normalize (hg : F.Iso g) (hn : g ≠ 1) (hl : OneLine g) :
    ∃ (T : Form k V) (u : V), u ≠ 0 ∧ g = T.tau u 1 ∧ T.symplectic = F.symplectic := by
  obtain ⟨x,hx⟩ : ∃ x : V, g x ≠ x := by
    by_contra! he
    exact hn (LinearEquiv.ext he)
  let u := g x - x
  have hu : u ≠ 0 := sub_ne_zero.mpr hx
  have hv : g x = x + u := by dsimp [u]; abel
  have hw (y : V) : ∃ s : k, g y = y + s • u ∧ F.B u y = s * F.B u x := by
    obtain ⟨s,hs⟩ := hl x y hx
    have hy : g y = y + s • u := by rw [← sub_eq_iff_eq_add',show u = _ from rfl]; exact hs
    have he := hg x y
    rw [hv,hy,BilinForm.add_left,BilinForm.add_right,BilinForm.add_right,
      BilinForm.smul_right,BilinForm.smul_right,F.self,F.skew x u] at he
    exact ⟨s,hy,by linear_combination he⟩
  have hc : F.B u x ≠ 0 := by
    intro he
    apply hu
    apply F.nd u
    intro y
    obtain ⟨s,_,h⟩ := hw y
    rw [h,he,mul_zero]
  let c := (F.B u x)⁻¹
  have hd : c ≠ 0 := inv_ne_zero hc
  refine ⟨F.rescale c hd,u,hu,?_,F.same c hd⟩
  apply LinearEquiv.ext
  intro y
  obtain ⟨s,hy,he⟩ := hw y
  rw [tau_apply,one_mul,hy]
  have h : (F.rescale c hd).B u y = s := by
    change (F.B u x)⁻¹ * F.B u y = s
    rw [he,mul_left_comm,inv_mul_cancel₀ hc,mul_one]
  rw [h]

end Form

end BUFM.PositiveBG.RealCohomology.Transvection
end

end


-- RedEFinite
section



/-! # Generation by deck conjugates of a rank-one unipotent -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Transvection
open Finset
open scoped Classical
universe u v w z
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

open LinearMap
open scoped MatrixGroups
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]

namespace Form
variable {F : Form k V} {H : Subgroup (V ≃ₗ[k] V)} {x y z u v : V} {g h : V ≃ₗ[k] V}

variable [Fintype k] [NeZero (2:k)]

open Module
variable [FiniteDimensional k V] {p : ℕ} [Fact p.Prime] [CharP k p]
  {A B : V ≃ₗ[k] V}

variable [Finite V] {m n : ℕ} {C : V ≃ₗ[k] V}

theorem finite_image (hA : B = C * A)
    (hc : F.Iso C) (hl : OneLine C) (hb : F.Iso B)
    (hn : ∀ x, B x = x → x = 0) (hm : B^m = 1) (hp : p.Coprime m)
    (ha : (A.toLinearMap-1)^n = 0)
    (fixed : ∀ r, RationalAt p B r → ∀ x : k, x ^ (p^r) = x)
    (small : p = 3 → RationalAt p B 2 → m = 5 ∧ n ≤ 2) :
    F.symplectic ≤ meridians B C := by
  cases subsingleton_or_nontrivial V with
  | inl h =>
    intro g _
    have he : g = 1 := LinearEquiv.ext (fun _ ↦ h.elim _ _)
    rw [he]
    exact Subgroup.one_mem _
  | inr h =>
    obtain ⟨x,hx⟩ := exists_ne (0:V)
    have hne : B ≠ 1 := fun e ↦ hx (hn _ (by rw [e]; rfl))
    have hua := power_unipotent (p:=p) ha
    have hbe := deck_mem hA hua hm (hp.pow_left n)
    have hce := distinct_meridian hA hua hm (hp.pow_left n) hne
    obtain ⟨T,u,hu,he,hiso⟩ := normalize hc hce hl
    have ht : T.Iso B := show B ∈ T.symplectic from hiso.symm ▸
      (show B ∈ F.symplectic from hb)
    have t := meridian_family hu he ht hbe hn
    have ha' : A ∈ meridians B C := by
      have hh := (meridians B C).mul_mem ((meridians B C).inv_mem (base_mem B C)) hbe
      have e : C⁻¹ * B = A := by rw [hA,inv_mul_cancel_left]
      rwa [e] at hh
    rw [← hiso]
    refine t.surject ha' (hA.trans (congrArg (· * A) he)) hn fixed ?_
    intro h₁ h₂
    obtain ⟨h₃,h₄⟩ := small h₁ h₂
    refine ⟨h₃ ▸ hm,?_⟩
    intro y
    have hh := LinearMap.congr_fun (pow_eq_zero_of_le h₄ ha) y
    rw [sq,Module.End.mul_apply,LinearMap.sub_apply,LinearMap.zero_apply,
      Module.End.one_apply,sub_eq_zero] at hh
    exact hh

#print axioms finite_image

end Form

end BUFM.PositiveBG.RealCohomology.Transvection
end

end


-- RedGComplement
section


/-! # Non-generating lifts of generators of a chief quotient give retractions -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 300000

def Triple (F : Type u) [Group F] : Prop :=
  ∃ b : Fin 3 → F, Subgroup.closure (Set.range b) = ⊤

variable {F : Type u} [Group F] {N : Subgroup F} [N.Normal]
    [IsSolvable F]

theorem Chief.bijective (c : Chief N) (J : Subgroup F) (hJ : J ≠ ⊤)
    (hs : Function.Surjective ((QuotientGroup.mk' N).comp J.subtype)) :
    Function.Bijective ((QuotientGroup.mk' N).comp J.subtype) := by
  let q := QuotientGroup.mk' N
  have lift (g : F) : ∃ j : J, (j.val)⁻¹ * g ∈ N := by
    obtain ⟨j,hj⟩ := hs (q g)
    exact ⟨j,QuotientGroup.eq.mp hj⟩
  have hn : (J ⊓ N).Normal := by
    constructor
    rintro x ⟨hx,hx'⟩ g
    refine ⟨?_,(inferInstance : N.Normal).conj_mem x hx' g⟩
    obtain ⟨j,hj⟩ := lift g
    have he : g*x*g⁻¹ = j.val*x*j.val⁻¹ := by
      apply mul_right_cancel (b:=g)
      apply mul_left_cancel (a:=j.val⁻¹)
      simpa only [mul_assoc,mul_inv_cancel,inv_mul_cancel,mul_one,one_mul,inv_mul_cancel_left]
        using (show j.val⁻¹ * (g*x*g⁻¹*g) = j.val⁻¹ * (j.val*x*j.val⁻¹*g) by
          rw [mul_assoc g x, mul_assoc g (x*g⁻¹) g, mul_assoc x g⁻¹ g, inv_mul_cancel, mul_one]
          rw [mul_assoc (j.val*x),mul_assoc j.val,inv_mul_cancel_left]
          simpa only [mul_assoc] using c.comm hj hx')
    rw [he]
    exact J.mul_mem (J.mul_mem j.property hx) (J.inv_mem j.property)
  have hI : J ⊓ N = ⊥ := by
    by_contra hne
    have hl : N ≤ J := (c.minimal _ hn hne inf_le_right).trans inf_le_left
    apply hJ
    apply top_unique
    intro g _
    obtain ⟨j,hj⟩ := lift g
    simpa using J.mul_mem j.property (hl hj)
  refine ⟨(MonoidHom.ker_eq_bot_iff _).mp (bot_unique ?_),hs⟩
  intro j hj
  have hx : j.val ∈ J ⊓ N := ⟨j.property,(QuotientGroup.eq_one_iff _).mp hj⟩
  rw [hI,Subgroup.mem_bot] at hx
  exact Subgroup.mem_bot.mpr (Subtype.ext hx)

theorem Chief.retraction (c : Chief N) (h : ¬ Triple F)
    (b : Fin 3 → F) (hb : Subgroup.closure (Set.range ((QuotientGroup.mk' N) ∘ b)) = ⊤) :
    ∃ t : F →* F, (∀ g, QuotientGroup.mk' N (t g) = QuotientGroup.mk' N g) ∧
      (∀ n : N, t n.val = 1) ∧ ∀ i, t (b i) = b i := by
  let q := QuotientGroup.mk' N
  let J := Subgroup.closure (Set.range b)
  have hj (i) : b i ∈ J := Subgroup.subset_closure (Set.mem_range_self _)
  let s := q.comp J.subtype
  have hs : Function.Surjective s := by
    rw [← MonoidHom.range_eq_top]
    apply top_unique
    rw [← hb]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨b i,hj i⟩,rfl⟩
  let e : J ≃* (F ⧸ N) := MulEquiv.ofBijective s (c.bijective J (fun he ↦ h ⟨b,he⟩) hs)
  let t := J.subtype.comp (e.symm.toMonoidHom.comp q)
  refine ⟨t,fun g ↦ e.apply_symm_apply (q g),fun n ↦ ?_,fun i ↦ ?_⟩
  · have hn : q n.val = 1 := (QuotientGroup.eq_one_iff n.val).mpr n.property
    change J.subtype (e.symm (q n.val)) = 1
    rw [hn,map_one,map_one]
  · exact congrArg Subtype.val (e.symm_apply_apply (⟨b i,hj i⟩:J))

end BUFM.PositiveBG.LocalRank
end

end


-- RedGRetractions
section


/-! # A chief quotient with no generating lift forces strictly more than |N|³ maps -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LocalRank
open scoped Classical
universe u
set_option maxHeartbeats 300000
variable {F : Type u} [Group F] (N : Subgroup F) [N.Normal]

def Over := {t : F →* F // ∀ g, QuotientGroup.mk' N (t g) = QuotientGroup.mk' N g}

def identityOver : Over N := ⟨MonoidHom.id _,fun _ ↦ rfl⟩

instance [Finite F] : Finite (Over N) := by
  haveI : Finite (F →* F) := Finite.of_injective (fun f : F →* F ↦ (f : F → F))
    DFunLike.coe_injective
  unfold Over
  infer_instance

variable {N} [IsSolvable F]

theorem Chief.over (c : Chief N) (h : ¬Triple F) (hQ : Triple (F ⧸ N)) :
    ∃ f : Option (Fin 3 → N) → Over N, Function.Injective f := by
  let q := QuotientGroup.mk' N
  obtain ⟨b',hb'⟩ := hQ
  choose b hb using fun i ↦ QuotientGroup.mk'_surjective N (b' i)
  have lift (x : Fin 3 → N) :
      ∃ t : Over N, (∀ n : N, t.val n.val = 1) ∧ ∀ i, t.val (b i) = (x i).val * b i := by
    let a := fun i ↦ (x i).val * b i
    have ha : q ∘ a = b' := by
      funext i
      have hx : q (x i).val = 1 := (QuotientGroup.eq_one_iff _).mpr (x i).property
      change q ((x i).val * b i) = b' i
      rw [map_mul,hx,one_mul]
      exact hb i
    obtain ⟨t,ht,hn,hi⟩ := c.retraction h a (by rw [show QuotientGroup.mk' N ∘ a = b' from ha,hb'])
    refine ⟨⟨t,ht⟩,hn,fun i ↦ ?_⟩
    have he := hi i
    change t ((x i).val*b i) = _ at he
    rw [map_mul,hn,one_mul] at he
    exact he
  choose t ht hu using lift
  have hne (x) : t x ≠ identityOver N := by
    intro he
    obtain ⟨n,hn⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp c.ne
    have hn' := ht x n
    rw [he] at hn'
    exact hn (Subtype.ext hn')
  let f : Option (Fin 3 → N) → Over N
    | none => identityOver _
    | some x => t x
  refine ⟨f,?_⟩
  rintro (_|x) (_|y) he
  · rfl
  · exact False.elim (hne y he.symm)
  · exact False.elim (hne x he)
  · have hxy : t x = t y := he
    congr 1
    funext i
    apply Subtype.ext
    apply mul_right_cancel (b:=b i)
    rw [← hu,← hu,hxy]

theorem Chief.lift [Finite F] (c : Chief N) (h : Nat.card (Over N) ≤ Nat.card N ^ 3)
    (hQ : Triple (F ⧸ N)) : Triple F := by
  by_contra hn
  obtain ⟨f,hf⟩ := c.over hn hQ
  have hh := (Nat.card_le_card_of_injective f hf).trans h
  letI := Fintype.ofFinite N
  rw [Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_fun,
      Fintype.card_fin,Nat.card_eq_fintype_card] at hh
  exact Nat.not_succ_le_self _ hh

end BUFM.PositiveBG.LocalRank
end

end


-- RedGCrossed
section




/-! # Endomorphisms inducing the identity on a quotient give continuous crossed homomorphisms -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LocalRank
open CompactSupport CompactSupport.Segment
open scoped Classical
universe u
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 160000

variable {G F : Type u} [Group G] [TopologicalSpace G] [Group F] (N : Subgroup F) [N.Normal]

def adjoint : F →* AddMonoid.End (Additive N) where
  toFun g := (MulEquiv.toAdditive (MulAut.conjNormal g : MulAut N)).toAddMonoidHom
  map_one' := by
    apply DFunLike.ext
    intro x
    exact congrArg Additive.ofMul (show (MulAut.conjNormal (1:F)) x.toMul = x.toMul by
      rw [map_one];rfl)
  map_mul' g h := by
    apply DFunLike.ext
    intro x
    exact congrArg Additive.ofMul (show (MulAut.conjNormal (g*h)) x.toMul =
      (MulAut.conjNormal g) ((MulAut.conjNormal h) x.toMul) by rw [map_mul];rfl)

variable {N}

def defect (t : Over N) (g : F) : Additive N := Additive.ofMul ⟨t.val g*g⁻¹,by
  apply (QuotientGroup.ker_mk' N).le
  rw [MonoidHom.mem_ker,map_mul,map_inv,t.property,mul_inv_cancel]⟩

theorem defect_rule (t : Over N) (g h : F) :
    defect t (g*h) = defect t g + adjoint N g (defect t h) := by
  apply Additive.toMul.injective
  apply Subtype.ext
  change t.val (g*h)*(g*h)⁻¹ =
    t.val g*g⁻¹ * (g*(t.val h*h⁻¹)*g⁻¹)
  simp [map_mul,mul_assoc]

theorem Chief.bound [Finite F] [IsSolvable F] (c : Chief N) (z : Cubic G)
    (f : G →* F) (hf : IsLocallyConstant f) (hs : Function.Surjective f) :
    Nat.card (Over N) ≤ Nat.card N ^ 3 := by
  letI := c.commGroup
  obtain ⟨p,hp,hP⟩ := c.prime
  letI : Fact p.Prime := ⟨hp⟩
  let A : Action G (Additive N) := (adjoint N).comp f
  have ha : IsLocallyConstant A := hf.comp (adjoint N)
  have hm (x : Additive N) : p • x = 0 := by
    apply Additive.toMul.injective
    rw [toMul_nsmul,hP]
    rfl
  obtain ⟨hf',hc⟩ := z p (Additive N) A ha hm
  letI := hf'
  let e : Over N → cocycles A := fun t ↦ ⟨(defect t) ∘ f,
    Z₁.of_rule (hf.comp _) (fun g h ↦ by
      rw [Function.comp_apply,map_mul]
      exact defect_rule t _ _)⟩
  suffices Function.Injective e from (Nat.card_le_card_of_injective e this).trans hc
  intro t s h
  apply Subtype.ext
  ext y
  obtain ⟨x,rfl⟩ := hs y
  have he : defect t (f x) = defect s (f x) := congrFun (congrArg Subtype.val h) x
  exact mul_right_cancel (congrArg (fun a : Additive N ↦ a.toMul.val) he :
    t.val (f x)*(f x)⁻¹ = s.val (f x)*(f x)⁻¹)

end BUFM.PositiveBG.LocalRank
end

end


-- RedGTriples
section



/-! # Three generators from a bound on continuous crossed homomorphisms -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LocalRank
open CompactSupport CompactSupport.Segment
open scoped Classical
universe u
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 160000

open Marked Patch

variable {G : Type u} [Group G] [TopologicalSpace G]

theorem finite_triple (z : Cubic G) (F : Type u) [Group F] [Finite F] [IsSolvable F]
    (f : G →* F) (hf : IsLocallyConstant f) (hs : Function.Surjective f) : Triple F := by
  suffices ∀ n, ∀ (F : Type u) [Group F] [Finite F] [IsSolvable F], Nat.card F ≤ n →
      ∀ f : G →* F, IsLocallyConstant f → Function.Surjective f → Triple F from
    this (Nat.card F) F le_rfl f hf hs
  intro n
  induction n with
  | zero =>
    intro B _ _ _ hB
    exact False.elim ((Nat.not_lt_of_ge hB) Nat.card_pos)
  | succ n ih =>
    intro B _ _ _ hB g hg ho
    rcases subsingleton_or_nontrivial B with h|h
    · refine ⟨fun _ ↦ 1,top_unique (fun y _ ↦ ?_)⟩
      rw [Subsingleton.elim y 1]
      exact Subgroup.one_mem _
    obtain ⟨N,hN,c⟩ := chief B
    let q := QuotientGroup.mk' N
    apply c.lift (c.bound z g hg ho)
    exact ih (B ⧸ N) (Nat.lt_succ_iff.mp (lt_of_lt_of_le c.smaller hB)) (q.comp g)
      (hg.comp q) ((QuotientGroup.mk'_surjective N).comp ho)

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

def Good (U : OpenNormalSubgroup G) : Set (Fin 3 → G) :=
  {b | (Subgroup.closure (Set.range b)).map (QuotientGroup.mk' U.toSubgroup) = ⊤}

omit [CompactSpace G] [TotallyDisconnectedSpace G] [IsTopologicalGroup G] in
theorem good_mono {U V : OpenNormalSubgroup G} (h : U ≤ V) : Good U ⊆ Good V := by
  intro b hb
  apply top_unique
  intro x _
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective V.toSubgroup x
  have he : QuotientGroup.mk' U.toSubgroup g ∈
      (Subgroup.closure (Set.range b)).map (QuotientGroup.mk' U.toSubgroup) :=
    (show _ = ⊤ from hb).ge (Subgroup.mem_top _)
  obtain ⟨y,hy,he'⟩ := he
  exact ⟨y,hy,QuotientGroup.eq.mpr (h (QuotientGroup.eq.mp he'))⟩

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
theorem closed_good (U : OpenNormalSubgroup G) : IsClosed (Good U) := by
  let q := QuotientGroup.mk' U.toSubgroup
  have hl : IsLocallyConstant q := lc_quot U.toOpenSubgroup.isOpen'
  rw [← isOpen_compl_iff,isOpen_iff_forall_mem_open]
  intro b hb
  refine ⟨⋂ i, {x : Fin 3 → G | q (x i) = q (b i)},?_,?_,Set.mem_iInter.mpr (fun _ ↦ rfl)⟩
  · intro x hx hx'
    apply hb
    have he : q ∘ x = q ∘ b := funext (fun i ↦ Set.mem_iInter.mp hx i)
    change (Subgroup.closure (Set.range x)).map q = ⊤ at hx'
    change (Subgroup.closure (Set.range b)).map q = ⊤
    rwa [MonoidHom.map_closure,← Set.range_comp,he,Set.range_comp,← MonoidHom.map_closure] at hx'
  · exact isOpen_iInter_of_finite (fun i ↦ (hl.comp_continuous (continuous_apply (π:=fun _ : Fin 3 ↦ G) i)).isOpen_fiber (q (b i)))

theorem compact_triple (z : Cubic G) (s : ∀ U : OpenNormalSubgroup G,
    IsSolvable (G ⧸ U.toSubgroup)) : ∃ b : Fin 3 → G, Generates b := by
  have hd : Directed (· ⊇ ·) (Good (G:=G)) :=
    fun U V ↦ ⟨U ⊓ V,good_mono inf_le_left,good_mono inf_le_right⟩
  have hn (U : OpenNormalSubgroup G) : (Good U).Nonempty := by
    let q := QuotientGroup.mk' U.toSubgroup
    haveI := s U
    haveI := Subgroup.quotient_finite_of_isOpen U.toSubgroup U.toOpenSubgroup.isOpen'
    obtain ⟨b,hb⟩ := finite_triple z _ q (lc_quot U.toOpenSubgroup.isOpen')
      (QuotientGroup.mk'_surjective _)
    choose a ha using fun i ↦ QuotientGroup.mk'_surjective U.toSubgroup (b i)
    refine ⟨a,?_⟩
    change (Subgroup.closure (Set.range a)).map q = ⊤
    rwa [MonoidHom.map_closure,← Set.range_comp,show q ∘ a = b from funext ha]
  obtain ⟨U₀,_⟩ := separates isOpen_univ (Set.mem_univ (1:G))
  haveI : Nonempty (OpenNormalSubgroup G) := ⟨U₀⟩
  obtain ⟨b,hb⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    Good hd hn (fun i ↦ (closed_good i).isCompact) closed_good
  refine ⟨b,fun x ↦ mem_closure_iff.mpr (fun O ho hx ↦ ?_)⟩
  obtain ⟨U,hU⟩ := separates ho hx
  have hh : (Subgroup.closure (Set.range b)).map (QuotientGroup.mk' U.toSubgroup) = ⊤ :=
    Set.mem_iInter.mp hb U
  obtain ⟨y,hy,he⟩ := hh.ge (Subgroup.mem_top (QuotientGroup.mk' U.toSubgroup x))
  exact ⟨y,hU _ he,hy⟩

end BUFM.PositiveBG.LocalRank
end

end
