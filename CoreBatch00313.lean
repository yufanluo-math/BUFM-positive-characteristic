import CoreBatch00306
import CoreBatch00293
import CoreBatch00301
import BUFM.BranchQuotients
import Mathlib.RingTheory.Ideal.Height
import BUFM.SingleBranch
import Mathlib.Algebra.Exact


-- Positive.StandardFactor
section




/-! # The minuscule translates on an unramified general linear factor -/
noncomputable section
namespace BUFM.Control.Adeles
open Filter Topology Jacquet RestrictedProduct
universe u v w
set_option maxHeartbeats 1200000

namespace Bundle
variable {I : Type u} (P : Bundle I)

open Matrix Isobaric.Chamber CompactPoints
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {i : I} {L : Panel.Place.{u}}

structure Standard (P : Bundle I) (ι : Type u) [Fintype ι] [LinearOrder ι]
    (i : I) (L : Panel.Place.{u}) where
  r : P.G i ≃* GL ι L.F
  integral : ∀ x, r x ∈ L.hyp ι ↔ x ∈ P.K i

namespace Standard
variable {P} (S : P.Standard ι i L) (D : P.Uniform)

abbrev sel := P.atOne S.r
abbrev action := D.action S.sel
abbrev factor : @Part _ D.model (GL ι L.F) _ (S.action D) := D.part S.sel



theorem isolates : letI := S.action D; (S.factor D).factorMap.Isolates P.base (L.hyp ι) :=
  P.atOne_isolate S.r S.integral

theorem minuscule (j : ℕ) : letI := S.action D;
    ∃ R : Translates D.points,
    ∃ J : Places ι (min j (Fintype.card ι)), Lists (L.hyp ι) (step L J.val) R := by
  letI := S.action D
  obtain ⟨s,hs⟩ := Finset.powersetCard_nonempty.mpr
    (show min j (Fintype.card ι) ≤ (Finset.univ : Finset ι).card by
      rw [Finset.card_univ]; exact min_le_right _ _)
  obtain ⟨R,hR⟩ := at_prime (e:=S.factor D) (S.isolates D) D.at_base (step L s)
  exact ⟨R,⟨s,hs⟩,hR⟩

def reps (j : ℕ) := (S.minuscule D j).choose

def site (d : L.Valuation) {q : ℕ} (hq : Fintype.card L.K = q) :
    SphericalSite D.model ι q (S.reps D) where
  κ := ι
  e := Equiv.refl _
  P := L
  d := d
  size := hq
  act := S.action D
  factor := S.factor D
  steps j := (S.minuscule D j).choose_spec

end Standard

end Bundle
end BUFM.Control.Adeles

end
end


-- Positive.GoodPlaceDisjoint
section



/-! # Disjointness for every spherical translation -/
noncomputable section
namespace BUFM.Control.Adeles
open Filter Topology Jacquet RestrictedProduct
universe u v w
set_option maxHeartbeats 1200000

namespace Bundle
variable {I : Type u} (P : Bundle I)

open CompactPoints

def avoids {G : Type u} [Group G] {P : Bundle I} {D : P.Uniform}
    [MulAction G D.points] (e : D.model.Part G) (i : I) :=
  ∀ g, e.proj (P.insertOne i g) = 1

open Matrix Isobaric.Chamber CompactPoints
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {i : I} {L : Panel.Place.{u}}

namespace Standard
variable {P} (S : P.Standard ι i L) {D : P.Uniform}
    {G B : Type u} [Group G] [Group B] [MulAction G D.points] [MulAction B D.points]
    {C : Grid.{u}} [MulAction C.GroupAt D.points]
    {e : D.model.Part G} {f : D.model.Part B} {c : D.model.Part C.GroupAt}

theorem off (h : avoids e i) : letI := S.action D; e.Apart (S.factor D) :=
  fun x ↦ h (S.r.symm x)

theorem regular (h : avoids e i) (j : ℕ) :
    SphericalBox e P.base (S.reps D j) := by
  letI := S.action D
  obtain ⟨J,hJ⟩ := (S.minuscule D j).choose_spec
  exact ⟨_,_,S.action D,S.factor D,_,_,_,S.off h,
    box_of_isolates (e:=S.factor D) (S.isolates D),hJ⟩

theorem outside (he : avoids e i) (hc : avoids c i) (hf : avoids f i) (j : ℕ) :
    OutsideThree e c f P.base (S.reps D j) := by
  letI := S.action D
  obtain ⟨J,hJ⟩ := (S.minuscule D j).choose_spec
  exact ⟨_,_,S.action D,S.factor D,_,_,S.off he,S.off hc,S.off hf,S.isolates D,hJ⟩

theorem site_at (D : P.Uniform) (d : L.Valuation) {q : ℕ} (hq : Fintype.card L.K = q) :
    (S.site D d hq).standard P.base ∧ Continuous (S.site D d hq).factor.factorMap.applied :=
  ⟨S.isolates D,P.atOne_applied S.r⟩

end Standard

end Bundle
end BUFM.Control.Adeles

end
end


-- Positive.ExchangeGenerators
section


/-! # Exchanging generators over a local ring by a differential pivot -/
noncomputable section
namespace BUFM.Geometry

universe u v w
set_option maxHeartbeats 1200000

open Conormal IsLocalRing Finset
open scoped Classical
namespace Parameters

variable {R A : Type u} [CommRing R] [CommRing A] [IsLocalRing R]
    {n d : ℕ} {x : Fin n → R} {z : Fin d → R} {f : A →+* R}
    {J : Ideal R}
set_option maxHeartbeats 2450000

def portion (z : Fin d → R) (s : Finset (Fin d)) :=
  Ideal.span (Set.range fun j : s ↦ z j)

omit [IsLocalRing R] in
theorem portion_le {s : Finset (Fin d)} : portion z s ≤ J ↔ ∀ i ∈ s, z i ∈ J := by
  rw [portion,Ideal.span_le,Set.range_subset_iff]
  exact ⟨fun h i hi ↦ h ⟨i,hi⟩,fun h i ↦ h i i.prop⟩

omit [IsLocalRing R] in
theorem portion_mem {s : Finset (Fin d)} {i : Fin d} (h : i ∈ s) : z i ∈ portion z s :=
  portion_le.mp le_rfl i h

omit [IsLocalRing R] in
theorem portion_mono {s t : Finset (Fin d)} (h : s ⊆ t) : portion z s ≤ portion z t :=
  portion_le.mpr fun _ hj ↦ portion_mem (h hj)

omit [IsLocalRing R] in
theorem portion_all (z : Fin d → R) : portion z univ = equations z :=
  le_antisymm (portion_le.mpr fun i _ ↦ equations_le.mp le_rfl i)
    (equations_le.mpr fun i ↦ portion_mem (mem_univ i))

theorem pivot (D : Differential f (RingHom.id R)) {s : Finset (Fin d)}
    (hz : ∀ i, z i ∈ maximalIdeal R) (hd : ∀ y ∈ J, D.d y ∈ maximalIdeal R)
    {a : R} (ha : D.d a = 1) (h : a ∈ J ⊔ portion z s) :
    ∃ b ∈ J, ∃ c : s → R, b + (∑ i, c i * z i) = a ∧ ∃ j, IsUnit (c j) := by
  obtain ⟨b,hb,y,hy,he⟩ := Submodule.mem_sup.mp h
  obtain ⟨c,rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hy
  refine ⟨b,hb,c,he,?_⟩
  by_contra! hbad
  have hm : D.d a ∈ maximalIdeal R := by
    rw [← he,map_add,map_sum]
    apply (maximalIdeal R).add_mem (hd _ hb)
    apply Ideal.sum_mem
    intro i _
    rw [D.leibniz,RingHom.id_apply,RingHom.id_apply]
    exact (maximalIdeal R).add_mem ((maximalIdeal R).mul_mem_right _ (show c i ∈
      maximalIdeal R from hbad i)) ((maximalIdeal R).mul_mem_right _ (hz i))
  rw [ha] at hm
  exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr hm)

theorem exchange (D : Differential f (RingHom.id R)) {s : Finset (Fin d)}
    (hz : ∀ i, z i ∈ maximalIdeal R) (hd : ∀ y ∈ J, D.d y ∈ maximalIdeal R)
    {a : R} (ha : D.d a = 1) (h : a ∈ J ⊔ portion z s)
    {J' : Ideal R} (hle : J ≤ J') (hm : a ∈ J') :
    ∃ j ∈ s, J ⊔ portion z s ≤ J' ⊔ portion z (s.erase j) := by
  obtain ⟨b,hb,c,he,j,hj⟩ := pivot D hz hd ha h
  let M := J' ⊔ portion z (s.erase j)
  have huv : J' ≤ M := le_sup_left
  have hv (i : Fin d) (hi : i ∈ s) (ht : i ≠ j.val) : z i ∈ M :=
    (show portion z (s.erase j) ≤ M from le_sup_right) (portion_mem (mem_erase.mpr ⟨ht,hi⟩))
  refine ⟨j,j.prop,sup_le (hle.trans huv) (portion_le.mpr ?_)⟩
  intro i hi
  by_cases e : i = j.val
  · subst i
    have hh : c j * z j ∈ M := by
      have h₀ : b + ∑ i, c i * z i ∈ M := he.symm ▸ huv hm
      rw [M.add_mem_iff_right (huv (hle hb)),← add_sum_erase _ _ (mem_univ j)] at h₀
      apply (M.add_mem_iff_left ?_).mp h₀
      apply Ideal.sum_mem
      intro k hk
      exact M.mul_mem_left _ (hv _ k.prop fun eq ↦ (mem_erase.mp hk).1 (Subtype.ext eq))
    obtain ⟨u,hu⟩ := hj
    rw [← hu] at hh
    simpa using M.mul_mem_left (↑(u⁻¹) : R) hh
  exact hv i hi e

end Parameters
end BUFM.Geometry

end
end


-- Positive.CompleteParameterList
section


/-! # Completion of a tuple cut out by a unit Jacobian minor -/
noncomputable section
namespace BUFM.Geometry

universe u v w
set_option maxHeartbeats 1200000

open Conormal IsLocalRing Finset
open scoped Classical
namespace Parameters

variable {R A : Type u} [CommRing R] [CommRing A] [IsLocalRing R]
    {n d : ℕ} {x : Fin n → R} {z : Fin d → R} {f : A →+* R}
    {J : Ideal R}
set_option maxHeartbeats 2450000

theorem exchange_list (hx : ∀ i, x i ∈ maximalIdeal R) (hM : maximalIdeal R = equations z)
    {D : Fin n → Differential f (RingHom.id R)}
    (hu : IsUnit (Matrix.of fun a b ↦ (D b).d (x a)).det) (s : Finset (Fin n)) :
    ∃ t : Finset (Fin d), s.card + t.card = d ∧
      maximalIdeal R = portion x s ⊔ portion z t := by
  have hz := equations_le.mp hM.ge
  induction s using Finset.induction_on with
  | empty =>
    have h : portion x ∅ = ⊥ := bot_unique (portion_le.mpr (by simp))
    exact ⟨univ,by simp,by simp [h,portion_all,hM]⟩
  | @insert i s hi ih =>
    obtain ⟨t,ht,hm⟩ := ih
    let δ := dual D x i
    have h₁ : ∀ y ∈ portion x s, δ.d y ∈ maximalIdeal R := by
      apply kills_span
      rintro _ ⟨j,rfl⟩
      exact ⟨hx j,(dual_entry hu i j).trans
        (if_neg (show j.val ≠ i from fun he ↦ hi (he ▸ j.prop)))⟩
    have h₂ : δ.d (x i) = 1 := (dual_entry hu i i).trans (if_pos rfl)
    have h₃ : x i ∈ portion x s ⊔ portion z t := hm ▸ hx i
    obtain ⟨j,hj,h⟩ := exchange δ hz h₁ h₂ h₃
      (portion_mono (subset_insert i s)) (portion_mem (z := x) (mem_insert_self i s))
    refine ⟨t.erase j,?_,le_antisymm (hm.le.trans h) ?_⟩
    · rw [card_insert_of_not_mem hi,card_erase_of_mem hj]
      have := card_pos.mpr (show t.Nonempty from ⟨j,hj⟩)
      omega
    exact sup_le (portion_le.mpr fun j _ ↦ hx j) (portion_le.mpr fun j _ ↦ hz j)

theorem complement (hx : ∀ i, x i ∈ maximalIdeal R) (hM : maximalIdeal R = equations z)
    {D : Fin n → Differential f (RingHom.id R)}
    (hu : IsUnit (Matrix.of fun a b ↦ (D b).d (x a)).det) :
    ∃ k, n+k = d ∧ ∃ y : Fin k → R, maximalIdeal R = equations x ⊔ equations y := by
  obtain ⟨t,ht,hm⟩ := exchange_list hx hM hu univ
  let e := Fintype.equivFinOfCardEq (Fintype.card_coe t)
  refine ⟨t.card,by simpa using ht,fun i ↦ z (e.symm i),?_⟩
  rw [portion_all] at hm
  have he : portion z t = equations (fun i ↦ z (e.symm i)) := by
    refine le_antisymm (portion_le.mpr fun i hi ↦ ?_)
      (equations_le.mpr fun i ↦ portion_mem (e.symm i).prop)
    simpa only [Equiv.symm_apply_apply] using
      (equations_le (x := fun i ↦ z (e.symm i))).mp le_rfl (e ⟨i,hi⟩)
  rwa [← he]

end Parameters
end BUFM.Geometry

end
end


-- Positive.RegularPrefix
section


/-! # Initial segments of regular systems of parameters -/
noncomputable section
namespace BUFM.Geometry

universe u v w
set_option maxHeartbeats 1200000

open Conormal IsLocalRing Finset
open scoped Classical
namespace Parameters

variable {R A : Type u} [CommRing R] [CommRing A] [IsLocalRing R]
    {n d : ℕ} {x : Fin n → R} {z : Fin d → R} {f : A →+* R}
    {J : Ideal R}
set_option maxHeartbeats 2450000

omit [IsLocalRing R] in
theorem appended (x : Fin n → R) (z : Fin d → R) :
    equations (Fin.append x z) = equations x ⊔ equations z := by
  apply le_antisymm
  · apply equations_le.mpr
    intro i
    induction i using Fin.addCases with
    | left j =>
      rw [Fin.append_left]
      exact equations_le.mp (show equations x ≤ equations x ⊔ equations z from le_sup_left) j
    | right j =>
      rw [Fin.append_right]
      exact equations_le.mp (show equations z ≤ equations x ⊔ equations z from le_sup_right) j
  apply sup_le
  · apply equations_le.mpr
    intro i
    simpa only [Fin.append_left] using
      (equations_le (x := Fin.append x z)).mp le_rfl (Fin.castAdd d i)
  apply equations_le.mpr
  intro i
  simpa only [Fin.append_right] using
    (equations_le (x := Fin.append x z)).mp le_rfl (Fin.natAdd n i)

omit [IsLocalRing R] [CommRing R] in
theorem before (x : Fin n → R) (z : Fin d → R) (i : Fin n) :
    Fin.append x z '' Set.Iio (Fin.castAdd d i) = x '' Set.Iio i := by
  ext y
  constructor
  · rintro ⟨a,ha,rfl⟩
    have h : a.val < i.val := ha
    let b : Fin n := ⟨a.val,h.trans i.isLt⟩
    have he : a = Fin.castAdd d b := Fin.ext rfl
    exact ⟨b,h,by rw [he,Fin.append_left]⟩
  rintro ⟨a,ha,rfl⟩
  exact ⟨Fin.castAdd d a,show a.val < i.val from ha,Fin.append_left x z a⟩

omit [IsLocalRing R] in
theorem prefix_regular (h : Sequence (Fin.append x z)) : Sequence x := by
  refine ⟨?_,fun i a ha ↦ ?_⟩
  · intro he
    exact h.1 (by rw [appended,he,top_sup_eq])
  have hv := h.2 (Fin.castAdd d i) a
  rw [before,Fin.append_left] at hv
  exact hv ha

theorem localization_max (Q : Ideal R) [Q.IsPrime] (hQ : maximalIdeal R ≤ Q) :
    ringKrullDim (Localization.AtPrime Q) = ringKrullDim R := by
  have hc : Q.primeCompl ≤ IsUnit.submonoid R := by
    intro a ha
    exact not_not.mp (show ¬ ¬ IsUnit a from fun h ↦ ha (hQ h))
  exact (ringKrullDim_eq_of_ringEquiv
    (IsLocalization.atUnits R Q.primeCompl (S := Localization.AtPrime Q) hc).toRingEquiv).symm

theorem parameters_regular (H : DepthCriteria.{u}) (hr : RegularLocal R)
    (hd : ringKrullDim R = n) (h : maximalIdeal R = equations x) : Sequence x := by
  refine H.cut x hr (h ▸ (maximalIdeal.isMaximal R).ne_top) ?_
  intro Q hQ he
  rw [localization_max Q (h.le.trans he),hd]

end Parameters
end BUFM.Geometry

end
end


-- Positive.JacobianFromParameters
section


/-! # The local Jacobian criterion from the regular parameter theorem -/
noncomputable section
namespace BUFM.Geometry

universe u v w
set_option maxHeartbeats 1200000

open Conormal IsLocalRing Finset
open scoped Classical
namespace Parameters

variable {R A : Type u} [CommRing R] [CommRing A] [IsLocalRing R]
    {n d : ℕ} {x : Fin n → R} {z : Fin d → R} {f : A →+* R}
    {J : Ideal R}
set_option maxHeartbeats 2450000

theorem quotient_regular [IsNoetherianRing R] (H : DepthCriteria.{u})
    (hd : ringKrullDim R = ↑(n+d)) (h : maximalIdeal R = equations x ⊔ equations z)
    (hx : Sequence x) : RegularLocal (R ⧸ equations x) := by
  let q := Ideal.Quotient.mk (equations x)
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  haveI := Ideal.Quotient.nontrivial hx.1
  letI := IsLocalRing.of_surjective' q hq
  obtain ⟨a,ha,he⟩ := H.dimension x hx
  have e : n + d = a + n := by exact_mod_cast hd.symm.trans he
  have h₀ : a = d := by omega
  subst a
  refine ⟨inferInstance,inferInstance,d,ha,q ∘ z,?_⟩
  have h₁ := Ideal.map_comap_of_surjective q hq (maximalIdeal (R ⧸ equations x))
  have h₂ : Ideal.map q (equations x) = ⊥ := Ideal.map_quotient_self _
  rw [eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective q hq),h,Ideal.map_sup,
    h₂,bot_sup_eq,equations_map] at h₁
  exact h₁.symm

theorem local_jacobian (H : DepthCriteria.{u}) : LocalJacobian.{u} := by
  intro A R _ _ _ n f x hr hx D hu
  obtain ⟨hno,hl,d,hd,z,hz⟩ := hr
  obtain ⟨r,eq,y,hy⟩ := complement hx hz hu
  subst d
  have hr' : RegularLocal R := ⟨hno,hl,n+r,hd,z,hz⟩
  have hs : Sequence x := prefix_regular (z := y) (parameters_regular H hr' hd
    (hy.trans (appended x y).symm))
  exact ⟨hs,quotient_regular H hd hy hs⟩

end Parameters
end BUFM.Geometry

end
end


-- Positive.PrincipalFromHeight
section




/-! # The principal ideal argument in the quotient by a prime -/
noncomputable section
namespace BUFM.Geometry

universe u v w
set_option maxHeartbeats 1200000

open Conormal IsLocalRing Finset
open scoped Classical
namespace Parameters

variable {R A : Type u} [CommRing R] [CommRing A] [IsLocalRing R]
    {n d : ℕ} {x : Fin n → R} {z : Fin d → R} {f : A →+* R}
    {J : Ideal R}
set_option maxHeartbeats 2450000

omit [IsLocalRing R] in
theorem maps_lt {P Q : Ideal R} (e : R →+* A) (he : Function.Surjective e)
    (hp : RingHom.ker e ≤ P) (h : P < Q) : P.map e < Q.map e := by
  refine lt_of_le_of_ne (Ideal.map_mono h.le) fun h₀ ↦ not_le_of_gt h ?_
  have hh := h₀.ge
  have hl := Ideal.map_le_iff_le_comap.mp hh
  rwa [Ideal.comap_map_of_surjective' e he,sup_eq_left.mpr hp] at hl

omit [IsLocalRing R] in
theorem height_one (H : Heights.{u}) [IsNoetherianRing R]
    {Q P U : Ideal R} [Q.IsPrime] [P.IsPrime] [U.IsPrime]
    (h : P < U) (h' : U ≤ Q) {a : R} (hf : Q ∈ (Ideal.span {a}).minimalPrimes) :
    Q ≤ U := by
  by_contra hs
  have ht : U < Q := lt_of_le_of_ne h' fun eq ↦ hs eq.ge
  have hu := Ideal.primeHeight_add_one_le_of_lt ht
  have hv := Ideal.primeHeight_add_one_le_of_lt h
  have he : Ideal.span {a} = equations (fun _ : Fin 1 ↦ a) := by simp [equations]
  rw [he] at hf
  have hl := H.krull _ Q hf
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q,Ideal.height_eq_primeHeight] at hl
  have hh : 1 + 1 ≤ Q.primeHeight :=
    (add_le_add_right (show 1 ≤ U.primeHeight from (le_add_self).trans hv) 1).trans hu
  have hq : Q.primeHeight ≤ 1 := by exact_mod_cast hl
  exact (by norm_num : ¬ (1 : ℕ∞) + 1 ≤ 1) (hh.trans hq)

omit [IsLocalRing R] in
theorem principal (H : Heights.{u}) [IsNoetherianRing R] : Curves.PIT R := by
  intro P hp y Q hQ U hu hpu huq
  let q := Ideal.Quotient.mk P
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  have hk : RingHom.ker q = P := Ideal.mk_ker
  have hf := TameGeometry.maps_minimal hq (hk.le.trans le_sup_left) hQ
  have hz : Ideal.map q P = ⊥ := Ideal.map_quotient_self P
  rw [Ideal.map_sup,hz,bot_sup_eq,Ideal.map_span,Set.image_singleton] at hf
  haveI := hf.1.1
  haveI : (Ideal.map q P).IsPrime := Ideal.map_isPrime_of_surjective hq hk.le
  haveI : (Ideal.map q U).IsPrime := Ideal.map_isPrime_of_surjective hq (hk.le.trans hpu.le)
  have hs := height_one H (maps_lt q hq hk.le hpu) (Ideal.map_mono huq) hf
  have he := Ideal.map_le_iff_le_comap.mp hs
  rwa [Ideal.comap_map_of_surjective' q hq,hk,sup_eq_left.mpr hpu.le] at he

end Parameters
end BUFM.Geometry

end
end


-- Positive.FiniteHeights
section


/-! # Finiteness of heights and the upper interval of the prime spectrum -/
noncomputable section
namespace BUFM.Geometry

universe u v w
set_option maxHeartbeats 1200000

open Conormal IsLocalRing Finset
open scoped Classical
namespace Parameters

variable {R A : Type u} [CommRing R] [CommRing A] [IsLocalRing R]
    {n d : ℕ} {x : Fin n → R} {z : Fin d → R} {f : A →+* R}
    {J : Ideal R}
set_option maxHeartbeats 2450000

/-- The height theorem and the dimension formula for complete local
domains are the two remaining dimension inputs. -/
structure DimensionTheorems.{a} : Prop where
  krull : ∀ {B : Type a} [CommRing B] [IsNoetherianRing B]
    {m : ℕ} (y : Fin m → B) (Q : Ideal B) [Q.IsPrime],
    Q ∈ (equations y).minimalPrimes → ringKrullDim (Localization.AtPrime Q) ≤ m
  complete : ∀ {B : Type a} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    [IsDomain B] [IsAdicComplete (maximalIdeal B) B] (Q : Ideal B) [Q.IsPrime],
    ringKrullDim B = ringKrullDim (Localization.AtPrime Q) + ringKrullDim (B ⧸ Q)

variable (H : DimensionTheorems.{u})

include H in
omit [IsLocalRing R] in
theorem finite_height [IsNoetherianRing R] (Q : Ideal R) [Q.IsPrime] :
    ∃ a : ℕ, ringKrullDim (Localization.AtPrime Q) = a := by
  obtain ⟨m,y,hy⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian Q)
  have hQ : Q ∈ (equations y).minimalPrimes := by
    rw [show equations y = Q from hy]
    exact ⟨⟨inferInstance,le_rfl⟩,fun _ h _ ↦ h.2⟩
  have h := H.krull y Q hQ
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q,← WithBot.coe_natCast] at h
  have ht : Q.height ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (WithBot.coe_le_coe.mp h) (by simp))
  obtain ⟨a,ha⟩ := ENat.ne_top_iff_exists.mp ht
  exact ⟨a,by rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q,← ha,WithBot.coe_natCast]⟩

include H in
theorem finite_dimension [IsNoetherianRing R] :
    ∃ a : ℕ, ringKrullDim R = a := by
  obtain ⟨a,ha⟩ := finite_height H (maximalIdeal R)
  exact ⟨a,(localization_max (maximalIdeal R) le_rfl).symm.trans ha⟩

omit [IsLocalRing R] in
theorem quotient_le (x : PrimeSpectrum R) :
    ringKrullDim (R ⧸ x.asIdeal) ≤ (Order.coheight x : ℕ∞) := by
  let q := Ideal.Quotient.mk x.asIdeal
  let s : PrimeSpectrum (R ⧸ x.asIdeal) → Set.Ici x :=
    fun y ↦ ⟨PrimeSpectrum.comap q y,show x.asIdeal ≤ y.asIdeal.comap q from
      fun b hb ↦ show q b ∈ y.asIdeal from by
        rw [show q b = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hb]
        exact y.asIdeal.zero_mem⟩
  rw [Order.coheight_eq_krullDim_Ici]
  apply Order.krullDim_le_of_strictMono s
  intro a b hab
  have h (a b : PrimeSpectrum (R ⧸ x.asIdeal)) : s a ≤ s b ↔ a ≤ b :=
    Ideal.comap_le_comap_iff_of_surjective q Ideal.Quotient.mk_surjective a.asIdeal b.asIdeal
  exact lt_of_le_of_ne ((h a b).mpr hab.le) fun he ↦ not_le_of_gt hab ((h b a).mp he.ge)

end Parameters
end BUFM.Geometry

end
end


-- Positive.PuncturedCut
section



/-! # Cutting down an arbitrary intersection on the punctured spectrum -/
noncomputable section
namespace BUFM.Geometry

universe u v w
set_option maxHeartbeats 1200000

open Conormal IsLocalRing Finset
open scoped Classical
namespace Parameters

variable {R A : Type u} [CommRing R] [CommRing A] [IsLocalRing R]
    {n d : ℕ} {x : Fin n → R} {z : Fin d → R} {f : A →+* R}
    {J : Ideal R}
set_option maxHeartbeats 2450000

namespace Punctured
variable [IsNoetherianRing R] {I P Q : Ideal R} {k m h : ℕ}

theorem avoid_minimals (J : Ideal R) :
    ∃ y ∈ maximalIdeal R, ∀ Q ∈ J.minimalPrimes, Q ≠ maximalIdeal R → y ∉ Q := by
  let S := {Q | Q ∈ J.minimalPrimes ∧ Q ≠ maximalIdeal R}
  have hs : S.Finite :=
    (Ideal.finite_minimalPrimes_of_isNoetherianRing R J).subset (fun _ h ↦ h.1)
  by_contra he
  have hc : (maximalIdeal R : Set R) ⊆ ⋃ U ∈ hs.toFinset, (U : Set R) := by
    intro y hy
    by_contra hu
    refine he ⟨y,hy,fun Q hq hn h ↦ hu ?_⟩
    exact Set.mem_iUnion₂.mpr ⟨Q,hs.mem_toFinset.mpr ⟨hq,hn⟩,h⟩
  obtain ⟨Q,hQ,hq⟩ := (Ideal.subset_union_prime ⊥ ⊥
    (fun U hu _ _ ↦ (hs.mem_toFinset.mp hu).1.1.1)).mp hc
  obtain ⟨he,hn⟩ := hs.mem_toFinset.mp hQ
  exact hn (le_antisymm (le_maximalIdeal he.1.1.ne_top) hq)

def Lower (J : Ideal R) (h : ℕ) : Prop :=
  ∀ P : Ideal R, ∀ [P.IsPrime], J ≤ P → P ≠ maximalIdeal R → (h : ℕ∞) ≤ P.primeHeight

theorem raise_one (hl : Lower J h) :
    ∃ y ∈ maximalIdeal R, Lower (J ⊔ Ideal.span {y}) (h + 1) := by
  obtain ⟨y,hy,ha⟩ := avoid_minimals J
  refine ⟨y,hy,?_⟩
  intro P hp he hn
  obtain ⟨Q,hq,hqp⟩ := Ideal.exists_minimalPrimes_le (le_sup_left.trans he : J ≤ P)
  haveI := hq.1.1
  have hx : Q ≠ maximalIdeal R := fun eq ↦
    hn (le_antisymm (le_maximalIdeal hp.ne_top) (eq ▸ hqp))
  have ht : Q < P := lt_of_le_of_ne hqp (fun eq ↦
    ha Q hq hx (eq.symm ▸ (le_sup_right.trans he : Ideal.span {y} ≤ P)
      (Ideal.subset_span (Set.mem_singleton y))))
  rw [Nat.cast_succ]
  exact (add_le_add_right (hl Q hq.1.2 hx) _).trans (Ideal.primeHeight_add_one_le_of_lt ht)

end Punctured

end Parameters
end BUFM.Geometry

end
end


-- Positive.DimensionIntervals
section


/-! # The concatenation inequality for local dimensions -/
noncomputable section
namespace BUFM.Geometry

universe u v w
set_option maxHeartbeats 1200000

open Conormal IsLocalRing Finset
open scoped Classical
namespace Parameters

variable {R A : Type u} [CommRing R] [CommRing A] [IsLocalRing R]
    {n d : ℕ} {x : Fin n → R} {z : Fin d → R} {f : A →+* R}
    {J : Ideal R}
set_option maxHeartbeats 2450000

omit [IsLocalRing R] in
theorem interval (Q : Ideal R) [Q.IsPrime] :
    ringKrullDim (Localization.AtPrime Q) + ringKrullDim (R ⧸ Q) ≤ ringKrullDim R := by
  let x : PrimeSpectrum R := ⟨Q,inferInstance⟩
  haveI : Nonempty (PrimeSpectrum R) := ⟨x⟩
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q,Ideal.height_eq_primeHeight]
  calc
    _ ≤ (Order.height x : ℕ∞) + (Order.coheight x : WithBot ℕ∞) :=
      add_le_add le_rfl (quotient_le x)
    _ ≤ ringKrullDim R := by
      rw [← WithBot.coe_add,ringKrullDim,Order.krullDim_eq_iSup_height_add_coheight_of_nonempty]
      exact WithBot.coe_le_coe.mpr (le_iSup (fun a : PrimeSpectrum R ↦
        Order.height a + Order.coheight a) x)

theorem heights (H : DimensionTheorems.{u}) (C : DepthCriteria.{u}) : Heights.{u} where
  depth := by
    intro A _ _ _ m y hy
    obtain ⟨d,_,he⟩ := C.dimension y hy
    rw [he]
    exact_mod_cast Nat.le_add_left m d
  krull := H.krull
  chain := by
    intro A _ _ _ Q hQ
    letI := IsLocalRing.of_surjective' (Ideal.Quotient.mk Q) Ideal.Quotient.mk_surjective
    obtain ⟨h,hh⟩ := finite_height H Q
    obtain ⟨d,hd⟩ := finite_dimension (R := A ⧸ Q) H
    exact ⟨h,d,hh,hd,by rw [Nat.cast_add,← hh,← hd]; exact interval Q⟩
  complete := H.complete

end Parameters
end BUFM.Geometry

end
end


-- Positive.ClosedPointHeight
section



/-! # Successive sections and the height of the closed point -/
noncomputable section
namespace BUFM.Geometry

universe u v w
set_option maxHeartbeats 1200000

open Conormal IsLocalRing Finset
open scoped Classical
namespace Parameters

variable {R A : Type u} [CommRing R] [CommRing A] [IsLocalRing R]
    {n d : ℕ} {x : Fin n → R} {z : Fin d → R} {f : A →+* R}
    {J : Ideal R}
set_option maxHeartbeats 2450000

namespace Punctured
variable [IsNoetherianRing R] {I P Q : Ideal R} {k m h : ℕ}

theorem raise_by (hl : Lower J h) (k : ℕ) :
    ∃ z : Fin k → R, equations z ≤ maximalIdeal R ∧ Lower (J ⊔ equations z) (h + k) := by
  induction k with
  | zero =>
    refine ⟨Fin.elim0,equations_le.mpr (fun i ↦ Fin.elim0 i),?_⟩
    intro P _ hp hn
    exact hl P (le_sup_left.trans hp) hn
  | succ k ih =>
    obtain ⟨z,hz,hl⟩ := ih
    obtain ⟨y,hy,h⟩ := raise_one hl
    let w : Fin 1 → R := fun _ ↦ y
    refine ⟨Fin.append z w,?_,?_⟩
    · rw [appended]
      exact sup_le hz (equations_le.mpr (fun _ ↦ hy))
    rw [appended,← sup_assoc,show equations w = Ideal.span {y} from by simp [w,equations]]
    exact h

omit [IsNoetherianRing R] in
theorem max_height (hd : ringKrullDim R = d) : (maximalIdeal R).primeHeight = (d : ℕ∞) := by
  have hh := localization_max (maximalIdeal R) le_rfl
  rw [hd,IsLocalization.AtPrime.ringKrullDim_eq_height (maximalIdeal R),
    Ideal.height_eq_primeHeight,← WithBot.coe_natCast] at hh
  exact WithBot.coe_eq_coe.mp hh

theorem cut (hd : ringKrullDim R = d) (hl : Lower J h) (hk : d ≤ h + k) :
    ∃ z : Fin k → R, equations z ≤ maximalIdeal R ∧
      ∀ P : Ideal R, ∀ [P.IsPrime], J ⊔ equations z ≤ P → P = maximalIdeal R := by
  obtain ⟨z,hz,h⟩ := raise_by hl k
  refine ⟨z,hz,?_⟩
  intro P hp hP
  by_contra hn
  have he := Ideal.primeHeight_add_one_le_of_lt (lt_of_le_of_ne (le_maximalIdeal hp.ne_top) hn)
  rw [max_height hd] at he
  have eb : (d : ℕ∞) + 1 ≤ d :=
    (add_le_add_right (le_trans (Nat.cast_le.mpr hk) (h P hP hn)) 1).trans he
  exact Nat.not_succ_le_self d (by exact_mod_cast eb)

end Punctured

end Parameters
end BUFM.Geometry

end
end


-- Positive.PowerSeriesTheory
section


/-! # Power series ring inputs after the parameter argument -/
noncomputable section
namespace BUFM.Series
open Geometry Conormal IsLocalRing MvPowerSeries
universe u

structure PowerSeriesTheory.{v} : Prop where
  flat : FlatSequence.{v}
  normal : NormalAscent.{v}
  bounds : Parameters.DimensionTheorems.{v}
  complete : ∀ (A σ : Type v) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [IsAdicComplete (maximalIdeal A) A] [Fintype σ],
    IsNoetherianRing (MvPowerSeries σ A) ∧
    IsAdicComplete (maximalIdeal (MvPowerSeries σ A)) (MvPowerSeries σ A)
  dim : ∀ (A σ : Type v) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [Fintype σ] {d : ℕ}, ringKrullDim A = d →
    ringKrullDim (MvPowerSeries σ A) = ↑(d + Fintype.card σ)
  ambient : ∀ (A σ : Type v) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [IsAdicComplete (maximalIdeal A) A] [Fintype σ],
    ∀ (Q : Ideal (MvPowerSeries σ A)) [Q.IsPrime], Ambient (C σ A) Q

theorem PowerSeriesTheory.derive (H : PowerSeriesTheory.{u}) (C : DepthCriteria.{u}) :
    CommutativeAlgebra.{u} :=
  let h := Parameters.heights H.bounds C
  ⟨Parameters.local_jacobian C,H.flat,H.normal,h,fun _ _ _ ↦ Parameters.principal h,
    H.complete,H.dim,H.ambient⟩

end BUFM.Series

end
end


-- Positive.SectionOfComponent
section


/-! # A section of every sufficiently large component meets the punctured spectrum -/
noncomputable section
namespace BUFM.Geometry

universe u v w
set_option maxHeartbeats 1200000

open Conormal IsLocalRing Finset
open scoped Classical
namespace Parameters

variable {R A : Type u} [CommRing R] [CommRing A] [IsLocalRing R]
    {n d : ℕ} {x : Fin n → R} {z : Fin d → R} {f : A →+* R}
    {J : Ideal R}
set_option maxHeartbeats 2450000

namespace Punctured
variable [IsNoetherianRing R] {I P Q : Ideal R} {k m h : ℕ}

theorem section_exists (H : DimensionTheorems.{u}) [P.IsPrime] (z : Fin k → R)
    (hz : equations z ≤ maximalIdeal R) (hd : (k : WithBot ℕ∞) < ringKrullDim (R ⧸ P)) :
    ∃ Q : Ideal R, Q.IsPrime ∧ P ⊔ equations z ≤ Q ∧ Q ≠ maximalIdeal R := by
  let q := Ideal.Quotient.mk P
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  letI := IsLocalRing.of_surjective' q hq
  let M := maximalIdeal (R ⧸ P)
  have hm : M.comap q = maximalIdeal R :=
    eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective q hq)
  have he : equations (q ∘ z) ≤ M := by
    apply equations_le.mpr
    intro i
    change z i ∈ M.comap q
    rw [hm]
    exact equations_le.mp hz i
  obtain ⟨J,hJ,hJM⟩ := Ideal.exists_minimalPrimes_le he
  haveI := hJ.1.1
  refine ⟨J.comap q,Ideal.comap_isPrime _ _,sup_le ?_ ?_,?_⟩
  · intro x hx
    change q x ∈ J
    rw [show q x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact J.zero_mem
  · exact equations_le.mpr (fun i ↦ equations_le.mp hJ.1.2 i)
  intro h
  have ht : M ≤ J := (Ideal.comap_le_comap_iff_of_surjective q hq M J).mp (hm.trans h.symm).le
  have hc := H.krull (q ∘ z) J hJ
  rw [localization_max J ht] at hc
  exact not_lt_of_ge hc hd

variable [IsDomain R] [IsAdicComplete (maximalIdeal R) R]

theorem prime_dimensions (H : DimensionTheorems.{u}) [P.IsPrime] (hd : ringKrullDim R = d) :
    ∃ h c : ℕ, P.primeHeight = (h : ℕ∞) ∧ ringKrullDim (R ⧸ P) = c ∧ d = h + c := by
  letI := IsLocalRing.of_surjective' (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
  obtain ⟨c,hc⟩ := finite_dimension (R:=R ⧸ P) H
  obtain ⟨h,hh⟩ := finite_height H P
  have he := H.complete P
  rw [hd,hh,hc,← Nat.cast_add] at he
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height P,Ideal.height_eq_primeHeight,
    ← WithBot.coe_natCast] at hh
  exact ⟨h,c,WithBot.coe_eq_coe.mp hh,hc,by exact_mod_cast he⟩

theorem section_at_component (H : DimensionTheorems.{u}) (hd : ringKrullDim R = d)
    (hp : P ∈ (equations x).minimalPrimes) {z : Fin k → R} (hz : equations z ≤ maximalIdeal R)
    (hk : n + k < d) :
    ∃ Q : Ideal R, Q.IsPrime ∧ P ⊔ equations z ≤ Q ∧ Q ≠ maximalIdeal R := by
  haveI := hp.1.1
  obtain ⟨h,c,hh,hc,he⟩ := prime_dimensions (P:=P) H hd
  have hp' := H.krull x P hp
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height P,Ideal.height_eq_primeHeight,hh,
    WithBot.coe_natCast] at hp'
  have hl : h ≤ n := by exact_mod_cast hp'
  apply section_exists H z hz
  rw [hc]
  exact_mod_cast (show k < c by omega)

end Punctured

end Parameters
end BUFM.Geometry

end
end


-- Positive.MayerVietorisIntersection
section



/-! # The local cohomology argument in the original complete domain -/
noncomputable section
namespace BUFM.Geometry

universe u v w
set_option maxHeartbeats 1200000

open Conormal IsLocalRing Finset
open scoped Classical
namespace Parameters

variable {R A : Type u} [CommRing R] [CommRing A] [IsLocalRing R]
    {n d : ℕ} {x : Fin n → R} {z : Fin d → R} {f : A →+* R}
    {J : Ideal R}
set_option maxHeartbeats 2450000

namespace Punctured
variable [IsNoetherianRing R] {I P Q : Ideal R} {k m h : ℕ}

/-- Local cohomology with coefficients in the ambient ring of dimension d+1.
The four properties are (1.4)--(1.7) of Brodmann and Rung, Comment. Math.
Helv. 61 (1986). Local cohomology depends only on the radical of support. -/
structure LocalGroups (R : Type u) [CommRing R] [IsLocalRing R] (d : ℕ) where
  H : Ideal R → ℕ → Type u
  [add : ∀ I j, AddCommGroup (H I j)]
  sequence : ∀ I J : Ideal R, ∃ (f : H (I ⊓ J) d →+ H (I ⊔ J) (d+1))
      (g : H (I ⊔ J) (d+1) →+ H I (d+1) × H J (d+1)), Function.Exact f g
  vanishing : ∀ I P : Ideal R, P.IsPrime → I ≤ P → P ≠ maximalIdeal R →
    Subsingleton (H I (d+1))
  topGroup : ∀ I : Ideal R, I.radical = maximalIdeal R → Nontrivial (H I (d+1))
  bound : ∀ {j : ℕ} (w : Fin j → R) (I : Ideal R), I.radical = (equations w).radical →
    j < d → Subsingleton (H I d)

attribute [instance] LocalGroups.add

def LocalCohomology.{a} : Prop :=
  ∀ {R : Type a} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    [IsAdicComplete (maximalIdeal R) R] {d : ℕ}, ringKrullDim R = ↑(d+1) →
    Nonempty (LocalGroups R d)

omit [IsNoetherianRing R] in
theorem meet (H : LocalGroups R d) (w : Fin n → R) (hn : n < d)
    (hi : I ≤ P) (hp : P.IsPrime) (hp' : P ≠ maximalIdeal R)
    (hj : J ≤ Q) (hq : Q.IsPrime) (hq' : Q ≠ maximalIdeal R)
    (hu : (I ⊓ J).radical = (equations w).radical) :
    (I ⊔ J).radical ≠ maximalIdeal R := by
  intro he
  haveI := H.vanishing I P hp hi hp'
  haveI := H.vanishing J Q hq hj hq'
  haveI := H.bound w _ hu hn
  obtain ⟨f,g,h⟩ := H.sequence I J
  have hs : Function.Surjective f := fun y ↦ (h y).mp (Subsingleton.elim _ _)
  exact not_nontrivial_iff_subsingleton.mpr hs.subsingleton (H.topGroup _ he)

end Punctured

end Parameters
end BUFM.Geometry

end
end


-- Positive.RadicalSection
section


/-! # Supports after cutting down two unions of components -/
noncomputable section
namespace BUFM.Geometry

universe u v w
set_option maxHeartbeats 1200000

open Conormal IsLocalRing Finset
open scoped Classical
namespace Parameters

variable {R A : Type u} [CommRing R] [CommRing A] [IsLocalRing R]
    {n d : ℕ} {x : Fin n → R} {z : Fin d → R} {f : A →+* R}
    {J : Ideal R}
set_option maxHeartbeats 2450000

namespace Punctured
variable [IsNoetherianRing R] {I P Q : Ideal R} {k m h : ℕ}

variable {S T : Set (Ideal R)}

omit [IsLocalRing R] [IsNoetherianRing R] in
theorem equal_radical (e : ∀ P : Ideal R, P.IsPrime → (I ≤ P ↔ J ≤ P)) :
    I.radical = J.radical := by
  rw [Ideal.radical_eq_sInf,Ideal.radical_eq_sInf]
  congr 1
  ext P
  exact ⟨fun h ↦ ⟨(e P h.2).mp h.1,h.2⟩,fun h ↦ ⟨(e P h.2).mpr h.1,h.2⟩⟩

omit [IsLocalRing R] [IsNoetherianRing R] in
theorem union_cut (h : S ∪ T = I.minimalPrimes) (J : Ideal R) :
    ((sInf S ⊔ J) ⊓ (sInf T ⊔ J)).radical = (I ⊔ J).radical := by
  apply equal_radical
  intro P hp
  rw [hp.inf_le,sup_le_iff,sup_le_iff,sup_le_iff]
  have hf {X : Set (Ideal R)} (hX : X ⊆ S ∪ T) : I ≤ sInf X := by
    apply le_sInf
    intro Q hQ
    exact (show Q ∈ I.minimalPrimes by rw [← h];exact hX hQ).1.2
  constructor
  · rintro (⟨hs,hj⟩ | ⟨ht,hj⟩)
    · exact ⟨(hf Set.subset_union_left).trans hs,hj⟩
    exact ⟨(hf Set.subset_union_right).trans ht,hj⟩
  rintro ⟨hi,hj⟩
  obtain ⟨Q,hQ,hq⟩ := Ideal.exists_minimalPrimes_le hi
  rw [← h] at hQ
  exact hQ.elim (fun hs ↦ .inl ⟨(sInf_le hs).trans hq,hj⟩)
    fun ht ↦ .inr ⟨(sInf_le ht).trans hq,hj⟩

omit [IsNoetherianRing R] in
theorem primary_at_closed (h : I ≤ maximalIdeal R)
    (hp : ∀ P : Ideal R, ∀ [P.IsPrime], I ≤ P → P = maximalIdeal R) :
    I.radical = maximalIdeal R := by
  rw [Ideal.radical_eq_sInf]
  refine le_antisymm (sInf_le (show maximalIdeal R ∈ {P | I ≤ P ∧ P.IsPrime} from
    ⟨h,inferInstance⟩)) ?_
  exact le_sInf fun P hP ↦ (@hp P hP.2 hP.1).ge

end Punctured

end Parameters
end BUFM.Geometry

end
end


-- Positive.ConnectedIntersection
section


/-! # Quantitative connectedness from the local cohomology sequence -/
noncomputable section
namespace BUFM.Geometry

universe u v w
set_option maxHeartbeats 1200000

open Conormal IsLocalRing Finset
open scoped Classical
namespace Parameters

variable {R A : Type u} [CommRing R] [CommRing A] [IsLocalRing R]
    {n d : ℕ} {x : Fin n → R} {z : Fin d → R} {f : A →+* R}
    {J : Ideal R}
set_option maxHeartbeats 2450000

namespace Punctured
variable [IsNoetherianRing R] {I P Q : Ideal R} {k m h : ℕ}

variable [IsDomain R] [IsAdicComplete (maximalIdeal R) R]
    {S T : Set (Ideal R)}

theorem cross (H : DimensionTheorems.{u}) (C : LocalCohomology.{u})
    (hd : ringKrullDim R = d) (he : d = n + k + 2)
    (hs : S.Nonempty) (ht : T.Nonempty) (h : S ∪ T = (equations x).minimalPrimes)
    (hl : Lower (sInf S ⊔ sInf T) (n+2)) : False := by
  obtain ⟨z,hz,hq⟩ := cut hd hl (show d ≤ n+2+k by omega)
  obtain ⟨P,hp⟩ := hs
  obtain ⟨Q,hQ⟩ := ht
  have hp' : P ∈ (equations x).minimalPrimes := by rw [← h]; exact Or.inl hp
  have hQ' : Q ∈ (equations x).minimalPrimes := by rw [← h]; exact Or.inr hQ
  obtain ⟨U,hu,hu₁,hu₂⟩ := section_at_component H hd hp' hz (by omega)
  obtain ⟨V,hv,hv₁,hv₂⟩ := section_at_component H hd hQ' hz (by omega)
  obtain ⟨D⟩ := C (R:=R) (d:=n+k+1) (by rw [hd,he])
  have ha : sInf S ⊔ equations z ≤ U := (sup_le_sup (sInf_le hp) (le_refl (equations z))).trans hu₁
  have hb : sInf T ⊔ equations z ≤ V := (sup_le_sup (sInf_le hQ) (le_refl (equations z))).trans hv₁
  have hn := meet D (Fin.append x z) (by omega) ha hu hu₂ hb hv hv₂
    (by rw [appended]; exact union_cut h _)
  apply hn
  apply primary_at_closed (sup_le (ha.trans (le_maximalIdeal hu.ne_top))
    (hb.trans (le_maximalIdeal hv.ne_top)))
  intro W hw hW
  apply hq
  obtain ⟨hl,hr⟩ := sup_le_iff.mp hW
  exact sup_le (sup_le (le_sup_left.trans hl) (le_sup_left.trans hr)) (le_sup_right.trans hr)

theorem intersection_bound (H : DimensionTheorems.{u}) (C : LocalCohomology.{u}) :
    Connectedness.{u} := by
  intro R _ _ _ _ _ n d x _ hd S T hs ht h
  by_contra hn
  have hl : Lower (sInf S ⊔ sInf T) (n+2) := by
    intro P hp hP _
    obtain ⟨a,b,ha,hb,e⟩ := prime_dimensions (P:=P) H hd
    rw [ha]
    exact Nat.cast_le.mpr (by
      by_contra hc
      exact hn ⟨P,hp,hP,b,hb,by omega⟩)
  have hh : n + 2 ≤ d := by
    by_contra hf
    obtain ⟨P,hP⟩ := hs
    obtain ⟨Q,hQ⟩ := ht
    have hp : P ∈ (equations x).minimalPrimes := by rw [← h]; exact Or.inl hP
    have hq : Q ∈ (equations x).minimalPrimes := by rw [← h]; exact Or.inr hQ
    obtain ⟨_,c,_,hc,_⟩ := prime_dimensions (P:=maximalIdeal R) H hd
    exact hn ⟨_,inferInstance,sup_le ((sInf_le hP).trans (le_maximalIdeal hp.1.1.ne_top))
      ((sInf_le hQ).trans (le_maximalIdeal hq.1.1.ne_top)),c,hc,by omega⟩
  exact cross H C hd (k:=d-(n+2)) (by omega) hs ht h hl

end Punctured

end Parameters
end BUFM.Geometry

end
end
