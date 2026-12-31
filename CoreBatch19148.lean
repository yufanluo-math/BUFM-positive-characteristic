import CoreBatch19144
import CoreBatch19102


-- KMSemisimple
section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 260000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Cyclic
open scoped Classical
open CuspidalTensor
universe u
variable {k G V X : Type u} [Field k] [Group G]
  [AddCommGroup V] [Module k V] [AddCommGroup X] [Module k X]
  {r : G →* Module.End k V} {a : G →* Module.End k X}
  {U B : Submodule k X}

def Closed (a : G →* Module.End k X) (U : Submodule k X) : Prop :=
  ∀ g, ∀ x ∈ U, a g x ∈ U

lemma Closed.sup (hu : Closed a U) (hb : Closed a B) : Closed a (U ⊔ B) := by
  intro g x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  exact Submodule.mem_sup.mpr ⟨_,hu g _ hy,_,hb g _ hz,(map_add _ _ _).symm⟩

lemma maximal (a : G →* Module.End k X) (U : Submodule k X) :
    ∃ B, Closed a B ∧ Disjoint U B ∧
      ∀ Y, Closed a Y → Disjoint U Y → B ≤ Y → Y ≤ B := by
  let S := {Y : Submodule k X | Closed a Y ∧ Disjoint U Y}
  have h0 : (⊥ : Submodule k X) ∈ S := by
    exact ⟨by simp [Closed],disjoint_bot_right⟩
  have z := zorn_le_nonempty₀ S (by
    intro c hc hh Y hY
    refine ⟨sSup c,⟨?_,?_⟩,fun _ h ↦ le_sSup h⟩
    · intro g x hx
      obtain ⟨A,hA,hx⟩ := (Submodule.mem_sSup_of_directed ⟨Y,hY⟩ hh.directedOn).mp hx
      exact le_sSup hA ((hc hA).1 g _ hx)
    · apply Submodule.disjoint_def.mpr
      intro x hx h
      obtain ⟨A,hA,he⟩ := (Submodule.mem_sSup_of_directed ⟨Y,hY⟩ hh.directedOn).mp h
      exact Submodule.disjoint_def.mp (hc hA).2 x hx he) ⊥ h0
  obtain ⟨B,_,⟨hc,hd⟩,hm⟩ := z
  exact ⟨B,hc,hd,fun Y hy h ↦ hm ⟨hy,h⟩⟩

lemma complement (hr : Simple r) (h : sSup (ranges r a) = ⊤) (hu : Closed a U) :
    ∃ B, Closed a B ∧ Disjoint U B ∧ U ⊔ B = ⊤ := by
  obtain ⟨B,hb,hd,hm⟩ := maximal a U
  refine ⟨B,hb,hd,top_unique ?_⟩
  rw [←h]
  apply sSup_le
  rintro _ ⟨f,_,he,rfl⟩
  have hh (g : G) (v) (hv : v ∈ (U ⊔ B).comap f) : r g v ∈ (U ⊔ B).comap f := by
    rw [Submodule.mem_comap,he g v]
    exact (hu.sup hb) g (f v) hv
  rcases hr _ hh with e|e
  · have hx : Disjoint (U ⊔ B) (LinearMap.range f) := by
      apply Submodule.disjoint_def.mpr
      rintro _ H ⟨x,rfl⟩
      have h' : x ∈ (U ⊔ B).comap f := H
      rw [e,Submodule.mem_bot] at h'
      rw [h',map_zero]
    have hf : Closed a (LinearMap.range f) := by
      rintro g _ ⟨x,rfl⟩
      exact ⟨r g x,he g x⟩
    have le := hm _ (hb.sup hf) (hd.disjoint_sup_right_of_disjoint_sup_left hx) le_sup_left
    exact le_trans le_sup_right (le.trans le_sup_right)
  rintro _ ⟨x,rfl⟩
  exact show x ∈ (U ⊔ B).comap f by rw [e];exact Submodule.mem_top

end BUFM.PositiveBG.Rankin.Cyclic
end
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 260000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Cyclic
open scoped Classical
open CuspidalTensor
universe u
variable {k G V X : Type u} [Field k] [Group G]
  [AddCommGroup V] [Module k V] [AddCommGroup X] [Module k X]
  {r : G →* Module.End k V} {a : G →* Module.End k X}
  {U B : Submodule k X}

variable {D : Subgroup G} {y : V}

def Stationary (a : G →* Module.End k X) (D : Subgroup G) (x : X) : Prop :=
  ∀ g : D, a g.val x = x

lemma cyclic (hr : Simple r) (h : sSup (ranges r a) = ⊤)
    (hz : y ≠ 0) (hy : Stationary r D y) (H : Submodule k X)
    (hf : ∀ x, Stationary a D x → ∀ g, a g x ∈ H) : H = ⊤ := by
  apply top_unique
  rw [←h]
  apply sSup_le
  rintro _ ⟨f,_,he,rfl⟩
  let L : Submodule k V := ⨅ g, H.comap (f.comp (r g))
  have hm (x) : x ∈ L ↔ ∀ g, f (r g x) ∈ H := by simp [L]
  have hy' : y ∈ L := by
    rw [hm]
    intro g
    rw [he g y]
    exact hf _ (fun i ↦ by rw [←he,hy i]) g
  have ht : L = ⊤ := by
    refine (hr L ?_).resolve_left (fun e ↦ hz (by simpa [e] using hy'))
    intro g x hx
    rw [hm]
    intro b
    rw [←Module.End.mul_apply,←map_mul]
    exact (hm x).mp hx _
  rintro _ ⟨x,rfl⟩
  have HH := (hm x).mp (ht ▸ Submodule.mem_top) 1
  rwa [map_one,Module.End.one_apply] at HH

lemma relative (hr : Simple r) (h : sSup (ranges r a) = ⊤)
    (hz : y ≠ 0) (hy : Stationary r D y) (hu : Closed a U)
    (H : Submodule k X)
    (hf : ∀ x ∈ U, Stationary a D x → ∀ g, a g x ∈ H) : U ≤ H := by
  obtain ⟨B,hb,hd,ht⟩ := complement hr h hu
  have hc : (H ⊓ U) ⊔ B = ⊤ := by
    refine cyclic hr h hz hy _ ?_
    intro x hx g
    obtain ⟨u,hu',v,hv,rfl⟩ := Submodule.mem_sup.mp
      (show x ∈ U ⊔ B by rw [ht];exact Submodule.mem_top)
    have hu'' : Stationary a D u := by
      intro d
      have e := hx d
      rw [map_add] at e
      apply sub_eq_zero.mp
      apply Submodule.disjoint_def.mp hd _ (U.sub_mem (hu _ _ hu') hu')
      rw [sub_eq_sub_iff_add_eq_add.mpr (e.trans (add_comm _ _))]
      exact B.sub_mem hv (hb _ _ hv)
    rw [map_add]
    exact Submodule.mem_sup.mpr ⟨_,⟨hf _ hu' hu'' g,hu _ _ hu'⟩,_,hb _ _ hv,rfl⟩
  intro x hx
  obtain ⟨u,⟨h',h''⟩,v,hv,rfl⟩ := Submodule.mem_sup.mp
    (show x ∈ (H ⊓ U) ⊔ B by rw [hc];exact Submodule.mem_top)
  have he : v ∈ U := by simpa using U.sub_mem hx h''
  rw [Submodule.disjoint_def.mp hd v he hv,add_zero]
  exact h'

end BUFM.PositiveBG.Rankin.Cyclic
end

end


-- KMSelection
section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 420000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Minuscule
open scoped Classical
open Finset Matrix Control Isobaric Isobaric.Chamber
open Chamber (Grid V Pieri inc es)
universe u
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}}
  {w : ℂˣ} {z : ι → ℂ} {j : ℕ} {l : Grid ι}
  {f : GL ι P.F → ℂ} {D : Places ι j}
open Jacquet.Parabolic.Blocks

def torIntegral (P : Panel.Place.{u}) (t : ι → P.Fˣ) : Prop := ∀ i, (t i).val ∈ P.O

lemma tor_integral (P : Panel.Place.{u}) (t : ι → P.Fˣ) (h : torIntegral P t) :
    integral P (P.fullTorus ι t) := by
  intro i j
  rw [Panel.Place.torus_matrix,Matrix.diagonal_apply]
  split
  · exact h i
  exact P.O.zero_mem

lemma tor_hyp (d : P.Valuation) {t : ι → P.Fˣ} (h : ∀ i, d.order (t i) = 0) :
    P.fullTorus ι t ∈ P.hyp ι := by
  rw [hyp_iff,←map_inv]
  constructor
  · exact tor_integral P _ (fun i ↦ (d.integral_iff _).mpr (h i).ge)
  apply tor_integral
  intro i
  rw [d.integral_iff,Pi.inv_apply,d.inverse,h,neg_zero]

lemma ord_power (d : P.Valuation) (k : ℕ) : d.order (P.uniformizer ^ k) = k := by
  induction k with
  | zero => rw [pow_zero,d.toDiscrete.one,Nat.cast_zero]
  | succ k ih => rw [pow_succ,d.mul,d.uniformizer,ih,Nat.cast_succ]

lemma ord_zpower (d : P.Valuation) (k : ℤ) : d.order (P.uniformizer ^ k) = k := by
  cases k with
  | ofNat n => exact ord_power d n
  | negSucc n =>
    rw [zpow_negSucc,d.inverse,ord_power]
    omega

lemma diagonal_split (d : P.Valuation) (t : ι → P.Fˣ) :
    ∃ (c : P.Fˣ) (l : Grid ι) (k : P.hyp ι),
    P.fullTorus ι t = scalarElement ι P.F c * tor P l * k.val := by
  obtain ⟨b,hb⟩ := (Set.finite_range (fun i ↦ d.order (t i))).bddBelow
  let l := fun i ↦ (d.order (t i)-b).toNat
  let c := P.uniformizer ^ b
  let u := fun i ↦ (c * P.uniformizer ^ l i)⁻¹ * t i
  have hu (i) : d.order (u i) = 0 := by
    have he : b ≤ d.order (t i) := hb ⟨i,rfl⟩
    unfold u c l
    rw [d.mul,d.inverse,d.mul,ord_zpower,ord_power,Int.toNat_of_nonneg (sub_nonneg.mpr he)]
    ring
  refine ⟨c,l,⟨_,tor_hyp d hu⟩,?_⟩
  have he : scalarElement ι P.F c = P.fullTorus ι (fun _ ↦ c) :=
    Units.ext (by rw [Panel.Place.torus_matrix];rfl)
  rw [he,tor,←map_mul,←map_mul]
  congr 1
  funext i
  exact (mul_inv_cancel_left _ _).symm

lemma unipotent_split (b : P.standardB ι) :
    ∃ (u : GL ι P.F) (t : ι → P.Fˣ), (∀ i j, j < i → u.val i j = 0) ∧
      (∀ i, u.val i i = 1) ∧ b.val = u * P.fullTorus ι t := by
  let t := P.diagonalMap ι b
  refine ⟨b.val * (P.fullTorus ι t)⁻¹,t,?_,?_,(inv_mul_cancel_right _ _).symm⟩
  · intro i j h
    rw [←map_inv,Units.val_mul,Panel.Place.torus_matrix,Matrix.mul_diagonal,
      Panel.Place.upper_entry b h,zero_mul]
  intro i
  rw [←map_inv,Units.val_mul,Panel.Place.torus_matrix,Matrix.mul_diagonal,
    ←Panel.Place.read_upper,Pi.inv_apply]
  exact Units.mul_inv _

lemma orbit_split (d : P.Valuation) (g : GL ι P.F) :
    ∃ (u : GL ι P.F) (c : P.Fˣ) (l : Grid ι) (k : P.hyp ι),
      (∀ i j, j < i → u.val i j = 0) ∧ (∀ i, u.val i i = 1) ∧
      g = u * (scalarElement ι P.F c * (tor P l * k.val)) := by
  obtain ⟨b,k,rfl⟩ := iwasawa d ι g
  obtain ⟨u,t,hu,hu',e⟩ := unipotent_split b
  obtain ⟨c,l,k',e'⟩ := diagonal_split d t
  exact ⟨u,c,l,k'*k,hu,hu',by rw [e,e',Subgroup.coe_mul];simp only [mul_assoc]⟩

end BUFM.PositiveBG.Rankin.Minuscule
end

/-! # The finite-place multiplicity input from inverse-transpose duality -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 320000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal


namespace PrimeEval
open Rankin Rankin.Minuscule
open Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary
variable {X : ClassicalSpace K n} {v : Place K} {z : Ix.{u} n → ℂ}
open FormTests
variable {L : Functional X} {x : X.V}

def source (X : ClassicalSpace K n) (v : Place K) (L : Functional X) (x : X.V) (g : LocalGL n v) : ℂ :=
  evaluate L ((functions X).localAt v g x)

lemma source_equations (hX : Admissibility X.discrete.toMinimal)
    (h : (functions X).hecke v z) (L : Functional X) (hx : Fixed X v x) :
    Equations (panel v) (sqrtNorm v) z (source X v L x) := by
  intro j hj hn
  obtain ⟨D,T,t,R,he⟩ := all_fixed hX h hx j hj hn
  refine ⟨D,T,t,R,fun g ↦ ?_⟩
  have e := congrArg (fun y ↦ complexLift.{u}.symm (L ((functions X).localAt v g y))) he
  dsimp only at e
  simp only [LinearMap.sum_apply,map_sum,map_smul,smul_eq_mul,map_mul,
    RingEquiv.symm_apply_apply] at e
  simp only [source,evaluate,map_mul,Module.End.mul_apply,e,normalizedValue]

lemma Primitive.raw (h : Primitive X v L) (hx : Fixed X v x) :
    Origin (panel v) (source X v L x) (evaluate L x) := by
  obtain ⟨ψ,ht,⟨t,ht'⟩,he⟩ := h.law
  constructor
  · simp only [source,map_one,Module.End.one_apply]
  · intro k g
    simp only [source,map_mul,Module.End.mul_apply,hx k]
  · intro u hu g
    have H : UnitUpper u := ⟨hu.2.2,hu.2.1⟩
    simp only [source,evaluate,map_mul,Module.End.mul_apply,he _ H,ht _ (integral_phase hu),one_mul]
  · intro i k hi
    refine ⟨t,_,ht',fun g ↦ ?_⟩
    simp only [source,evaluate,map_mul,Module.End.mul_apply]
    have hh := he _ (elementary_upper (P:=panel v) hi (t.val * (panel v).π⁻¹))
    rw [elementary_phase hi] at hh
    exact hh _

lemma Primitive.on_torus (h : Primitive X v L) (hX : Admissibility X.discrete.toMinimal)
    (ha : (functions X).hecke v z) (hx : Fixed X v x) (he : L x = 0)
    (l : Rankin.Chamber.Grid (Ix.{u} n)) :
    L ((functions X).localAt v (tor (panel v) l) x) = 0 := by
  have H := h.raw hx
  suffices hn : source X v L x (tor (panel v) l) = 0 from
    complexLift.{u}.symm.injective (hn.trans (map_zero _).symm)
  by_contra hn
  have hl := H.active hn
  let r : Rankin.Chamber.Grid (Fin n) := fun i ↦ l ⟨i⟩
  have h' : Antitone r := (up_anti.{u} (l:=r)).mp hl
  have E := (H.rule (root_square v) (source_equations hX ha L hx)).pieri
  have h0 := H.base (sqrtNorm v)
  rw [show evaluate L x = 0 from by rw [evaluate,he,map_zero]] at h0
  have h₁ := E.vanish h0 h'
  apply hn
  rw [H.diagonal (sqrtNorm v),if_pos hl]
  exact mul_eq_zero_of_right _ h₁

end PrimeEval
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

/-! # The finite-place multiplicity input from inverse-transpose duality -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 305000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal


namespace PrimeEval
open Rankin Rankin.Minuscule
open Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary
variable {X : ClassicalSpace K n} {v : Place K} {z : Ix.{u} n → ℂ}
open FormTests
variable {L : Functional X} {x : X.V}

lemma Primitive.on_orbit (h : Primitive X v L) (hX : Admissibility X.discrete.toMinimal)
    (ha : (functions X).hecke v z) (hx : Fixed X v x) (he : L x = 0)
    (g : LocalGL n v) : L ((functions X).localAt v g x) = 0 := by
  obtain ⟨u,c,l,k,hb,hd,rfl⟩ := orbit_split (panelVal v) g
  have hz := h.on_torus hX ha hx he l
  obtain ⟨ω,hω⟩ := ClassicalSpace.central X
  obtain ⟨ψ,_,_,hp⟩ := h.law
  have hh : UnitUpper u := ⟨hb,hd⟩
  have hχ : (functions X).Scalar (hω.split X.discrete).fin :=
    (hω.finite X.discrete).at_place
  apply complexLift.{u}.symm.injective
  simp only [map_mul,Module.End.mul_apply,hx k]
  rw [hp u hh,hχ v c,map_smul,hz,smul_zero,
    map_zero,mul_zero]

lemma every_copy {D : Type u} {X : Space D K n} {U : LocalSpace (panel v) (Ix.{u} n)}
    (hX : X.simpleWithCommutant) (h : HasCopy (v:=v) X U) :
    sSup (CuspidalTensor.ranges U.r (X.localAt v)) = ⊤ := by
  refine (hX _ ?_ ?_).resolve_left ?_
  · intro g x hx
    obtain ⟨a,z,rfl,ha⟩ := split_component v g
    rw [map_mul,Module.End.mul_apply]
    refine CuspidalTensor.commuting (a:=⇑(X.localAt v)) (X.action a) ?_
      _ (preserves_span (Set.Subset.refl _) z x hx)
    intro w y
    exact DFunLike.congr_fun ((ha w).map X.action).eq y
  · intro T e
    exact CuspidalTensor.commuting T (fun w ↦ e (onePlace v n w))
  intro hb
  obtain ⟨f,hf,e⟩ := h
  have le : LinearMap.range f ≤ sSup (CuspidalTensor.ranges U.r (X.localAt v)) :=
    le_sSup ⟨f,hf,e,rfl⟩
  rw [hb] at le
  exact hf (LinearMap.range_eq_bot.mp (eq_bot_iff.mpr le))

def fixedAt (X : ClassicalSpace K n) (T : Set (Place K)) : Submodule Coefficient.{u} X.V where
  carrier := {x | ∀ w ∈ T, Fixed X w x}
  zero_mem' := fun _ _ _ ↦ map_zero _
  add_mem' := fun hx hy w hw k ↦ by rw [map_add,hx w hw k,hy w hw k]
  smul_mem' := fun _ _ hx w hw k ↦ by rw [map_smul,hx w hw k]

lemma fixed_stable {T : Set (Place K)} (hv : v ∉ T) :
    Rankin.Cyclic.Closed ((functions X).localAt v) (fixedAt X T) := by
  intro g y hy w hw k
  have he := (slot_commute w v (fun e ↦ hv (e ▸ hw)) k.val g).map (functions X).action
  have hh := DFunLike.congr_fun he.eq y
  exact hh.trans (congrArg ((functions X).localAt v g) (hy w hw k))

theorem Primitive.fix {T : Set (Place K)} (h : Primitive X v L)
    (hX : Admissibility X.discrete.toMinimal) (ha : (functions X).hecke v z)
    (hv : v ∉ T) (hx : x ∈ fixedAt X T) (hn : L x ≠ 0) :
    ∃ y ∈ fixedAt X (insert v T), L y ≠ 0 := by
  obtain ⟨V,hV,hc⟩ := Space.local_part hX.model.simple hX.model.finite v
  have hs : Realizes (v:=v) (functions X) V := Space.separates hX.model.simple hV hc
  obtain ⟨y,hy,hk,_⟩ := ha.lower hs
  have he : sSup (CuspidalTensor.ranges V.r ((functions X).localAt v)) = ⊤ :=
    every_copy hX.model.simple hc
  by_contra! hh
  have H : fixedAt X T ≤ LinearMap.ker L := by
    refine Rankin.Cyclic.relative (isSimple hV) he hy
      (D:=(panel v).hyp (Ix.{u} n)) hk (fixed_stable hv) _ ?_
    intro z hz hfix g
    apply h.on_orbit hX ha hfix _ g
    apply hh
    rintro w (rfl|hw)
    · exact hfix
    exact hz w hw
  exact hn (H hx)


end PrimeEval
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

/-! # The finite-place multiplicity input from inverse-transpose duality -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 265000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal


namespace PrimeEval
open Rankin Rankin.Minuscule
open Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary
variable {X : ClassicalSpace K n} {v : Place K} {z : Ix.{u} n → ℂ}

variable {L : Functional X} {S : Set (Place K)}

lemma eventually_fixed (X : ClassicalSpace K n) (x : X.V) :
    ∀ᶠ v : Place K in cofinite, Fixed X v x := by
  obtain ⟨J,hJ⟩ := X.smooth x
  filter_upwards [J.outside] with v hv
  intro k
  exact hJ _ (J.one_mem_product v k.val (by rw [hv];exact k.property))

lemma finish (hX : Admissibility X.discrete.toMinimal)
    (hz : ∀ v : Good S, ∃ a, (functions X).hecke v.val a)
    (hL : ∀ v : Good S, Primitive X v.val L)
    (s : Finset (Place K)) (x : X.V) (hn : L x ≠ 0)
    (hx : ∀ v ∉ S, v ∉ s → Fixed X v x) :
    ∃ y : X.V, L y ≠ 0 ∧ ∀ v : Good S, Fixed X v.val y := by
  induction s using Finset.induction_on generalizing x with
  | empty => exact ⟨x,hn,fun v ↦ hx _ v.property (by simp)⟩
  | @insert v s hv ih =>
    by_cases he : v ∈ S
    · exact ih x hn (fun w hw hw' ↦ hx _ hw (by simp [hw',show w ≠ v from fun e ↦ hw (e ▸ he)]))
    let T := {w | w ∉ S ∧ w ∉ insert v s}
    have H : x ∈ fixedAt X T := fun w hw ↦ hx w hw.1 hw.2
    obtain ⟨a,ha⟩ := hz ⟨v,he⟩
    obtain ⟨y,hy,hne⟩ := (hL ⟨v,he⟩).fix hX ha
      (show v ∉ T from fun h ↦ h.2 (Finset.mem_insert_self _ _)) H hn
    apply ih y hne
    intro w hw hw'
    apply hy
    by_cases e : w = v
    · exact Or.inl e
    exact Or.inr ⟨hw,by simp [e,hw']⟩

theorem selection (hX : Admissibility X.discrete.toMinimal)
    (hz : ∀ v : Good S, ∃ a, (functions X).hecke v.val a)
    (hL : ∀ v : Good S, Primitive X v.val L) (hne : L ≠ 0) :
    ∃ y : X.V, L y ≠ 0 ∧ ∀ v : Good S, Fixed X v.val y := by
  obtain ⟨x,hx⟩ : ∃ x, L x ≠ 0 := by
    by_contra! h
    exact hne (LinearMap.ext h)
  let H := eventually_cofinite.mp (eventually_fixed X x)
  exact finish hX hz hL H.toFinset x hx
    (fun v _ hv ↦ not_not.mp (fun h ↦ hv (H.mem_toFinset.mpr h)))

theorem seed (hX : Admissibility X.discrete.toMinimal)
    (hz : ∀ v : Good S, ∃ a, (functions X).hecke v.val a) : Nonempty (Seed X S) := by
  obtain ⟨L,hL,H⟩ := primitive_period X
  obtain ⟨x,hx,h⟩ := selection hX hz (fun v ↦ H v.val) hL
  exact ⟨⟨L,x,fun v ↦ H v.val,h,hx⟩⟩


end PrimeEval
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- KMAbscissa
section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 850000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Chamber
open scoped Classical
open Finset
universe u v
variable {ι : Type u}
attribute [local instance] gridTsub

namespace Restricted
variable {A : Type v} [Zero A] {F : ι → A → ℝ} {b : ι → ℝ}

theorem positive (h0 : ∀ i, F i 0 = 1) (hF : ∀ i x, 0 ≤ F i x)
    (hb : ∀ i, 0 ≤ b i) (hs : Summable b) (hl : ∀ i, Summable (F i))
    (hm : ∀ i, ∑' x, F i x ≤ Real.exp (b i)) :
    Summable (fun l : ι →₀ A ↦ l.prod F) := by
  have hpos (l : ι →₀ A) : 0 ≤ l.prod F :=
    prod_nonneg fun _ _ ↦ hF _ _
  apply summable_of_sum_le hpos (c:=Real.exp (∑' i, b i))
  intro s
  let t := s.biUnion Finsupp.support
  have h : ∀ i, HasSum (fun x ↦ (F i x : ℂ)) (↑(∑' x, F i x) : ℂ) :=
    fun i ↦ Complex.hasSum_ofReal.mpr (hl i).hasSum
  have ht : HasSum (fun l : ↥(small t (A:=A)) ↦ l.val.prod F) (∏ i ∈ t, ∑' x, F i x) := by
    apply Complex.hasSum_ofReal.mp
    rw [Complex.ofReal_prod]
    refine (partialSum (fun i ↦ by simp [h0]) h t).congr_fun ?_
    intro l
    exact (Complex.ofReal_prod l.val.support (fun i ↦ F i (l.val i)))
  have e : ∀ x ∈ s, x ∈ small t := fun x hx ↦ subset_biUnion_of_mem Finsupp.support hx
  rw [← sum_subtype_of_mem (p:=fun x ↦ x ∈ small t) (fun x ↦ x.prod F) e]
  refine (ht.summable.sum_le_tsum _ (fun x _ ↦ hpos x.val)).trans ?_
  rw [ht.tsum_eq]
  apply le_trans (prod_le_prod (fun i _ ↦ tsum_nonneg (hF i)) (fun i _ ↦ hm i))
  rw [←Real.exp_sum]
  exact Real.exp_le_exp.mpr (hs.sum_le_tsum t (fun i _ ↦ hb i))

end Restricted
open scoped ComplexConjugate
variable {m n : ℕ} {a : Fin n → ℂ} {W : V (Fin n)}

lemma inverse_factor {x : ℂ} {t : ℝ} (h : ‖x‖ ≤ t) (ht : t ≤ 1/2) :
    ‖(1-x)⁻¹‖ ≤ Real.exp (2*t) := by
  have hh : 1-t ≤ ‖1-x‖ :=
    (sub_le_sub_left h 1).trans (by simpa using norm_sub_norm_le (1:ℂ) x)
  rw [norm_inv,←one_div]
  refine le_trans ((div_le_iff₀ (show 0 < ‖1-x‖ by linarith)).mpr ?_) (Real.add_one_le_exp _)
  have hp : 0 ≤ t := (norm_nonneg _).trans h
  exact le_trans (b:=(2*t+1)*(1-t)) (by nlinarith)
    (mul_le_mul_of_nonneg_left hh (by positivity))

lemma euler_bound {r t : ℝ} (ht : t ≤ 1/2)
    (ha : ∀ i j, ‖a i * conj (a j) * (r:ℂ)‖ ≤ t) :
    ‖euler a (fun j ↦ conj (a j)) (r:ℂ)‖ ≤ Real.exp ((n:ℝ) * n * 2 * t) := by
  unfold euler
  have he : (n:ℝ) * n * 2 * t = ∑ _ : Fin n, ∑ _ : Fin n, 2*t := by simp; ring
  rw [he]
  simp only [Real.exp_sum,norm_prod]
  exact prod_le_prod (fun i _ ↦ prod_nonneg (fun _ _ ↦ norm_nonneg _))
    fun i _ ↦ prod_le_prod (fun _ _ ↦ norm_nonneg _) fun j _ ↦ inverse_factor (ha i j) ht

def weightedSquare (W : V (Fin n)) (r : ℝ) (l : Shape m) : ℝ :=
  ‖W (pad l.val)‖ ^ 2 * r ^ degree l.val

theorem Pieri.square_bound (h : m ≤ n) (hw : Pieri a W) (h0 : W 0 = 1)
    {r t : ℝ} (hr : 0 ≤ r) (ht : t ≤ 1/2)
    (ha : ∀ i j, ‖a i * conj (a j) * (r:ℂ)‖ ≤ t) :
    Summable (weightedSquare (m:=m) W r) ∧
    ∑' l : Shape m, weightedSquare W r l ≤ Real.exp ((n:ℝ) * n * 2 * t) := by
  have hz : ∀ i j, ‖a i‖ * ‖a j‖ * ‖(r:ℂ)‖ < 1 := by
    intro i j
    simpa only [norm_mul,Complex.norm_conj] using (ha i j).trans_lt (by linarith : t < 1)
  let G (l : Shape n) := ‖W l.val‖ ^ 2 * r ^ degree l.val
  have hg : HasSum G (euler a (fun j ↦ conj (a j)) (r:ℂ)).re := by
    have hh := hw.total le_rfl hw.conjugate hz (by simpa only [Complex.norm_conj] using hz)
    rw [h0,map_one,one_mul,one_mul] at hh
    refine (Complex.hasSum_re hh).congr_fun ?_
    intro l
    rw [pad_refl,Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_pow,
      ←Complex.ofReal_mul,Complex.ofReal_re]
  have he : weightedSquare (m:=m) W r = G ∘ enlarge h := by
    funext l
    simp only [weightedSquare,G,Function.comp_apply,enlarge,pad_degree h]
  rw [he]
  have hs := hg.summable.comp_injective (enlarge_injective h)
  refine ⟨hs,le_trans (hs.tsum_le_tsum_of_inj _ (enlarge_injective h)
    (fun l _ ↦ by unfold G; positivity) (fun _ ↦ le_rfl) hg.summable) ?_⟩
  rw [hg.tsum_eq]
  exact (Complex.re_le_norm _).trans (euler_bound ht ha)

end BUFM.PositiveBG.Rankin.Chamber
end

/-! # The finite-place multiplicity input from inverse-transpose duality -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 360000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal


namespace PrimeEval
open Rankin Rankin.Minuscule
open Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary
variable {X : ClassicalSpace K n} {v : Place K} {z : Ix.{u} n → ℂ}
open Rankin.Chamber
variable {m d : ℕ} {Y : ClassicalSpace K m} {S : Set (Place K)}

lemma Table.square {W : Rankin.Chamber.V (Fin n)} {v : Good S}
    (h : Table X v.val W) (hX : OnUnitarySpectrum X)
    (ha : ∃ a, (functions X).hecke v.val a) (hd : d ≤ n)
    {s : ℝ} (hs : abscissa n < s) :
    let r := Real.exp (Rankin.Euler.lengths S v * (-s))
    Summable (weightedSquare (m:=d) W r) ∧
    ∑' l : Shape d, weightedSquare W r l ≤
      Real.exp ((n:ℝ) * n * 2 * (Primes.norm v.val : ℝ) ^ (-(2:ℝ))) := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨ω,hω,hu⟩ := hX
  have hq : 2 ≤ (Primes.norm v.val : ℝ) := by exact_mod_cast PrimeSums.two_le v.val
  have hp : 0 < (Primes.norm v.val : ℝ) := by linarith
  have hr := Estimate.roots X (ClassicalSpace.bounded_of_unitary X hω hu) v.val a ha
  refine (h.action a ha).square_bound hd h.base (Real.exp_pos _).le ?_ ?_
  · rw [Real.rpow_neg hp.le,Real.rpow_two,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  intro i j
  have he := Size.decay (z:=↑(-s)) hq (hr ⟨i⟩) (y:=(conj (a ⟨j⟩))⁻¹)
    (n:=n + (n+n^2)) (by rw [inv_inv,Complex.norm_conj]; exact hr ⟨j⟩) (by
      rw [Complex.ofReal_re,Nat.cast_add]
      unfold abscissa at hs
      linarith)
  rw [div_inv_eq_mul] at he
  rw [Complex.ofReal_exp,Complex.ofReal_mul]
  exact he

lemma Seed.square (A : Seed X S) (hX : Admissibility X.discrete.toMinimal)
    (hx : OnUnitarySpectrum X) (ha : ∀ v : Good S, ∃ a, (functions X).hecke v.val a)
    (hd : d ≤ n) {s : ℝ} (hs : abscissa n < s) :
    Summable (fun l : Exponents S d ↦ ‖A.coefficient l‖ ^ 2 * Real.exp (height l * (-s))) := by
  let r (v : Good S) := Real.exp (Rankin.Euler.lengths S v * (-s))
  let F (v : Good S) := weightedSquare (m:=d) (A.table v) (r v)
  have h (v : Good S) : Table X v.val (A.table v) :=
    (A.primitive v).table hX (A.fixed v) A.nonzero
  have he (v : Good S) := (h v).square hx (ha v) hd hs
  have hb := ((PrimeSums.summable_absNorm_rpow_neg (K:=K)
    (show (1:ℝ)<2 by norm_num)).subtype Sᶜ).mul_left ((n:ℝ) * n * 2)
  have h0 (v : Good S) : F v 0 = 1 := by
    have hh : (pad (0 : Grid (Fin d)) : Grid (Fin n)) = 0 := by ext i; simp [pad]
    change ‖A.table v (pad (0 : Grid (Fin d)))‖ ^ 2 * (r v) ^ degree (0 : Grid (Fin d)) = 1
    simp [hh,(h v).base,Rankin.Chamber.degree]
  have hf := Restricted.positive h0 (fun v l ↦ by unfold F weightedSquare r; positivity)
    (fun v ↦ by dsimp; positivity) hb (fun v ↦ (he v).1) (fun v ↦ (he v).2)
  apply hf.congr
  intro l
  rw [A.coefficient_eq hX ha hd,height,Finset.sum_mul,Real.exp_sum]
  simp only [Finsupp.prod,F,weightedSquare,norm_prod,Finset.prod_mul_distrib,Finset.prod_pow]
  congr 1
  apply Finset.prod_congr rfl
  intro v _
  unfold r; rw [←Real.exp_nat_mul]
  congr 1
  ring

lemma summable (A : Seed X S) (B : Seed Y S) (hX : Admissibility X.discrete.toMinimal)
    (hY : Admissibility Y.discrete.toMinimal)
    (hx : OnUnitarySpectrum X) (hy : OnUnitarySpectrum Y)
    (ha : ∀ v : Good S, ∃ a, (functions X).hecke v.val a)
    (hb : ∀ v : Good S, ∃ a, (functions Y).hecke v.val a)
    {s : ℝ} (hs : max (abscissa n) (abscissa m) < s) : Summable (summand A B s) := by
  have a := A.square hX hx ha (min_le_left n m) (lt_of_le_of_lt (le_max_left _ _) hs)
  have b := B.square hY hy hb (min_le_right n m) (lt_of_le_of_lt (le_max_right _ _) hs)
  refine Summable.of_norm_bounded _ (a.add b) ?_
  intro l
  simp only [summand,norm_mul,Pi.add_apply,Complex.norm_exp,←Complex.ofReal_mul,Complex.ofReal_re]
  rw [←add_mul]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  nlinarith [sq_nonneg (‖A.coefficient l‖ - ‖B.coefficient l‖),
    norm_nonneg (A.coefficient l),norm_nonneg (B.coefficient l)]


end PrimeEval
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- KMSmoothed
section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 350000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Tests.Line
open Laplace Filter Topology Set MeasureTheory
universe u v
open scoped Classical

def weight (s t : ℝ) : ℂ := (Real.exp ((-s)*t) : ℂ)
def twist (s : ℝ) (f : ℝ → ℂ) (t : ℝ) : ℂ := f t * weight s t
def moment (s : ℝ) (f : ℝ → ℂ) : ℂ := ∫ t, twist s f t

lemma weight_norm (s t : ℝ) : ‖weight s t‖ = Real.exp ((-s)*t) := by
  simp only [weight,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]

def Temperate (f : ℝ → ℂ) := Measurable f ∧ ∀ s : ℝ, 0 < s → Integrable (twist s f)

variable {f g : ℝ → ℂ}

def density.{w} (hf : Temperate f) : Density.{w} where
  Ω := ULift.{w} ℝ
  μ := volume.map MeasurableEquiv.ulift.symm
  height := MeasurableEquiv.ulift
  value := f ∘ MeasurableEquiv.ulift
  height_meas := MeasurableEquiv.ulift.measurable
  value_meas := hf.1.comp MeasurableEquiv.ulift.measurable
  bound := by
    intro t ht
    apply (MeasurableEquiv.ulift.symm.measurableEmbedding.integrable_map_iff).mpr
    change Integrable (fun x ↦ ‖f x‖ * Real.exp (t*x))
    simpa only [twist,norm_mul,weight_norm,neg_neg] using
      (hf.2 _ (neg_pos.mpr ht)).norm

lemma evaluate (hf : Temperate f) (s : ℝ) :
    (density.{u} hf).transform (↑(-s)) = moment s f := by
  unfold Density.transform
  rw [show (density.{u} hf).μ = volume.map MeasurableEquiv.ulift.symm from rfl]
  erw [MeasurableEquiv.ulift.symm.measurableEmbedding.integral_map]
  change (∫ x : ℝ, f x * Complex.exp (↑(-s) * ↑x)) = _
  simp only [moment,twist,weight,Complex.ofReal_exp,Complex.ofReal_mul]

def main (c : ℂ) : ℝ → ℂ := (Ioi 0).indicator (fun t ↦ c * (Real.exp t:ℂ))

lemma main_eq (c : ℂ) (s : ℝ) : twist s (main c) =
    (Ioi 0).indicator (fun t ↦ c * (Real.exp ((1-s)*t):ℂ)) := by
  funext t
  unfold twist main weight
  by_cases h : t ∈ Ioi (0:ℝ)
  · rw [indicator_of_mem h,indicator_of_mem h,mul_assoc,←Complex.ofReal_mul,←Real.exp_add]
    ring_nf
  rw [indicator_of_not_mem h,indicator_of_not_mem h,zero_mul]

lemma polar (c : ℂ) {s : ℝ} (hs : 1 < s) :
    Integrable (twist s (main c)) ∧ moment s (main c) = c / ((s:ℂ)-1) := by
  have h : 1-s < 0 := by linarith
  unfold moment
  rw [main_eq,integrable_indicator_iff measurableSet_Ioi,integral_indicator measurableSet_Ioi]
  constructor
  · exact (Integrable.ofReal (𝕜:=ℂ) (integrableOn_exp_mul_Ioi h 0)).const_mul c
  rw [integral_const_mul]
  erw [integral_ofReal (𝕜:=ℂ) (f:=fun t ↦ Real.exp ((1-s)*t)),integral_exp_mul_Ioi h]
  simp only [mul_zero,Real.exp_zero,Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_sub,
    Complex.ofReal_one]
  rw [←neg_sub,neg_div_neg_eq]
  change c * ((↑((1:ℝ) / (s-1))):ℂ) = _
  rw [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_sub,Complex.ofReal_one,mul_one_div]

variable {ι : Type u} [Countable ι]

def shift (a : ι → ℂ) (h : ι → ℝ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∑' i, a i * f (t-h i)

lemma translated {a : ι → ℂ} {h : ι → ℝ} {s : ℝ} (hf : Integrable (twist s f))
    (ha : Summable fun i ↦ a i * weight s (h i)) :
    moment s (shift a h f) = (∑' i, a i * weight s (h i)) * moment s f := by
  let b (i : ι) := a i * weight s (h i)
  let F (i : ι) (t : ℝ) := b i * twist s f (t-h i)
  have he : twist s (shift a h f) = fun t ↦ ∑' i, F i t := by
    funext t
    unfold twist shift
    rw [←tsum_mul_right]
    apply tsum_congr
    intro i
    have hh : weight s t = weight s (h i) * weight s (t-h i) := by
      rw [weight,weight,weight,←Complex.ofReal_mul,←Real.exp_add]
      ring_nf
    rw [hh]
    unfold F b twist
    ring
  have hi (i : ι) : Integrable (F i) :=
    (((measurePreserving_sub_right volume (h i)).integrable_comp
      hf.aestronglyMeasurable).mpr hf).const_mul (b i)
  have hsum : Summable (fun i ↦ ∫ t, ‖F i t‖) := by
    apply (ha.norm.mul_right (∫ t, ‖twist s f t‖)).congr
    intro i
    simp only [F,b,norm_mul,integral_const_mul]
    rw [integral_sub_right_eq_self (fun t ↦ ‖twist s f t‖)]
  unfold moment
  rw [he,←integral_tsum_of_summable_integral_norm hi hsum,←tsum_mul_right]
  apply tsum_congr
  intro i
  rw [show F i = fun t ↦ b i * twist s f (t-h i) by rfl,integral_const_mul,
    integral_sub_right_eq_self]

end BUFM.PositiveBG.Rankin.Tests.Line
end
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 350000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Tests.Line
open Laplace Filter Topology Set MeasureTheory
universe u v
open scoped Classical
variable {ι : Type u} [Countable ι]
variable {f : ℝ → ℂ} {a : ι → ℂ} {h : ι → ℝ} {c : ℂ}

/-- The tails required of a smoothed kernel in the logarithm of the determinant.
It is rapidly decreasing as the logarithm tends to minus infinity. -/
def Test (f : ℝ → ℂ) := Measurable f ∧
    ∀ s : ℝ, 0 < s → ∃ C : ℝ, ∀ t : ℝ, ‖f t‖ ≤ C * Real.exp (s*t)

def Asymptotic (g : ℝ → ℂ) (c : ℂ) :=
  ∀ s : ℝ, 0 < s → ∃ C : ℝ, ∀ t : ℝ, 0 < t →
    ‖g t - c * (Real.exp t : ℂ)‖ ≤ C * Real.exp (s*t)

lemma Test.temperate (h : Test f) : Temperate f := by
  refine ⟨h.1,fun s hs ↦ ?_⟩
  obtain ⟨B,hB⟩ := h.2 (s+1) (by linarith)
  obtain ⟨C,hC⟩ := h.2 (s/2) (by linarith)
  have hm : Measurable (twist s f) :=
    h.1.mul (Complex.measurable_ofReal.comp (measurable_const.mul measurable_id).exp)
  rw [←integrableOn_univ,←Iic_union_Ioi (a:=(0:ℝ)),integrableOn_union]
  constructor
  · refine ((Integrable.const_mul (integrableOn_exp_mul_Iic (show (0:ℝ)<1 by norm_num) 0)
      B)).mono' hm.aestronglyMeasurable ?_
    refine Eventually.of_forall fun t ↦ ?_
    rw [twist,norm_mul,weight_norm]
    apply le_trans (mul_le_mul_of_nonneg_right (hB t) (Real.exp_pos _).le)
    rw [mul_assoc,←Real.exp_add]
    ring_nf; exact le_rfl
  refine ((Integrable.const_mul (integrableOn_exp_mul_Ioi (show -(s/2)<0 by linarith) 0)
    C)).mono' hm.aestronglyMeasurable ?_
  refine Eventually.of_forall fun t ↦ ?_
  rw [twist,norm_mul,weight_norm]
  apply le_trans (mul_le_mul_of_nonneg_right (hC t) (Real.exp_pos _).le)
  rw [mul_assoc,←Real.exp_add]
  ring_nf; exact le_rfl

omit [Countable ι] in
lemma Test.shift_bound (hf : Test f) {s : ℝ} (hs : 0 < s)
    (ha : Summable fun i ↦ a i * weight s (h i)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t : ℝ, Summable (fun i ↦ a i * f (t-h i)) ∧
      ‖shift a h f t‖ ≤ D * Real.exp (s*t) := by
  obtain ⟨C,hC⟩ := hf.2 s hs
  have hp : 0 ≤ C := (norm_nonneg _).trans (by simpa using hC 0)
  let b (i : ι) := ‖a i * weight s (h i)‖
  refine ⟨(∑' i, b i) * C,mul_nonneg (tsum_nonneg (fun i ↦ norm_nonneg _)) hp,fun t ↦ ?_⟩
  have hm (i : ι) : ‖a i * f (t-h i)‖ ≤ b i * (C * Real.exp (s*t)) := by
    rw [norm_mul]
    apply le_trans (mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _))
    rw [show s * (t - h i) = (-s)*h i + s*t by ring,Real.exp_add,show b i = ‖a i * weight s (h i)‖ by rfl,norm_mul,weight_norm]
    exact le_of_eq (by ring)
  have hb := ha.norm.mul_right (C * Real.exp (s*t))
  have hg := Summable.of_norm_bounded _ hb hm
  refine ⟨hg,(norm_tsum_le_tsum_norm hg.norm).trans ?_⟩
  apply le_trans (hg.norm.tsum_le_tsum hm hb)
  rw [tsum_mul_right,mul_assoc]

lemma Test.remainder (hf : Test f)
    (ha : ∀ᶠ s : ℝ in atTop, Summable fun i ↦ a i * weight s (h i))
    (hc : Asymptotic (shift a h f) c) : Test (shift a h f - main c) := by
  have H (s : ℝ) (hs : 0 < s) :
      ∃ r D : ℝ, s ≤ r ∧ 0 ≤ D ∧ ∀ t : ℝ, Summable (fun i ↦ a i * f (t-h i)) ∧
        ‖shift a h f t‖ ≤ D * Real.exp (r*t) := by
    obtain ⟨r,hr,he⟩ := (ha.and (eventually_ge_atTop s)).exists
    exact ⟨r, (hf.shift_bound (hs.trans_le he) hr).imp (fun D h ↦ ⟨he,h⟩)⟩
  constructor
  · obtain ⟨r,D,_,_,hd⟩ := H 1 (by norm_num)
    have hm : Measurable (shift a h f) := by
      refine measurable_of_tendsto_metrizable' (f:=fun u : Finset ι ↦
        fun t ↦ ∑ i ∈ u, a i * f (t-h i)) atTop (fun u ↦ ?_) ?_
      · exact Finset.measurable_sum _ (fun i _ ↦ measurable_const.mul
          (hf.1.comp (measurable_id.sub measurable_const)))
      exact tendsto_pi_nhds.mpr fun t ↦ (hd t).1.hasSum
    exact hm.sub ((measurable_const.mul (Complex.measurable_ofReal.comp measurable_id.exp)).indicator
      measurableSet_Ioi)
  intro s hs
  obtain ⟨r,D,hr,hD,hd⟩ := H s hs
  obtain ⟨C,hC⟩ := hc s hs
  refine ⟨max C D,fun t ↦ ?_⟩
  rw [Pi.sub_apply,main]
  by_cases ht : 0 < t
  · rw [indicator_of_mem (show t ∈ Ioi 0 from ht)]
    exact (hC t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  rw [indicator_of_not_mem (show t ∉ Ioi 0 from ht),sub_zero]
  exact (hd t).2.trans (mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_right hr (le_of_not_gt ht))) (Real.exp_pos _).le (le_max_of_le_right hD))

end BUFM.PositiveBG.Rankin.Tests.Line
end
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 350000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Tests.Line
open Laplace Filter Topology Set MeasureTheory
universe u v
open scoped Classical
variable {ι : Type u} [Countable ι]
variable {f : ℝ → ℂ} {a : ι → ℂ} {h : ι → ℝ} {c : ℂ}

theorem Test.regular (hf : Test f)
    (ha : ∀ᶠ s : ℝ in atTop, Summable fun i ↦ a i * weight s (h i))
    (hc : Asymptotic (shift a h f) c) {x : ℝ} (hx : moment x f ≠ 0) :
    ∃ B J : Density.{v}, J.transform (↑(-x)) ≠ 0 ∧ ∀ᶠ s : ℝ in atTop,
      ∃ y, HasSum (fun i ↦ a i * weight s (h i)) y ∧
        B.transform (↑(-s)) + c / ((s:ℂ)-1) = y * J.transform (↑(-s)) := by
  have hg := (hf.remainder ha hc).temperate
  refine ⟨density hg, density hf.temperate, by rwa [evaluate], ?_⟩
  filter_upwards [ha,eventually_gt_atTop 1] with s hs h1
  have h0 : 0 < s := by linarith
  refine ⟨_,hs.hasSum,?_⟩
  rw [evaluate,evaluate,←translated (hf.temperate.2 s h0) hs,←(polar c h1).2]
  unfold moment
  rw [←integral_add (hg.2 s h0) (polar c h1).1]
  simp only [twist,Pi.sub_apply,sub_mul,sub_add_cancel]


end BUFM.PositiveBG.Rankin.Tests.Line
end

end


-- KMAsymptotic
section


/-! # The finite-place multiplicity input from inverse-transpose duality -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 430000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 800000
open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus
open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module
open LocalType.Logarithm
open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors
open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}
namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor
open Matrix IsDedekindDomain
attribute [local instance 4000] instDecidableEqIx
variable {L : Type u} [Field L] [NumberField L]
open Jacquet Jacquet.UnitaryForm
namespace Adelic
open scoped ComplexConjugate
open MeasureTheory


open SinglePlace.Induction.IdeleOrder CuspidalTensor.Multiplicity


open Unitarize
open SinglePlace.Induction.CyclicTransfer
open Primes.Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.CuspidalBlocks
open Step UnitaryClasses SatakeChoice

namespace CyclicForms

open ArchAtPlace
open CharacterData

open PlaceRing.DirectArtin LocalWD.Infinity.Global
namespace Journal


namespace PrimeEval
open Rankin Rankin.Minuscule
open Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary
variable {X : ClassicalSpace K n} {v : Place K} {z : Ix.{u} n → ℂ}
open Rankin.Chamber Rankin.Tests.Line
variable {m d : ℕ} {Y : ClassicalSpace K m} {S : Set (Place K)}

lemma countable_good (S : Set (Place K)) : Countable (Good S) := by
  apply Set.countable_univ_iff.mp
  apply ((PrimeSums.summable_absNorm_rpow_neg (K:=K)
    (show (1:ℝ)<2 by norm_num)).subtype Sᶜ).countable_support.mono
  intro v _
  rw [Function.mem_support]
  have hq : 2 ≤ (Primes.norm v.val : ℝ) := by exact_mod_cast PrimeSums.two_le v.val
  exact (Real.rpow_pos_of_pos (by linarith : 0 < (Primes.norm v.val : ℝ)) _).ne'

lemma Seed.independent (A B : Seed X S)
    (hX : Admissibility X.discrete.toMinimal)
    (ha : ∀ v : Good S, ∃ a, (functions X).hecke v.val a)
    (hd : d ≤ n) (l : Exponents S d) : A.coefficient l = B.coefficient l := by
  rw [A.coefficient_eq hX ha hd,B.coefficient_eq hX ha hd]
  apply Finsupp.prod_congr
  intro v _
  obtain ⟨a,h⟩ := ha v
  have hA := (A.primitive v).table hX (A.fixed v) A.nonzero
  have hB := (B.primitive v).table hX (B.fixed v) B.nonzero
  exact (hA.action _ h).unique (hB.action _ h) (hA.base.trans hB.base.symm)
    ((pad_antitone hd).mpr (l v).property)

def sequence (A : Seed X S) (B : Seed Y S) (l : Exponents S (min n m)) :=
  A.coefficient l * B.coefficient l

lemma summand_weight (A : Seed X S) (B : Seed Y S) (s : ℝ) :
    summand A B s = fun l ↦ sequence A B l * Tests.Line.weight s (height l) := by
  funext l
  unfold summand sequence Tests.Line.weight
  rw [Complex.ofReal_exp,Complex.ofReal_mul,mul_comm (height l : ℂ)]

/-- A real-variable estimate for a smoothed sum of products of normalized
periods. For each positive real x, the test only needs one nonzero moment.
The error estimate is required only for positive T. -/
def Cancellation (A : Seed X S) (B : Seed Y S) (diag : Prop) :=
  ∀ x : ℝ, 0 < x → ∃ (f : ℝ → ℂ) (c : ℂ), (¬ diag → c = 0) ∧
    Tests.Line.Test f ∧ moment x f ≠ 0 ∧ Asymptotic (Tests.Line.shift (sequence A B) height f) c

lemma Cancellation.independent {A A' : Seed X S} {B B' : Seed Y S} {diag : Prop}
    (h : Cancellation A B diag)
    (hX : Admissibility X.discrete.toMinimal)
    (hY : Admissibility Y.discrete.toMinimal)
    (ha : ∀ v : Good S, ∃ a, (functions X).hecke v.val a)
    (hb : ∀ v : Good S, ∃ a, (functions Y).hecke v.val a) :
    Cancellation A' B' diag := by
  have he : sequence A B = sequence A' B' := by
    funext l
    rw [sequence,sequence,A.independent A' hX ha (min_le_left _ _) l,
      B.independent B' hY hb (min_le_right _ _) l]
  simpa only [Cancellation,he] using h

theorem Cancellation.mellin {A : Seed X S} {B : Seed Y S} {diag : Prop}
    (h : Cancellation A B diag)
    (hX : Admissibility X.discrete.toMinimal)
    (hY : Admissibility Y.discrete.toMinimal)
    (hx : OnUnitarySpectrum X) (hy : OnUnitarySpectrum Y)
    (ha : ∀ v : Good S, ∃ a, (functions X).hecke v.val a)
    (hb : ∀ v : Good S, ∃ a, (functions Y).hecke v.val a) :
    Mellin X Y S diag := by
  letI := countable_good S
  intro x hx'
  obtain ⟨f,c,hc,hf,hx',h'⟩ := h x hx'
  have ht : ∀ᶠ s : ℝ in atTop, Summable fun l ↦
      sequence A B l * Tests.Line.weight s (height l) := by
    filter_upwards [eventually_gt_atTop (max (abscissa n) (abscissa m))] with s hs
    rw [←summand_weight]
    exact summable A B hX hY hx hy ha hb hs
  obtain ⟨G,J,hj,hu⟩ := Tests.Line.Test.regular.{u,u} hf ht h' hx'
  refine ⟨A,B,G,J,c,hc,by simpa only [Complex.ofReal_neg] using hj,?_⟩
  simpa only [summand_weight,Complex.ofReal_neg] using hu


end PrimeEval
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- KMPhase
section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 350000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Tests.Line
open Laplace Filter Topology Set MeasureTheory
universe u v
open scoped Classical
variable {ι : Type u} [Countable ι] {a : ι → ℂ} {h : ι → ℝ} {f g : ℝ → ℂ}
variable {d : ℝ} {z c : ℂ}

def finiteDiff (d : ℝ) (z : ℂ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  f (t+d) - z * f t

lemma Test.diff (hf : Test f) (d : ℝ) (z : ℂ) : Test (finiteDiff d z f) := by
  constructor
  · exact (hf.1.comp (measurable_id.add measurable_const)).sub (measurable_const.mul hf.1)
  intro s hs
  obtain ⟨C,hC⟩ := hf.2 s hs
  refine ⟨C * Real.exp (s*d) + ‖z‖ * C,fun t ↦ ?_⟩
  apply le_trans (norm_sub_le _ _)
  rw [norm_mul,add_mul]
  apply add_le_add ((hC _).trans (le_of_eq ?_))
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC t) (norm_nonneg _)
  rw [mul_add,Real.exp_add]
  ring

lemma Test.diff_moment (hf : Test f) (d : ℝ) (z : ℂ) {s : ℝ} (hs : 0 < s) :
    moment s (finiteDiff d z f) = ((Real.exp (s*d) : ℂ) - z) * moment s f := by
  have he : twist s (finiteDiff d z f) = fun t ↦
      (Real.exp (s*d) : ℂ) * twist s f (t+d) - z * twist s f t := by
    funext t
    have hh : (Real.exp (s*d) : ℂ) * weight s (t+d) = weight s t := by
      rw [weight,weight,←Complex.ofReal_mul,←Real.exp_add]
      ring_nf
    unfold twist finiteDiff
    rw [sub_mul]
    congr 1
    · rw [←hh]
      ring
    ring
  have hg := hf.temperate.2 s hs
  have h' := ((measurePreserving_add_right volume d).integrable_comp
    hg.aestronglyMeasurable).mpr hg
  unfold moment
  rw [he]; dsimp only [Function.comp_def] at h'; rw [integral_sub (h'.const_mul _) (hg.const_mul _),integral_const_mul,integral_const_mul,
    integral_add_right_eq_self,sub_mul]

omit [Countable ι] in
lemma Test.diff_shift (hf : Test f) (d : ℝ) (z : ℂ)
    (ha : ∀ᶠ s : ℝ in atTop, Summable fun i ↦ a i * weight s (h i)) :
    shift a h (finiteDiff d z f) = finiteDiff d z (shift a h f) := by
  obtain ⟨s,hs,h0⟩ := (ha.and (eventually_gt_atTop 0)).exists
  obtain ⟨_,_,H⟩ := hf.shift_bound h0 hs
  funext t
  unfold shift finiteDiff
  rw [←tsum_mul_left,←(H (t+d)).1.tsum_sub ((H t).1.mul_left z)]
  apply tsum_congr
  intro i
  rw [show t+d-h i = t-h i+d by ring]
  ring

/-- Exponential main term with a unitary frequency, as occurs when integrating
an irreducible pair over determinant-one matrices. The frequency may be nonreal. -/
def Oscillatory (g : ℝ → ℂ) (c : ℂ) (φ : ℝ → ℂ) : Prop :=
  ∀ s : ℝ, 0 < s → ∃ C : ℝ, ∀ t : ℝ, 0 < t →
    ‖g t - c * (Real.exp t : ℂ) * φ t‖ ≤ C * Real.exp (s*t)

structure Phase (φ : ℝ → ℂ) : Prop where
  unit : ∀ t, ‖φ t‖ = 1
  add : ∀ x y, φ (x+y) = φ x * φ y

variable {φ : ℝ → ℂ}

lemma Phase.nontrivial (hφ : Phase φ) (h : ¬ ∀ t, φ t = 1) :
    ∃ d : ℝ, 0 < d ∧ ∀ x : ℝ, (Real.exp (x*d) : ℂ) ≠ (Real.exp d : ℂ) * φ d := by
  have hz : φ 0 = 1 := by
    have h₀ : φ 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [hφ.unit]; norm_num)
    exact mul_left_cancel₀ h₀ (by rw [← hφ.add,add_zero,mul_one])
  have hh : ∃ d : ℝ, 0 < d ∧ φ d ≠ 1 := by
    by_contra! ht
    apply h
    intro t
    rcases lt_trichotomy t 0 with he|he|he
    · have hu := hφ.add t (-t)
      rwa [add_neg_cancel,hz,ht (-t) (by linarith),mul_one,eq_comm] at hu
    · rwa [he]
    exact ht t he
  obtain ⟨d,hd,hne⟩ := hh
  refine ⟨d,hd,fun x he ↦ hne ?_⟩
  have he' := congrArg norm he
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    norm_mul,hφ.unit,mul_one] at he'
  rw [he'] at he
  exact mul_left_cancel₀ (show (Real.exp d : ℂ) ≠ 0 by exact_mod_cast (Real.exp_pos d).ne') (by rw [←he,mul_one])

lemma Oscillatory.cancel (hg : Oscillatory g c φ) (hφ : Phase φ) (hd : 0 < d) :
    Asymptotic (finiteDiff d ((Real.exp d : ℂ)*φ d) g) 0 := by
  intro s hs
  obtain ⟨C,hC⟩ := hg s hs
  let z := (Real.exp d : ℂ)*φ d
  let E (t : ℝ) := g t - c * (Real.exp t : ℂ) * φ t
  refine ⟨C * Real.exp (s*d) + ‖z‖ * C,fun t ht ↦ ?_⟩
  have he : finiteDiff d z g t = E (t+d) - z * E t := by
    unfold finiteDiff E z
    rw [Real.exp_add,Complex.ofReal_mul,hφ.add]
    ring
  rw [zero_mul,sub_zero,he]
  apply le_trans (norm_sub_le _ _)
  rw [norm_mul,add_mul]
  apply add_le_add ((hC (t+d) (by linarith)).trans (le_of_eq ?_))
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC t ht) (norm_nonneg _)
  rw [mul_add,Real.exp_add]
  ring

end BUFM.PositiveBG.Rankin.Tests.Line
end
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 350000
noncomputable section
namespace BUFM.PositiveBG.Rankin.Tests.Line
open Laplace Filter Topology Set MeasureTheory
universe u v
open scoped Classical

structure CompactKernel (f : ℝ → ℂ) : Prop where
  cont : Continuous f
  co : HasCompactSupport f
  sector : ∀ t, 0 ≤ (f t).re
  nonzero : ∃ t, 0 < (f t).re

variable {f : ℝ → ℂ}

lemma CompactKernel.test (hf : CompactKernel f) : Test f := by
  refine ⟨hf.cont.measurable,fun s _ ↦ ?_⟩
  have hc : Continuous (fun t ↦ ‖f t‖ * Real.exp ((-s)*t)) :=
    hf.cont.norm.mul (continuous_const.mul continuous_id).rexp
  have hk : HasCompactSupport (fun t ↦ ‖f t‖ * Real.exp ((-s)*t)) :=
    HasCompactSupport.mul_right hf.co.norm
  obtain ⟨C,hC⟩ := hc.bddAbove_range_of_hasCompactSupport hk
  refine ⟨C,fun t ↦ ?_⟩
  have hh : ‖f t‖ * Real.exp ((-s)*t) ≤ C := hC ⟨t,rfl⟩
  rwa [neg_mul,Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)] at hh

lemma CompactKernel.moment_pos (hf : CompactKernel f) (s : ℝ) :
    0 < (moment s f).re := by
  have h : Continuous (twist s f) :=
    hf.cont.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id).rexp)
  have hs : HasCompactSupport (twist s f) := HasCompactSupport.mul_right hf.co
  have he := h.integrable_of_hasCompactSupport (μ:=volume) hs
  obtain ⟨x,hx⟩ := hf.nonzero
  change 0 < RCLike.re (∫ t, twist s f t)
  rw [← integral_re he]
  apply integral_pos_of_integrable_nonneg_nonzero (x:=x)
    (Complex.continuous_re.comp h) he.re
  · intro t
    change 0 ≤ (twist s f t).re
    rw [twist,weight,Complex.re_mul_ofReal]
    exact mul_nonneg (hf.sector _) (Real.exp_pos _).le
  change (twist s f x).re ≠ 0
  rw [twist,weight,Complex.re_mul_ofReal]
  exact (mul_pos hx (Real.exp_pos _)).ne'

variable {ι : Type u} [Countable ι] {a : ι → ℂ} {h : ι → ℝ}
    {c : ℂ} {φ : ℝ → ℂ} {diag : Prop}

/-- Removal of a possible nonreal shift of the main term by two translates
of one compact kernel. -/
theorem CompactKernel.isolate (hf : CompactKernel f)
    (ha : ∀ᶠ s : ℝ in atTop, Summable fun i ↦ a i * weight s (h i))
    (hφ : Phase φ) (hc : Oscillatory (shift a h f) c φ)
    (hd : ¬diag → (∀ t, φ t = 1) → c = 0) :
    ∃ (F : ℝ → ℂ) (C : ℂ), (¬diag → C = 0) ∧ Test F ∧
      (∀ s : ℝ, 0 < s → moment s F ≠ 0) ∧ Asymptotic (shift a h F) C := by
  have hn (s : ℝ) : moment s f ≠ 0 :=
    fun he ↦ (hf.moment_pos s).ne (by rw [he,Complex.zero_re])
  by_cases hu : ∀ t, φ t = 1
  · refine ⟨f,c,fun hn ↦ hd hn hu,hf.test,fun s _ ↦ hn s,?_⟩
    simpa only [Asymptotic,Oscillatory,hu,mul_one] using hc
  obtain ⟨d,hd,he⟩ := hφ.nontrivial hu
  let z := (Real.exp d : ℂ) * φ d
  refine ⟨finiteDiff d z f,0,fun _ ↦ rfl,hf.test.diff _ _,?_,?_⟩
  · intro s hs
    rw [hf.test.diff_moment d z hs]
    exact mul_ne_zero (sub_ne_zero.mpr (he s)) (hn s)
  rw [hf.test.diff_shift d z ha]
  exact hc.cancel hφ hd


end BUFM.PositiveBG.Rankin.Tests.Line
end

end


-- SpCasimir
section


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}

namespace Spectrum

set_option maxHeartbeats 1500000
open Tensor
theorem scalar_quad (X : ClassicalSpace K n)
    {I : Type*} [Fintype I] {tr : Mat K n →ₗ[ℝ] ℝ} {a b : I → Mat K n}
    (h : Pair tr a b) :
    ∃ c : Coefficient.{u}, quad (diffOp X) a b = c • (1 : Ops X) := by
  refine X.scalar (quad (diffOp X) a b) ?_ ?_ ?_
  · have hq : quad (diffOp X) a b ∈ X.differentialAlgebra :=
      X.differentialAlgebra.sum_mem (fun i _ ↦
        X.differentialAlgebra.mul_mem (differential X (a i)) (differential X (b i)))
    exact X.differential_commutes _ hq
  · intro k
    have hk := Pair.commutes (R:=Mat K n) (E:=Ops X) (diffOp X) h k.val (rotate X k)
    have hr := rotate_op X k
    exact hk hr
  intro r
  obtain ⟨A,he⟩ := tangent_is_op X r
  rw [he]
  have ha := Pair.central (R:=Mat K n) (E:=Ops X) (diffOp X) h
  exact ha (lie_action X) A

end Spectrum
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}

namespace Spectrum

open NormedSpace
open scoped ContDiff
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

instance archStar : StarRing (realRing K) where
  star := flipRing
  star_involutive x := Subtype.ext (funext fun s ↦ by
    change x.val (mate (mate s)) = x.val s
    rw [twice])
  star_mul a b := by rw [map_mul,mul_comm]
  star_add a b := map_add flipRing a b

instance archStarModule : StarModule ℝ (realRing K) where
  star_smul _ _ := rfl

instance archStarCont : ContinuousStar (realRing K) where
  continuous_star := by
    apply continuous_induced_rng.mpr
    exact continuous_pi fun s ↦ (continuous_apply (mate s)).comp continuous_subtype_val

theorem star_eval (x : realRing K) (s : Emb K) : (star x).val s = conj (x.val s) := x.property s

def dagger (K : Type u) [Field K] [NumberField K] (n : ℕ) : Mat K n →ₗ[ℝ] Mat K n where
  toFun := star
  map_add' := star_add
  map_smul' a x := (star_smul a x).trans rfl

def reSum (K : Type u) [Field K] [NumberField K] : realRing K →ₗ[ℝ] ℝ where
  toFun x := ∑ s, (x.val s).re
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' r x := by
    change (∑ s, ((r:ℂ) * x.val s).re) = r * ∑ s, (x.val s).re
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Finset.mul_sum]

def trAt (K : Type u) [Field K] [NumberField K] (n : ℕ) : Mat K n →ₗ[ℝ] ℝ :=
  (reSum K).comp (Matrix.traceLinearMap _ _ _)

end Spectrum
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}

namespace Spectrum

open NormedSpace
open scoped ContDiff
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem trAt_cycle (x y : Mat K n) : trAt K n (x * y) = trAt K n (y * x) :=
  congrArg (reSum K) (Matrix.trace_mul_comm x y)

theorem trAt_entry (x y : Mat K n) :
    trAt K n (x * star y) =
      ∑ i, ∑ j, ∑ s, ((x i j).val s * conj ((y i j).val s)).re := by
  change reSum K (Matrix.trace (x * star y)) = _
  simp only [Matrix.trace,Matrix.diag_apply,mul_apply,Matrix.star_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change (∑ s, ((x i j).val s * (star (y i j)).val s).re) = _
  simp only [star_eval]

theorem trAt_symmetric (x y : Mat K n) :
    trAt K n (x * star y) = trAt K n (y * star x) := by
  rw [trAt_entry,trAt_entry]
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,mul_neg,sub_neg_eq_add]
  simp only [mul_comm]

theorem trAt_diag (x : Mat K n) :
    trAt K n (x * star x) =
      ∑ i, ∑ j, ∑ s, Complex.normSq ((x i j).val s) := by
  rw [trAt_entry]
  simp only [Complex.mul_conj,Complex.ofReal_re]
theorem trAt_nonneg (x : Mat K n) : 0 ≤ trAt K n (x * star x) := by
  rw [trAt_diag]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

theorem trAt_zero (x : Mat K n) (h : trAt K n (x * star x) = 0) : x = 0 := by
  rw [trAt_diag] at h
  have hn (i j : Ix.{u} n) : 0 ≤ ∑ s, Complex.normSq ((x i j).val s) :=
    Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  apply Matrix.ext
  intro i j
  apply Subtype.ext
  funext s
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ hn i j)).mp h i (Finset.mem_univ i)
  have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ hn i k)).mp hi j (Finset.mem_univ j)
  exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦
    Complex.normSq_nonneg _)).mp hj s (Finset.mem_univ s))

set_option maxHeartbeats 1600000 in
theorem trace_frame (K : Type u) [Field K] [NumberField K] (n : ℕ) :
    ∃ e : Fin (Module.finrank ℝ (Mat K n)) → Mat K n,
      Tensor.Pair (trAt K n) e (fun i ↦ star (e i)) :=
  by
    refine @Tensor.orthogonal (Mat K n) _ _ (inferInstanceAs (FiniteDimensional ℝ (Mat K n))) (trAt K n) (dagger K n) ?_ ?_ ?_ ?_ ?_
    · exact trAt_cycle
    · intro x
      exact star_star x
    · intro x y
      exact trAt_symmetric x y
    · intro x
      exact trAt_nonneg x
    · intro x h
      exact trAt_zero x h

end Spectrum
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}

namespace Spectrum

namespace Tensor
variable {R : Type*} [Ring R] [Algebra ℝ R]
variable {I : Type*} [Fintype I] {tr : R →ₗ[ℝ] ℝ} {a b : I → R}
theorem Pair.full (h : Pair tr a b) (x : R) :
    ∃ c : I ⊕ I → ℝ, ∑ i, c i • Sum.elim (fun j ↦ a j + b j) (fun j ↦ a j - b j) i = x := by
  let f : I → ℝ := fun j ↦ tr (x * b j) / 2
  refine ⟨Sum.elim f f,?_⟩
  rw [Fintype.sum_sum_type,←Finset.sum_add_distrib]
  apply Eq.trans _ (h.left x)
  apply Finset.sum_congr rfl
  intro i _
  simp only [Sum.elim_inl,Sum.elim_inr,←smul_add]
  rw [show a i + b i + (a i - b i) = a i + a i by abel,←two_smul ℝ _,smul_smul]
  unfold f
  rw [div_mul_cancel₀ _ (two_ne_zero (α:=ℝ))]

end Tensor

end Spectrum
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}

namespace Spectrum

open NormedSpace
open scoped ContDiff
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem skew_orbit {A : Mat K n} (h : star A = -A) (t : ℝ) :
    orbit A t ∈ unitary K n := by
  have hs : star ((orbit A t).val) = ((orbit A t)⁻¹).val := by
    change star (exp ℝ (t • A)) = exp ℝ (-(t • A))
    rw [NormedSpace.star_exp, star_smul,star_trivial,h]
    exact congrArg (exp ℝ) (smul_neg t A)
  apply (unitary_iff _).mpr
  intro s i j
  rw [←hs,Matrix.star_apply]
  rfl

theorem operator_square_total (X : ClassicalSpace K n)
    {I : Type*} [Fintype I] {a b : I → Mat K n} (h : Tensor.Pair (trAt K n) a b) :
    ∃ c : Coefficient.{u},
      (∑ i, diffOp X (a i + b i) * diffOp X (a i + b i)) =
        c • (1:Ops X) + ∑ i, diffOp X (a i - b i) * diffOp X (a i - b i) := by
  obtain ⟨c,hc⟩ := scalar_quad X h
  obtain ⟨d,hd⟩ := scalar_quad X h.flip
  refine ⟨(c+d)+(c+d),?_⟩
  have ht := Tensor.pair_square (R:=Mat K n) (E:=Ops X) (diffOp X) a b
  rw [hc,hd] at ht
  rw [ht,add_smul,add_smul]

end Spectrum
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4000
noncomputable section
namespace BUFM.PositiveBG.Published.CuspidalModel.Adelic
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.Induction SinglePlace.Induction.GlobalArtin
open SinglePlace.Induction.FiniteUnits SinglePlace.Induction.IdeleOrder
open Primes
open Matrix IsDedekindDomain NumberField
open scoped Classical NumberField ComplexConjugate
open Filter Topology
attribute [local instance 4000] instDecidableEqIx
universe u v w
variable {K : Type u} [Field K] [NumberField K] {n : ℕ}

namespace Spectrum

open NormedSpace
open scoped ContDiff
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

def lap (X : ClassicalSpace K n) {I : Type*} [Fintype I] (A : I → Mat K n) : Ops X :=
  ∑ i, diffOp X (A i) * diffOp X (A i)

structure Axes (X : ClassicalSpace K n) (I : Type) [Fintype I] where
  dirs : I → Mat K n
  skew : I → Mat K n
  constant : Coefficient.{u}
  compact : ∀ i t, orbit (skew i) t ∈ unitary K n
  span : ∀ A : Mat K n, ∃ c : I → ℝ, ∑ i, c i • dirs i = A
  formula : lap X dirs = constant • (1 : Ops X) + lap X skew

set_option maxHeartbeats 1800000 in
theorem axes (X : ClassicalSpace K n) : ∃ (I : Type) (_ : Fintype I), Nonempty (Axes X I) := by
  let I := Fin (Module.finrank ℝ (Mat K n))
  obtain ⟨a,h⟩ := trace_frame K n
  let b := fun i ↦ star (a i)
  let H := fun i ↦ a i - b i
  let S := fun i ↦ a i + b i
  obtain ⟨c,hc⟩ := operator_square_total X h
  refine ⟨I ⊕ I,inferInstance,⟨Sum.elim S H,Sum.elim H H,c,?_,?_,?_⟩⟩
  · have hu (i : I) (t : ℝ) : orbit (H i) t ∈ unitary K n := by
      apply skew_orbit
      simp only [H,b,star_sub,star_star,neg_sub]
    rintro (i|i) t <;> exact hu i t
  · exact h.full
  · unfold lap
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
    change lap X S + lap X H = c • (1:Ops X) + (lap X H + lap X H)
    rw [show lap X S = c • (1:Ops X) + lap X H from hc,add_assoc]

end Spectrum
end BUFM.PositiveBG.Published.CuspidalModel.Adelic
end


end
