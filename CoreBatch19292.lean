import KMArchExpand


-- KMConcurrency
section


/-! # The finite-place multiplicity input from inverse-transpose duality -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 510000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 65000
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
open Periodic Periodic.Ascent FormTests
open scoped Pointwise
namespace Terminal

namespace Shrink
section
variable {I R : Type u} [Fintype I] [DecidableEq I] [CommRing R]

lemma update_det (p : I) (x : I → R) :
    Matrix.det (Matrix.updateRow (1 : Matrix I I R) p x) = x p := by
  have e : ∑ k, x k • (1 : Matrix I I R) k = x := by
    funext i
    simp [Finset.sum_apply, Matrix.one_apply]
  simpa only [e, Matrix.det_one, smul_eq_mul, mul_one] using
    Matrix.det_updateRow_sum (1 : Matrix I I R) p x
end

lemma hyp_update (P : Panel.Place.{u}) (p : Ix.{u} n) (x : Ix.{u} n → P.F)
    (hx : ∀ i, x i ∈ P.O) (h : ∃ a : P.O, x p - 1 = P.π * a.val) :
    ∃ k : GL (Ix.{u} n) P.F, k ∈ P.hyp _ ∧ k.val = Matrix.updateRow 1 p x := by
  let y (i : Ix.{u} n) : P.O := ⟨x i,hx i⟩
  have hr : P.red (y p - 1) = 0 := (P.kernel _).mpr h
  rw [map_sub,map_one,sub_eq_zero] at hr
  have hu : IsUnit (Matrix.updateRow (1 : Matrix (Ix.{u} n) _ P.O) p y) := by
    rw [Matrix.isUnit_iff_isUnit_det,update_det]
    exact P.unit _ (by rw [hr]; exact one_ne_zero)
  refine ⟨P.embedGL hu.unit,⟨_,rfl⟩,?_⟩
  ext i j
  change ((Matrix.updateRow (1 : Matrix (Ix.{u} n) _ P.O) p y) i j).val = _
  by_cases hi : i = p
  · subst i;rw [Matrix.updateRow_self,Matrix.updateRow_self]
  simp [Matrix.updateRow_ne hi,Matrix.one_apply]; split <;> simp

lemma local_slot (v : Place K) :
    letI := (placeTopology v).top
    ∀ U ∈ 𝓝 (0 : (panel v).F), ∃ t : (panel v).Fˣ, t.val ∈ U := by
  letI := (placeTopology v).top
  letI := (placeTopology v).ring
  intro U hU
  by_contra! hh
  have h : ({0} : Set (panel v).F) ∈ 𝓝 (0 : (panel v).F) := by
    refine Filter.mem_of_superset hU fun a ha ↦ ?_
    exact not_not.mp (fun e ↦ hh (Units.mk0 a e) ha)
  haveI : DiscreteTopology (panel v).F := discreteTopology_iff_isOpen_singleton_zero.mpr
    (isOpen_iff_mem_nhds.mpr (by rintro _ rfl; exact h))
  let f (m : ℕ) := ((panel v).uniformizer^m).val
  have hf : Function.Injective f := by
    intro a b e
    have he : (panel v).uniformizer ^ (a:ℤ) = (panel v).uniformizer ^ (b:ℤ) := by
      simpa only [zpow_natCast] using (Units.ext e :
        (panel v).uniformizer ^ a = (panel v).uniformizer ^ b)
    exact Int.ofNat_injective (((panelVal v).toDiscrete.pow _).symm.trans
      ((congrArg (panelVal v).order he).trans ((panelVal v).toDiscrete.pow _)))
  refine Set.infinite_range_of_injective hf
    ((placeTopology v).cp.finite_of_discrete.subset (Set.range_subset_iff.mpr fun m ↦ ?_))
  unfold f
  rw [Units.val_pow_eq_pow_val]
  exact (panel v).O.pow_mem (panel v).integral _
end Shrink

end Terminal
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
set_option maxHeartbeats 510000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 65000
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
open Periodic Periodic.Ascent FormTests
open scoped Pointwise
namespace Terminal

namespace Shrink

abbrev rowOne (R : Type u) [CommRing R] (p : Ix.{u} n) :=
  (1 : Matrix (Ix.{u} n) (Ix.{u} n) R) p

def Close (v : Place K) (p : Ix.{u} n) (t : (panel v).Fˣ) (x : Ix.{u} n → (panel v).F) :=
  ∀ i, (x i - rowOne _ p i) / t.val ∈ (panel v).O

lemma small (v : Place K) (p : Ix.{u} n) (A B : FiniteLevel K n) :
    ∃ t : (panel v).Fˣ, ∀ x : Ix.{u} n → (panel v).F, Close v p t x →
      ∃ k : LocalGL n v, k ∈ (panel v).hyp (Ix.{u} n) ∧ k ∈ A.group v ∧ k ∈ B.group v ∧
        k.val = Matrix.updateRow 1 p x := by
  letI := (placeTopology v).top
  letI := (placeTopology v).ring
  letI := (placeTopology v).sep
  letI : CompactSpace (panel v).O := isCompact_iff_compactSpace.mp (placeTopology v).cp
  let H := (panel v).hyp (Ix.{u} n)
  let C := (H : Set (LocalGL n v)) \ (↑(A.group v) ∩ ↑(B.group v))
  have hC : IsCompact C := ((placeTopology v).compact_gl _).diff ((A.opened v).inter (B.opened v))
  have h1 : (1 : Matrix (Ix.{u} n) _ (panel v).F) ∉ Units.val '' C := by
    rintro ⟨k,hk,e⟩
    have h : k = 1 := Units.ext e
    rw [h] at hk
    exact hk.2 ⟨(A.group v).one_mem,(B.group v).one_mem⟩
  let E := (panel v).F × (Ix.{u} n → (panel v).O)
  let y (a : E) (i : Ix.{u} n) := rowOne (panel v).F p i + a.1 * (a.2 i).val
  let f (a : E) := Matrix.updateRow (1 : Matrix (Ix.{u} n) _ (panel v).F) p (y a)
  have hf : Continuous f := by
    apply continuous_matrix
    intro i j
    by_cases h : i = p
    · subst i
      simp only [f,Matrix.updateRow_self,y]
      exact continuous_const.add (continuous_fst.mul
        (continuous_subtype_val.comp ((continuous_apply j).comp continuous_snd)))
    simp only [f,Matrix.updateRow_ne h]; exact continuous_const
  let U : Set E := {a | a.1 * (panel v).π⁻¹ ∈ (panel v).O} ∩ f ⁻¹' (Units.val '' C)ᶜ
  have hU : IsOpen U := ((placeTopology v).op.preimage
    (continuous_fst.mul continuous_const)).inter
      ((hC.image Units.continuous_val).isClosed.isOpen_compl.preimage hf)
  have h0 : {(0 : (panel v).F)} ×ˢ Set.univ ⊆ U := by
    rintro ⟨_,b⟩ ⟨ha,_⟩
    simp only [Set.mem_singleton_iff] at ha
    subst ha
    refine ⟨by simp; exact (panel v).O.zero_mem,?_⟩
    change f (0,b) ∉ Units.val '' C
    have e : f (0,b) = 1 := by
      ext i j
      by_cases h : i = p
      · subst i;simp [f,y,rowOne]
      simp only [f,Matrix.updateRow_ne h]
    rwa [e]
  obtain ⟨U₀,V,hU₀,_,hZ,hV,h⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ hU h0
  obtain ⟨t,ht⟩ := local_slot v U₀ (hU₀.mem_nhds (hZ rfl))
  refine ⟨t,fun x hx ↦ ?_⟩
  let b (i) : (panel v).O := ⟨_,hx i⟩
  have hm : (t.val,b) ∈ U := h ⟨ht,hV (Set.mem_univ _)⟩
  have he : y (t.val,b) = x := by
    funext i
    change _ + t.val * ((x i - _) / t.val) = _
    rw [mul_div_cancel₀ _ t.ne_zero,add_sub_cancel]
  let a : (panel v).O := ⟨_,hm.1⟩
  have hat : (panel v).π * a.val = t.val := by
    change _ * (t.val * (panel v).π⁻¹) = _
    rw [mul_comm, mul_assoc, inv_mul_cancel₀ (panel v).nonzero,mul_one]
  have hi : ∀ i, x i ∈ (panel v).O := by
    rw [←he]
    intro i
    apply (panel v).O.add_mem (Panel.Place.hyp_entry H.one_mem p i)
    exact (panel v).O.mul_mem (hat ▸ (panel v).O.mul_mem (panel v).integral a.property) (b i).property
  have hp : x p - 1 = (panel v).π * (a * b p).val := by
    conv_lhs => rw [←he]
    simp [y,rowOne,←mul_assoc,hat]
  obtain ⟨k,hk,ek⟩ := hyp_update (panel v) p x hi ⟨_,hp⟩
  have hk' : k ∈ A.group v ∧ k ∈ B.group v := by
    by_contra hn
    exact hm.2 ⟨k,⟨hk,hn⟩,by rw [ek];unfold f;rw [he]⟩
  exact ⟨k,hk,hk'.1,hk'.2,ek⟩
end Shrink

end Terminal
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
set_option maxHeartbeats 510000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 65000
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
open Periodic Periodic.Ascent FormTests
open scoped Pointwise
namespace Terminal

namespace Shrink
section
variable {A V : Type u} [AddCommGroup A] [TopologicalSpace A] [CompactSpace A]
  [AddCommGroup V] [Module Coefficient.{u} V]

theorem project (L : A → V →ₗ[Coefficient.{u}] V) (h : ∀ s t x, L s (L t x) = L (s+t) x)
    (M : Submodule Coefficient.{u} V) (x : V) (hM : ∀ a, L a x ∈ M)
    (hl : IsLocallyConstant fun a ↦ L a x) :
    ∃ y ∈ M, ∀ f : V →ₗ[Coefficient.{u}] Coefficient.{u}, ∀ χ : A → Coefficient.{u},
      (∀ a z, f (L a z) = χ a * f z) →
      f y = if ∀ a, χ a = 1 then f x else 0 := by
  let U := hl.range_finite.toFinset
  have mem (z : V) : z ∈ U ↔ ∃ a, L a x = z := hl.range_finite.mem_toFinset
  let y := ∑ z ∈ U, z
  have hc : (U.card : Coefficient.{u}) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨_,(mem _).mpr ⟨0,rfl⟩⟩)
  refine ⟨(U.card : Coefficient.{u})⁻¹ • y, M.smul_mem _ (Submodule.sum_mem _ ?_),?_⟩
  · intro z hz
    obtain ⟨a,rfl⟩ := (mem z).mp hz
    exact hM a
  intro f χ hf
  split
  next ht =>
    have hh : ∀ z ∈ U, f z = f x := by
      intro z hz
      obtain ⟨a,rfl⟩ := (mem z).mp hz
      rw [hf,ht,one_mul]
    rw [map_smul,smul_eq_mul,show f y = ∑ z ∈ U, f z from map_sum _ _ _,
      Finset.sum_congr rfl hh,Finset.sum_const,nsmul_eq_mul,inv_mul_cancel_left₀ hc]
  next ht =>
    push_neg at ht
    obtain ⟨a,ha⟩ := ht
    have H (t : A) (z : V) (hz : z ∈ U) : L t z ∈ U := by
      obtain ⟨b,rfl⟩ := (mem z).mp hz
      exact (mem _).mpr ⟨t+b,(h _ _ _).symm⟩
    have he : L a y = y := by
      unfold y; rw [map_sum]
      refine Finset.sum_bij' (fun z _ ↦ L a z) (fun z _ ↦ L (-a) z)
        (H a) (H (-a)) ?_ ?_ (fun _ _ ↦ rfl)
      all_goals
        intro z hz
        obtain ⟨b,rfl⟩ := (mem z).mp hz
        simp only [h,neg_add_cancel_left,add_neg_cancel_left]
    have he' : χ a * f y = 1 * f y := by rw [←hf,he,one_mul]
    have hz : f y = 0 := by_contra fun h ↦ ha (mul_right_cancel₀ h he')
    rw [map_smul,hz,smul_zero]
end

def wave (v : Place K) (x : (panel v).F) : Coefficient.{u} := (psi (spike v x)).val

lemma wave_add (v : Place K) (x y : (panel v).F) :
    wave v (x+y) = wave v x * wave v y :=
  congrArg Units.val (map_mul (psiAt v) (Multiplicative.ofAdd x) (Multiplicative.ofAdd y))

lemma wave_zero (v : Place K) : wave v 0 = 1 := by
  rw [wave,spike_trivial (panel v).O.zero_mem,Units.val_one]

lemma wave_test {c : (panel v).Fˣ} (hc : PrimitiveAt v c) (x : (panel v).F) :
    (∀ b : (panel v).O, wave v (c.val * (x*b.val)) = 1) ↔ x ∈ (panel v).O := by
  refine ⟨fun h ↦ ?_, fun hx b ↦ ?_⟩
  · by_contra hn
    let z := Units.mk0 x (show x ≠ 0 by intro e;rw [e] at hn; exact hn (panel v).O.zero_mem)
    have hz : (panelVal v).order z < 0 :=
      lt_of_not_ge (fun hh ↦ hn (((panelVal v).integral_iff z).mpr hh))
    let a := ((panel v).uniformizer * z)⁻¹
    have ha : a.val ∈ (panel v).O := by
      rw [(panelVal v).integral_iff]
      have e := (panelVal v).mul ((panel v).uniformizer*z) a
      rw [show (panel v).uniformizer*z*a = 1 from mul_inv_cancel _,
        (panelVal v).toDiscrete.one,(panelVal v).mul,(panelVal v).uniformizer] at e
      omega
    obtain ⟨t,ht⟩ := hc.2
    have e : x * (t.val * a.val) = t.val*(panel v).π⁻¹ := by
      rw [mul_left_comm,show x = z.val from rfl,←Units.val_mul]
      have he : z*a = (panel v).uniformizer⁻¹ := by
        unfold a;rw [_root_.mul_inv_rev, mul_inv_cancel_left]
      rw [he,Units.val_inv_eq_inv_val];rfl
    have hh := h ⟨_,(panel v).O.mul_mem t.property ha⟩
    dsimp only at hh
    rw [e] at hh
    exact ht (Units.ext hh)
  rw [wave,hc.1 _ ((panel v).O.mul_mem hx b.property),Units.val_one]
end Shrink

end Terminal
end PrimeEval
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- KMSpot
section


/-! # The finite-place multiplicity input from inverse-transpose duality -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 510000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 65000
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
open Periodic Periodic.Ascent FormTests
open scoped Pointwise
namespace Terminal

namespace Shrink
open AdditiveBox Rankin.Stages BUFM.Fourier
variable {p j : Ix.{u} n}

lemma signal_C {R : Type u} [CommRing R] (hp : idx p + 1 = idx j) (x : Ix.{u} n → R) :
    simpleSum (C j x) = x p := by
  have he (a b : Ix.{u} n) :
      (if b.down.val = a.down.val + 1 then (C j x).val a b else 0) =
      if a = p then (if b = j then x p else 0) else 0 := by
    change (if idx b = idx a + 1 then _ else _) = _
    rw [Ascent.C,col_entry]
    by_cases e : idx b = idx a + 1
    · have ne : a ≠ b := fun eq ↦ by subst b; omega
      rw [if_pos e,Matrix.one_apply_ne ne,zero_add]
      by_cases h : b = j
      · subst b
        have h' : a = p := ULift.ext _ _ (Fin.ext (by change idx a = idx p; omega))
        subst a
        simp only [show idx p < idx j from by omega,if_true,eq_self_iff_true,and_self]
      simp [h]
    rw [if_neg e]
    split
    next h =>
      subst a
      exact (if_neg (show b ≠ j from fun e' ↦ e (by rw [e',hp]))).symm
    rfl
  rw [simpleSum]
  simp_rw [he]
  simp [Finset.sum_ite_irrel]

def ray (v : Place K) (t c : (panel v).Fˣ) (b : Ix.{u} n → (panel v).O) (i : Ix.{u} n) :=
  c.val * (b i).val / t.val

lemma ray_add (t c : (panel v).Fˣ) (b d : Ix.{u} n → (panel v).O) :
    ray v t c (b+d) = ray v t c b + ray v t c d := by
  funext i
  simp only [ray,Pi.add_apply,Subring.coe_add,mul_add,add_div]

lemma wave_sum {I : Type u} (s : Finset I) (b : I → (panel v).F)
    (h : ∀ i ∈ s, wave v (b i) = 1) : wave v (∑ i ∈ s, b i) = 1 := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,wave_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,wave_add,h _ (Finset.mem_insert_self _ _),
      ih (fun i hi ↦ h _ (Finset.mem_insert_of_mem hi)),one_mul]

lemma detect {c : (panel v).Fˣ} (hc : PrimitiveAt v c) (t : (panel v).Fˣ)
    (q : LocalGL n v) :
    (∀ b : Ix.{u} n → (panel v).O,
      wave v ((q.val *ᵥ ray v t c b) p - ray v t c b p) = 1) ↔ Close v p t (q.val p) := by
  have he (b : Ix.{u} n → (panel v).O) :
      (q.val *ᵥ ray v t c b) p - ray v t c b p =
      ∑ i, c.val * (((q.val p i - rowOne _ p i) / t.val) * (b i).val) := by
    have e : ∑ i, rowOne (panel v).F p i * ray v t c b i = ray v t c b p :=
      congrFun (Matrix.one_mulVec (ray v t c b)) p
    conv_lhs => rhs;rw [←e]
    rw [mulVec,dotProduct,←Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    unfold ray;ring
  simp_rw [he]
  constructor
  · intro h i
    apply (wave_test hc _).mp
    intro a
    have e := h (Pi.single i a)
    rw [Finset.sum_eq_single i] at e
    · simpa using e
    · intro j _ hj
      simp only [Pi.single_eq_of_ne hj,Subring.coe_zero,mul_zero]
    simp
  intro h b
  exact wave_sum _ _ fun i _ ↦ (wave_test hc _).mpr (h i) (b i)

lemma shift_C (hp : idx p + 1 = idx j) (g : Ambient K n)
    (h : Active (idx j) (entry v n g)) (a : Ix.{u} n → (panel v).F) (x : X.V) :
    atPoint X g ((functions X).localAt v (C j a) x) =
      wave v (((entry v n g).val *ᵥ a) p) * atPoint X g x := by
  let q := entry v n g
  let z := C j (q.val *ᵥ a)
  have he : g * placeIn v n (C j a) = placeIn v n z * g := by
    let r := (placeIn v n q)⁻¹*g
    have hr : entry v n r = 1 := by
      rw [show r = _ from rfl,map_mul,map_inv,entry_here];exact inv_mul_cancel _
    have h' : g = placeIn v n q * r := (mul_inv_cancel_left _ _).symm
    have e : q * C j a = z*q := C_exchange _ h _
    rw [h',mul_assoc,(comm _ hr _).eq,←mul_assoc,←map_mul,e,map_mul,mul_assoc]
  rw [atPoint_local,he]
  change complexLift.{u} (wh x (placeIn v n z * g)) = _
  rw [wh_left _ (place_upper (show UnitUpper z from upper_col _ _ _)),map_mul,place_phase]
  have e : simpleSum z = (q.val *ᵥ a) p := signal_C hp _
  rw [e];rfl
end Shrink

end Terminal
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
set_option maxHeartbeats 510000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 65000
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
open Periodic Periodic.Ascent FormTests
open scoped Pointwise
namespace Terminal

namespace Shrink
open AdditiveBox Rankin.Stages BUFM.Fourier
variable {p j : Ix.{u} n} {S : Set (Place K)}
abbrev Param (v : Place K) (n : ℕ) := Ix.{u} n → (panel v).O

def psiAction (X : ClassicalSpace K n) (p j : Ix.{u} n) (t c : (panel v).Fˣ)
    (b : Param v n) : X.V →ₗ[Coefficient.{u}] X.V :=
  wave v (-ray v t c b p) • (functions X).localAt v (C j (ray v t c b))

lemma psiAction_apply (t c : (panel v).Fˣ) (b : Param v n) (x : X.V) :
    psiAction X p j t c b x = wave v (-ray v t c b p) •
      ((functions X).localAt v (C j (ray v t c b)) x) := rfl

lemma psiAction_add (t c : (panel v).Fˣ) (b d : Param v n) (x : X.V) :
    psiAction X p j t c b (psiAction X p j t c d x) = psiAction X p j t c (b+d) x := by
  simp only [psiAction_apply,map_smul,smul_smul,ray_add,C_add,
    map_mul,Module.End.mul_apply,Pi.add_apply,neg_add,wave_add]
  rw [mul_comm (wave _ _)]

lemma psiAction_lc (t c : (panel v).Fˣ) (x : X.V) (p j : Ix.{u} n) :
    letI := (placeTopology v).top
    IsLocallyConstant fun b ↦ psiAction X p j t c b x := by
  letI := (placeTopology v).top
  letI := (placeTopology v).ring
  have hc : Continuous (fun b : Param v n ↦ ray v t c b) := by
    apply continuous_pi
    intro i
    simp only [ray,div_eq_mul_inv]
    exact (continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))).mul
      continuous_const
  have hz : ray v t c (0 : Param v n) = 0 := by
    funext i
    simp [ray]
  obtain ⟨A,hA⟩ := X.smooth x
  have he : ∀ᶠ d : Param v n in 𝓝 0, psiAction X p j t c d x = x := by
    have h1 : ∀ᶠ d : Param v n in 𝓝 0, C j (ray v t c d) ∈ A.group v := by
      apply (((col_cont j (idx j)).comp hc).tendsto 0).eventually
      apply (A.opened v).mem_nhds
      change C j (ray v t c (0 : Param v n)) ∈ A.group v
      rw [hz,C_zero];exact (A.group v).one_mem
    have h2 : ∀ᶠ d : Param v n in 𝓝 0, wave v (-ray v t c d p) = 1 := by
      have h := ((continuous_apply p).comp hc).neg.tendsto (0 : Param v n)
      simp only [Function.comp_apply,hz,Pi.zero_apply,neg_zero] at h
      filter_upwards [h.eventually (psiAt_open v)] with d hd
      exact congrArg Units.val hd
    filter_upwards [h1,h2] with d hd hd'
    rw [psiAction_apply,hd',one_smul]
    exact hA _ (A.one_mem_product v _ hd)
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun b ↦ ?_
  have h : Tendsto (fun d ↦ d - b) (𝓝 b) (𝓝 (0 : Param v n)) := by
    simpa using (continuous_id.sub continuous_const).tendsto b (f:=fun d : Param v n ↦ d - b)
  filter_upwards [h.eventually he] with d hd
  exact (show psiAction X p j t c d x = psiAction X p j t c b (psiAction X p j t c (d-b) x)
    by rw [psiAction_add,add_sub_cancel]).trans (by rw [hd])

theorem spot (hv : v ∈ S) (hp : idx p+1 = idx j) (t : (panel v).Fˣ)
    (x : X.V) (h : x ∈ fixedAt X Sᶜ) :
    ∃ y ∈ fixedAt X Sᶜ, ∀ g : Ambient K n, Active (idx j) (entry v n g) →
      wh y g = if Close v p t ((entry v n g).val p) then wh x g else 0 := by
  obtain ⟨c,hc⟩ := primitive_exists v
  letI := (placeTopology v).top
  letI := (placeTopology v).ring
  letI : CompactSpace (panel v).O := isCompact_iff_compactSpace.mp (placeTopology v).cp
  obtain ⟨y,hy,hL⟩ := project (psiAction X p j t c) (psiAction_add _ _) (fixedAt X Sᶜ) x
    (fun b ↦ (fixedAt X Sᶜ).smul_mem _ (fixed_stable (X:=X) (v:=v) (T:=Sᶜ) (fun h ↦ h hv) (C j (ray v t c b)) _ h))
    (psiAction_lc _ _ _ _ _)
  refine ⟨y,hy,fun g hg ↦ ?_⟩
  let q := entry v n g
  let χ (b : Param v n) := wave v ((q.val *ᵥ ray v t c b) p - ray v t c b p)
  have he (b : Param v n) (z : X.V) :
      atPoint X g (psiAction X p j t c b z) = χ b * atPoint X g z := by
    unfold χ
    rw [psiAction_apply,map_smul,smul_eq_mul,shift_C hp g hg,
      sub_eq_add_neg,wave_add,←mul_assoc,mul_comm (wave _ _)]
  have h' := hL (atPoint X g) χ he
  have e : (∀ a, χ a = 1) ↔ Close v p t (q.val p) := detect hc _ _
  apply complexLift.{u}.injective
  rw [if_congr e rfl rfl] at h'
  split at h' <;> rename_i hb
  · rw [if_pos hb];exact h'
  rw [if_neg hb,map_zero];exact h'
end Shrink

end Terminal
end PrimeEval
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- KMPost
section


/-! # The finite-place multiplicity input from inverse-transpose duality -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 510000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 65000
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
open Periodic Periodic.Ascent FormTests
open scoped Pointwise
namespace Terminal

namespace Shrink
open AdditiveBox Rankin.Stages BUFM.Fourier
variable {p j : Ix.{u} n} {S : Set (Place K)}

lemma basic_level (z : FiniteGL K n) (hz : z ∈ FiniteLevel.Basics K n) :
    Periodic.level (Periodic.finitePart K n z) = 0 := by
  have hc : Continuous (Periodic.finitePart K n) :=
    (Periodic.split K n).symm.continuous.comp (continuous_const.prodMk continuous_id)
  exact level_compact ((FiniteLevel.Basics K n).map (Periodic.finitePart K n))
    ((product_topology (FiniteLevel.standard K n) le_rfl).2.image hc)
      _ (Subgroup.mem_map.mpr ⟨z,hz,rfl⟩)

lemma hyp_level (k : LocalGL n v) (hk : k ∈ (panel v).hyp _) :
    Periodic.level (placeIn v n k) = 0 :=
  basic_level _ ((FiniteLevel.standard K n).one_mem_product v _ hk)

lemma good_acts {x : X.V} (h : x ∈ fixedAt X Sᶜ) (z : FiniteGL K n)
    (hz : z ∈ FiniteLevel.Basics K n) (he : ∀ v ∈ S, projection v n z = 1) :
    (functions X).action z x = x := by
  obtain ⟨L,hL⟩ := X.smooth x
  suffices hh : ∀ s : Finset (Place K), ∀ a : FiniteGL K n, a ∈ FiniteLevel.Basics K n →
      (∀ v ∈ S, projection v n a = 1) → (∀ v ∉ s, projection v n a ∈ L.group v) →
      (functions X).action a x = x by
    let F := eventually_cofinite.mp L.outside
    apply hh F.toFinset z hz he
    intro w hw
    have ew : L.group w = (panel w).hyp _ := not_not.mp fun e ↦ hw (F.mem_toFinset.mpr e)
    rw [ew];exact Subgroup.mem_iInf.mp hz w
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro a _ _ ha
    exact hL _ (Subgroup.mem_iInf.mpr fun v ↦ ha v (by simp))
  | @insert v s hv ih =>
    intro a ha he hA
    let k := projection v n a
    let b := onePlace v n k
    have hk : k ∈ (panel v).hyp _ := Subgroup.mem_iInf.mp ha v
    have hb : b ∈ FiniteLevel.Basics K n := (FiniteLevel.standard K n).one_mem_product v k hk
    have h1 : projection v n (b⁻¹*a) = 1 := by
      rw [map_mul,map_inv,show projection v n b = k from projection_slot _ _]
      exact inv_mul_cancel k
    have hn (w) (hw : w ≠ v) : projection w n (b⁻¹*a) = projection w n a := by
      have ht : projection w n b = 1 := Units.ext (atOnePlace_ne hw k.val)
      rw [map_mul,map_inv,ht,inv_one,one_mul]
    have H : (functions X).action (b⁻¹*a) x = x := by
      refine ih _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hb) ha) ?_ ?_
      · intro w hw
        rcases eq_or_ne w v with rfl|e
        · exact h1
        rw [hn w e];exact he w hw
      intro w hw
      rcases eq_or_ne w v with rfl|e
      · rw [h1];exact (L.group _).one_mem
      rw [hn w e];exact hA w (by simp [hw,e])
    rw [←mul_inv_cancel_left b a,map_mul,Module.End.mul_apply,H]
    by_cases e : v ∈ S
    · have eb : b = 1 := by unfold b k;rw [he _ e,map_one]
      rw [eb,map_one,Module.End.one_apply]
    exact h v e ⟨k,hk⟩

section
variable {R : Type u} [CommRing R] {g k : AL R n}

lemma correct (hg : Active (idx p+1) g)
    (hk : k.val = Matrix.updateRow 1 p (g.val p)) :
    ∃ u : AL R n, UnitUpper u ∧ Active (idx p) (u*(g*k⁻¹)) := by
  have hka : k ∈ Ascent.Linear R n (idx p+1) := by
    intro i j h
    change idx p + 1 ≤ idx i ∨ idx p + 1 ≤ idx j at h
    rw [hk]
    by_cases hi : i = p
    · subst i
      rw [Matrix.updateRow_self]
      exact hg _ _ h
    rw [Matrix.updateRow_ne hi]
  let r := g*k⁻¹
  have hr : r ∈ Ascent.Linear R n (idx p+1) :=
    Subgroup.mul_mem _ (linear_iff.mpr hg) (Subgroup.inv_mem _ hka)
  have hp (i : Ix.{u} n) : r.val p i = rowOne R p i := by
    have e : g.val p = k.val p := by rw [hk, Matrix.updateRow_self]
    unfold r rowOne
    rw [Units.val_mul,Matrix.mul_apply,e,←Matrix.mul_apply]
    change (k*k⁻¹).val p i = _
    rw [mul_inv_cancel,Units.val_one]
  have he (a : Ix.{u} n) (ha : idx p ≤ idx a) (b : Ix.{u} n) :
      r.val a b = rowOne R a b := by
    rcases ha.eq_or_lt with h|h
    · have e : p = a := ULift.ext _ _ (Fin.ext h)
      subst a;exact hp b
    exact hr _ _ (.inl h)
  let z := fun i ↦ -(r.val i p)
  refine ⟨C p z,upper_col _ _ _,fun a b hab ↦ ?_⟩
  change (C p z*r).val a b = _
  rw [Ascent.C,col_left,hp]
  by_cases ha : idx p ≤ idx a
  · rw [if_neg (fun h ↦ not_lt_of_ge ha h.1),he a ha,add_zero]
  have hb := hab.resolve_left ha
  rcases hb.eq_or_lt with h|h
  · have e : p = b := ULift.ext _ _ (Fin.ext h)
    subst b
    rw [if_pos ⟨lt_of_not_ge ha,lt_of_not_ge ha⟩,rowOne, Matrix.one_apply_eq,mul_one,
      Matrix.one_apply_ne (show a ≠ p from fun e ↦ ha (le_of_eq (congrArg idx e.symm)))]
    exact add_neg_cancel _
  rw [if_pos ⟨lt_of_not_ge ha,lt_of_not_ge ha⟩,rowOne,
    Matrix.one_apply_ne (show p ≠ b from fun e ↦ h.ne (congrArg idx e)),mul_zero,add_zero]
  exact hr _ _ (.inr h)
end
end Shrink

end Terminal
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
set_option maxHeartbeats 510000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 65000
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
open Periodic Periodic.Ascent FormTests
open scoped Pointwise
namespace Terminal

namespace Shrink
open AdditiveBox Rankin.Stages BUFM.Fourier
variable {p j : Ix.{u} n} {S : Set (Place K)} {Y : ClassicalSpace K n}

def clean (v : Place K) (g : Ambient K n) := g*(placeIn v n (entry v n g))⁻¹

lemma clean_one (v : Place K) (g : Ambient K n) : entry v n (clean v g) = 1 := by
  rw [clean,map_mul,map_inv,entry_here,mul_inv_cancel]

lemma clean_other {w : Place K} (h : w ≠ v) (g : Ambient K n) :
    entry w n (clean v g) = entry w n g := by
  rw [clean,map_mul,map_inv,entry_away h,inv_one,mul_one]

lemma clean_shift (v : Place K) (g : Ambient K n) (u k : LocalGL n v) :
    clean v (placeIn v n u * (g * placeIn v n k)) = clean v g := by
  let z := clean v g
  let q := entry v n g
  have e : g = z * placeIn v n q := (inv_mul_cancel_right _ _).symm
  have h : placeIn v n u * (g * placeIn v n k) = z * placeIn v n (u*(q*k)) := by
    rw [e,mul_assoc z,←mul_assoc,(comm _ (clean_one _ _) _).eq.symm,mul_assoc,
      map_mul,map_mul]
  rw [h,clean,map_mul (entry v n),show entry v n z = 1 from clean_one _ _,entry_here,one_mul,mul_inv_cancel_right]

lemma clean_arch (v : Place K) (g : Ambient K n) :
    (Periodic.split K n (clean v g)).1 = (Periodic.split K n g).1 := by
  rw [clean,map_mul,map_inv,placeIn,MonoidHom.comp_apply,split_finite,
    Prod.fst_mul, Prod.fst_inv,inv_one,mul_one]

def Pair (x : X.V) (y : Y.V) (g b d : Ambient K n) :=
  wh x (g*b) * conj (wh y (g*d))

def Compare (x : X.V) (y z : Y.V) (g h : Ambient K n) :=
  (∀ b d, Pure b → Pure d → Pair x y g b d = 0) ∨
    (Periodic.level g = Periodic.level h ∧ ∀ b d, Pure b → Pure d →
      Pair x y g b d = Pair x z h b d)

variable {x : X.V} {y z w : Y.V} {g h r : Ambient K n}

lemma Compare.refl (x : X.V) (y : Y.V) (g : Ambient K n) : Compare x y y g g :=
  Or.inr ⟨rfl,fun _ _ _ _ ↦ rfl⟩

lemma Compare.trans (he : Compare x y z g h) (hf : Compare x z w h r) :
    Compare x y w g r := by
  rcases he with H|⟨hg,He⟩
  · exact Or.inl H
  rcases hf with H|⟨hh,Hf⟩
  · exact Or.inl fun b d hb hd ↦ (He b d hb hd).trans (H b d hb hd)
  exact Or.inr ⟨hg.trans hh,fun b d hb hd ↦ (He b d hb hd).trans (Hf b d hb hd)⟩

lemma compare_upper (x : X.V) (y : Y.V) (g : Ambient K n) {u : Ambient K n}
    (hu : UnitUpper u) : Compare x y y g (u*g) := by
  right
  refine ⟨by rw [level_add,level_upper hu,zero_add],?_⟩
  intro b d _ _
  have hn : (datum K).phase u * conj ((datum K).phase u) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,
      show ‖(datum K).phase u‖ = 1 from (datum K).unit _];simp
  rw [Pair,Pair,mul_assoc u,mul_assoc u,wh_left _ hu,wh_left _ hu,map_mul,
    mul_mul_mul_comm,hn,one_mul]

lemma local_stable (x : X.V) (v : Place K) (g : Ambient K n)
    {k : LocalGL n v} (hk : (functions X).localAt v k x = x) {b : Ambient K n} (hb : Pure b) :
    wh x (g*b) = wh x (g*placeIn v n k*b) := by
  rw [mul_assoc g,←(comm _ (hb.entry_eq _) _).eq,←mul_assoc]
  apply complexLift.{u}.injective
  change atPoint X (g*b) x = _
  exact (congrArg (atPoint X (g*b)) hk.symm).trans (atPoint_local x k _)

lemma compare_local (x : X.V) (y : Y.V) (v : Place K) (g : Ambient K n)
    {k : LocalGL n v} (hk : k ∈ (panel v).hyp _)
    (hx : (functions X).localAt v k x = x) (hy : (functions Y).localAt v k y = y) :
    Compare x y y g (g*placeIn v n k) :=
  Or.inr ⟨by rw [level_add,hyp_level k hk,add_zero],
    fun _ _ hb hd ↦ congrArg₂ (·*·) (local_stable x v g hx hb)
      (congrArg _ (local_stable y v g hy hd))⟩

end Shrink

end Terminal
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
set_option maxHeartbeats 510000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 65000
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
open Periodic Periodic.Ascent FormTests
open scoped Pointwise
namespace Terminal

namespace Shrink
open AdditiveBox Rankin.Stages BUFM.Fourier
variable {p j : Ix.{u} n} {S : Set (Place K)} {Y : ClassicalSpace K n}

lemma prepare (v : Place K) (p : Ix.{u} n) (x : X.V) (y z : Y.V)
    (H : ∀ g, Active (idx p) (entry v n g) → Compare x z y g (clean v g)) :
    ∃ t : (panel v).Fˣ, ∀ g, Active (idx p+1) (entry v n g) →
      Close v p t ((entry v n g).val p) → Compare x z y g (clean v g) := by
  obtain ⟨A,hA⟩ := X.smooth x
  obtain ⟨B,hB⟩ := Y.smooth z
  obtain ⟨t,ht⟩ := small v p A B
  refine ⟨t,fun g ha hc ↦ ?_⟩
  obtain ⟨k,hk,hkA,hkB,ek⟩ := ht _ hc
  obtain ⟨u,hu,he⟩ := correct ha ek
  let g' := placeIn v n u * (g*placeIn v n k⁻¹)
  have h' : Active (idx p) (entry v n g') := by
    unfold g';rw [map_mul,map_mul,entry_here,entry_here];exact he
  have h1 := H g' h'
  have eq : clean v g' = clean v g := clean_shift _ _ _ _
  rw [eq] at h1
  refine Compare.trans (compare_local x z v g ((panel v).hyp _ |>.inv_mem hk) ?_ ?_)
    ((compare_upper _ _ _ (place_upper hu)).trans h1)
  · exact hA _ (A.one_mem_product v _ ((A.group _).inv_mem hkA))
  exact hB _ (B.one_mem_product v _ ((B.group _).inv_mem hkB))

lemma Close.one (v : Place K) (p : Ix.{u} n) (t : (panel v).Fˣ) :
    Close v p t (rowOne _ p) := by
  intro i;rw [sub_self,zero_div];exact (panel v).O.zero_mem

lemma inner (hv : v ∈ S) (x : X.V) (y : Y.V) (h : y ∈ fixedAt Y Sᶜ)
    (j : Ix.{u} n) :
    ∃ z ∈ fixedAt Y Sᶜ,
      (∀ g, entry v n g = 1 → wh z g = wh y g) ∧
      ∀ g, Active (idx j) (entry v n g) → Compare x z y g (clean v g) := by
  generalize he : idx j = m
  induction m generalizing j with
  | zero =>
    refine ⟨y,h,fun _ _ ↦ rfl,fun g hg ↦ ?_⟩
    have e : entry v n g = 1 := Units.ext (Matrix.ext fun i k ↦ hg i k (.inl (Nat.zero_le _)))
    rw [clean,e,map_one,inv_one,mul_one];exact Compare.refl _ _ _
  | succ m ih =>
    let p : Ix.{u} n := ⟨⟨m,by have hj : idx j < n := j.down.isLt;omega⟩⟩
    have hp : idx p = m := rfl
    obtain ⟨z,hz,heq,H⟩ := ih p hp
    obtain ⟨t,ht⟩ := prepare v p x y z H
    obtain ⟨w,hw,hw'⟩ := spot hv (p:=p) (j:=j) he.symm t z hz
    refine ⟨w,hw,?_,?_⟩
    · intro g hg
      have ha : Active (idx j) (entry v n g) := by rw [hg];exact fun _ _ _ ↦ rfl
      rw [hw' _ ha,heq _ hg,hg]
      exact if_pos (Close.one _ _ _)
    intro g hg
    have e (d : Ambient K n) (hd : Pure d) : wh w (g*d) =
        if Close v p t ((entry v n g).val p) then wh z (g*d) else 0 := by
      have he' : entry v n (g*d) = entry v n g := by rw [map_mul,hd.entry_eq,mul_one]
      rw [hw' _ (by rw [he',he];exact hg)]
      simp only [he']
    by_cases hc : Close v p t ((entry v n g).val p)
    · refine Compare.trans (h:=g) (Or.inr ⟨rfl,?_⟩) (ht g hg hc)
      intro b d _ hd
      rw [Pair,Pair,e d hd,if_pos hc]
    left
    intro b d _ hd
    rw [Pair,e d hd,if_neg hc,map_zero,mul_zero]

lemma single (hv : v ∈ S) (x : X.V) (y : Y.V) (h : y ∈ fixedAt Y Sᶜ)
    (p : Ix.{u} n) (hp : idx p + 1 = n) :
    ∃ z ∈ fixedAt Y Sᶜ, ∃ t : (panel v).Fˣ,
      (∀ g, entry v n g = 1 → wh z g = wh y g) ∧
      ∀ g, Close v p t ((entry v n g).val p) → Compare x z y g (clean v g) := by
  obtain ⟨z,hz,he,H⟩ := inner hv x y h p
  obtain ⟨t,ht⟩ := prepare v p x y z H
  refine ⟨z,hz,t,he,fun g ↦ ht g ?_⟩
  rw [hp]
  intro i j h
  have hi : idx i < n := i.down.isLt
  have hj : idx j < n := j.down.isLt
  omega

end Shrink

end Terminal
end PrimeEval
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end


-- KMEliminate
section


/-! # The finite-place multiplicity input from inverse-transpose duality -/

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 510000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 65000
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
open Periodic Periodic.Ascent FormTests
open scoped Pointwise
namespace Terminal

namespace Shrink
open AdditiveBox Rankin.Stages BUFM.Fourier
variable {p j : Ix.{u} n} {S : Set (Place K)} {Y : ClassicalSpace K n}

abbrev Width (K : Type u) [Field K] [NumberField K] := ∀ v : Place K, (panel v).Fˣ

lemma many (x : X.V) (y : Y.V) (h : y ∈ fixedAt Y Sᶜ)
    (hp : idx p + 1 = n) (s : Finset (Place K)) (hs : ∀ v ∈ s, v ∈ S) :
    ∃ z ∈ fixedAt Y Sᶜ, ∃ t : Width K,
      (∀ g, (∀ v ∈ S, entry v n g = 1) → wh z g = wh y g) ∧
      ∀ g, (∀ v ∈ s, Close v p (t v) ((entry v n g).val p)) →
        ∃ r, (Periodic.split K n r).1 = (Periodic.split K n g).1 ∧
          (∀ v, entry v n r = if v ∈ s then 1 else entry v n g) ∧ Compare x z y g r := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨y,h,1,fun _ _ ↦ rfl,fun g _ ↦ ⟨g,rfl,fun _ ↦ by simp,Compare.refl _ _ _⟩⟩
  | @insert v s hv ih =>
    obtain ⟨z,hz,t,he,H⟩ := ih (fun w hw ↦ hs _ (Finset.mem_insert_of_mem hw))
    obtain ⟨a,ha,u,he',F⟩ := single (hs v (Finset.mem_insert_self _ _)) x z hz p hp
    refine ⟨a,ha,Function.update t v u,fun g hg ↦ (he' g (hg v (hs _ (Finset.mem_insert_self _ _)))).trans
      (he g hg),fun g hg ↦ ?_⟩
    have h0 : Close v p u ((entry v n g).val p) := by
      simpa using hg v (Finset.mem_insert_self _ _)
    have h1 : ∀ w ∈ s, Close w p (t w) ((entry w n (clean v g)).val p) := by
      intro w hw
      have ew : w ≠ v := fun e ↦ hv (e ▸ hw)
      rw [clean_other ew]
      simpa only [Function.update_of_ne ew] using hg w (Finset.mem_insert_of_mem hw)
    obtain ⟨r,hr,her,hc⟩ := H _ h1
    refine ⟨r,hr.trans (clean_arch _ _),fun w ↦ ?_,(F _ h0).trans hc⟩
    rw [her]
    rcases eq_or_ne w v with rfl|e
    · simp [hv,clean_one]
    simp [e,clean_other e]

def inf (g : Ambient K n) := archPart K n (Periodic.split K n g).1

lemma split_inf (g : Ambient K n) :
    Periodic.split K n (inf g) = ((Periodic.split K n g).1,1) :=
  (Periodic.split K n).apply_symm_apply _

lemma pure_inf (g : Ambient K n) : Pure (inf g) := by rw [Pure,split_inf]

lemma wh_good {x : X.V} (hx : x ∈ fixedAt X Sᶜ) (z : FiniteGL K n)
    (hz : z ∈ FiniteLevel.Basics K n) (he : ∀ v ∈ S, projection v n z = 1)
    (g : Ambient K n) {b : Ambient K n} (hb : Pure b) :
    wh x (g*Periodic.finitePart K n z*b) = wh x (g*b) := by
  have h : Commute (Periodic.finitePart K n z) b := by
    apply (Periodic.split K n).injective
    rw [map_mul,map_mul,split_finite]
    apply Prod.ext
    · simp
    simp [show (Periodic.split K n b).2 = 1 from hb]
  rw [mul_assoc,h.eq,←mul_assoc,←wh_action,good_acts hx z hz he]

lemma compare_good {x : X.V} {y : Y.V} (hx : x ∈ fixedAt X Sᶜ) (hy : y ∈ fixedAt Y Sᶜ)
    {a g r : Ambient K n} (ha : ∀ v ∈ S, entry v n a = 1) (hg : Standard S g)
    (hr : (Periodic.split K n r).1 = (Periodic.split K n (a*g)).1)
    (her : ∀ v, entry v n r = if v ∈ S then 1 else entry v n (a*g)) :
    Compare x y y r (a*inf g) := by
  let f := (a*inf g)⁻¹*r
  let z := (Periodic.split K n f).2
  have hz : f = Periodic.finitePart K n z := by
    apply (Periodic.split K n).injective
    rw [split_finite]
    apply Prod.ext
    · unfold f;rw [map_mul,map_inv,map_mul,Prod.fst_mul,Prod.fst_inv,Prod.fst_mul,split_inf,hr,
        map_mul,Prod.fst_mul];exact inv_mul_cancel _
    rfl
  have he (v : Place K) : projection v n z = if v ∈ S then 1 else entry v n g := by
    change entry v n f = _
    unfold f
    rw [map_mul,map_inv,map_mul,(pure_inf _).entry_eq,mul_one,her]
    by_cases h : v ∈ S
    · rw [if_pos h,if_pos h,ha _ h,inv_one,mul_one]
    rw [if_neg h,if_neg h,map_mul,inv_mul_cancel_left]
  have hb : z ∈ FiniteLevel.Basics K n := by
    refine Subgroup.mem_iInf.mpr fun v ↦ ?_
    change projection v n z ∈ (panel v).hyp _
    rw [he]
    split
    · exact Subgroup.one_mem _
    next h => exact hg ⟨v,h⟩
  have h1 : ∀ v ∈ S, projection v n z = 1 := fun v h ↦ (he v).trans (if_pos h)
  have e : r = a*inf g*Periodic.finitePart K n z := by rw [←hz];exact (mul_inv_cancel_left _ _).symm
  rw [e]
  exact Or.inr ⟨by rw [level_add,basic_level _ hb,add_zero],fun b d hB hD ↦
    congrArg₂ (·*·) (wh_good hx z hb h1 _ hB) (congrArg _ (wh_good hy z hb h1 _ hD))⟩

end Shrink

end Terminal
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
set_option maxHeartbeats 510000
set_option maxRecDepth 6000
open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime
set_option synthInstance.maxHeartbeats 65000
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
open Periodic Periodic.Ascent FormTests
open scoped Pointwise
namespace Terminal

namespace Shrink
open AdditiveBox Rankin.Stages BUFM.Fourier
variable {p : Ix.{u} n} {S : Set (Place K)} {Y : ClassicalSpace K n} {a : Ambient K n}

lemma fixed_anchor (A : Anchor X S a) : A.x ∈ fixedAt X Sᶜ := fun v hv ↦ A.fixed ⟨v,hv⟩

lemma normalize (A : Anchor X S a) : ∃ B : Anchor X S a, wh B.x (a*B.b) = 1 := by
  let c := complexLift.{u} (wh A.x (a*A.b))⁻¹
  have h : wh (c • A.x) (a*A.b) = 1 := by
    rw [wh_smul];exact inv_mul_cancel₀ A.nonzero
  have hf : c • A.x ∈ fixedAt X Sᶜ := (fixedAt X Sᶜ).smul_mem _ (fixed_anchor A)
  refine ⟨⟨c • A.x,A.b,A.pure,A.balanced,fun v ↦ hf v.val v.property,h.trans_ne one_ne_zero⟩,h⟩

def Adapted (p : Ix.{u} n) (t : Width K) (A : Anchor X S a) (B D : Anchor Y S a) :=
  ∀ g : Ambient K n, Standard S g → (∀ v ∈ S, Close v p (t v) ((entry v n g).val p)) →
    Compare A.x D.x B.x (a*g) (a*inf g)

theorem adapt (hS : S.Finite) (ha : Aligned S p a) (A : Anchor X S a) (B : Anchor Y S a) :
    ∃ t : Width K, ∃ D : Anchor Y S a, D.b = B.b ∧ wh D.x (a*D.b) = wh B.x (a*B.b) ∧
      Adapted p t A B D := by
  obtain ⟨z,hz,t,he,H⟩ := many A.x B.x (fixed_anchor B) ha.last hS.toFinset
    (fun _ h ↦ hS.mem_toFinset.mp h)
  have e : wh z (a*B.b) = wh B.x (a*B.b) := he _ (fun v hv ↦ by
    rw [map_mul,ha.bad v hv,B.pure.entry_eq,one_mul])
  refine ⟨t,⟨z,B.b,B.pure,B.balanced,fun v ↦ hz v.val v.property,e.trans_ne B.nonzero⟩,
    rfl,e,fun g hg ht ↦ ?_⟩
  have hg' : ∀ v ∈ hS.toFinset, Close v p (t v) ((entry v n (a*g)).val p) := by
    intro v hv
    have h := hS.mem_toFinset.mp hv
    rw [map_mul,ha.bad v h,one_mul];exact ht _ h
  obtain ⟨r,hr,her,hc⟩ := H _ hg'
  exact hc.trans (compare_good (fixed_anchor A) (fixed_anchor B) ha.bad hg hr
    (by simpa only [hS.mem_toFinset] using her))
end Shrink

end Terminal
end PrimeEval
end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end


end
