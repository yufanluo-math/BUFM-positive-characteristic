import CoreBatch16153
import CoreBatch10464
import CoreBatch10040


-- RedIRReduction
section



set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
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

open Rankin


open Rankin.Laplace
namespace Incomplete

def rate (X : IntegralSpace K n) : ℝ :=
  growth X / (Module.finrank ℚ K * Real.log 2)

lemma rate_strict {r t : ℕ} {X : IntegralSpace K r} {Y : IntegralSpace K t}
    (h : growth X < growth Y) : rate X < rate Y := by
  have hK : 0 < Module.finrank ℚ K := Module.finrank_pos
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact div_lt_div_of_pos_right h (by positivity)

lemma rate_eq {r t : ℕ} {X : IntegralSpace K r} {Y : IntegralSpace K t}
    (h : growth X = growth Y) : rate X = rate Y := by rw [rate,rate,h]

lemma isomorphic_reverse {s t : Σ n, IntegralSpace K n} (h : Isomorphic s t) : Isomorphic t s := by
  obtain ⟨n,X,Y,rfl,rfl,e,he⟩ := h
  refine ⟨n,Y,X,rfl,rfl,e.symm,?_,?_,?_⟩
  · intro g x
    apply e.injective
    rw [e.apply_symm_apply,he.finite,e.apply_symm_apply]
  · intro k x
    apply e.injective
    rw [e.apply_symm_apply,he.compact,e.apply_symm_apply]
  intro r x
  apply e.injective
  rw [e.apply_symm_apply,he.derived,e.apply_symm_apply]

lemma rankin_eq {r t : ℕ} {S : Set (Place K)}
    (a : ↥(Sᶜ : Set (Place K)) → Ix.{u} r → ℂ)
    (d : ↥(Sᶜ : Set (Place K)) → Ix.{u} t → ℂ) :
    rankinFactor a d = Rankin.Euler.family a d (Rankin.Euler.lengths S) := by
  funext s v
  have h : 0 < (Primes.norm v.val : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (PrimeSums.two_le v.val))
  have he : inversePower s v.val = Rankin.Euler.point (Rankin.Euler.lengths S) (↑(-s)) v := by
    rw [inversePower,Real.rpow_def_of_pos h,Complex.ofReal_exp,Complex.ofReal_mul]
    rfl
  exact congrArg (Rankin.factor (a v) (d v)) he

end Incomplete

/-- Local unitarity of the growth-normalized unramified parameters. -/
def SphericalDuality.{a} : Prop :=
  ∀ {F : Type a} [Field F] [NumberField F] {r : ℕ} (X : IntegralSpace F r),
    Admissibility X.minimal →
    ∀ S : Set (Place F), S.Finite →
    ∀ α : (Sᶜ : Set (Place F)) → Ix.{a} r → ℂ,
    (∀ v, (functions X.read).hecke v.val (α v)) →
    Rankin.Euler.Unitary (Rankin.Euler.centered α (Rankin.Euler.lengths S) (Incomplete.rate X))

/-- Only continuation along the positive real axis, expressed in the
variable z = −s. The diagonal has at most a simple pole. No residue,
nonvanishing, convergence near one or mixed-growth theorem is assumed. -/
structure RankinContinuation.{a} : Prop where
  self : ∀ {F : Type a} [Field F] [NumberField F] {r : ℕ} (X : IntegralSpace F r),
    Admissibility X.minimal →
    ∀ S : Set (Place F), S.Finite →
    ∀ α : (Sᶜ : Set (Place F)) → Ix.{a} r → ℂ,
    (∀ v, (functions X.read).hecke v.val (α v)) →
    AtMost (Rankin.Euler.coeff α α) (Rankin.Euler.weight (Rankin.Euler.lengths S))
  cross : ∀ {F : Type a} [Field F] [NumberField F] {r t : ℕ}
    (X : IntegralSpace F r) (Y : IntegralSpace F t),
    Admissibility X.minimal → Admissibility Y.minimal →
    ¬ Isomorphic (K:=F) ⟨r,X⟩ ⟨t,Y⟩ → growth X = growth Y →
    ∀ S : Set (Place F), S.Finite →
    ∀ (α : (Sᶜ : Set (Place F)) → Ix.{a} r → ℂ)
      (β : (Sᶜ : Set (Place F)) → Ix.{a} t → ℂ),
    (∀ v, (functions X.read).hecke v.val (α v)) →
    (∀ v, (functions Y.read).hecke v.val (β v)) →
    Regular (Rankin.Euler.coeff α β) (Rankin.Euler.weight (Rankin.Euler.lengths S))

theorem RankinContinuation.rankin (h : RankinContinuation.{u}) (u₀ : SphericalDuality.{u}) :
    RankinSelberg.{u} where
  diagonal X hX S hS a ha := by
    rw [Incomplete.rankin_eq]
    exact Rankin.Euler.same_diagonal _ _ _ (Rankin.Euler.lengths_pos S)
      (Rankin.Euler.abundant hS) (u₀ X hX S hS a ha) (h.self X hX S hS a ha)
  distinct X Y hX hY hne he S hS a d ha hd := by
    rw [Incomplete.rankin_eq]
    have hu := u₀ X hX S hS a ha
    have hv := u₀ Y hY S hS d hd
    have hs := h.self X hX S hS a ha
    have ht := h.self Y hY S hS d hd
    rcases he.lt_or_eq with hlt|he
    · exact Rankin.Euler.different_pair _ _ _ _ _ (Incomplete.rate_strict hlt)
        (Rankin.Euler.lengths_pos S) hu hv hs ht
    rw [← Incomplete.rate_eq he] at hv
    exact Rankin.Euler.same_pair _ _ _ _ (Rankin.Euler.lengths_pos S)
      (Rankin.Euler.abundant hS) hu hv hs ht
      (h.cross X Y hX hY hne he S hS a d ha hd)
      (h.cross Y X hY hX (fun e => hne (Incomplete.isomorphic_reverse e)) he.symm S hS d a hd ha)




end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- RedIRBar
section

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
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

open Rankin


namespace Mirror

def σ : Coefficient.{u} →+* Coefficient.{u} :=
  ((complexLift.{u}.symm.trans (starRingAut (R:=ℂ))).trans complexLift.{u}).toRingHom

theorem σ_apply (x : Coefficient.{u}) : σ x = complexLift (conj x.down) := rfl

lemma σ_twice (x : Coefficient.{u}) : σ (σ x) = x := by
  apply ULift.ext
  exact starRingEnd_self_apply x.down

instance surjective : RingHomSurjective σ.{u} := ⟨fun x => ⟨σ x,σ_twice x⟩⟩

def form : Form K n →ₛₗ[σ.{u}] Form K n where
  toFun x d g := σ (x d g)
  map_add' x y := by funext d g; exact map_add _ _ _
  map_smul' c x := by funext d g; exact map_mul _ _ _

lemma form_twice (x : Form K n) : form (form x) = x := by
  funext d g
  exact σ_twice _

lemma form_injective : Function.Injective (form (K:=K) (n:=n)) :=
  (Function.LeftInverse.injective (show Function.LeftInverse form _ from form_twice))

lemma form_value (x : Form K n) (p : Point K n) :
    (value (form x) p).down = conj (value x p).down := rfl

lemma form_derivative {r : Arc K n} {x y : Form K n} (h : Derivative r x y) :
    Derivative r (form x) (form y) :=
  fun d g => Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (h d g)

lemma form_cusp {x : Form K n} (h : Cuspidal x) : Cuspidal (form x) := by
  intro s hs hc g a ε hε
  obtain ⟨m,b,hb,ht⟩ := h s hs hc g (conj a) ε hε
  refine ⟨m,b,hb,fun u hu => ?_⟩
  have he := ht u hu
  rw [← Complex.norm_conj,map_sum] at he
  simpa only [form_value,map_mul,starRingEnd_self_apply] using he

def piece (V : Piece K n) := V.map form

lemma piece_twice (V : Piece K n) : piece (piece V) = V := by
  apply le_antisymm
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    rwa [form_twice]
  intro x hx
  exact ⟨_,⟨x,hx,rfl⟩,form_twice x⟩

lemma piece_finite (V : Piece K n) (h : Module.Finite Coefficient.{u} V) :
    Module.Finite Coefficient.{u} (piece V) :=
  Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp h).map form)

lemma form_regular {x : Form K n} (h : RegularVector x) : RegularVector (form x) := by
  obtain ⟨ha,W,hw,hd⟩ := h
  refine ⟨⟨Complex.continuous_conj.comp ha.continuous,ha.smooth.comp form,?_,?_,?_⟩,
    piece W,piece_finite W hw,?_⟩
  · obtain ⟨U,hu,hk⟩ := ha.finite
    exact ⟨piece U,piece_finite U hu,fun a h => ⟨_,hk _ h,rfl⟩⟩
  · intro z hz
    obtain ⟨c,hc⟩ := ha.center z hz
    refine ⟨Units.map (starRingEnd ℂ).toMonoidHom c,fun p => ?_⟩
    change conj (FormTests.eval x (p*z)) = conj c.val * conj (FormTests.eval x p)
    rw [hc,map_mul]
  · obtain ⟨χ,R,hχ,hc,hg⟩ := ha.growth
    refine ⟨χ,R,hχ,hc,fun p => ?_⟩
    change ‖conj (FormTests.eval x p)‖ ≤ _
    rw [Complex.norm_conj]
    exact hg p
  intro r
  obtain ⟨y,hy,hxy⟩ := hd r
  exact ⟨_,⟨y,hy,rfl⟩,form_derivative hxy⟩

lemma invariant {V : Piece K n} (h : Invariant V) : Invariant (piece V) where
  finite g := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,h.finite g _ hx,rfl⟩
  compact a ha := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,h.compact a ha _ hx,rfl⟩
  tangent r := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,hxy⟩ := h.tangent r _ hx
    exact ⟨_,⟨y,hy,rfl⟩,form_derivative hxy⟩

lemma minimal {V : Piece K n} (h : Minimal V) : Minimal (piece V) where
  toInvariant := invariant h.toInvariant
  nonzero eq := by
    apply h.nonzero
    rw [← piece_twice V,eq]
    exact Submodule.map_bot _
  simple W hW hI := by
    have le : piece W ≤ V :=
      (Submodule.map_mono hW).trans (piece_twice V).le
    rcases h.simple _ le (invariant hI) with h0|he
    · left
      rw [← piece_twice W, h0]
      exact Submodule.map_bot _
    · right
      rw [← piece_twice W, he]

def bar (X : ClassicalSpace K n) : ClassicalSpace K n where
  V := piece X.V
  positive := X.positive
  discrete := {
    toMinimal := minimal X.discrete.toMinimal
    left := by
      rintro _ ⟨x,hx,rfl⟩ m g
      exact congrArg σ (X.discrete.left x hx m g)
    cusp := by
      rintro _ ⟨x,hx,rfl⟩
      exact form_cusp (X.discrete.cusp x hx)
  }
  regular := by
    rintro _ ⟨x,hx,rfl⟩
    exact form_regular (X.regular x hx)

end Mirror

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- RedIRSatake
section

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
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

open Rankin


open Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary
namespace Mirror
variable {ι : Type u} [Fintype ι] {F : Type u} [Field F] {j : ℕ}

lemma top (z : ι → F) : (Finset.univ.val.map z).esymm (Fintype.card ι) = ∏ i, z i := by
  rw [Finset.esymm_map_val,← Finset.card_univ,Finset.powersetCard_self,Finset.sum_singleton]

lemma sphere_zero (w : Fˣ) (z : ι → F) : Isobaric.sphericalValues w z 0 = 1 := by
  simp [Isobaric.sphericalValues,Finset.esymm_map_val]

lemma sphere_scale (w : Fˣ) (c : F) (z : ι → F) (j : ℕ) :
    Isobaric.sphericalValues w (fun i => c * z i) j =
      c ^ j * Isobaric.sphericalValues w z j := by
  rw [Isobaric.sphericalValues,Isobaric.sphericalValues,Finset.esymm_map_val,
    Finset.esymm_map_val,mul_left_comm (c ^ j),Finset.mul_sum _ _ (c ^ j)]
  apply congrArg (_ * ·)
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.prod_mul_distrib,Finset.prod_const,(Finset.mem_powersetCard.mp hs).2]

lemma sphere_map (w : Fˣ) (f : F →+* F) (hw : f w.val = w.val) (z : ι → F) (j : ℕ) :
    f (Isobaric.sphericalValues w z j) =
      Isobaric.sphericalValues w (fun i => f (z i)) j := by
  simp only [Isobaric.sphericalValues,Finset.esymm_map_val,map_mul,map_pow,hw,map_sum,map_prod]

lemma sphere_dual (w : Fˣ) (z : ι → F) (hz : ∀ i, z i ≠ 0) (hj : j ≤ Fintype.card ι) :
    Isobaric.sphericalValues w (fun i => (z i)⁻¹) j =
      (∏ i, z i)⁻¹ * Isobaric.sphericalValues w z (Fintype.card ι - j) := by
  rw [Isobaric.sphericalValues,Isobaric.sphericalValues,Nat.sub_sub_self hj,
    Nat.mul_comm (Fintype.card ι - j),Finset.esymm_map_val,Finset.esymm_map_val,
    mul_left_comm (∏ i, z i)⁻¹,Finset.mul_sum _ _ (∏ i, z i)⁻¹]
  apply congrArg (_ * ·)
  refine Finset.sum_bij' (fun s _ => sᶜ) (fun s _ => sᶜ) ?_ ?_
    (fun _ _ => compl_compl _) (fun _ _ => compl_compl _) ?_
  · intro s hs
    rw [Finset.mem_powersetCard_univ,Finset.card_compl,(Finset.mem_powersetCard.mp hs).2]
  · intro s hs
    rw [Finset.mem_powersetCard_univ,Finset.card_compl,(Finset.mem_powersetCard.mp hs).2,
      Nat.sub_sub_self hj]
  intro s hs
  rw [Finset.prod_inv_distrib,← Finset.prod_mul_prod_compl s,mul_inv, mul_assoc,
    inv_mul_cancel₀ (Finset.prod_ne_zero_iff.mpr (fun i _ => hz i)),mul_one]

lemma complexRoot_fixed (v : Place K) :
    σ (ComplexRoots.root complexLift.{u}.toRingHom v).val =
      (ComplexRoots.root complexLift.{u}.toRingHom v).val := by
  apply ULift.ext
  exact Complex.conj_ofReal _

end Mirror

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- RedIRCosets
section

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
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

open Rankin


open Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary
namespace Mirror
variable {G : Type u} [Group G] {U : Subgroup G} {s t z : G} {I : Type u}

def moveCosets (e : G ≃* G) (he : ∀ g ∈ U, e g ∈ U) (hb : ∀ g ∈ U, e.symm g ∈ U)
    (hz : ∀ g, Commute z g) (ht : t = e s * z) (R : OrdinaryReps U s I) :
    OrdinaryReps U t I where
  c i := ⟨e (R.c i).val,he _ (R.c i).prop⟩
  cover a := by
    obtain ⟨i,v,hv⟩ := R.cover ⟨e.symm a.val,hb _ a.prop⟩
    have h := congrArg e hv
    simp only [map_mul,e.apply_symm_apply] at h
    refine ⟨i,⟨e v.val,he _ v.prop⟩,?_⟩
    change a.val * t = e (R.c i).val * t * e v.val
    rw [ht,← mul_assoc,h,mul_assoc,← mul_assoc (e (R.c i).val) (e s) z,mul_assoc _ z, (hz _).eq]
  unique i j v h := by
    apply R.unique i j ⟨e.symm v.val,hb _ v.prop⟩
    apply e.injective
    simp only [map_mul,e.apply_symm_apply]
    change e (R.c i).val * t = e (R.c j).val * t * v.val at h
    rw [ht,← mul_assoc,← mul_assoc, mul_assoc _ z v.val,(hz _).eq,← mul_assoc] at h
    exact mul_right_cancel h

lemma moveCosets_line (e : G ≃* G) (he : ∀ g ∈ U, e g ∈ U) (hb : ∀ g ∈ U, e.symm g ∈ U)
    (hz : ∀ g, Commute z g) (ht : t = e s * z) (R : OrdinaryReps U s I) (i : I) :
    (moveCosets e he hb hz ht R).line i = e (R.line i) * z := by
  change e (R.c i).val * t = e ((R.c i).val * s) * z
  rw [ht,map_mul,mul_assoc]

end Mirror

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- RedIRSteps
section


set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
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

open Rankin


open Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary
namespace Mirror
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}} {j : ℕ}

lemma dual_hyp (g : GL ι P.F) (hg : g ∈ P.hyp ι) :
    Hermitian.dual g ∈ P.hyp ι := by
  obtain ⟨a,rfl⟩ := hg
  exact ⟨Hermitian.dual a,rfl⟩

lemma step_empty (P : Panel.Place.{u}) : step P (∅ : Finset ι) = 1 := by
  rw [step,show vector P (∅ : Finset ι) = 1 by funext i; simp [vector],map_one]

lemma dual_step (P : Panel.Place.{u}) (D : Finset ι) :
    Hermitian.dual (step P D) = (step P D)⁻¹ := by
  apply Units.ext
  exact Matrix.diagonal_transpose (fun i => (vector P D i).inv)

lemma complement_step (P : Panel.Place.{u}) (D : Finset ι) :
    step P Dᶜ = Hermitian.dual (step P D) * step P Finset.univ := by
  rw [dual_step,step,step,step,← map_inv,← map_mul]
  apply congrArg _
  funext i
  by_cases hi : i ∈ D <;> simp [vector,hi]

lemma step_det (P : Panel.Place.{u}) (D : Isobaric.Chamber.Places ι j) :
    GeneralLinearGroup.det (step P D.val) = P.uniformizer ^ j := by
  apply Units.ext
  change (step P D.val).val.det = _
  rw [step,Panel.Place.torus_matrix,Matrix.det_diagonal,Units.val_pow_eq_pow_val]
  simp only [vector,apply_ite Units.val,Units.val_one]
  rw [Finset.prod_ite_mem Finset.univ D.val (fun _ => P.uniformizer.val),Finset.univ_inter,
    Finset.prod_const,Finset.mem_powersetCard_univ.mp D.prop]

lemma trivial_det {v : Place K} {χ : ClassChar K} (hu : Angular.TrivialOnUnits χ.fin v)
    (g : LocalGL n v) (hg : g ∈ (panel v).hyp (Ix.{u} n)) :
    χ.fin (slot v (GeneralLinearGroup.det g)) = 1 := by
  obtain ⟨a,rfl⟩ := hg
  change χ.fin (slot v (GeneralLinearGroup.det
    (GeneralLinearGroup.map (panel v).O.subtype a))) = 1
  rw [GeneralLinearGroup.map_det]
  obtain ⟨u,he⟩ := (unitsCopy v).surjective (GeneralLinearGroup.det a)
  rw [← he]
  change χ.fin (slot v ((panel v).unitEmbed (unitsCopy v u))) = _
  rw [slot_unit]
  exact hu _

def complement {j : ℕ} (D : Isobaric.Chamber.Places ι (Fintype.card ι - j))
    (hj : j ≤ Fintype.card ι) : Isobaric.Chamber.Places ι j :=
  ⟨D.valᶜ,Finset.mem_powersetCard_univ.mpr (by
    rw [Finset.card_compl,Finset.mem_powersetCard_univ.mp D.prop,Nat.sub_sub_self hj])⟩

end Mirror

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- RedIRCentral
section

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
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

open Rankin


namespace Mirror
variable {X : ClassicalSpace K n} {ω : Idelic K →* ℂˣ}

def conjUnits : ℂˣ →* ℂˣ := Units.map (starRingEnd ℂ).toMonoidHom

lemma cont_conjUnits : Continuous conjUnits := by
  apply Units.continuous_iff.mpr
  have hc : Continuous (Units.val ∘ conjUnits) :=
    Complex.continuous_conj.comp Units.continuous_val
  exact ⟨hc,by
    simp only [Units.val_inv_eq_inv_val]
    exact hc.inv₀ fun z => (conjUnits z).ne_zero⟩

theorem conjugate_central (h : Central X.V ω) :
    Central (bar X).V (conjUnits.comp ω) where
  continuous := cont_conjUnits.comp h.continuous
  action a z x g := by
    obtain ⟨y,hy,he⟩ := x.prop
    change form y = x.val at he
    rw [← he]
    change σ (value y _) = σ (complexLift.{u} (ω _).val) * σ (value y g)
    rw [h.action a z ⟨y,hy⟩ g,map_mul]

lemma scalar_dual {R : Type u} [CommRing R] (a : Rˣ) :
    Hermitian.dual (scalar n a) = scalar n a⁻¹ := by
  apply GeneralLinearGroup.ext
  intro i j
  change Matrix.scalar (Ix.{u} n) a⁻¹.val j i = Matrix.scalar (Ix.{u} n) a⁻¹.val i j
  rw [Matrix.scalar_apply,Matrix.diagonal_apply,Matrix.diagonal_apply]
  by_cases e : i = j
  · simp [e]
  simp [e,Ne.symm e]

theorem dual_central (h : Central X.V ω) : Central X.dual.V ω⁻¹ where
  continuous := h.continuous.inv
  action a z x g := by
    obtain ⟨y,hy,he⟩ := x.prop
    let c : Change K K n := Change.transpose
    change c.pullback y = x.val at he
    have hv (p : Point K n) : value (c.pullback y) p =
        value y (Hermitian.dual p.1,Hermitian.dual p.2) :=
      one_mul _
    rw [← he,hv,hv]
    simp only [Prod.fst_mul,Prod.snd_mul,map_mul,scalar_dual]
    have hh := h.action a⁻¹ z⁻¹ ⟨y,hy⟩ (Hermitian.dual g.1,Hermitian.dual g.2)
    rw [map_inv coordinates,show (z⁻¹, (coordinates a)⁻¹) = (z,coordinates a)⁻¹ from rfl,map_inv ω] at hh
    exact hh

lemma growth_central (h : Central X.V ω) :
    growth X.ordinary = - Real.log ‖(ω (archTwo K)).val‖ / n := by
  unfold growth
  rw [unique_central X.ordinary.read (ClassicalSpace.central X.ordinary.read).choose_spec h]

lemma growth_dual (X : ClassicalSpace K n) :
    growth (bar X.dual).ordinary = -growth X.ordinary := by
  obtain ⟨ω,hω⟩ := ClassicalSpace.central X
  rw [growth_central (conjugate_central (dual_central hω)),growth_central hω]
  change -Real.log ‖conj (ω (archTwo K))⁻¹.val‖ / n = _
  rw [Complex.norm_conj,Units.val_inv_eq_inv_val,norm_inv,Real.log_inv]
  ring

end Mirror

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- RedIREigen
section

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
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

open Rankin


open Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary
namespace Mirror
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}} {j : ℕ}
  {F V : Type u} [Field F] [AddCommGroup V] [Module F V]
  {w : Fˣ} {z : ι → F} {r : GL ι P.F →* Module.End F V}

structure Eigen (P : Panel.Place.{u}) (w : Fˣ) (z : ι → F)
    (r : GL ι P.F →* Module.End F V) (x : V) : Prop where
  ne : x ≠ 0
  fixed : ∀ k : P.hyp ι, r k.val x = x
  diag : ∀ j, j ≤ Fintype.card ι →
    ∃ (D : Isobaric.Chamber.Places ι j) (X : Type u) (_ : Fintype X)
      (R : OrdinaryReps (P.hyp ι) (step P D.val) X),
      (∑ t, r (R.line t)) x = Isobaric.sphericalValues w z j • x

lemma eigen (h : diagonalTest P w z r) : ∃ x, Eigen P w z r x := by
  obtain ⟨x,hx,hk,he⟩ := h
  refine ⟨x,hx,hk,fun j hj => ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl|h'
  · let D : Isobaric.Chamber.Places ι 0 := ⟨∅,Finset.mem_powersetCard_univ.mpr rfl⟩
    have h₀ (g : GL ι P.F) : Commute (step P D.val) g := by
      rw [show D.val = ∅ from rfl,step_empty]
      exact Commute.one_left _
    let R := oneRepresentative (P.hyp ι) (step P D.val) h₀
    refine ⟨D,_,inferInstance,R,?_⟩
    rw [Fintype.sum_unique,sphere_zero,one_smul]
    simp [R,OrdinaryReps.line,oneRepresentative,D,step_empty]
  exact he _ h' hj

variable {x : V}

lemma Eigen.top_step (h : Eigen P w z r x) :
    r (step P Finset.univ) x = (∏ i, z i) • x := by
  obtain ⟨D,X,_,T,hT⟩ := h.diag _ le_rfl
  let D₀ : Isobaric.Chamber.Places ι (Fintype.card ι) := ⟨Finset.univ,
    Finset.mem_powersetCard.mpr ⟨Finset.Subset.refl _,Finset.card_univ⟩⟩
  let R := oneRepresentative (P.hyp ι) (step P Finset.univ) (top_step_central P)
  rw [← single_translation (top_step_central P) (r:=r) (K:=P.hyp ι) (x:=x) h.fixed,
    switch_representatives (D:=D₀) R T (r:=r) (x:=x) h.fixed,hT]
  simp only [Isobaric.sphericalValues,Nat.sub_self,mul_zero,pow_zero,one_mul,top]

lemma Eigen.top_ne (h : Eigen P w z r x) : (∏ i, z i) ≠ 0 := by
  intro e
  have he := h.top_step
  rw [e,zero_smul] at he
  apply h.ne
  rw [← Module.End.one_apply (R:=F) x,← map_one r,
    ← inv_mul_cancel (step P (Finset.univ : Finset ι)),map_mul,Module.End.mul_apply,he,map_zero]

lemma Eigen.root_ne (h : Eigen P w z r x) (i : ι) : z i ≠ 0 :=
  Finset.prod_ne_zero_iff.mp h.top_ne i (Finset.mem_univ _)

lemma Eigen.inv_top (h : Eigen P w z r x) :
    r (step P Finset.univ)⁻¹ x = (∏ i, z i)⁻¹ • x := by
  apply (smul_right_injective V h.top_ne)
  dsimp only
  rw [← map_smul,← h.top_step,← Module.End.mul_apply,← map_mul,inv_mul_cancel,
    map_one,Module.End.one_apply,smul_smul,mul_inv_cancel₀ h.top_ne,one_smul]

lemma root_ne (X : ClassicalSpace K n) (v : Place K) (a : Ix.{u} n → ℂ)
    (h : (functions X).hecke v a) (i : Ix.{u} n) : a i ≠ 0 := by
  obtain ⟨_,he⟩ := eigen h
  exact (map_ne_zero _).mp (he.root_ne i)

end Mirror

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- RedIRRadius
section

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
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

open Rankin


namespace Mirror

lemma arch_two_power (K : Type u) [Field K] [NumberField K] (r : ℝ) :
    Real.log ‖((Modulus.power K r).full (archTwo K)).val‖ =
      r * (Module.finrank ℚ K * Real.log 2) := by
  let b := Units.mk0 (2 : K) (by norm_num)
  let c := Modulus.power K r
  change Real.log ‖(c.fin 1 * c.inf (diagonalPart b)).val‖ = _
  rw [map_one,one_mul]
  change Real.log ‖((‖(archProduct K (diagonalPart b)).val‖ ^ r : ℝ) : ℂ)‖ = _
  rw [arch_product_diag]
  change Real.log ‖((‖algebraMap ℚ ℂ (Algebra.norm ℚ (2:K))‖ ^ r : ℝ) : ℂ)‖ = _
  have he : Algebra.norm ℚ (2:K) = 2 ^ Module.finrank ℚ K := by
    simpa using (Algebra.norm_algebraMap (L:=K) (2 : ℚ))
  rw [he,map_pow,map_ofNat,norm_pow,Complex.norm_ofNat,Complex.norm_real,
    Real.norm_of_nonneg (by positivity),Real.log_rpow (by positivity),Real.log_pow]

lemma growth_twist (X : ClassicalSpace K n) (r : ℝ) :
    growth (ClassicalSpace.ordinary (X.twist (Modulus.power K r))) =
      growth X.ordinary - r * (Module.finrank ℚ K * Real.log 2) := by
  let c := Modulus.power K r
  obtain ⟨ω,hω⟩ := ClassicalSpace.central X
  unfold growth
  rw [unique_central X.ordinary.read (ClassicalSpace.central X.ordinary.read).choose_spec hω,
    unique_central (ClassicalSpace.ordinary (X.twist c)).read
      (ClassicalSpace.central (ClassicalSpace.ordinary (X.twist c)).read).choose_spec (twisted_central hω c)]
  rw [MonoidHom.mul_apply,MonoidHom.pow_apply,Units.val_mul,Units.val_pow_eq_pow_val,
    norm_mul,norm_pow,Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr
      (c.full _).ne_zero)) (norm_ne_zero_iff.mpr (ω _).ne_zero),Real.log_pow]
  rw [show Real.log ‖(c.full (archTwo K)).val‖ = _ from arch_two_power K r]
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast X.positive.ne'
  field_simp
  ring

end Mirror

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- RedIRRigid
section


set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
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

open Rankin


namespace Incomplete
open Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary

lemma hecke_rigid (X : IntegralSpace K n) (hX : Admissibility X.minimal)
    {v : Place K} {z z' : Ix.{u} n → ℂ}
    (h : (functions X.read).hecke v z) (h' : (functions X.read).hecke v z') :
    ∃ e : Equiv.Perm (Ix.{u} n), ∀ i, z i = z' (e i) := by
  obtain ⟨V,hV,hc⟩ := Space.local_part hX.model.simple hX.model.finite v
  have hs : Realizes (v:=v) (functions X.read) V :=
    Space.separates hX.model.simple hV hc
  letI := (placeTopology v).top
  letI := (placeTopology v).ring
  letI : IsAlgClosed (ULift.{u} ℂ) := LocalWD.copyClosed
  letI : CharZero (ULift.{u} ℂ) := (complexLift.{u}).symm.toRingHom.charZero
  letI : Nonempty (Ix.{u} n) := ⟨⟨⟨0,X.positive⟩⟩⟩
  have hi : Panel.FullLevel.HasVector (A:=panel v) V.r := by
    obtain ⟨x,hx,hk,_⟩ := h.lower hs
    exact ⟨x,hx,fun g hg ↦ hk ⟨g,Panel.Place.include_ordinary hg⟩⟩
  obtain ⟨ξ,hξ,⟨a⟩⟩ := Panel.Frame.Spherical.of_iwahori
    (UpperPoints.atPrime v (Ix.{u} n) 1) V.r (panelVal v)
    (ComplexRoots.root (complexLift.{u}).toRingHom v).ne_zero
    ((placeTopology v).compact_gl _) ((placeTopology v).unit_open (panelVal v))
    hV hi
  obtain ⟨e,he⟩ := (h.lower hs).roots a hξ (by rw [ComplexRoots.square,PlaceRing.size])
  obtain ⟨f,hf⟩ := (h'.lower hs).roots a hξ (by rw [ComplexRoots.square,PlaceRing.size])
  refine ⟨e.symm.trans f,fun i ↦ ?_⟩
  apply complexLift.{u}.injective
  rw [Equiv.trans_apply,← hf,he,e.apply_symm_apply]

lemma hecke_move (X Y : IntegralSpace K n)
    (hi : Isomorphic (K:=K) ⟨n,X⟩ ⟨n,Y⟩) {v : Place K} {z : Ix.{u} n → ℂ}
    (h : (functions X.read).hecke v z) : (functions Y.read).hecke v z := by
  obtain ⟨m,U,V,hX,hY,e,he⟩ := hi
  cases hX
  cases hY
  exact move_diagonal h e.toLinearMap e.injective (fun g => he.finite (onePlace v n g))

end Incomplete

open Rankin.Euler Rankin.Laplace
theorem RankinContinuation.reciprocal (h : RankinContinuation.{u})
    (X Y : IntegralSpace K n) (hX : Admissibility X.minimal) (hY : Admissibility Y.minimal)
    (he : growth X = growth Y)
    (S : Set (Place K)) (hS : S.Finite)
    (a d : (Sᶜ : Set (Place K)) → Ix.{u} n → ℂ)
    (ha : ∀ v, (functions X.read).hecke v.val (a v))
    (hd : ∀ v, (functions Y.read).hecke v.val (d v))
    (hr : Reflects (centered a (lengths S) (Incomplete.rate X))
      (centered d (lengths S) (Incomplete.rate X))) :
    Unitary (centered a (lengths S) (Incomplete.rate X)) := by
  letI : Nonempty (Ix.{u} n) := ⟨⟨⟨0,X.positive⟩⟩⟩
  have hi : Isomorphic (K:=K) ⟨n,X⟩ ⟨n,Y⟩ := by
    by_contra hn
    apply hr.obstruction (lengths_pos S) (abundant hS)
    · rw [coeff_center]
      exact h.cross X Y hX hY hn he S hS a d ha hd
    rw [coeff_center]
    exact h.cross Y X hY hX (fun e => hn (Incomplete.isomorphic_reverse e)) he.symm S hS d a hd ha
  apply hr.of_equal
  intro v
  obtain ⟨e,he⟩ := Incomplete.hecke_rigid Y hY (hd v) (Incomplete.hecke_move X Y hi (ha v))
  exact ⟨e,fun j => congrArg (· * _) (he j)⟩

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- RedIRConjugate
section

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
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

open Rankin


open Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary
namespace Mirror

def onBar (X : ClassicalSpace K n) : X.V →ₛₗ[σ.{u}] (bar X).V where
  toFun x := ⟨form x.val,⟨x.val,x.prop,rfl⟩⟩
  map_add' x y := Subtype.ext (map_add form x.val y.val)
  map_smul' c x := Subtype.ext (map_smulₛₗ form c x.val)

lemma onBar_injective (X : ClassicalSpace K n) : Function.Injective (onBar X) := by
  intro x y h
  exact Subtype.ext (form_injective (congrArg Subtype.val h))

lemma onBar_local (X : ClassicalSpace K n) (v : Place K) (g : LocalGL n v) (x : X.V) :
    onBar X ((functions X).localAt v g x) = (functions (bar X)).localAt v g (onBar X x) := rfl

lemma conjugate_hecke (X : ClassicalSpace K n) (v : Place K) (a : Ix.{u} n → ℂ)
    (h : (functions X).hecke v a) : (functions (bar X)).hecke v (fun i => conj (a i)) := by
  obtain ⟨x,hx,hk,hd⟩ := h
  refine ⟨onBar X x,fun e => hx (onBar_injective X (e.trans (map_zero _).symm)),?_,?_⟩
  · intro g
    rw [← onBar_local,hk g]
  intro j hj hnj
  obtain ⟨D,T,i,R,hR⟩ := hd j hj hnj
  refine ⟨D,T,i,R,?_⟩
  have hr := congrArg (onBar X) hR
  simp only [LinearMap.sum_apply,map_sum,onBar_local,map_smulₛₗ] at hr ⊢
  rw [sphere_map _ σ (complexRoot_fixed v)] at hr
  exact hr

end Mirror

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- RedIRDual
section

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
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

open Rankin


open Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary
namespace Mirror
variable {ι : Type u} [Fintype ι] [LinearOrder ι] {P : Panel.Place.{u}} {j : ℕ}
  {F V W : Type u} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
  {w : Fˣ} {z : ι → F} {r : GL ι P.F →* Module.End F V}
  {s : GL ι P.F →* Module.End F W} {x : V}

lemma Eigen.transport (h : Eigen P w z r x) (e : V ≃ₗ[F] W)
    (he : ∀ g y, s g (e y) = e (r (Hermitian.dual g) y)) :
    diagonalTest P w (fun i => (z i)⁻¹) s := by
  refine ⟨e x,fun h' => h.ne (e.injective (h'.trans (map_zero e).symm)),?_,?_⟩
  · intro g
    rw [he,h.fixed ⟨_,dual_hyp _ g.prop⟩]
  intro j hj hnj
  obtain ⟨D,T,i,R,hR⟩ := h.diag (Fintype.card ι - j) (Nat.sub_le _ _)
  let R' := moveCosets Hermitian.dual (dual_hyp (P:=P)) (dual_hyp (P:=P))
    (top_step_central P) (complement_step P D.val) R
  refine ⟨complement D hnj,T,i,R',?_⟩
  have hl (t : T) : s (R'.line t) (e x) =
      (∏ i, z i)⁻¹ • e (r (R.line t) x) := by
    unfold R'
    rw [he,moveCosets_line,map_mul,show Hermitian.dual (Hermitian.dual (R.line t)) = R.line t
      from Hermitian.flip_twice _,dual_step,map_mul,Module.End.mul_apply,h.inv_top,map_smul,map_smul]
  have hm := congrArg e hR
  simp only [LinearMap.sum_apply,map_sum,map_smul] at hm
  rw [LinearMap.sum_apply]
  simp_rw [hl]
  rw [← Finset.smul_sum,hm,smul_smul,sphere_dual _ z h.root_ne hnj]

def onDual (X : ClassicalSpace K n) : X.V ≃ₗ[Coefficient.{u}] X.dual.V :=
  Change.transpose.pullback.submoduleMap X.V

lemma dual_local (X : ClassicalSpace K n) (v : Place K) (g : LocalGL n v) (x : X.V) :
    (functions X.dual).localAt v g (onDual X x) =
      onDual X ((functions X).localAt v (Hermitian.dual g) x) := by
  apply Subtype.ext
  change translate (onePlace v n g) (Change.transpose.pullback x.val) =
    Change.transpose.pullback (translate (onePlace v n (Hermitian.dual g)) x.val)
  rw [Change.translate_pull]
  change (1 : Coefficient.{u}) • Change.transpose.pullback
    (translate (Hermitian.dual (onePlace v n g)) x.val) = _
  rw [one_smul,slot_dual]

lemma dual_hecke (X : ClassicalSpace K n) (v : Place K) (a : Ix.{u} n → ℂ)
    (h : (functions X).hecke v a) :
    (functions X.dual).hecke v (fun i => (a i)⁻¹) := by
  obtain ⟨x,hx⟩ := eigen h
  unfold Space.hecke
  simp only [map_inv₀]
  exact hx.transport (onDual X) (dual_local X v)

end Mirror

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- RedIRReflected
section



set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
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

open Rankin


namespace Mirror

def twistRate (X : IntegralSpace K n) : ℝ := -2 * Incomplete.rate X

def reflected (X : IntegralSpace K n) : IntegralSpace K n :=
  ClassicalSpace.ordinary ((bar X.read.dual).twist (Modulus.power K (twistRate X)))

lemma reflected_growth (X : IntegralSpace K n) : growth X = growth (reflected X) := by
  unfold reflected
  rw [growth_twist,growth_dual,twistRate,Incomplete.rate]
  have hK : 0 < Module.finrank ℚ K := Module.finrank_pos
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  change growth X = -growth X - -2 * (growth X / _) * _
  rw [mul_assoc,div_mul_cancel₀ _ (by positivity)]
  ring

def reflectedRoots (X : IntegralSpace K n) (v : Place K) (a : Ix.{u} n → ℂ) : Ix.{u} n → ℂ :=
  fun j => (Angular.valueAt (Modulus.power K (twistRate X)).fin v).val * conj (a j)⁻¹

open Rankin.Euler

lemma reflects (X : IntegralSpace K n) (S : Set (Place K))
    (a : (Sᶜ : Set (Place K)) → Ix.{u} n → ℂ)
    (h : ∀ v j, a v j ≠ 0) :
    Reflects (centered a (lengths S) (Incomplete.rate X))
      (centered (fun v => reflectedRoots X v.val (a v)) (lengths S) (Incomplete.rate X)) := by
  constructor
  · intro v j
    exact mul_ne_zero (h v j) (Complex.exp_ne_zero _)
  intro v j
  let r := Incomplete.rate X
  let q := (Primes.norm v.val:ℝ)
  have hq : 0 < q := by
    unfold q
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (PrimeSums.two_le v.val))
  have hp : point (lengths S) (↑(-r)) v = (Real.exp (Real.log q * (-r)) : ℂ) := by
    rw [Complex.ofReal_exp,Complex.ofReal_mul]
    rfl
  have hu : (Angular.valueAt (Modulus.power K (twistRate X)).fin v.val).val =
      ((Real.exp (Real.log q * (-r)) : ℂ)⁻¹) ^ 2 := by
    rw [prime_power]
    change ((q ^ (-(-2 * r)) : ℝ) : ℂ) = _
    rw [Real.rpow_def_of_pos hq,← Complex.ofReal_inv,← Complex.ofReal_pow,← Real.exp_neg,
      ← Real.exp_nat_mul]
    push_cast
    ring_nf
  rw [centered,centered,reflectedRoots,hu,hp,mul_inv,map_mul,map_inv₀,map_inv₀,Complex.conj_ofReal]
  have hn : (Real.exp (Real.log q * (-r)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  rw [mul_right_comm _ _ (↑(Real.exp (Real.log q * (-r))):ℂ),pow_two,mul_assoc _ _ (↑(Real.exp (Real.log q * (-r))):ℂ),inv_mul_cancel₀ hn,mul_one,mul_comm]

end Mirror

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- RedIRTwist
section

set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 12000000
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

open Rankin


open Isobaric.Chamber Jacquet Control AtCoefficient.Demushkin.Primary
namespace Mirror

lemma twist_local (X : ClassicalSpace K n) (χ : ClassChar K) (v : Place K)
    (g : LocalGL n v) (x : X.V) :
    (functions (X.twist χ)).localAt v g (Unitarize.equiv X χ x) =
      complexLift.{u} (χ.fin (slot v (GeneralLinearGroup.det g))).val •
        Unitarize.equiv X χ ((functions X).localAt v g x) := by
  apply Subtype.ext
  change translate (onePlace v n g) ((Change.character χ).pullback x.val) =
    _ • (Change.character χ).pullback (translate (onePlace v n g) x.val)
  rw [Change.translate_pull]
  congr 1
  change complexLift.{u} (χ.inf (atDet (1 : Factor K n)) * χ.fin
      (GeneralLinearGroup.det (onePlace v n g))).val = _
  rw [determinant,map_one,map_one,one_mul]

lemma twist_line {v : Place K} {χ : ClassChar K} (hu : Angular.TrivialOnUnits χ.fin v)
    {j : ℕ} {D : Isobaric.Chamber.Places (Ix.{u} n) j} {T : Type u}
    (R : OrdinaryReps ((panel v).hyp (Ix.{u} n)) (step (panel v) D.val) T) (t : T) :
    χ.fin (slot v (GeneralLinearGroup.det (R.line t))) = (Angular.valueAt χ.fin v) ^ j := by
  rw [OrdinaryReps.line,map_mul,map_mul,map_mul,trivial_det hu _ (R.c t).prop,one_mul,
    step_det _ D,map_pow,map_pow]
  rfl

lemma twist_hecke (X : ClassicalSpace K n) (χ : ClassChar K) (v : Place K)
    (hu : Angular.TrivialOnUnits χ.fin v) (a : Ix.{u} n → ℂ) (h : (functions X).hecke v a) :
    (functions (X.twist χ)).hecke v (fun i => (Angular.valueAt χ.fin v).val * a i) := by
  obtain ⟨x,hx,hk,hd⟩ := h
  let e := Unitarize.equiv X χ
  refine ⟨Unitarize.equiv X χ x,fun h => hx (e.injective (h.trans (map_zero e).symm)),?_,?_⟩
  · intro g
    rw [twist_local,trivial_det hu _ g.prop,Units.val_one,map_one,one_smul,hk g]
  intro j hj hnj
  obtain ⟨D,T,i,R,hR⟩ := hd j hj hnj
  refine ⟨D,T,i,R,?_⟩
  rw [LinearMap.sum_apply]
  simp_rw [twist_local,twist_line (D:=D) hu R,Units.val_pow_eq_pow_val,map_pow]
  have hr := congrArg (Unitarize.equiv X χ) hR
  simp only [LinearMap.sum_apply,map_sum,map_smul] at hr
  rw [← Finset.smul_sum,hr,smul_smul]
  simp only [map_mul,sphere_scale]

end Mirror

end Journal
end CyclicForms
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end
