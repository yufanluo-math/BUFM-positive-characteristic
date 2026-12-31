import CoreBatch16121
import CoreBatch00589


-- FlagMeans
section



/-! # Constant terms on a flag quotient and orbitwise cancellation -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 8000000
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


open BUFM.VectorQuotient FormTests.Rectangle
namespace FlagRadical
open StandardRadical

open OrbitMean
variable {b : Flag.{u} n}

/-- A compact quotient of the radical, with its invariant probability
and the right translations from the first rectangle. No group law on
the quotient is requested. Values of q off the radical are irrelevant. -/
structure Presentation (b : Flag.{u} n) (K : Type u) [Field K] [NumberField K] where
  T : Type u
  [topology : TopologicalSpace T]
  [compact : CompactSpace T]
  [sep : T2Space T]
  [countable : SecondCountableTopology T]
  [meas : MeasurableSpace T]
  [borel : BorelSpace T]
  μ : Measure T
  [prob : IsProbabilityMeasure μ]
  action : OrbitMean.Action (Points b.start K) T
  invariant : ∀ j, MeasurePreserving (action.act j) μ μ
  q : Point K n → T
  onto : ∀ t, ∃ u, b.member u ∧ q u = t
  right : ∀ u, b.member u → ∀ j, action.act j (q u) = q (u * push b.start j)

attribute [instance] Presentation.topology Presentation.compact Presentation.sep
  Presentation.countable Presentation.meas Presentation.borel Presentation.prob

namespace Presentation
variable (P : Presentation b K) (a : GL (Ix.{u} n) K) (x : Form K n)
    (g : Point K n) (f : C(P.T,ℂ))

def represents : Prop :=
  ∀ u, b.member u → f (P.q u) =
    (value x (rational a * u * (rational a)⁻¹ * g)).down

theorem at_orbit (hx : Left x) (hf : P.represents a x g f)
    {u : Point K n} (hu : b.member u) (j : Points b.start K) :
    f (P.action.act j (P.q u)) =
      (value x (u * push b.start j * ((rational a)⁻¹ * g))).down := by
  rw [P.right u hu,hf _ (b.mul hu (b.includes j))]
  simp only [mul_assoc]
  rw [hx]

theorem shifted (hx : Left x) (hf : P.represents a x g f)
    {u : Point K n} (hu : b.member u)
    {v : Point K n} (hv : Radical b.start v) (j : Points b.start K) :
    f (P.action.act (coordinatesOf b.start (u⁻¹*v*u)) (P.action.act j (P.q u))) =
    (value x (v * (u * push b.start j * u⁻¹) * (u * ((rational a)⁻¹ * g)))).down := by
  rw [← P.action.add,P.at_orbit a x g f hx hf hu,StandardRadical.plus,
    recovers _ _ (b.normal_inv hu hv)]
  simp only [mul_assoc,mul_inv_cancel_left,inv_mul_cancel_left]

theorem cancellation (hx : Left x) (hf : P.represents a x g f)
    (h : Cuspidal x) : P.action.cancels f := by
  intro t ε hε
  obtain ⟨u,hu,rfl⟩ := P.onto t
  obtain ⟨m,v,hv,hs⟩ := h b.start b.first b.later (u * ((rational a)⁻¹ * g)) 1 ε hε
  let z : Sample (Points b.start K) :=
    ⟨m,fun i ↦ coordinatesOf b.start (u⁻¹ * v i * u)⟩
  refine ⟨z,fun j ↦ ?_⟩
  have hn : ‖(m:ℂ)+1‖ = (m:ℝ)+1 := by
    rw [← Nat.cast_add_one,Complex.norm_natCast,Nat.cast_add_one]
  have hp : (0:ℝ) < m+1 := by positivity
  have ht := hs _ (b.normal hu (in_radical b.start j))
  simp only [one_mul] at ht
  rw [OrbitMean.Action.mean_apply,norm_div]
  dsimp only [z]
  rw [hn,div_le_iff₀ hp]
  simp only [P.shifted a x g f hx hf hu (hv _) j]
  exact ht.le

theorem constant_term (hx : Left x) (hf : P.represents a x g f)
    (h : Cuspidal x) : (∫ t, f t ∂P.μ) = 0 :=
  P.action.integral_zero P.invariant f (P.cancellation a x g f hx hf h)

end Presentation

/-- All proper flag radicals, with arbitrary rational change of basis. -/
def allTerms (x : Form K n) : Prop :=
  ∀ (b : Flag.{u} n) (P : Presentation b K) (a : GL (Ix.{u} n) K)
    (g : Point K n) (f : C(P.T,ℂ)), P.represents a x g f → (∫ t, f t ∂P.μ) = 0

theorem all_of_maximal {x : Form K n} (hx : Left x) (hc : Continuous (FormTests.eval x))
    (h : StandardRadical.Vanishing hx hc) : allTerms x :=
  fun _ P a g f hf ↦ P.constant_term a x g f hx hf ((iff_cusp hx hc).mpr h)

end FlagRadical
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- TwoBlockPresentation
section



/-! # The two-block presentation and equivalence of cusp tests -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 8000000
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


open BUFM.VectorQuotient FormTests.Rectangle
namespace FlagRadical
open StandardRadical

open OrbitMean

namespace Flag
variable {s : Set (Ix.{u} n)}

def two (hs : s.Nonempty) (ht : sᶜ.Nonempty) : Flag.{u} n where
  block i := if i ∈ s then 0 else 1
  first := by
    obtain ⟨i,hi⟩ := hs
    exact ⟨i,if_pos hi⟩
  later := by
    obtain ⟨i,hi⟩ := ht
    exact ⟨i,by rw [if_neg (show i ∉ s from hi)]; decide⟩

theorem first_block (hs : s.Nonempty) (ht : sᶜ.Nonempty) : (two hs ht).start = s := by
  ext i
  simp [start,two]

def twoLevels (b : Flag.{u} n) : Prop := ∀ i, b.block i ≤ 1

theorem two_levels (hs : s.Nonempty) (ht : sᶜ.Nonempty) : (two hs ht).twoLevels := by
  intro i
  simp only [two]
  split <;> decide

variable {b : Flag.{u} n}

theorem rectangle_of_two {R : Type u} [CommRing R] {d : GL (Ix.{u} n) R}
    (hb : b.twoLevels) (hd : b.upper d) : OffBlock b.start d := by
  intro i j hij
  apply hd
  rcases hij with hi | hj
  · exact (hb j).trans (Nat.one_le_iff_ne_zero.mpr hi)
  · exact le_trans (le_of_eq hj) (Nat.zero_le _)

theorem to_radical (hb : b.twoLevels) {u : Point K n} (hu : b.member u) :
    Radical b.start u := ⟨rectangle_of_two hb hu.1,rectangle_of_two hb hu.2⟩

end Flag

variable {b : Flag.{u} n} (K)

def translate (s : Set (Ix.{u} n)) : OrbitMean.Action (Points s K) (QuotientPoints s K) where
  act j t := toQuotient s j * t
  cont _ := continuous_const.mul continuous_id
  zero := by
    intro t
    have hz : toQuotient (K:=K) s 0 = 1 := by
      have e := to_mul (K:=K) s 0 0
      rw [add_zero] at e
      exact (mul_left_cancel (show toQuotient (K:=K) s 0 * toQuotient s 0 =
        toQuotient s 0 * 1 by rw [← e,mul_one]))
    rw [hz,one_mul]
  add := fun j k t ↦ by rw [to_mul,mul_assoc]

def twoPresentation (hb : b.twoLevels) : Presentation b K :=
  let G := QuotientPoints b.start K
  letI : CompactSpace G := compact b.start K
  letI : T2Space G := t2 b.start K
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  letI : (probability G).IsMulLeftInvariant := BUFM.VectorQuotient.invariant G
  { T := G
    topology := inferInstanceAs (TopologicalSpace G)
    compact := inferInstanceAs (CompactSpace G)
    sep := inferInstanceAs (T2Space G)
    countable := quotient_countable b.start K
    meas := borel G
    borel := ⟨rfl⟩
    μ := probability G
    prob := prob G
    action := translate K b.start
    invariant := fun j ↦ measurePreserving_mul_left (probability G) (toQuotient b.start j)
    q := fun u ↦ toQuotient b.start (coordinatesOf b.start u)
    onto := by
      intro t
      obtain ⟨u,hu,he⟩ := onto b.start t
      exact ⟨u,⟨b.rectangular hu.1,b.rectangular hu.2⟩,he⟩
    right := by
      intro u hu j
      have hr := Flag.to_radical hb hu
      change toQuotient b.start j * toQuotient b.start (coordinatesOf b.start u) =
        toQuotient b.start (coordinatesOf b.start (u * push b.start j))
      rw [mul_comm,←to_mul]
      have eq : coordinatesOf b.start (u * push b.start j) =
          coordinatesOf b.start u + j := by
        have e := recovers_coords b.start (coordinatesOf b.start u + j)
        rwa [StandardRadical.plus,recovers _ _ hr] at e
      rw [eq] }

section
variable {F : Type u} [Field F] [NumberField F] {x : Form F n}
  (hx : Left x) (hc : Continuous (FormTests.eval x))

theorem rectangular_term (hb : b.twoLevels) (h : allTerms x) (g : Point F n) :
    constantTerm b.start hx hc g = 0 := by
  let P := twoPresentation F hb
  let f : C(P.T,ℂ) := ⟨(factor b.start hx hc g).choose,(factor b.start hx hc g).choose_spec.1⟩
  apply h b P 1 g f
  intro u hu
  change (factor b.start hx hc g).choose (toQuotient b.start (coordinatesOf b.start u)) = _
  have he : rational (1 : GL (Ix.{u} n) F) = 1 :=
    Prod.ext (map_one (GeneralLinearGroup.map (original F))) (map_one (GeneralLinearGroup.map (adele F)))
  rw [(factor b.start hx hc g).choose_spec.2,recovers _ _ (Flag.to_radical hb hu),
    he,one_mul,inv_one,mul_one]

theorem maximal_of_all (h : allTerms x) : StandardRadical.Vanishing hx hc := by
  intro s hs ht g
  have he := rectangular_term hx hc (Flag.two_levels hs ht) h g
  rwa [Flag.first_block hs ht] at he

theorem equivalent : allTerms x ↔ StandardRadical.Vanishing hx hc :=
  ⟨maximal_of_all hx hc,all_of_maximal hx hc⟩
end

end FlagRadical
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- FlagCells
section


/-! # Polynomial cells and rational row operations for arbitrary block sizes -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 8000000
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


open BUFM.VectorQuotient FormTests.Rectangle
namespace FlagRadical
open StandardRadical

open FormTests.SplitPhase
namespace Flag
variable (b : Flag.{u} n) {R S : Type u} [CommRing R] [CommRing S]

def array (x : Cells.{u} n → R) : Matrix (Ix.{u} n) (Ix.{u} n) R :=
  Matrix.of fun i j ↦ if b.block i < b.block j then x (i,j) else if i = j then 1 else 0

theorem triangular (x : Cells.{u} n → R) : (b.array x).BlockTriangular b.block := by
  intro i j hj
  have hn : i ≠ j := fun he ↦ (lt_irrefl _ (he ▸ hj : b.block j < b.block j))
  simp [array,not_lt.mpr hj.le,hn]

theorem identity_blocks (x : Cells.{u} n → R) (a : ℕ) :
    (b.array x).toSquareBlock b.block a = 1 := by
  ext i j
  change b.array x i.val j.val = _
  have he : b.block i.val = b.block j.val := i.property.trans j.property.symm
  simp [array,he,Matrix.one_apply,Subtype.val_inj]

theorem determinant (x : Cells.{u} n → R) : (b.array x).det = 1 := by
  rw [(b.triangular x).det]
  exact Finset.prod_eq_one fun a _ ↦ by rw [b.identity_blocks,Matrix.det_one]

def assemble (x : Cells.{u} n → R) : GL (Ix.{u} n) R :=
  unimodular (b.array x) (b.determinant x)

theorem upper_assemble (x : Cells.{u} n → R) : b.upper (b.assemble x) := by
  intro i j h
  change b.array x i j - (1 : Matrix _ _ R) i j = 0
  simp [array,not_lt.mpr h,Matrix.one_apply]

theorem assemble_eq (x : Cells.{u} n → R) {d : GL (Ix.{u} n) R} (hd : b.upper d)
    (he : ∀ i j, b.block i < b.block j → x (i,j) = d.val i j) : b.assemble x = d := by
  apply Units.ext
  ext i j
  change b.array x i j = _
  rcases lt_or_ge (b.block i) (b.block j) with h|h
  · exact (if_pos h : b.array x i j = x (i,j)).trans (he i j h)
  have h₁ : d.val i j = (1 : Matrix _ _ R) i j := sub_eq_zero.mp (hd i j h)
  rw [h₁]
  simp [array,not_lt.mpr h,Matrix.one_apply]

theorem continuous_assemble [TopologicalSpace R] [IsTopologicalRing R] :
    Continuous (b.assemble (R:=R)) := by
  have h : Continuous (b.array (R:=R)) := by
    apply continuous_matrix
    intro i j
    simp only [array,of_apply]
    exact (continuous_apply _).if_const _ continuous_const
  exact Units.continuous_iff.mpr ⟨h,h.matrix_adjugate⟩

variable {b} {i j : Ix.{u} n}

def operation (h : b.block i < b.block j) (x : R) : GL (Ix.{u} n) R :=
  unimodular (transvection i j x)
    (det_transvection_of_ne i j (fun he ↦ h.ne (congrArg b.block he)) x)

theorem upper_operation (h : b.block i < b.block j) (x : R) :
    b.upper (operation h x) := by
  intro k l hkl
  change (transvection i j x - 1) k l = 0
  rw [transvection,add_sub_cancel_left]
  apply Matrix.StdBasisMatrix.apply_of_ne
  rintro ⟨rfl,rfl⟩
  exact (not_lt.mpr hkl) h

theorem operation_map (f : R →+* S) (h : b.block i < b.block j) (x : R) :
    GeneralLinearGroup.map f (operation h x) = operation h (f x) := by
  apply Units.ext
  ext a c
  change f (transvection i j x a c) = transvection i j (f x) a c
  simp [transvection,stdBasisMatrix,one_apply,apply_ite f]

theorem change_entry (h : b.block i < b.block j) (x : R)
    {d : GL (Ix.{u} n) R} (hd : b.upper d) :
    (operation h x * d).val i j = d.val i j + x := by
  change (transvection i j x * d.val) i j = _
  have h₁ : d.val j j = (1 : Matrix _ _ R) j j := sub_eq_zero.mp (hd j j le_rfl)
  rw [transvection_mul_apply_same,h₁,Matrix.one_apply_eq,mul_one]

theorem keep_entry (h : b.block i < b.block j) (x : R)
    {d : GL (Ix.{u} n) R} (hd : b.upper d) {k l : Ix.{u} n}
    (hl : b.block l ≤ b.block j) (hne : (k,l) ≠ (i,j)) :
    (operation h x * d).val k l = d.val k l := by
  change (transvection i j x * d.val) k l = _
  by_cases hk : k = i
  · subst k
    have hn : j ≠ l := fun e ↦ hne (by rw [e])
    have h₁ : d.val j l = (1 : Matrix _ _ R) j l := sub_eq_zero.mp (hd j l hl)
    rw [transvection_mul_apply_same,h₁,Matrix.one_apply_ne hn,mul_zero,add_zero]
  exact transvection_mul_apply_of_ne i j k l hk x _

end Flag

end FlagRadical
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- FlagBoxes
section



/-! # A compact system of representatives for the arithmetic flag quotient -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 8000000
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


open BUFM.VectorQuotient FormTests.Rectangle
namespace FlagRadical
open StandardRadical

namespace Flag
open AdditiveBox FormTests.SplitPhase
variable (b : Flag.{u} n)

def readCell (u : b.over K) (c : Cells.{u} n) : Adeles K :=
  (u.val.1.val c.1 c.2, u.val.2.val c.1 c.2)

def element (x : Cells.{u} n → Adeles K) : b.over K :=
  ⟨(b.assemble (fun i ↦ (x i).1), b.assemble (fun i ↦ (x i).2)),
    b.upper_assemble _,b.upper_assemble _⟩

theorem continuous_element (K : Type u) [Field K] [NumberField K] :
    Continuous (b.element (K:=K)) := by
  apply Continuous.subtype_mk
  exact (b.continuous_assemble.comp (continuous_pi fun i ↦ continuous_fst.comp
    (continuous_apply i))).prodMk
      (b.continuous_assemble.comp (continuous_pi fun i ↦ continuous_snd.comp (continuous_apply i)))

theorem element_eq (x : Cells.{u} n → Adeles K) (u : b.over K)
    (h : ∀ i j, b.block i < b.block j → x (i,j) = b.readCell u (i,j)) : b.element x = u :=
  Subtype.ext (Prod.ext (b.assemble_eq _ u.property.1 (fun i j hij ↦ congrArg Prod.fst (h i j hij)))
    (b.assemble_eq _ u.property.2 (fun i j hij ↦ congrArg Prod.snd (h i j hij))))

def move {i j : Ix.{u} n} (h : b.block i < b.block j) (k : K) : b.overK K :=
  ⟨operation h k,upper_operation h k⟩

theorem new_cell {i j : Ix.{u} n} (h : b.block i < b.block j) (k : K) (u : b.over K) :
    b.readCell (b.diagonalMap K (b.move h k) * u) (i,j) =
      b.readCell u (i,j) + (original K k,adele K k) := by
  change ((GeneralLinearGroup.map (original K) (operation h k) * u.val.1).val i j,
          (GeneralLinearGroup.map (adele K) (operation h k) * u.val.2).val i j) = _
  rw [operation_map,operation_map,change_entry _ _ u.property.1,change_entry _ _ u.property.2]
  rfl

theorem old_cell {i j : Ix.{u} n} (h : b.block i < b.block j) (k : K) (u : b.over K)
    {c : Cells.{u} n} (hl : b.block c.2 ≤ b.block j) (hn : c ≠ (i,j)) :
    b.readCell (b.diagonalMap K (b.move h k) * u) c = b.readCell u c := by
  change ((GeneralLinearGroup.map (original K) (operation h k) * u.val.1).val c.1 c.2,
          (GeneralLinearGroup.map (adele K) (operation h k) * u.val.2).val c.1 c.2) = _
  rw [operation_map,operation_map,keep_entry _ _ u.property.1 hl hn,
      keep_entry _ _ u.property.2 hl hn]
  rfl

/-- Process by increasing column block. Ties may be broken arbitrarily. -/
theorem into_box (u : b.over K) (t : Finset (Cells.{u} n)) :
    ∃ a : b.overK K, ∀ c ∈ t, b.block c.1 < b.block c.2 →
      b.readCell (b.diagonalMap K a * u) c ∈ box K := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    rcases t.eq_empty_or_nonempty with rfl|ht
    · exact ⟨1,by simp⟩
    obtain ⟨⟨i,j⟩,hm,hmax⟩ := t.exists_max_image (fun c ↦ b.block c.2) ht
    obtain ⟨a,ha⟩ := ih _ (Finset.erase_ssubset hm)
    by_cases hij : b.block i < b.block j
    · let v := b.diagonalMap K a * u
      obtain ⟨k,hk⟩ := covers K (b.readCell v (i,j))
      refine ⟨b.move hij k * a,?_⟩
      rw [map_mul,mul_assoc]
      intro c hc hel
      by_cases he : c = (i,j)
      · subst c
        rw [b.new_cell]
        exact hk
      rw [b.old_cell hij k v (hmax c hc) he]
      exact ha c (Finset.mem_erase.mpr ⟨he,hc⟩) hel
    refine ⟨a,fun c hc hl ↦ ha c (Finset.mem_erase.mpr ⟨?_,hc⟩) hl⟩
    rintro rfl
    exact hij hl

theorem compact_quotient (K : Type u) [Field K] [NumberField K] :
    CompactSpace (b.quotient K) := by
  let F : (Cells.{u} n → Adeles K) → b.quotient K := b.project ∘ b.element
  have hf : Continuous F := (b.project_continuous K).comp (b.continuous_element K)
  let C := Set.univ.pi (fun _ : Cells.{u} n ↦ box K)
  have hC : IsCompact C := isCompact_univ_pi (fun _ ↦ compact_box K)
  have he : F '' C = Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    obtain ⟨u,rfl⟩ := b.project_surjective K t
    obtain ⟨a,ha⟩ := b.into_box u Finset.univ
    let v := b.diagonalMap K a * u
    obtain ⟨k,hk⟩ := covers K 0
    let x (c : Cells.{u} n) := if b.block c.1 < b.block c.2 then b.readCell v c
      else (0:Adeles K) + (original K k,adele K k)
    refine ⟨x,?_,?_⟩
    · intro c _
      unfold x
      split
      · exact ha c (Finset.mem_univ c) ‹_›
      exact hk
    change b.project (b.element x) = b.project u
    rw [b.element_eq x v (fun i j h ↦ if_pos h)]
    exact b.project_left a u
  exact isCompact_univ_iff.mp (he ▸ hC.image hf : IsCompact Set.univ)
end Flag

end FlagRadical
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- FlagHausdorff
section


/-! # Isolation of the rational group and separation of the quotient -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 8000000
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


open BUFM.VectorQuotient FormTests.Rectangle
namespace FlagRadical
open StandardRadical

open AdditiveBox
namespace Flag
variable (b : Flag.{u} n)

def entry (i j : Ix.{u} n) (x : b.lattice K) : Adeles K :=
  ((x.val.val.1.val-1) i j,(x.val.val.2.val-1) i j)

theorem continuous_entry (i j : Ix.{u} n) : Continuous (b.entry (K:=K) i j) := by
  have h : Continuous (fun x : b.lattice K ↦ x.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  exact (((Units.continuous_val.comp h.fst).sub continuous_const).matrix_elem i j).prodMk
    (((Units.continuous_val.comp h.snd).sub continuous_const).matrix_elem i j)

theorem entry_of_rational (x : b.lattice K) (a : b.overK K)
    (ha : b.diagonalMap K a = x.val) (i j : Ix.{u} n) :
    b.entry i j x = AdditiveBox.diag K ((a.val.val-1) i j) := by
  unfold entry
  rw [← ha]
  change (original K (a.val.val i j) - (1 : Matrix _ _ (realRing K)) i j,
    adele K (a.val.val i j) - (1 : Matrix _ _ (CuspidalModel.FiniteRing K)) i j) =
    (original K ((a.val.val-1) i j),adele K ((a.val.val-1) i j))
  simp only [Matrix.sub_apply,map_sub,Matrix.one_apply,apply_ite (original K),apply_ite (adele K),map_zero,map_one]

theorem isolated (K : Type u) [Field K] [NumberField K] :
    DiscreteTopology (b.lattice K) := by
  apply discreteTopology_iff_isOpen_singleton_one.mpr
  have he : {x : b.lattice K | ∀ i j, b.entry i j x ∈ small K} = {1} := by
    ext x
    change (∀ i j, b.entry i j x ∈ small K) ↔ x = 1
    constructor
    · intro hx
      obtain ⟨a,ha⟩ := x.property
      have he : a = 1 := by
        apply Subtype.ext
        apply Units.ext
        ext i j
        have ht := hx i j
        rw [b.entry_of_rational x a ha] at ht
        exact sub_eq_zero.mp (no_small ht)
      apply Subtype.ext
      rw [← ha,he,map_one]
      rfl
    rintro rfl i j
    rw [b.entry_of_rational (1 : b.lattice K) 1 (map_one _)]
    change AdditiveBox.diag K (((1 : Matrix (Ix.{u} n) (Ix.{u} n) K)-1) i j) ∈ small K
    rw [sub_self,Matrix.zero_apply,map_zero]
    exact small_zero K
  rw [← he]
  simp only [Set.setOf_forall]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
    (small_open K).preimage (b.continuous_entry i j)

theorem separated {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : Subgroup G) (h : IsClosed (H : Set G)) : T2Space (G ⧸ H) := by
  have he : IsOpenQuotientMap (QuotientGroup.mk : G → G ⧸ H) :=
    QuotientGroup.isOpenQuotientMap_mk
  apply t2_iff_isClosed_diagonal.mpr
  apply (he.prodMap he).isQuotientMap.isClosed_preimage.mp
  have eq : (Prod.map (QuotientGroup.mk (s:=H)) (QuotientGroup.mk (s:=H))) ⁻¹'
      Set.diagonal (G ⧸ H) = (fun x : G × G ↦ x.1⁻¹ * x.2) ⁻¹' (H : Set G) := by
    ext x
    exact QuotientGroup.eq
  rw [eq]
  exact h.preimage (continuous_fst.inv.mul continuous_snd)

theorem hausdorff (K : Type u) [Field K] [NumberField K] : T2Space (b.quotient K) := by
  letI := b.isolated K
  exact separated (b.lattice K) Subgroup.isClosed_of_discrete
end Flag

end FlagRadical
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- FlagIntegrals
section




/-! # Normalized invariant measures on the arithmetic quotient -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 8000000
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


open BUFM.VectorQuotient FormTests.Rectangle
namespace FlagRadical
open StandardRadical

namespace Flag
open OrbitMean
variable (b : Flag.{u} n)

def includeFirst (j : Points b.start K) : b.over K :=
  ⟨push b.start j,b.includes j⟩

theorem include_add (i j : Points b.start K) :
    b.includeFirst (i+j) = b.includeFirst i * b.includeFirst j :=
  Subtype.ext (StandardRadical.plus b.start i j)

theorem include_zero (K : Type u) [Field K] [NumberField K] :
    b.includeFirst (K:=K) 0 = 1 := by
  have he := b.include_add (K:=K) 0 0
  rw [add_zero] at he
  apply mul_left_cancel (a:=b.includeFirst (K:=K) 0)
  rw [← he,mul_one]

/-- Right translation on the left quotient is left translation by the
inverse on our right coset model. -/
def right (u : b.over K) (t : b.quotient K) := u⁻¹ • t

theorem right_project (u v : b.over K) : b.right v (b.project u) = b.project (u*v) := by
  rw [project,project,_root_.mul_inv_rev]
  rfl

def firstAction (K : Type u) [Field K] [NumberField K] :
    OrbitMean.Action (Points b.start K) (b.quotient K) where
  act i := b.right (b.includeFirst i)
  cont _ := continuous_const.smul continuous_id
  zero t := by rw [b.include_zero,right,inv_one,one_smul]
  add i j t := by
    unfold right
    rw [add_comm,b.include_add,_root_.mul_inv_rev,MulAction.mul_smul]

instance space (K : Type u) [Field K] [NumberField K] :
    MeasurableSpace (b.quotient K) := borel (b.quotient K)
instance spaceBorel (K : Type u) [Field K] [NumberField K] :
    BorelSpace (b.quotient K) := ⟨rfl⟩

def invariant (μ : Measure (b.quotient K)) : Prop :=
  ∀ u : b.over K, MeasurePreserving (b.right u) μ μ

def extend (u : Point K n) : b.quotient K :=
  if h : b.member u then b.project ⟨u,h⟩ else b.project 1

theorem on_group (u : b.over K) : b.extend u.val = b.project u :=
  dif_pos u.property

def arithmetic (μ : Measure (b.quotient K)) [IsProbabilityMeasure μ]
    (hi : b.invariant μ) : Presentation b K where
  T := b.quotient K
  topology := inferInstanceAs (TopologicalSpace (b.quotient K))
  compact := b.compact_quotient K
  sep := b.hausdorff K
  countable := b.space_countable K
  meas := borel (b.quotient K)
  borel := ⟨rfl⟩
  μ := μ
  prob := inferInstanceAs (IsProbabilityMeasure μ)
  action := b.firstAction K
  invariant j := hi (b.includeFirst j)
  q := b.extend
  onto t := by
    obtain ⟨u,rfl⟩ := b.project_surjective K t
    exact ⟨u.val,u.property,b.on_group u⟩
  right u hu j := by
    let v : b.over K := ⟨u,hu⟩
    change b.right (b.includeFirst j) (b.extend v.val) =
      b.extend (v * b.includeFirst j).val
    rw [b.on_group,b.on_group,b.right_project]

def representative (t : b.quotient K) : b.over K :=
  (b.project_surjective K t).choose

theorem representative_eq (t : b.quotient K) : b.project (b.representative t) = t :=
  (b.project_surjective K t).choose_spec

variable (a : GL (Ix.{u} n) K) (x : Form K n) (g : Point K n)

def integrand (t : b.quotient K) : ℂ :=
  (value x (rational a * (b.representative t).val * (rational a)⁻¹ * g)).down

theorem value_on_coset (hx : Left x) (u : b.over K) :
    b.integrand a x g (b.project u) =
      (value x (rational a * u.val * (rational a)⁻¹ * g)).down := by
  obtain ⟨d,hd⟩ := (b.project_eq _ u).mp (b.representative_eq (b.project u))
  unfold integrand
  rw [← hd,Subgroup.coe_mul]
  change (value x (rational a * (rational d.val * u.val) * (rational a)⁻¹ * g)).down = _
  simp only [mul_assoc]
  rw [hx,hx,hx]

theorem integrand_continuous (hx : Left x) (hc : Continuous (FormTests.eval x)) :
    Continuous (b.integrand a x g) := by
  apply (QuotientGroup.isQuotientMap_mk (b.lattice K)).continuous_iff.mpr
  have he : b.integrand a x g ∘ (QuotientGroup.mk : b.over K → b.quotient K) =
      fun u : b.over K ↦ FormTests.eval x (rational a * u⁻¹.val * (rational a)⁻¹ * g) := by
    funext u
    have h := b.value_on_coset a x g hx u⁻¹
    rw [project,inv_inv] at h
    exact h
  rw [he]
  exact hc.comp (((continuous_const.mul (continuous_subtype_val.comp
    continuous_inv)).mul continuous_const).mul continuous_const)

def integral (μ : Measure (b.quotient K)) : ℂ :=
  ∫ t, b.integrand a x g t ∂μ

theorem vanishes (hx : Left x) (hc : Continuous (FormTests.eval x)) (h : allTerms x)
    (μ : Measure (b.quotient K)) [IsProbabilityMeasure μ] (hi : b.invariant μ) :
    b.integral a x g μ = 0 := by
  let P := b.arithmetic μ hi
  let f : C(P.T,ℂ) := ⟨b.integrand a x g,b.integrand_continuous a x g hx hc⟩
  apply h b P a g f
  intro u hu
  let v : b.over K := ⟨u,hu⟩
  change b.integrand a x g (b.extend v.val) = _
  rw [b.on_group]
  exact b.value_on_coset a x g hx v

end Flag

def arithmeticTerms (x : Form K n) : Prop :=
  ∀ (b : Flag.{u} n) (a : GL (Ix.{u} n) K) (g : Point K n)
    (μ : Measure (b.quotient K)) [IsProbabilityMeasure μ], b.invariant μ →
    b.integral a x g μ = 0

theorem arithmetic_of_all {x : Form K n} (hx : Left x) (hc : Continuous (FormTests.eval x))
    (h : allTerms x) : arithmeticTerms x :=
  fun b a g μ _ hi ↦ b.vanishes a x g hx hc h μ hi

end FlagRadical
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end


-- FlagCommutators
section


/-! # The filtration of a flag radical by the distance above the block diagonal -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 8000000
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


open BUFM.VectorQuotient FormTests.Rectangle
namespace FlagRadical
open StandardRadical

namespace Flag
variable (b : Flag.{u} n) {R : Type u} [CommRing R]

def gap (r : ℕ) (M : Matrix (Ix.{u} n) (Ix.{u} n) R) : Prop :=
  ∀ i j, b.block j ≤ b.block i + r → M i j = 0

def deep (r : ℕ) : Set (b.over K) :=
  {x | b.gap r (x.val.1.val - 1) ∧ b.gap r (x.val.2.val - 1)}

theorem deep_zero (K : Type u) [Field K] [NumberField K] :
    b.deep (K:=K) 0 = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  exact x.property

theorem step (r : ℕ) : b.deep (K:=K) (r+1) ⊆ b.deep r :=
  fun _ hx ↦ ⟨fun i j hj ↦ hx.1 i j (hj.trans (Nat.le_succ _)),
    fun i j hj ↦ hx.2 i j (hj.trans (Nat.le_succ _))⟩

theorem ends (K : Type u) [Field K] [NumberField K] :
    ∃ r, ∀ x ∈ b.deep (K:=K) r, x = 1 := by
  let r := Finset.univ.sup b.block
  have ht (i j) : b.block j ≤ b.block i + r :=
    (Finset.le_sup (f:=b.block) (Finset.mem_univ j)).trans (Nat.le_add_left _ _)
  refine ⟨r,fun x hx ↦ ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    apply Matrix.ext
    intro i j
    exact sub_eq_zero.mp (hx.1 i j (ht i j))
  · apply Units.ext
    apply Matrix.ext
    intro i j
    exact sub_eq_zero.mp (hx.2 i j (ht i j))

variable {r : ℕ} {A B : Matrix (Ix.{u} n) (Ix.{u} n) R}
  {a d : GL (Ix.{u} n) R}

theorem increase (ha : b.gap r A) (hb : b.gap 0 B) : b.gap (r+1) (A * B) := by
  intro i j h
  rw [mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  rcases le_or_gt (b.block k) (b.block i + r) with he|he
  · rw [ha i k he,zero_mul]
  · have hj : b.block j ≤ b.block k := by omega
    rw [hb k j hj,mul_zero]

theorem preserve_gap (ha : b.upper a) (hb : b.gap r B) : b.gap r (a.val * B) := by
  intro i j h
  rw [mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  rcases le_or_gt (b.block i) (b.block k) with he|he
  · rw [hb k j (h.trans (Nat.add_le_add_right he r)),mul_zero]
  have hz : a.val i k = (1 : Matrix _ _ R) i k := sub_eq_zero.mp (ha i k he.le)
  rw [hz,Matrix.one_apply_ne (fun e ↦ he.ne (congrArg b.block e.symm)),zero_mul]

theorem commutator_gap (ha : b.upper a) (hd : b.upper d)
    (ha' : b.gap r (a.val-1)) (hd' : b.gap r (d.val-1)) :
    b.gap (r+1) (((d*a)⁻¹*(a*d)).val-1) := by
  have he : ((d*a)⁻¹*(a*d)).val-1 =
      (d*a)⁻¹.val * ((a.val-1)*(d.val-1) - (d.val-1)*(a.val-1)) := by
    have hh : (a.val-1)*(d.val-1) - (d.val-1)*(a.val-1) = (a*d).val - (d*a).val := by
      simp only [sub_mul,mul_sub,mul_one,one_mul,Units.val_mul]
      abel
    rw [hh,mul_sub,Units.inv_mul,Units.val_mul (d*a)⁻¹]
  rw [he]
  apply b.preserve_gap (b.upper_inv (b.product hd ha))
  have h₁ := b.increase ha' (show b.gap 0 (d.val-1) from hd)
  have h₂ := b.increase hd' (show b.gap 0 (a.val-1) from ha)
  intro i j h
  rw [Matrix.sub_apply,h₁ i j h,h₂ i j h,sub_self]

theorem commute_mod (r : ℕ) (x y : b.over K) (hx : x ∈ b.deep r) (hy : y ∈ b.deep r) :
    ∃ z ∈ b.deep (K:=K) (r+1), x*y = y*x*z := by
  refine ⟨(y*x)⁻¹*(x*y),⟨?_,?_⟩,(mul_inv_cancel_left _ _).symm⟩
  · exact b.commutator_gap x.property.1 y.property.1 hx.1 hy.1
  · exact b.commutator_gap x.property.2 y.property.2 hx.2 hy.2

end Flag

end FlagRadical
end Adelic
end CuspidalModel
end Published
end BUFM.PositiveBG
end

end
