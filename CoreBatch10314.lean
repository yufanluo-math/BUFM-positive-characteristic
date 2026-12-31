import CoreBatch10282
import Mathlib.NumberTheory.Padics.PadicNumbers
import CoreBatch00247
import CoreBatch10273
import CoreBatch00288
import CoreBatch00496


-- Positive.SemilinearFermatLines
section




/-! # A single semilinear Frobenius on the rational Fermat character basis -/
noncomputable section
namespace BUFM.PositiveBG.AtCoefficient.Origin
open Jacquet Periods.Weil Finset Matrix Module
open scoped Classical
universe u
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 3800000

variable {K E S I : Type u} [Field K] [Field E] [Fintype S] [Fintype I] [DecidableEq I]
    {q : ℕ} {ν : Slope E q} {z : I → E} {b : S → I → ℤ}

/-- Coordinates at the origin. In the application the auxiliary prime
splits the character group. Frobenius therefore acts semilinearly on
each character line before any coefficient extension. -/
structure RationalFermat (p : ℕ) [Fact p.Prime] (ν : Slope E q) (z : I → E) (b : S → I → ℤ) where
  K : Type u
  [field : Field K]
  [scalars : Algebra ℚ_[p] K]
  [finite : Module.Finite ℚ_[p] K]
  i : K →+* E
  σ : K ≃ₐ[ℚ_[p]] K
  c : I → K
  nz : ∀ j, c j ≠ 0
  f : ℕ
  dimension : Module.finrank ℚ_[p] K = f
  positive : 0 < f
  residue : q = p ^ f
  order : ∀ x, σ^[f] x = x

attribute [instance] RationalFermat.field RationalFermat.scalars RationalFermat.finite

variable {p : ℕ} [Fact p.Prime]
namespace RationalFermat
variable (D : RationalFermat p ν z b)

def φ (x : I → D.K) (i : I) : D.K := D.c i * D.σ (x i)

def multiplier : ℕ → I → D.K
  | 0 => fun _ ↦ 1
  | m+1 => fun i ↦ D.c i * D.σ (multiplier m i)

omit [Fintype I] [DecidableEq I] [Fintype S]
theorem iterate (m : ℕ) (x : I → D.K) (i : I) :
    D.φ^[m] x i = D.multiplier m i * D.σ^[m] (x i) := by
  induction m with
  | zero => rw [Function.iterate_zero_apply,Function.iterate_zero_apply,multiplier,one_mul]
  | succ m ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',φ,ih,map_mul,
      multiplier,mul_assoc]

theorem acts (x : I → D.K) (i : I) :
    D.φ^[D.f] x i = D.multiplier D.f i * x i := by
  rw [D.iterate,D.order]

end RationalFermat

end BUFM.PositiveBG.AtCoefficient.Origin

end
end


-- Positive.LinearFermatPower
section


/-! # The Newton number of a subobject from the linear power of Frobenius -/
noncomputable section
namespace BUFM.PositiveBG.AtCoefficient.Origin
open Jacquet Periods.Weil Finset Matrix Module
open scoped Classical
universe u
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 3800000

variable {K E S I : Type u} [Field K] [Field E] [Fintype S] [Fintype I] [DecidableEq I]
    {q : ℕ} {ν : Slope E q} {z : I → E} {b : S → I → ℤ}

variable {p : ℕ} [Fact p.Prime]
namespace RationalFermat
variable (D : RationalFermat p ν z b)

def stable (U : Submodule D.K (I → D.K)) := ∀ x ∈ U, D.φ x ∈ U

def linear : Module.End D.K (I → D.K) :=
  Matrix.toLin' (diagonal (D.multiplier D.f))

omit [Fintype S] in
theorem linear_eval (x : I → D.K) (i : I) :
    D.linear x i = D.multiplier D.f i * x i := by
  rw [linear,Matrix.toLin'_apply,mulVec_diagonal]

omit [Fintype S] in
theorem power : ⇑D.linear = D.φ^[D.f] := by
  funext x i
  rw [D.linear_eval,D.acts]

omit [Fintype I] [DecidableEq I] [Fintype S] in
theorem axes_stable (A : Finset I) : D.stable (axes D.K A) := by
  intro x hx i hi
  rw [φ,hx _ hi,map_zero,mul_zero]

omit [Fintype S] in
theorem stable_power {U : Submodule D.K (I → D.K)} (h : D.stable U) :
    ∀ x ∈ U, D.linear x ∈ U := by
  intro x hx
  rw [D.power]
  exact Set.MapsTo.iterate (show Set.MapsTo D.φ (U : Set (I → D.K)) U from h) D.f hx

def newtonNumber (U : Submodule D.K (I → D.K)) : ℚ :=
  if h : D.stable U then
    (Fintype.card S : ℚ) * ν.val (D.i (LinearMap.det (D.linear.restrict (D.stable_power h))))
  else 0

end RationalFermat

end BUFM.PositiveBG.AtCoefficient.Origin

end
end


-- Positive.FermatComparisonAtZero
section


/-! # Weak admissibility of the full rational fibre suffices at the Fermat point -/
noncomputable section
namespace BUFM.PositiveBG.AtCoefficient.Origin
open Jacquet Periods.Weil Finset Matrix Module
open scoped Classical
universe u
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 3800000

variable {K E S I : Type u} [Field K] [Field E] [Fintype S] [Fintype I] [DecidableEq I]
    {q : ℕ} {ν : Slope E q} {z : I → E} {b : S → I → ℤ}

variable {p : ℕ} [Fact p.Prime]
namespace RationalFermat
variable (D : RationalFermat p ν z b)

def object : Underlying.{u} where
  K := D.K
  D := I → D.K
  frob := D.φ
  monodromy := 0
  tH := hodgeNumber b
  tN := D.newtonNumber

def agrees : Prop := ∀ i, D.i (D.multiplier D.f i) = z i

theorem stable_axes (A : Finset I) : D.object.Stable (axes D.K A) :=
  ⟨D.axes_stable A,fun _ _ ↦ (axes D.K A).zero_mem⟩

theorem newton_axes (he : D.agrees) (A : Finset I) :
    D.object.tN (axes D.K A) =
      Fintype.card S * ν.val (diagonal (fun i : A ↦ z i.val)).det := by
  change D.newtonNumber (axes D.K A) = _
  rw [newtonNumber,dif_pos (D.axes_stable A),
    mapped_determinant A D.linear _ _ D.linear_eval D.i he]

def from_whole (hc : D.agrees) (hw : D.object.WeaklyAdmissible ⊤) : Object ν z b where
  Y := D.object
  weak := hw
  block := axes D.K
  full := all_axes
  stable := D.stable_axes
  hodge := hodge_axes
  newton := D.newton_axes hc

end RationalFermat

/-- At the origin the comparison supplies the rational Frobenius and
the weak admissibility of the whole filtered module. -/
structure Whole (p : ℕ) [Fact p.Prime] (ν : Slope E q) (z : I → E) (b : S → I → ℤ) where
  D : RationalFermat p ν z b
  identification : D.agrees
  weak : D.object.WeaklyAdmissible ⊤

def Whole.blocks {p : ℕ} [Fact p.Prime] (W : Whole p ν z b) : Object ν z b :=
  W.D.from_whole W.identification W.weak

end BUFM.PositiveBG.AtCoefficient.Origin

end
end


-- Positive.TheHodgeFiltrationInOrderedPivotCoordinates
section



/-! # Hodge filtrations in coordinates ordered by decreasing weight -/
noncomputable section
namespace BUFM.PositiveBG.AtCoefficient.Origin
open Jacquet Periods.Weil Finset Matrix Module
open scoped Classical
universe u
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 3800000

variable {K E S I : Type u} [Field K] [Field E] [Fintype S] [Fintype I]
    {q : ℕ} {ν : Slope E q} {z : I → E} {b : S → I → ℤ}

variable {p : ℕ} [Fact p.Prime]
open Isobaric.Chamber
namespace OrderedLines
variable [LinearOrder I] {d : I → ℤ} {U : Submodule K (I → K)}

theorem filtered_pivots (hd : Antitone d) (U : Submodule K (I → K)) (j : ℤ) :
    pivots (U ⊓ level K d j) = (pivots U).filter (fun i ↦ j ≤ d i) := by
  ext i
  rw [mem_filter,at_pivot,at_pivot]
  constructor
  · rintro ⟨x,⟨hu,hx⟩,hi⟩
    refine ⟨⟨x,hu,hi⟩,?_⟩
    by_contra hn
    exact hi.1 (hx i (fun h ↦ hn (mem_filter.mp h).2))
  · rintro ⟨⟨x,hu,hi⟩,hdj⟩
    refine ⟨x,⟨hu,?_⟩,hi⟩
    intro l hl
    exact hi.2 l (lt_of_not_ge (fun h ↦ hl (mem_filter.mpr ⟨mem_univ _,hdj.trans (hd h)⟩)))

theorem depth_pivots (hd : Antitone d) (U : Submodule K (I → K)) (j : ℤ) :
    depth d U j = depth d (axes K (pivots U)) j := by
  rw [depth,depth,Isobaric.Chamber.dimension,filtered_pivots hd,cut,axes_rank]

theorem hodge_pivots (hb : ∀ s, Antitone (b s)) (U : Submodule K (I → K)) :
    hodgeNumber b U = hodgeNumber b (axes K (pivots U)) := by
  unfold hodgeNumber
  refine sum_congr rfl fun s _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [multiplicity,multiplicity,depth_pivots (hb s) U,depth_pivots (hb s) U]

end OrderedLines
end BUFM.PositiveBG.AtCoefficient.Origin

end
end


-- Positive.TheNewtonNumberFromTheSamePivotCoordinates
section


/-! # The determinant of Frobenius in the same pivot coordinates -/
noncomputable section
namespace BUFM.PositiveBG.AtCoefficient.Origin
open Jacquet Periods.Weil Finset Matrix Module
open scoped Classical
universe u
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 3800000

variable {K E S I : Type u} [Field K] [Field E] [Fintype S] [Fintype I]
    {q : ℕ} {ν : Slope E q} {z : I → E} {b : S → I → ℤ}

variable {p : ℕ} [Fact p.Prime]
open Isobaric.Chamber
namespace OrderedLines
variable [LinearOrder I] {d : I → ℤ} {U : Submodule K (I → K)}


theorem determinant (U : Submodule K (I → K)) (t : Module.End K (I → K))
    (h : ∀ x ∈ U, t x ∈ U)
    (c : I → K) (hc : ∀ x i, t x i = c i * x i) :
    LinearMap.det (t.restrict h) = (diagonal (fun i : pivots U ↦ c i.val)).det := by
  let e := identify U
  have he : e.toLinearMap ∘ₗ (t.restrict h) ∘ₗ e.symm.toLinearMap =
      Matrix.toLin' (diagonal (fun i : pivots U ↦ c i.val)) := by
    apply LinearMap.ext
    intro y
    ext i
    rw [Matrix.toLin'_apply,mulVec_diagonal]
    change t (e.symm y).val i.val = _
    rw [hc]
    exact congrArg (fun z ↦ c i.val * z) (congrFun (e.apply_symm_apply y) i)
  rw [← LinearMap.det_conj _ e,he,LinearMap.det_toLin']

theorem newton_pivots (D : RationalFermat p ν z b)
    (U : Submodule D.K (I → D.K)) (h : D.stable U) :
    D.newtonNumber U = D.newtonNumber (axes D.K (pivots U)) := by
  rw [RationalFermat.newtonNumber,dif_pos h,RationalFermat.newtonNumber,
      dif_pos (D.axes_stable _),determinant U D.linear _ _ D.linear_eval,
      determinant_on_axes _ D.linear _ _ D.linear_eval]

end OrderedLines
end BUFM.PositiveBG.AtCoefficient.Origin

end
end


-- Positive.ExactAdmissibilityOnEveryStableSubspaceOfASplitFermatCrystal
section


/-! # Equality of the two degrees on every stable subspace of a split crystal -/
noncomputable section
namespace BUFM.PositiveBG.AtCoefficient.Origin
open Jacquet Periods.Weil Finset Matrix Module
open scoped Classical
universe u
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 3800000

variable {K E S I : Type u} [Field K] [Field E] [Fintype S] [Fintype I]
    {q : ℕ} {ν : Slope E q} {z : I → E} {b : S → I → ℤ}

variable {p : ℕ} [Fact p.Prime]
open Isobaric.Chamber
namespace OrderedLines
variable [LinearOrder I] {d : I → ℤ} {U : Submodule K (I → K)}


theorem balance (D : RationalFermat p ν z b) (ha : D.agrees)
    (hz : ∀ i, z i ≠ 0) (hb : ∀ s, Antitone (b s))
    (he : ∀ s i, ν.val (z i) = (b s i : ℚ))
    (U : Submodule D.K (I → D.K)) (h : D.stable U) :
    hodgeNumber b U = D.newtonNumber U := by
  rw [hodge_pivots hb,newton_pivots D U h,hodge_axes]
  change _ = D.object.tN (axes D.K (pivots U))
  rw [D.newton_axes ha,by_determinant ν hz,← nsmul_eq_mul,← card_univ,← sum_const]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [by_degree]
  exact sum_congr rfl (fun i _ ↦ (he s i).symm)

theorem weak (D : RationalFermat p ν z b) (ha : D.agrees)
    (hz : ∀ i, z i ≠ 0) (hb : ∀ s, Antitone (b s))
    (he : ∀ s i, ν.val (z i) = (b s i : ℚ)) :
    D.object.WeaklyAdmissible ⊤ := by
  have hf : D.stable ⊤ := fun _ _ ↦ Submodule.mem_top
  refine ⟨⟨hf,fun _ _ ↦ Submodule.mem_top⟩,balance D ha hz hb he ⊤ hf,?_⟩
  intro U _ h
  exact (balance D ha hz hb he U h.1).le

end OrderedLines
end BUFM.PositiveBG.AtCoefficient.Origin

end
end


-- Positive.OrderingTheSplitLinesByTheirFrobeniusValues
section


/-! # Ordering a finite family by rational Frobenius values -/
noncomputable section
namespace BUFM.PositiveBG.AtCoefficient.Origin
open Jacquet Periods.Weil Finset Matrix Module
open scoped Classical
universe u
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 3800000

variable {K E S I : Type u} [Field K] [Field E] [Fintype S] [Fintype I]
    {q : ℕ} {ν : Slope E q} {z : I → E} {b : S → I → ℤ}

variable {p : ℕ} [Fact p.Prime]
open Isobaric.Chamber
namespace OrderedLines

theorem decreasing (t : I → ℚ) :
    ∃ o : LinearOrder I, @Antitone I ℚ o.toPreorder _ t := by
  let f : I → Lex (ℚ × Fin (Fintype.card I)) :=
    fun i ↦ toLex (-t i,Fintype.equivFin I i)
  have hf : Function.Injective f := by
    intro i j he
    exact (Fintype.equivFin I).injective (congrArg (fun x ↦ (ofLex x).2) he)
  refine ⟨LinearOrder.lift' f hf,?_⟩
  intro i j hij
  exact neg_le_neg_iff.mp (Prod.Lex.monotone_fst (f i) (f j) hij)

theorem all_lines [dd : DecidableEq I] (D : RationalFermat p ν z b) (ha : D.agrees)
    (hz : ∀ i, z i ≠ 0) (he : ∀ s i, ν.val (z i) = (b s i : ℚ)) :
    D.object.WeaklyAdmissible ⊤ := by
  obtain ⟨o,ho⟩ := decreasing (fun i ↦ ν.val (z i))
  have hb : ∀ s, Antitone (b s) := by
    intro s i j hij
    have h : ν.val (z j) ≤ ν.val (z i) := ho hij
    rw [he s,he s] at h
    exact_mod_cast h
  have h := weak D ha hz hb he
  have hd : o.toDecidableEq = dd := Subsingleton.elim _ _
  rw [hd] at h
  exact h

end OrderedLines
end BUFM.PositiveBG.AtCoefficient.Origin

end
end


-- Positive.NormalizingTheEigenvalueOfARationalCrystallineCharacter
section




/-! # The valuation of the power of a rank one crystalline Frobenius -/
noncomputable section
namespace BUFM.PositiveBG.AtCoefficient.Origin
open Jacquet Periods.Weil Finset Matrix Module
open scoped Classical
universe u
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 3800000

variable {K E S I : Type u} [Field K] [Field E] [Fintype S] [Fintype I]
    {q : ℕ} {ν : Slope E q} {z : I → E} {b : S → I → ℤ}

variable {p : ℕ} [Fact p.Prime]
open Isobaric.Chamber
namespace OrderedLines

theorem unit_part (a : ℚ_[p]) (ha : a ≠ 0) :
    ∃ u : ℚ_[p], ‖u‖ = 1 ∧ a = u * (p:ℚ_[p])^a.valuation := by
  let x := (p:ℚ_[p])^a.valuation
  have hp : (p:ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hn : x ≠ 0 := zpow_ne_zero _ hp
  refine ⟨a / x,?_,(div_mul_cancel₀ a hn).symm⟩
  rw [norm_div,div_eq_one_iff_eq (norm_ne_zero_iff.mpr hn),
    Padic.norm_eq_zpow_neg_valuation ha,Padic.norm_eq_zpow_neg_valuation hn]
  dsimp only [x]
  rw [Padic.valuation_zpow,Padic.valuation_p,mul_one]

theorem normalized_value (ν : Slope E q) (i : ℚ_[p] →+* E)
    (hu : ∀ u : ℚ_[p], ‖u‖ = 1 → ν.val (i u) = 0) {f : ℕ} (hq : q = p^f)
    (a : ℚ_[p]) (ha : a ≠ 0) :
    ν.val (i (a^f)) = (a.valuation : ℚ) := by
  obtain ⟨u,h₁,he⟩ := unit_part a ha
  have hn : i u ≠ 0 := (map_ne_zero_iff _ i.injective).mpr
    (norm_ne_zero_iff.mp (h₁ ▸ one_ne_zero))
  have hq' : (q : E) = (p:E)^f := by rw [hq,Nat.cast_pow]
  have hid : i (a^f) = (i u)^f * (q:E)^a.valuation := by
    calc
      _ = i ((u * (p:ℚ_[p])^a.valuation)^f) := congrArg (fun x ↦ i (x^f)) he
      _ = _ := by
        rw [mul_pow,map_mul,map_pow,map_pow,map_zpow₀,map_natCast,hq',
          ← zpow_natCast ((p:E)^a.valuation),← zpow_mul,mul_comm a.valuation,zpow_mul,zpow_natCast]
  rw [hid,ν.product _ _ (pow_ne_zero f hn) (zpow_ne_zero _ ν.residue),
      Splitting.Spectral.valuation_power ν hn,hu _ h₁,mul_zero,zero_add,slope_zpow]

end OrderedLines
end BUFM.PositiveBG.AtCoefficient.Origin

end
end


-- Positive.TheRankOneDataOverThePrimeFieldAtTheFermatPoint
section


/-! # One rational crystalline character for each Fermat line -/
noncomputable section
namespace BUFM.PositiveBG.AtCoefficient.Origin
open Jacquet Periods.Weil Finset Matrix Module
open scoped Classical
universe u
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 3800000

variable {K E S I : Type u} [Field K] [Field E]
    {q : ℕ} {ν : Slope E q} {z : I → E} {b : S → I → ℤ}

variable {p : ℕ} [Fact p.Prime]
open Isobaric.Chamber

structure PrimeLines (p : ℕ) [Fact p.Prime] (ν : Slope E q) (z : I → E) (w : I → ℤ) where
  K : Type u
  [field : Field K]
  [scalars : Algebra ℚ_[p] K]
  [finite : Module.Finite ℚ_[p] K]
  i : K →+* E
  σ : K ≃ₐ[ℚ_[p]] K
  f : ℕ
  dimension : Module.finrank ℚ_[p] K = f
  positive : 0 < f
  residue : q = p ^ f
  order : ∀ x, σ^[f] x = x
  units : ∀ u : ℚ_[p], ‖u‖ = 1 → ν.val (i (algebraMap ℚ_[p] K u)) = 0
  a : I → ℚ_[p]
  nz : ∀ j, a j ≠ 0
  degree : ∀ j, (a j).valuation = w j
  extension : ∀ j, i (algebraMap ℚ_[p] K (a j ^ f)) = z j

attribute [instance] PrimeLines.field PrimeLines.scalars PrimeLines.finite

namespace PrimeLines
variable {w : I → ℤ} (R : PrimeLines p ν z w)

def rational (b : S → I → ℤ) : RationalFermat p ν z b where
  K := R.K
  i := R.i
  σ := R.σ
  c j := algebraMap ℚ_[p] R.K (R.a j)
  nz j := (map_ne_zero_iff _ (algebraMap ℚ_[p] R.K).injective).mpr (R.nz j)
  f := R.f
  dimension := R.dimension
  positive := R.positive
  residue := R.residue
  order := R.order

theorem multiplier (b : S → I → ℤ) (n : ℕ) (j : I) :
    (R.rational b).multiplier n j = algebraMap ℚ_[p] R.K (R.a j ^ n) := by
  induction n with
  | zero => rw [RationalFermat.multiplier,pow_zero,map_one]
  | succ n ih =>
    simp only [RationalFermat.multiplier,ih,pow_succ',map_mul]
    exact congrArg (fun x ↦ algebraMap ℚ_[p] R.K (R.a j) * x) (R.σ.commutes _)

theorem agrees (b : S → I → ℤ) : (R.rational b).agrees := by
  intro j
  rw [R.multiplier]
  exact R.extension j

end PrimeLines
end BUFM.PositiveBG.AtCoefficient.Origin

end
end


-- Positive.AFilteredVectorSpaceSplitByTheFermatCharacters
section


/-! # The rational filtration split by the Fermat characters -/
noncomputable section
namespace BUFM.PositiveBG.AtCoefficient.Origin.PrimeFiltration
open Matrix Module Finset
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000
variable {p : ℕ} [Fact p.Prime] {I J : Type u} [Fintype I] [Fintype J]
    {w : I → ℤ} {a : I → ℚ_[p]} {h : ℕ}

def step (p : ℕ) [Fact p.Prime] (w : I → ℤ) (j : ℤ) : Submodule ℚ_[p] (I → ℚ_[p]) where
  carrier := {f | ∀ i, w i < j → f i = 0}
  zero_mem' := fun _ _ ↦ rfl
  add_mem' := fun {x y} hx hy i hi ↦ by rw [Pi.add_apply,hx i hi,hy i hi,add_zero]
  smul_mem' := fun c x hx i hi ↦ by rw [Pi.smul_apply,hx i hi,smul_zero]

theorem step_dimension (p : ℕ) [Fact p.Prime] (w : I → ℤ) (j : ℤ) :
    (finrank ℚ_[p] (step p w j) : ℤ) = ∑ i, if j ≤ w i then (1 : ℤ) else 0 := by
  let e : step p w j →ₗ[ℚ_[p]] ({i // j ≤ w i} → ℚ_[p]) := {
    toFun := fun x i ↦ x.val i.val
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }
  have he : Function.Bijective e := by
    constructor
    · intro x y hxy
      apply Subtype.ext
      funext i
      by_cases hi : j ≤ w i
      · exact congrFun hxy ⟨i,hi⟩
      · exact (x.prop i (lt_of_not_ge hi)).trans (y.prop i (lt_of_not_ge hi)).symm
    intro x
    let y := fun i ↦ if h : j ≤ w i then x ⟨i,h⟩ else 0
    have hy : y ∈ step p w j := fun i hi ↦ dif_neg (not_le.mpr hi)
    refine ⟨⟨y,hy⟩,funext fun i ↦ ?_⟩
    change y i.val = x i
    exact dif_pos i.prop
  rw [(LinearEquiv.ofBijective e he).finrank_eq,Module.finrank_pi,
    Fintype.card_subtype,Finset.sum_boole]

end BUFM.PositiveBG.AtCoefficient.Origin.PrimeFiltration

end
end


-- Positive.TheHodgeNumberOfTheEntireRationalFermatFibre
section


/-! # Calculating the Hodge number from all positive steps of the filtration -/
noncomputable section
namespace BUFM.PositiveBG.AtCoefficient.Origin.PrimeFiltration
open Matrix Module Finset
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000
variable {p : ℕ} [Fact p.Prime] {I J : Type u} [Fintype I] [Fintype J]
    {w : I → ℤ} {a : I → ℚ_[p]} {h : ℕ}

def hodge (h : ℕ) (w : I → ℤ) (f : (J → ℚ_[p]) →ₗ[ℚ_[p]] (I → ℚ_[p])) : ℤ :=
  ∑ j ∈ range h, (finrank ℚ_[p] ((step p w ((j:ℤ)+1)).comap f) : ℤ)

theorem count_steps {z : ℤ} (hz : 0 ≤ z) (hu : z ≤ h) :
    (∑ j ∈ range h, if (j:ℤ)+1 ≤ z then (1:ℤ) else 0) = z := by
  have he : (range h).filter (fun j : ℕ ↦ (j:ℤ)+1 ≤ z) = range z.toNat := by
    ext x
    rw [Finset.mem_filter,mem_range,mem_range]
    omega
  rw [sum_boole,he,card_range,Int.toNat_of_nonneg hz]

theorem hodge_total (p : ℕ) [Fact p.Prime] (hl : ∀ i, 0 ≤ w i) (hu : ∀ i, w i ≤ h) :
    hodge (p:=p) h w LinearMap.id = ∑ i, w i := by
  unfold hodge
  trans ∑ j ∈ range h, ∑ i, if (j:ℤ)+1 ≤ w i then (1:ℤ) else 0
  · exact sum_congr rfl fun j _ ↦ step_dimension p w ((j:ℤ)+1)
  rw [sum_comm]
  exact sum_congr rfl fun i _ ↦ count_steps (hl i) (hu i)

end BUFM.PositiveBG.AtCoefficient.Origin.PrimeFiltration

end
end


-- Positive.TheNewtonNumberOfTheEntireRationalFermatFibre
section


/-! # The Newton number of the diagonal prime-field Frobenius -/
noncomputable section
namespace BUFM.PositiveBG.AtCoefficient.Origin.PrimeFiltration
open Matrix Module Finset
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000
variable {p : ℕ} [Fact p.Prime] {I J : Type u} [Fintype I] [Fintype J]
    {w : I → ℤ} {a : I → ℚ_[p]} {h : ℕ}

def frobenius (a : I → ℚ_[p]) : (I → ℚ_[p]) →ₗ[ℚ_[p]] (I → ℚ_[p]) :=
  Matrix.toLin' (diagonal a)

theorem frobenius_apply (a : I → ℚ_[p]) (x : I → ℚ_[p]) (i : I) :
    frobenius a x i = a i * x i := by
  rw [frobenius,toLin'_apply,mulVec_diagonal]

omit [Fintype I] in
theorem valuation_product (hn : ∀ i, a i ≠ 0) (s : Finset I) :
    (∏ i ∈ s, a i).valuation = ∑ i ∈ s, (a i).valuation := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,sum_empty,Padic.valuation_one]
  | @insert i s h ih =>
    rw [prod_insert h,sum_insert h,Padic.valuation_mul (hn i)
      (prod_ne_zero_iff.mpr fun i _ ↦ hn i),ih]

theorem newton_total (hn : ∀ i, a i ≠ 0) :
    (LinearMap.det (frobenius a)).valuation = ∑ i, (a i).valuation := by
  rw [← LinearMap.det_toMatrix',frobenius,LinearMap.toMatrix'_toLin',
    Matrix.det_diagonal,valuation_product hn]

end BUFM.PositiveBG.AtCoefficient.Origin.PrimeFiltration

end
end


-- Positive.TheRationalFiltrationInAnyCopyOfThePrimeField
section




/-! # The rational Hodge filtration and its expression in filtered coordinates -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Bundle.Filtered
open Matrix Module Finset
open scoped Classical
universe u
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 460000
namespace Origin
variable {E F H I W : Type u} [Field E] [Field F] [CommGroup H] 
    [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    {b : I → H →* Eˣ} {w : I → ℤ} {a : H →* Matrix W W E}

open PositiveBG.AtCoefficient.Origin.PrimeFiltration
variable {p : ℕ} [Fact p.Prime] (q : E ≃+* ℚ_[p])

def rational (X : Submodule E (W → E)) : Submodule ℚ_[p] (W → ℚ_[p]) where
  carrier := {x | (fun i ↦ q.symm (x i)) ∈ X}
  zero_mem' := by simpa only [Set.mem_setOf_eq,Pi.zero_apply,map_zero] using X.zero_mem
  add_mem' {x y} hx hy := by
    simp only [Set.mem_setOf_eq,Pi.add_apply,map_add]
    exact X.add_mem hx hy
  smul_mem' c x hx := by
    simp only [Set.mem_setOf_eq,Pi.smul_apply,smul_eq_mul,map_mul]
    exact X.smul_mem (q.symm c) hx

omit [DecidableEq W] in
theorem restrict_step (U : Matrix W I E) (L : Matrix I W E) (h : L * U = 1)
    (w : I → ℤ) (j : ℤ) :
    (rational q (Graded.slice L w j)).comap (U.map q.toRingHom).mulVecLin = step p w j := by
  ext x
  have he : (fun k ↦ q.symm ((U.map q.toRingHom).mulVecLin x k)) = U *ᵥ (q.symm ∘ x) := by
    funext k
    apply q.injective
    rw [RingEquiv.apply_symm_apply]
    change ((U.map q.toRingHom) *ᵥ x) k = q.toRingHom ((U *ᵥ (q.symm ∘ x)) k)
    rw [q.toRingHom.map_mulVec]
    have hx : q.toRingHom ∘ (q.symm ∘ x) = x := funext fun l ↦ q.apply_symm_apply _
    rw [hx]
  change (∀ i, w i < j → (L *ᵥ (fun k ↦ q.symm ((U.map q.toRingHom).mulVecLin x k))) i = 0) ↔
    ∀ i, w i < j → x i = 0
  rw [he,mulVec_mulVec,h,one_mulVec]
  simp only [Function.comp_apply,map_eq_zero]

end Origin
end BUFM.Dwork.DualPair.Integral.Bundle.Filtered

end
end


-- Positive.WeakAdmissibilityFromTheOneDimensionalFermatComparisons
section


/-! # From rational crystalline lines to the whole filtered module -/
noncomputable section
namespace BUFM.PositiveBG.AtCoefficient.Origin
open Jacquet Periods.Weil Finset Matrix Module
open scoped Classical
universe u
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 3800000

variable {K E S I : Type u} [Field K] [Field E] [Fintype S] [Fintype I]
    {q : ℕ} {ν : Slope E q} {z : I → E} {b : S → I → ℤ}

variable {p : ℕ} [Fact p.Prime]
open Isobaric.Chamber

namespace PrimeLines
variable {w : I → ℤ} (R : PrimeLines p ν z w)
include R

omit [Fintype I] in
theorem normalized (j : I) : ν.val (z j) = (w j : ℚ) := by
  let i := R.i.comp (algebraMap ℚ_[p] R.K)
  rw [← R.extension j]
  exact (OrderedLines.normalized_value ν i R.units R.residue _ (R.nz j)).trans
    (congrArg Int.cast (R.degree j))

omit [Fintype I] in
theorem nonzero (j : I) : z j ≠ 0 := by
  rw [← R.extension j,map_ne_zero_iff R.i R.i.injective,
    map_ne_zero_iff _ (algebraMap ℚ_[p] R.K).injective]
  exact pow_ne_zero _ (R.nz j)

def whole [DecidableEq I] (h : ∀ s j, w j = b s j) : Whole p ν z b where
  D := R.rational b
  identification := R.agrees b
  weak := OrderedLines.all_lines (R.rational b) (R.agrees b) R.nonzero
    (fun s j ↦ (R.normalized j).trans (congrArg Int.cast (h s j)))

end PrimeLines
end BUFM.PositiveBG.AtCoefficient.Origin

end
end


-- Positive.TheFiltrationAndFrobeniusInducedOnAnyCharacterLine
section


/-! # Embedding each character as a Frobenius-stable rational subspace -/
noncomputable section
namespace BUFM.PositiveBG.AtCoefficient.Origin.PrimeFiltration
open Matrix Module Finset
open scoped Classical
universe u
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 400000
variable {p : ℕ} [Fact p.Prime] {I J : Type u} [Fintype I] [Fintype J]
    {w : I → ℤ} {a : I → ℚ_[p]} {h : ℕ}

abbrev OneIndex := PUnit.{u+1}

def line (p : ℕ) [Fact p.Prime] (i : I) :
    (OneIndex.{u} → ℚ_[p]) →ₗ[ℚ_[p]] (I → ℚ_[p]) where
  toFun x j := if i = j then x PUnit.unit else 0
  map_add' x y := by
    funext j
    by_cases h : i = j <;> simp [h]
  map_smul' c x := by
    funext j
    by_cases h : i = j <;> simp [h]

omit [Fintype I] in
theorem line_apply (x : OneIndex.{u} → ℚ_[p]) (i j : I) :
    line p i x j = if i = j then x PUnit.unit else 0 := rfl

omit [Fintype I] in
theorem line_inj (p : ℕ) [Fact p.Prime] (i : I) :
    Function.Injective (line p i) := by
  intro x y he
  have ht := congrFun he i
  rw [line_apply,line_apply,if_pos rfl,if_pos rfl] at ht
  exact funext fun j ↦ by cases j; exact ht

theorem line_stable (a : I → ℚ_[p]) (i : I) :
    (frobenius a).comp (line p i) = (line p i).comp (frobenius (fun _ : OneIndex.{u} ↦ a i)) := by
  ext x j
  simp only [LinearMap.comp_apply,frobenius_apply,line_apply]
  by_cases h : i = j
  · subst j
    simp
  · simp [h]

omit [Fintype I] in
theorem line_step (p : ℕ) [Fact p.Prime] (w : I → ℤ) (i : I) (j : ℤ) :
    (step p w j).comap (line p i) = step p (fun _ : OneIndex.{u} ↦ w i) j := by
  refine Submodule.ext fun x ↦ ?_
  constructor
  · intro hx u hu
    cases u
    have h := hx i hu
    rwa [line_apply,if_pos rfl] at h
  intro hx l hl
  rw [line_apply]
  split
  · next h => subst l; exact hx PUnit.unit hl
  · rfl

end BUFM.PositiveBG.AtCoefficient.Origin.PrimeFiltration

end
end


-- Positive.ThePrimeFieldHodgeNumberBeforeDiagonalization
section



/-! # Hodge degrees on the full fibre and arbitrary subobjects in rational coordinates -/
noncomputable section
namespace BUFM.Dwork.DualPair.Integral.Bundle.Filtered
open Matrix Module Finset
open scoped Classical
universe u
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 460000
namespace Origin
variable {E F H I W : Type u} [Field E] [Field F] [CommGroup H] 
    [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    {b : I → H →* Eˣ} {w : I → ℤ} {a : H →* Matrix W W E}

open PositiveBG.AtCoefficient.Origin.PrimeFiltration
variable {p : ℕ} [Fact p.Prime] (q : E ≃+* ℚ_[p])

variable {J : Type u} [Fintype J]

def degree (h : ℕ) (T : ℤ → Submodule ℚ_[p] (W → ℚ_[p]))
    (u : (J → ℚ_[p]) →ₗ[ℚ_[p]] (W → ℚ_[p])) : ℤ :=
  ∑ j ∈ range h, (finrank ℚ_[p] ((T ((j:ℤ)+1)).comap u) : ℤ)

variable {T : ℤ → Submodule ℚ_[p] (W → ℚ_[p])}
    (e : (I → ℚ_[p]) ≃ₗ[ℚ_[p]] (W → ℚ_[p]))
    (hs : ∀ j, (T j).comap e.toLinearMap = step p w j)

include hs
omit [Fintype W] [Fintype I] [Fintype J] [DecidableEq W] [DecidableEq I] in
theorem degree_embedding (h : ℕ) (u : (J → ℚ_[p]) →ₗ[ℚ_[p]] (I → ℚ_[p])) :
    degree h T (e.toLinearMap.comp u) = hodge h w u := by
  unfold degree hodge
  apply Finset.sum_congr rfl
  intro j _
  rw [Submodule.comap_comp,hs]

omit [Fintype W] [Fintype I] [DecidableEq W] [DecidableEq I] in
theorem degree_whole (h : ℕ) :
    degree h T LinearMap.id = hodge (p:=p) h w LinearMap.id := by
  rw [← degree_embedding e hs,LinearMap.comp_id]
  unfold degree
  apply Finset.sum_congr rfl
  intro j _
  rw [Submodule.comap_id,Submodule.comap_equiv_eq_map_symm,e.symm.finrank_map_eq]

end Origin
end BUFM.Dwork.DualPair.Integral.Bundle.Filtered

end
end
