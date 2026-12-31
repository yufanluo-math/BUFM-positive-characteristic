import CoreBatch16132
import CoreBatch10019


-- GradedWeights
section


/-! # Transport of character multiplicities and descent of the centre -/
noncomputable section
namespace BUFM.Singular.Central.Fourier
open Matrix Module Finset
open BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.PositiveBG.RealCohomology.Descent
open BUFM.Control.Adeles.Pieces
open scoped Classical
universe u
set_option maxHeartbeats 5250000
set_option synthInstance.maxHeartbeats 430000

open BUFM.Dwork.Fermat
open BUFM.Dwork.DualPair.Integral.Diagonal.Ground.Projective.FermatRank.ScalarChange
open BUFM.PositiveBG.SinglePlace.Middle
open BUFM.Dwork.DualPair.Integral.Diagonal.Ground.Projective
open scoped TensorProduct
variable {G V E X N : Type u} [CommGroup G] [Fintype G] [Field E] [Field N]
    [AddCommGroup V] [AddCommGroup X] [Module E V] [Module E X]
    {r : G →* Module.End E V} {s : G →* Module.End E X}
    (T : V ≃ₗ[E] X) (hT : ∀ g v, T (r g v) = s g (T v))

include hT in
theorem maps_iff (χ : G →* Eˣ) (v : V) :
    T v ∈ Diamond.weight s χ ↔ v ∈ Diamond.weight r χ := by
  constructor
  · intro hv g
    apply T.injective
    rw [hT,hv g,map_smul]
  · intro hv g
    rw [←hT,hv g,map_smul]

def transfer (χ : G →* Eˣ) (h : ∀ g v, T (r g v) = s g (T v)) :
    Diamond.weight r χ ≃ₗ[E] Diamond.weight s χ where
  toFun x := ⟨T x.val,(maps_iff T h χ _).mpr x.property⟩
  invFun y := ⟨T.symm y.val,(maps_iff T h χ _).mp (by rw [T.apply_symm_apply];exact y.prop)⟩
  left_inv x := Subtype.ext (T.symm_apply_apply _)
  right_inv y := Subtype.ext (T.apply_symm_apply _)
  map_add' x y := Subtype.ext (map_add T x.val y.val)
  map_smul' a x := Subtype.ext (map_smul T a x.val)

include hT in
theorem dimension_eq (χ : G →* Eˣ) :
    finrank E (Diamond.weight r χ) = finrank E (Diamond.weight s χ) :=
  (transfer T χ hT).finrank_eq

variable {U : Type u} [AddCommGroup U] [Module N U] [Algebra N E]

omit [Fintype G] in
theorem scalar_triviality (a : G →* Module.End N U)
    (B : (E ⊗[N] U) ≃ₗ[E] X) (hb : ∀ g v, B (FermatRank.ScalarChange.change a E g v) = s g (B v))
    (g : G) (hg : s g = 1) : a g = 1 := by
  apply LinearMap.ext
  intro x
  apply embedding (E:=E) (N:=N)
  apply B.injective
  have h := hb g (1 ⊗ₜ[N] x)
  rw [hg,Module.End.one_apply] at h
  change B ((a g).baseChange E (1 ⊗ₜ[N] x)) = _ at h
  rw [LinearMap.baseChange_tmul] at h
  exact h

theorem fixes_line (d : Module.End E V) {U : Submodule E V} (hd : finrank E U = 1)
    {x : V} (hx : x ∈ U) (hn : x ≠ 0) (hf : d x = x) (v : V) (hv : v ∈ U) : d v = v := by
  let u : U := ⟨x,hx⟩
  have hu : u ≠ 0 := fun h ↦ hn (congrArg Subtype.val h)
  obtain ⟨b,hb⟩ := (finrank_eq_one_iff_of_nonzero' u hu).mp hd ⟨v,hv⟩
  have he : b • x = v := congrArg Subtype.val hb
  rw [←he,map_smul,hf]

end BUFM.Singular.Central.Fourier
end

end


-- GriffithsDegree
section


/-! # Homogeneous monomials and the first Hodge index -/
noncomputable section
namespace BUFM.Singular.Central.Fourier
open Matrix Module Finset
open BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.PositiveBG.RealCohomology.Descent
open BUFM.Control.Adeles.Pieces
open scoped Classical
universe u
set_option maxHeartbeats 5250000
set_option synthInstance.maxHeartbeats 430000

open BUFM.Dwork.Fermat
variable {J : Type u} [Fintype J] {m : ℕ} [NeZero m]
    (t : Characters J m)

def numerator (i : J) : ℕ := (t.val i).val - 1

theorem exponent (i : J) : numerator t i + 1 = (t.val i).val :=
  Nat.sub_add_cancel (Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr (t.prop.1 i)))

theorem jacobian_bound (i : J) : numerator t i + 1 < m := by
  rw [exponent]
  exact ZMod.val_lt _

theorem hodge_degree (hc : Fintype.card J = m) :
    ∃ q : ℕ, q ≤ m-2 ∧ (∑ i, numerator t i) = q*m ∧
      Ground.index t = (m:ℤ)-2-q := by
  have hsum : (∑ i, (t.val i).val) = (∑ i, numerator t i) + m := by
    simp only [←exponent,sum_add_distrib,sum_const,card_univ,hc,smul_eq_mul,mul_one]
  have hd : m ∣ ∑ i, (t.val i).val := by
    rw [← CharP.cast_eq_zero_iff (ZMod m) m]
    simpa only [Nat.cast_sum,ZMod.natCast_zmod_val] using t.prop.2
  rw [hsum,Nat.dvd_add_self_right] at hd
  obtain ⟨q,hq⟩ := hd
  refine ⟨q,?_,hq.trans (mul_comm _ _),?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (NeZero.pos m)
    rw [←hq]
    calc
      _ ≤ ∑ _ : J, (m-2) := sum_le_sum (fun i _ ↦ by
        have := jacobian_bound t i
        omega)
      _ = _ := by simp [hc]
  · have hm : (m:ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    have he : (∑ i, ((t.val i).val:ℤ)) = (m:ℤ) * ((q:ℤ)+1) := by
      rw [←Nat.cast_sum,hsum,hq,Nat.cast_add,Nat.cast_mul,mul_add,mul_one]
    rw [Ground.index,he,Int.mul_ediv_cancel_left _ hm]
    ring

variable {N E : Type u} [Field N] [Field E]
theorem numerator_character (j : N →+* E) (z : J → rootsOfUnity m N) :
    (∏ i, j (z i).val.val ^ (numerator t i + 1)) =
      Diamond.value (label j t.val) z := by
  simp only [eval,exponent,←map_pow]
  rfl

end BUFM.Singular.Central.Fourier
end

end


-- GriffithsClass
section


/-! # One class per nonzero Jacobian monomial -/
noncomputable section
namespace BUFM.Singular.Central.Fourier
open Matrix Module Finset
open BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.PositiveBG.RealCohomology.Descent
open BUFM.Control.Adeles.Pieces
open scoped Classical
universe u
set_option maxHeartbeats 5250000
set_option synthInstance.maxHeartbeats 430000

open BUFM.Dwork.Fermat
open BUFM.PositiveBG.SinglePlace.Middle
open ProjectiveBetti
variable {J E N V : Type u} [Fintype J] [Field E] [Field N] [AddCommGroup V] [Module E V]
  {m : ℕ} [NeZero m]
  (j : N →+* E) (r : (J → rootsOfUnity m N) →* Module.End E V) (d : ℤ → Module.End E V)

def MonomialClasses : Prop :=
  ∀ (q : ℕ), q ≤ m-2 → ∀ b : J → ℕ, (∀ i, b i + 1 < m) → (∑ i, b i) = q*m →
    ∃ x : V, x ≠ 0 ∧ (∀ z, r z x = (∏ i, j (z i).val.val ^ (b i + 1)) • x) ∧
      d ((m:ℤ)-2-q) x = x

def Lines : Prop :=
  ∀ t : J → ZMod m, (∑ i, t i) = 0 → finrank E (Diamond.weight r (label j t)) =
    if ∀ i, t i ≠ 0 then 1 else 0

variable {r j d}

theorem graded_on_weight (hc : Fintype.card J = m) (hr : Lines j r)
    (hd : MonomialClasses j r d) (t : Characters J m)
    (x : V) (hx : x ∈ Diamond.weight r (label j t.val)) :
    d (Ground.index t) x = x := by
  obtain ⟨q,hq,hs,he⟩ := hodge_degree t hc
  obtain ⟨v,hv,hχ,hv'⟩ := hd q hq _ (jacobian_bound t) hs
  have hp : v ∈ Diamond.weight r (label j t.val) := by
    intro z
    rw [hχ,numerator_character]
  have hn := hr t.val t.prop.2
  rw [if_pos t.prop.1] at hn
  rw [he]
  exact fixes_line _ hn hp hv hv' x hx

variable {W : Type u} [Fintype W] [DecidableEq W]

theorem linked_lines {A : GroupModScalars J m N →* Matrix W W ℤ}
    (h : dimensions A j) (T : V ≃ₗ[E] (W → E))
    (hT : ∀ g x, T (r g x) = BUFM.PositiveBG.SinglePlace.Middle.linear (bettiAt E (pull A)) g (T x)) : Lines j r := by
  intro t ht
  rw [dimension_eq T hT,weight_pull A j t ht,h t ht]

end BUFM.Singular.Central.Fourier
end

end


-- FermatComparison
section


/-! # The equivariant comparison at zero in odd rank -/
noncomputable section
namespace BUFM.Singular.Central.Fourier
open Matrix Module Finset
open BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.PositiveBG.RealCohomology.Descent
open BUFM.Control.Adeles.Pieces
open scoped Classical
universe u
set_option maxHeartbeats 5250000
set_option synthInstance.maxHeartbeats 430000

open BUFM.Dwork.Fermat
open Ground Ground.Projective Ground.Projective.FermatRank.ScalarChange
open BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open ProjectiveBetti
open scoped TensorProduct
variable {N ι : Type u} [Field N] [Fintype ι] [DecidableEq ι] {m : ℕ} [NeZero m]
    {s : ι → ZMod m} (Y : Lattice N (Slots s) m)
    (C : Graded (Line N m) (symmetry s N)) (r : Full C)

abbrev act (Y : Lattice N (Slots s) m) :=
  BUFM.PositiveBG.SinglePlace.Middle.linear (bettiAt Cplx.{u} (pull Y.action))

def AtZero : Prop :=
  letI := (std.symm.toRingHom.comp Y.j).toAlgebra
  letI := (atZero N m).toAlgebra
  (∀ z : symmetry s N, r z.val = (C.ρ z).baseChange N) ∧
  (∃ T : (Cplx.{u} ⊗[N] (N ⊗[Line N m] C.V)) ≃ₗ[Cplx.{u}] (Y.W → Cplx.{u}),
    ∀ z v, T (FermatRank.ScalarChange.change r Cplx.{u} z v) = act Y z (T v)) ∧
  MonomialClasses (V:=Cplx.{u} ⊗[N] (N ⊗[Line N m] C.V)) (J:=Slots s) (m:=m) (algebraMap N Cplx.{u}) (FermatRank.ScalarChange.change r Cplx.{u})
    (fun d ↦ ((C.d d).baseChange N).baseChange Cplx.{u})

omit [DecidableEq ι] in
theorem scalar_on_betti (z : rootsOfUnity m N) : act Y (fun _ ↦ z) = 1 := by
  have e : project (Slots s) m N (fun _ ↦ z) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨z,rfl⟩
  change BUFM.PositiveBG.SinglePlace.Middle.linear (bettiAt Cplx.{u} Y.action)
    (project (Slots s) m N (fun _ ↦ z)) = _
  rw [e,map_one]

variable {C r Y}
theorem AtZero.marked (hc : Fintype.card (Slots s) = m) (h : AtZero Y C r) :
    FermatRank.ScalarChange.marked Y.j C r := by
  letI := (std.symm.toRingHom.comp Y.j).toAlgebra
  letI := (atZero N m).toAlgebra
  obtain ⟨hs,⟨T,hT⟩,hd⟩ := h
  have hr : Lines (V:=Cplx.{u} ⊗[N] (N ⊗[Line N m] C.V)) (J:=Slots s) (m:=m) (algebraMap N Cplx.{u}) (FermatRank.ScalarChange.change r Cplx.{u}) :=
    linked_lines Y.ranks T hT
  exact ⟨hs,fun z ↦ scalar_triviality r T hT _ (scalar_on_betti Y z),
    hr,graded_on_weight hc hr hd⟩

end BUFM.Singular.Central.Fourier
end

end


-- OddFermatPaths
section


/-! # A duality input in odd rank -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Dwork Dwork.Matching Dwork.DualPair Dwork.Correction Primes AtCoefficient SinglePlace
  AuxiliaryPrime Completions SingleBlock
namespace CharacterPair
variable {L N H K : Type u} [Field L] [Field N] [Field H] [Field K]
    [NumberField L] [NumberField N] [NumberField H] [NumberField K]
    [Algebra L N] [Algebra L H] [Algebra H K] [Algebra N K]
    {Q : FieldView L N} {W : FieldView L H} {Z : FieldView N K} {Q' : FieldView H K}
    {ι k : Type u} [Fintype ι] [DecidableEq ι] [Field k] {D : Numbers}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {pr : Γ →* GK L} {δ : GK L →* ℤ}
    {p : ℕ} [Fact p.Prime] {P : LinePaths pr D.m}
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000

open Dwork.Hecke Dwork.Fermat Ordinary OrderedFlag CutAt Avoidance Specialization
variable {k₁ : Type u} [Field k₁] {ℓ : ℕ} [Fact ℓ.Prime]
    {e : ι ≃ Index D.r} {ζ : N} {d : finrank L N = 2} {hn : Nonreal N}
    {A : Generators pr} {hz : IsPrimitiveRoot ζ D.m}

open Coefficient Crystalline
variable {Φ : RationalTheory.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

open Integral Integral.Diagonal RealCohomology.Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open scoped Classical

open CyclicCover

open BUFM.PositiveBG.Based
open LinePaths.GeometricLine.Base.GeometricPoint

open Monodromy IntegralStalk RadicalCover.Generic
variable {O : Operators e hz} {R : RootLoops pr D.m} {F : FermatAction O Q p}

open Splitting Splitting.OpenLine Splitting.Unramified Splitting.Branch

variable {C : PointedLine L D.m} {S : RootLoops C.pr D.m}
open GoodPencil

open Integral.Diagonal.Ground

open Crystalline.Rational Crystalline.Rational.Logarithm.Change
variable (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀)

open SinglePlace.Hodge.TateFixed.Inertial

open Integral.Diagonal.Ground.Projective

open RealCohomology.Descent.ProjectiveBetti

open LinePaths.GeometricLine.Base.GeometricPoint.Meridians

open IntegralLine.SeparateLevels

set_option maxHeartbeats 14000000

open Integral.NodalOrbit Control.Adeles.Pieces SinglePlace.Middle

inductive OddFermatPaths (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) : Prop
  | sheaves
    (X : OddMiddle D e)
    (hc : BUFM.Dwork.DualPair.Integral.NodalOrbit.SphereDuality (oddMark hF Q hz e X).U (oddMark hF Q hz e X).projective.Q.val)
    (hb : ((OddFrame.project (Y:=(oddMark hF Q hz e X).projective) (oddMark hF Q hz e X).U (oddIndex e)).ops hz).AtInfinity (oddMark hF Q hz e X).U.integral)
    (atTwo : ∃ (T : Levels (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) (oddMark hF Q hz e X).U.integral 2),
        oddRationalZero ((OddFrame.project (Y:=(oddMark hF Q hz e X).projective) (oddMark hF Q hz e X).U (oddIndex e)).ops hz) Q T ∧
        oddRationalPoints ((OddFrame.project (Y:=(oddMark hF Q hz e X).projective) (oddMark hF Q hz e X).U (oddIndex e)).ops hz) Q T)
    (atSplit : ∃ (C : Graded (Integral.Diagonal.Ground.Line N D.m)
      (symmetry (labels D e) N)) (r : FermatRank.ScalarChange.Full C)
      (hC : BUFM.Singular.Central.Fourier.AtZero (oddMark hF Q hz e X).projective C r) (b : ℕ),
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2 * (D.n+1) < ℓ → D.m ∣ ℓ-1 →
      ∃ (T : Levels (ComplexPoints.Compass.geometric
          (hz.map_of_injective Q.subfield.injective)) (oddMark hF Q hz e X).U.integral ℓ),
        oddRationalZero ((OddFrame.project (Y:=(oddMark hF Q hz e X).projective) (oddMark hF Q hz e X).U (oddIndex e)).ops hz) Q T ∧
        oddRationalPoints ((OddFrame.project (Y:=(oddMark hF Q hz e X).projective) (oddMark hF Q hz e X).U (oddIndex e)).ops hz) Q T ∧
        oddOverLocalFields ((OddFrame.project (Y:=(oddMark hF Q hz e X).projective) (oddMark hF Q hz e X).U (oddIndex e)).ops hz) Q T R₀ H₀ h₀ P₀ (hC.marked (slot_count (admissible D e).injective)))

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime

def OddFromFermat (hF : BUFM.Singular.Central.Fourier.Chenevert.{u}) (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u})
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      OddFermatPaths hF F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) Q hr hn d hz e


theorem OddFromFermat.homology {hF : BUFM.Singular.Central.Fourier.Chenevert.{u}}
    {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (X : OddFromFermat hF T H) : OddFromHomology T H := by
  intro H₀ h₀ m hs i c d₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  obtain ⟨Y,hc,hb,t,C,r,hC,b,w⟩ := X H₀ h₀ m hs i d₀ Q hr hn d D ζ hz e
  exact .sheaves (oddMark hF Q hz e Y) (oddIndex e) (oddMark_normalization hF Q hz e Y)
    hc hb t ⟨C,r,hC.marked (slot_count (admissible D e).injective),b,w⟩

end CharacterPair
end BUFM.PositiveBG
end

end


-- FermatResidue
section



/-! # Monomial eigenspaces from pole reduction and naturality -/
noncomputable section
namespace BUFM.Singular.Central.Fourier
open MvPolynomial Finset
open scoped Classical
universe u
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 360000
variable {J E N V : Type u} [Fintype J] [Field E] [Field N] [AddCommGroup V] [Module E V]
  {m : ℕ} [NeZero m]
  (j : N →+* E) (r : (J → rootsOfUnity m N) →* Module.End E V) (d : ℤ → Module.End E V)

namespace Residue

theorem poly_mem [CharZero E] : poly J E m ∈ jac J E m := by
  have hm := NeZero.ne m
  have hn : (m:E) ≠ 0 := Nat.cast_ne_zero.mpr hm
  unfold poly
  refine Ideal.sum_mem _ (fun i _ ↦ ?_)
  have hp : pderiv i (poly J E m) ∈ jac J E m := Ideal.subset_span (Set.mem_range_self i)
  have e := (jac J E m).mul_mem_left (X i * C (m:E)⁻¹) hp
  rw [partial_at,← mul_assoc, mul_assoc (X i), ← map_natCast (C : E →+* MvPolynomial J E),
    ← map_mul,inv_mul_cancel₀ hn,map_one,mul_one,← pow_succ',Nat.sub_add_cancel
      (Nat.pos_of_ne_zero hm)] at e
  exact e

theorem exact_pole [CharZero E] (b : J → ℕ) (hb : ∀ i, b i + 1 < m) :
    ¬ poly J E m ∣ monomial (indices b) 1 := by
  rintro ⟨P,hP⟩
  apply survives (E:=E) (indices b) hb
  rw [hP]
  exact (jac J E m).mul_mem_right P poly_mem

/-- Graded residue on all numerators of the prescribed degree. The kernel
condition is needed only for a numerator with full pole order. The action
is tested by equality of the differential forms before taking residues. -/
def PoleReduction : Prop :=
  ∀ q : ℕ, q ≤ m - 2 →
    ∃ T : homogeneousSubmodule J E (q*m) →ₗ[E] V,
      ∀ P : homogeneousSubmodule J E (q*m),
        (¬ poly J E m ∣ P.val → T P = 0 → P.val ∈ jac J E m) ∧
        d ((m:ℤ)-2-q) (T P) = T P ∧
        ∀ (z : J → rootsOfUnity m N) (Q : homogeneousSubmodule J E (q*m)),
          let a := fun i ↦ j (z i).val.val
          substitute a (poly J E m) = poly J E m →
          (∀ i, coefficient a P.val i = Q.val * X i) →
          r z (T P) = T Q

variable {j r d}

theorem PoleReduction.classes [CharZero E] (h : PoleReduction j r d) :
    MonomialClasses j r d := by
  intro q hq b hb he
  obtain ⟨T,hT⟩ := h q hq
  let P : homogeneousSubmodule J E (q*m) := ⟨monomial (indices b) 1,numerator b he⟩
  obtain ⟨hker,hd,hn⟩ := hT P
  refine ⟨T P,fun hz ↦ survives (indices b) hb (hker (exact_pole b hb) hz),?_,hd⟩
  intro z
  let a : J → E := fun i ↦ j (z i).val.val
  have ha (i : J) : a i ^ m = 1 := by
    rw [show a i = j (z i).val.val from rfl,← map_pow,
      (mem_rootsOfUnity' _ _).mp (z i).property,map_one]
  let s := ∏ i, a i ^ (b i + 1)
  exact (hn z (s • P) (denominator a ha) (fun i ↦ eigen a b i)).trans (map_smul T s P)

end Residue
end BUFM.Singular.Central.Fourier
end

end


-- PoleComparison
section



/-! # The pole-order comparison at zero in odd rank -/
noncomputable section
namespace BUFM.Singular.Central.Fourier
open Matrix Module Finset
open BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.PositiveBG.RealCohomology.Descent
open BUFM.Control.Adeles.Pieces
open scoped Classical
universe u
set_option maxHeartbeats 5250000
set_option synthInstance.maxHeartbeats 430000

open BUFM.Dwork.Fermat
open Ground Ground.Projective Ground.Projective.FermatRank.ScalarChange
open BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open ProjectiveBetti
open scoped TensorProduct
variable {N ι : Type u} [Field N] [Fintype ι] [DecidableEq ι] {m : ℕ} [NeZero m]
    {s : ι → ZMod m} (Y : Lattice N (Slots s) m)
    (C : Graded (Line N m) (symmetry s N)) (r : Full C)

def AtPole : Prop :=
  letI := (std.symm.toRingHom.comp Y.j).toAlgebra
  letI := (atZero N m).toAlgebra
  (∀ z : symmetry s N, r z.val = (C.ρ z).baseChange N) ∧
  (∃ T : (Cplx.{u} ⊗[N] (N ⊗[Line N m] C.V)) ≃ₗ[Cplx.{u}] (Y.W → Cplx.{u}),
    ∀ z v, T (FermatRank.ScalarChange.change r Cplx.{u} z v) = act Y z (T v)) ∧
  Residue.PoleReduction (V:=Cplx.{u} ⊗[N] (N ⊗[Line N m] C.V)) (J:=Slots s) (m:=m) (algebraMap N Cplx.{u}) (FermatRank.ScalarChange.change r Cplx.{u})
    (fun d ↦ ((C.d d).baseChange N).baseChange Cplx.{u})

theorem AtPole.origin (h : AtPole Y C r) : AtZero Y C r := by
  letI := (std.symm.toRingHom.comp Y.j).toAlgebra
  letI := (atZero N m).toAlgebra
  exact ⟨h.1,h.2.1,h.2.2.classes⟩

end BUFM.Singular.Central.Fourier
end

end
