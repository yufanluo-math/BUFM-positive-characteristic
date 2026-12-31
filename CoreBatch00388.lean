import CoreBatch00243
import CoreBatch00190
import CoreBatch00381
import CoreBatch00229
import CoreBatch00136
import CoreBatch00295
import CoreBatch00366
import CoreBatch00278
import CoreBatch00369
import CoreBatch00257
import BUFM.FieldView
import BUFM.RealOrigin
import BUFM.RootPlace
import BUFM.QuadraticTower


-- Positive.CorrectionNorm
section



/-! # Norm of the rank correction and continuity of signed powers -/
noncomputable section
namespace BUFM.Isobaric
open Matrix
universe u v w
set_option maxHeartbeats 1200000

variable {G F : Type u} [Group G] [Field F]
    {ε : G →* Fˣ}

theorem correcting_norm (a b N : ℕ) {u v : Fˣ} (h : u * v = 1) (w : Fˣ) :
    correcting a b N w u * correcting a b N w v = (w ^ 2)⁻¹ ^ twiceShift a b N := by
  unfold correcting
  rw [mul_mul_mul_comm,← mul_inv,h,inv_one,one_mul,← mul_inv,← sq,inv_zpow]
  congr 1
  rw [← zpow_natCast,← zpow_natCast,← zpow_mul,← zpow_mul,mul_comm]

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace F] [IsTopologicalRing F]

theorem power_continuous (h : Continuous (values ε)) (k : ℤ) : Continuous (power ε k) := by
  cases k with
  | ofNat m => simpa only [power,Int.ofNat_eq_coe,zpow_natCast,Units.val_pow_eq_pow_val] using
      (show Continuous (fun g ↦ ((ε g).val)^m) from h.pow m)
  | negSucc m =>
    have e : power ε (Int.negSucc m) = fun g ↦ (ε g⁻¹).val^(m+1) := by
      funext g
      rw [power,zpow_negSucc,map_inv,← inv_pow,Units.val_pow_eq_pow_val]
    rw [e]
    exact (h.comp continuous_inv).pow _

end BUFM.Isobaric

end
end


-- Positive.DescentOfEigenvectors
section



/-! # Simultaneous eigenvectors over a smaller field with the prescribed eigenvalues -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Descent
open Matrix Module
universe u v w t
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 380000
variable {K : Type u} {E : Type v} [Field K] [Field E] [Algebra K E]
    {W : Type w} {I : Type t} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]

variable {G : Type*} {r : G → Matrix W W K} {eig : G → I → K}
    {U : Matrix W I E} {L : Matrix I W E}

omit [DecidableEq W] [Fintype I] in
theorem column (i : I) (h : L * U = 1) : ∃ w, U w i ≠ 0 := by
  have he : (L * U) i i ≠ 0 := by rw [h,Matrix.one_apply_eq];exact one_ne_zero
  rw [Matrix.mul_apply] at he
  obtain ⟨w,_,hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  exact ⟨w,right_ne_zero_of_mul hw⟩

omit [DecidableEq W] in
theorem rational_columns (h : L * U = 1)
    (e : ∀ g, (r g).map (algebraMap K E) * U =
      U * diagonal (fun i ↦ algebraMap K E (eig g i))) :
    ∃ A : Matrix W I K, (∀ i, ∃ w, A w i ≠ 0) ∧
       ∀ g, r g * A = A * diagonal (eig g) := by
  have aux (i : I) : ∃ f : E →ₗ[K] K, ∃ w, f (U w i) ≠ 0 := by
    obtain ⟨w,hw⟩ := column i h
    obtain ⟨f,hf,_⟩ := Submodule.exists_dual_map_eq_bot_of_nmem
      (show U w i ∉ (⊥ : Submodule K E) by simpa using hw) inferInstance
    exact ⟨f,w,hf⟩
  choose f hf using aux
  refine ⟨Matrix.of (fun w i ↦ f i (U w i)),hf,?_⟩
  intro g
  ext w i
  have h' := congrArg (fun M : Matrix W I E ↦ f i (M w i)) (e g)
  dsimp only at h'
  rw [Matrix.mul_diagonal] at h'
  simp only [Matrix.mul_apply,map_sum,Matrix.map_apply,
    ← Algebra.smul_def,map_smul,smul_eq_mul] at h'
  rw [mul_comm (U w i),← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm (eig g i)] at h'
  rw [Matrix.mul_diagonal,Matrix.mul_apply]
  exact h'

end BUFM.PositiveBG.RealCohomology.Descent

end
end


-- Positive.DiagonalComparisonOfEigenvectors
section


/-! # Diagonal comparison of columns with distinct joint eigenvalues -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Descent
open Matrix Module
universe u v w t
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 380000
variable {K : Type u} {E : Type v} [Field K] [Field E] [Algebra K E]
    {W : Type w} {I : Type t} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]

variable {G : Type*} {r : G → Matrix W W K} {eig : G → I → K}
    {U : Matrix W I E} {L : Matrix I W E}

variable {V : Matrix W I E}

omit [DecidableEq W] [Algebra K E] in
theorem diagonal_of_commuting {c : G → I → E} (A : Matrix I I E)
    (hs : Function.Injective fun i g ↦ c g i)
    (h : ∀ g, diagonal (c g) * A = A * diagonal (c g)) :
    A = diagonal (fun i ↦ A i i) := by
  ext i j
  by_cases he : i = j
  · subst j
    rw [diagonal_apply_eq]
  rw [diagonal_apply_ne _ he]
  by_contra hn
  apply he
  apply hs
  funext g
  have e := congrArg (fun B ↦ B i j) (h g)
  dsimp only at e
  rw [diagonal_mul,mul_diagonal,mul_comm (A i j)] at e
  exact mul_right_cancel₀ hn e

omit [Algebra K E] in
theorem joint {r : G → Matrix W W E} {c : G → I → E}
    (h₁ : U * L = 1) (h₂ : L * U = 1)
    (hs : Function.Injective fun i g ↦ c g i)
    (he : ∀ g, r g * U = U * diagonal (c g))
    (hf : ∀ g, r g * V = V * diagonal (c g)) :
    L * V = diagonal fun i ↦ (L * V) i i := by
  apply diagonal_of_commuting _ hs
  intro g
  have hl : diagonal (c g) * L = L * r g := by
    have h := congrArg (fun A ↦ L * A * L) (he g)
    dsimp only at h
    rw [← Matrix.mul_assoc L U,h₂,Matrix.one_mul,Matrix.mul_assoc,Matrix.mul_assoc,
      h₁,Matrix.mul_one] at h
    exact h.symm
  rw [← Matrix.mul_assoc,hl,Matrix.mul_assoc,hf,Matrix.mul_assoc]

omit [Algebra K E] in
theorem nonvanishing (h₁ : U * L = 1)
    (h : L * V = diagonal fun i ↦ (L * V) i i) (hv : ∀ i, ∃ w, V w i ≠ 0) :
    ∀ i, (L * V) i i ≠ 0 := by
  intro i hz
  obtain ⟨w,hw⟩ := hv i
  have e := congrArg (fun A ↦ (U * A) w i) h
  dsimp only at e
  rw [← Matrix.mul_assoc,h₁,Matrix.one_mul,mul_diagonal,hz,mul_zero] at e
  exact hw e

end BUFM.PositiveBG.RealCohomology.Descent

end
end


-- Positive.EigenbasisOverTheGroundField
section


/-! # Splitting a simple joint spectrum over its field of values -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Descent
open Matrix Module
universe u v w t
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 380000
variable {K : Type u} {E : Type v} [Field K] [Field E] [Algebra K E]
    {W : Type w} {I : Type t} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]

variable {G : Type*} {r : G → Matrix W W K} {eig : G → I → K}
    {U : Matrix W I E} {L : Matrix I W E}

omit [Algebra K E] in
theorem normalized_inverse {V : Matrix W I E}
    (h₁ : U * L = 1) (h : L * V = diagonal fun i ↦ (L * V) i i)
    (hv : ∀ i, ∃ w, V w i ≠ 0) :
    ∃ Q : Matrix I W E, V * Q = 1 ∧ Q * V = 1 := by
  let D := diagonal (fun i ↦ ((L * V) i i)⁻¹)
  have hin : L * V * D = 1 := by
    conv_lhs => lhs; rw [h]
    unfold D
    rw [diagonal_mul_diagonal]
    simp only [mul_inv_cancel₀ (nonvanishing h₁ h hv _),diagonal_one]
  refine ⟨D * L,?_,?_⟩
  · have e : U * (L * V) = V := by rw [← Matrix.mul_assoc,h₁,Matrix.one_mul]
    conv_lhs => lhs; rw [← e]
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (L * V),hin,Matrix.one_mul,h₁]
  rw [Matrix.mul_assoc,Matrix.mul_eq_one_comm.mp hin]

theorem descend (h₁ : U * L = 1) (h₂ : L * U = 1)
    (hs : Function.Injective fun i g ↦ eig g i)
    (he : ∀ g, (r g).map (algebraMap K E) * U =
      U * diagonal (fun i ↦ algebraMap K E (eig g i))) :
    ∃ (A : Matrix W I K) (B : Matrix I W K),
      A * B = 1 ∧ B * A = 1 ∧ ∀ g, r g * A = A * diagonal (eig g) := by
  obtain ⟨A,ha,ha'⟩ := rational_columns h₂ he
  let V := A.map (algebraMap K E)
  have hd : L * V = diagonal fun i ↦ (L * V) i i := by
    apply joint (c:=fun g i ↦ algebraMap K E (eig g i)) h₁ h₂ _ he
    · intro g
      change (r g).map _ * A.map _ = A.map _ * _
      rw [← Matrix.map_mul,ha',Matrix.map_mul,Matrix.diagonal_map (map_zero _)]
    exact fun _ _ h ↦ hs (funext fun g ↦ (algebraMap K E).injective (congrFun h g))
  obtain ⟨Q,hq,hq'⟩ := normalized_inverse h₁ hd (fun i ↦ by
    obtain ⟨w,hw⟩ := ha i
    exact ⟨w,(map_ne_zero (algebraMap K E)).mpr hw⟩)
  obtain ⟨B,hb,hb'⟩ := inverse A Q hq hq'
  exact ⟨A,B,hb,hb',ha'⟩

end BUFM.PositiveBG.RealCohomology.Descent

end
end


-- Positive.ComplexFermatEigenlines
section




/-! # Descent of the complex Fermat decomposition -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.Descent
open Matrix Module
universe u v w t
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 380000
variable {K : Type u} {E : Type v} [Field K] [Field E] [Algebra K E]
    {W : Type w} {I : Type t} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]

variable {G : Type*} {r : G → Matrix W W K} {eig : G → I → K}
structure ComplexBasis (r : G → Matrix W W K) (eig : G → I → K) (j : K →+* ℂ) where
  U : Matrix W I ℂ
  L : Matrix I W ℂ
  ul : U * L = 1
  lu : L * U = 1
  equivariant : ∀ g, (r g).map j * U = U * diagonal (fun i ↦ j (eig g i))

theorem ComplexBasis.descend {j : K →+* ℂ} (X : ComplexBasis r eig j)
    (hi : Function.Injective fun i g ↦ eig g i) :
    ∃ (A : Matrix W I K) (B : Matrix I W K),
      A * B = 1 ∧ B * A = 1 ∧ ∀ g, r g * A = A * diagonal (eig g) := by
  letI := j.toAlgebra
  exact Descent.descend (r := r) (eig := eig) X.ul X.lu hi X.equivariant

open Dwork.Fermat Dwork.DualPair.Integral.Diagonal
variable {m : ℕ} [NeZero m] {α : Type v} [Fintype α]

abbrev tuple (K : Type u) [Field K] (z : α → rootsOfUnity m K) (t : Characters α m) :=
  tupleChar (Dwork.DualPair.Integral.Diagonal.eigenvalue (RingHom.id K)) t.val z

theorem distinct {x : Kˣ} (hx : IsPrimitiveRoot x m) :
    Function.Injective fun t : Characters α m ↦ fun z ↦ tuple K z t :=
  fun _ _ h ↦ Characters.ext (tuple_injective
    (injective_of_differences (separates (RingHom.id K).injective hx)) (fun z ↦ congrFun h z))
end BUFM.PositiveBG.RealCohomology.Descent

end
end


-- Positive.OrbitOnSpecial
section



/-! # Product characters and orbits on the Steinberg representation -/
noncomputable section
namespace BUFM.Control.Adeles.Grid

universe u v w
set_option maxHeartbeats 1200000

open Matrix Module Finset Steinberg Jacquet
open scoped Classical
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 365000
variable {C : Grid.{u}} {F : Type u} [Field F]
variable [Fintype C.V] [∀ v, TopologicalSpace (C.groupAtOne v)]
  [∀ v, IsTopologicalGroup (C.groupAtOne v)]

def productCharacter (χ : ∀ v, (C.F v)ˣ →* F) : C.UnitsAtAll →* F where
  toFun g := ∏ v, χ v (g v)
  map_one' := by simp
  map_mul' a b := by simp [prod_mul_distrib]

omit [∀ v, TopologicalSpace (C.groupAtOne v)] [∀ v, IsTopologicalGroup (C.groupAtOne v)] in
theorem product_unramified {χ : ∀ v, (C.F v)ˣ →* F}
    (h : ∀ v (u : (C.F v)ˣ), u.val ∈ C.O v → u.inv ∈ C.O v → χ v u = 1) :
    UnramifiedTwist (productCharacter (C := C) χ) := by
  intro a ha
  exact prod_eq_one fun i _ ↦ h i (a i) (ha i).1 (ha i).2

theorem special_orbit {χ : ∀ v, (C.F v)ˣ →* F}
    (hc : ∀ v, Rect.CompactMod (lower C.ι (C.F v)))
    (h : ∀ v, Rect.Irreducible (lower C.ι (C.F v)) (Rect.steps C.ι (C.F v))
      ((χ v).comp GeneralLinearGroup.det)) :
    ProductFactor.ProductOrbit (fun v ↦ Rect.model (h v))
      (onSpecial (C := C) (productCharacter (C := C) χ)) := by
  exact Rect.product_orbit (U := C.groupAtOne) (B := fun v ↦ lower C.ι (C.F v))
    (S := fun v ↦ Rect.steps C.ι (C.F v))
    (χ := fun v ↦ (χ v).comp GeneralLinearGroup.det) hc h
    ((productCharacter (C := C) χ).comp C.determinant) (fun _ ↦ rfl)
    (C.pullbacks F) (C.pullbacks_eq F) (onSpecial (productCharacter (C := C) χ))
    (fun _ _ ↦ rfl)

end BUFM.Control.Adeles.Grid

end
end


-- Positive.SteinbergAtOnePlace
section



/-! # Steinberg types of simple local subrepresentations -/
noncomputable section
namespace BUFM.Jacquet
open Module LinearMap Finset
universe u v w
set_option maxHeartbeats 1200000

open Series Control Filter
open scoped Classical Topology

namespace Rect

variable {I F G : Type u} [Field F] [Group G] {U : I → Type u} [∀ i, Group (U i)]
    {B : ∀ i, Subgroup (U i)} {f : (∀ i, U i) → F}
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 230000

open Matrix Control.Steinberg
variable {ι E V : Type u} [Fintype ι] [LinearOrder ι] [Field E]
    [TopologicalSpace (GL ι E)] [IsTopologicalGroup (GL ι E)]
    [AddCommGroup V] [Module F V] {s : GL ι E →* Module.End F V} {O : Subring E}

/-- The usual unramified twist of the smooth Steinberg representation
on complete flags, with left parabolic pullbacks divided out. -/
def IsSteinberg (O : Subring E) (s : GL ι E →* Module.End F V) : Prop :=
  ∃ χ : Eˣ →* F, (∀ u : Eˣ, u.val ∈ O → u.inv ∈ O → χ u = 1) ∧
    ∃ e : special (lower ι E) (steps ι E) F ≃ₗ[F] V,
    ∀ g x, e (twisted (lower ι E) (steps ι E) (χ.comp GeneralLinearGroup.det) g x) =
      s g (e x)

def ContainsSteinberg (O : Subring E) (s : GL ι E →* Module.End F V) : Prop :=
  ∃ χ : Eˣ →* F, (∀ u : Eˣ, u.val ∈ O → u.inv ∈ O → χ u = 1) ∧
    ∃ h : Irreducible (lower ι E) (steps ι E) (χ.comp GeneralLinearGroup.det),
      (model h).Appears s

theorem IsSteinberg.occurs {D : Submodule F V} (b : Preserved s D)
    (hs : IsSteinberg (V := ↥D) (ι := ι) (F := F) O b.subaction)
    (hd : ProductFactor.Absolute (V := ↥D) (F := F) (G := GL ι E) b.subaction) :
    ContainsSteinberg O s := by
  obtain ⟨χ,hu,e,he⟩ := hs
  have h := hd.transport e he
  exact ⟨χ,hu,⟨h.simple,h.scalar,h.nonzero⟩,D.subtype.comp e.toLinearMap,
    D.subtype_injective.comp e.injective,fun g x ↦ congrArg Subtype.val (he g x)⟩

end Rect
end BUFM.Jacquet

end
end


-- Positive.SimultaneousSteinberg
section



/-! # A simultaneous constituent from individual Steinberg factors -/
noncomputable section
namespace BUFM.Control.Adeles.Grid

universe u v w
set_option maxHeartbeats 1200000

open Matrix Module Finset Steinberg Jacquet
open scoped Classical
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 365000
variable {C : Grid.{u}} {F : Type u} [Field F]
variable [Fintype C.V] [∀ v, TopologicalSpace (C.groupAtOne v)]
  [∀ v, IsTopologicalGroup (C.groupAtOne v)]

open CompactPoints
variable {A : Type u} {T : CompactPoints A} [MulAction C.GroupAt A]
    {Y : Submodule F (A → F)} {a : T.AutomorphicPart Y} {c : T.Part C.GroupAt}

theorem special_of_factors (j : ℂ ≃+* F) [CharZero F] (hc : Continuous c.factorMap.applied)
    (hB : ∀ v, Rect.CompactMod (lower C.ι (C.F v)))
    (m : ∀ v, Selector T.H (C.groupAtOne v))
    (hm : ∀ v (x : C.groupAtOne v), c.incl (Pi.mulSingle v x) = (m v).inl x)
    (hp : ∀ v g, (m v).out (c.incl g) = g v)
    (hs : ∀ v, Rect.ContainsSteinberg (ι := C.ι) (F := F) (V := ↥Y) (C.O v)
      (a.atPlace (m v).inl)) : SpecialConstituent c a := by
  haveI : Nontrivial Y := Submodule.nontrivial_iff_ne_bot.mpr a.simple.1
  obtain ⟨x,hx⟩ := exists_ne (0 : Y)
  obtain ⟨D,b,_⟩ := a.at_vector j c.factorMap hc hx
  unfold Rect.ContainsSteinberg at hs
  choose χ hu h using hs
  choose t ht using h
  have hA : ProductFactor.Factors (F := F) (V := ↥Y) (U := C.groupAtOne)
      a.whole c.incl (fun v ↦ Rect.model (t v)) := by
    refine ⟨m,?_,hp,a.irreducible,ht⟩
    intro v z
    exact ⟨Pi.mulSingle v z,hm v z,fun i hi ↦ Pi.mulSingle_eq_of_ne hi _⟩
  refine ⟨D,b,productCharacter (C := C) χ,product_unramified hu,?_⟩
  exact hA.embedding (special_orbit (C := C) (χ := χ) hB t) b.2.1 b.1

end BUFM.Control.Adeles.Grid

end
end


-- Positive.ReframeOnePeriodProjection
section


/-! # Basis changes on the selected component of a period module -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Module
open scoped TensorProduct Classical
universe u v w
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 480000

variable {R : Type v} {F : Type u} [Field R] [Field F] [Algebra R F] {n : ℕ}
namespace Coefficient.Source
variable (P : Source R F n)


open Matrix
variable (B : GL (Fin n) F)

/-- The underlying filtered object is fixed. The selected projection
is read in a new basis over the algebraic closure. -/
def reframe : Source R F n :=
  { P with
    read := ((Matrix.toLin' B.val).restrictScalars P.K).comp P.read
    linear := by
      intro b z
      change B.val *ᵥ P.read (P.act b z) = _ • B.val *ᵥ P.read z
      rw [P.linear,Matrix.mulVec_smul] }

theorem reframe_read (v : P.V) : (P.reframe B).read v = B.val *ᵥ P.read v := rfl

theorem reframe_project (g : P.E ≃ₐ[R] P.E) (z : P.L ⊗[P.K] P.V) :
    (P.reframe B).project g z = B.val *ᵥ P.project g z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero,Matrix.mulVec_zero]
  | tmul x z =>
    refine ((P.reframe B).project_tensor g x z).trans ?_
    rw [P.project_tensor,Matrix.mulVec_smul]
    rfl
  | add x y hx hy => rw [map_add,map_add,hx,hy,Matrix.mulVec_add]

theorem reframe_level (s : P.Label) (a : ℕ) :
    (P.reframe B).level s a = (P.level s a).map (Matrix.toLin' B.val) := by
  rw [level,level,Submodule.map_span,Set.image_image]
  apply congrArg (Submodule.span F)
  have e : ⇑((P.reframe B).project s.out) =
      fun z ↦ Matrix.toLin' B.val (P.project s.out z) :=
    funext (P.reframe_project B s.out)
  rw [e]
  rfl

theorem reframe_regular (h : P.regular) : (P.reframe B).regular := by
  intro s a
  rw [P.reframe_level B s a,← h s a]
  exact (Submodule.equivMapOfInjective (Matrix.toLin' B.val)
    (Matrix.mulVec_injective_iff_isUnit.mpr B.isUnit) (P.level s a)).finrank_eq.symm

end Coefficient.Source
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.BoundedRadicalsInOneNumberField
section



/-! # Bounded radicals in a number field -/
noncomputable section
namespace BUFM.Reduction.FieldView
open Primes Module NumberField
open scoped Classical
universe u
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 325000

namespace Rigidity
variable {K : Type u} [Field K] [NumberField K] {x y : K} {n : ℕ}

/-- The exponents of x are allowed to vary with the degree. -/
def radicals (x y : K) := {b : K | ∃ n l : ℕ, 0 < n ∧ l ≤ n ∧ b ^ n = y * x ^ l}

theorem finite_radicals (hx : IsIntegral ℤ x) (hy : IsIntegral ℤ y) :
    (radicals x y).Finite := by
  obtain ⟨X,hX⟩ := (Set.finite_range (fun φ : K →+* ℂ ↦ ‖φ x‖)).bddAbove
  obtain ⟨Y,hY⟩ := (Set.finite_range (fun φ : K →+* ℂ ↦ ‖φ y‖)).bddAbove
  apply (Embeddings.finite_of_norm_le K ℂ (max 1 Y * max 1 X)).subset
  rintro b ⟨n,l,hn,hl,e⟩
  refine ⟨IsIntegral.of_pow hn (e.symm ▸ hy.mul (hx.pow l)),fun φ ↦ ?_⟩
  apply le_of_pow_le_pow_left₀ hn.ne' (by positivity)
  rw [← norm_pow,← map_pow,e,map_mul,map_pow,norm_mul,norm_pow,mul_pow]
  have ha : ‖φ y‖ ≤ max 1 Y := le_max_of_le_right (hY ⟨φ,rfl⟩)
  have hb : ‖φ x‖ ≤ max 1 X := le_max_of_le_right (hX ⟨φ,rfl⟩)
  exact mul_le_mul (ha.trans (le_self_pow₀ (le_max_left 1 Y) hn.ne'))
    ((pow_le_pow_left₀ (norm_nonneg _) hb l).trans (pow_le_pow_right₀ (le_max_left 1 X) hl))
    (by positivity) (by positivity)

theorem finite_torsion (K : Type u) [Field K] [NumberField K] :
    {x : K | ∃ n : ℕ, 0 < n ∧ x ^ n = 1}.Finite := by
  refine (finite_radicals (x := (1 : K)) (y := 1) isIntegral_one isIntegral_one).subset ?_
  rintro x ⟨n,hn,hx⟩
  exact ⟨n,0,hn,Nat.zero_le _,by rw [hx,one_pow,one_mul]⟩

end Rigidity
end BUFM.Reduction.FieldView

end
end


-- Positive.TheRationalRadicalDeterminesTheExponent
section


/-! # Comparing exponents with a rational radical -/
noncomputable section
namespace BUFM.Reduction.FieldView
open Primes Module NumberField
open scoped Classical
universe u
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 325000

namespace Rigidity
variable {K : Type u} [Field K] [NumberField K] {x y : K} {n : ℕ}

omit [NumberField K] in
theorem cross_power {n m l k : ℕ} {a : K} (h : a ^ n = y * x ^ l)
    (h' : a ^ m = y * x ^ k) : y ^ m * x ^ (l*m) = y ^ n * x ^ (k*n) := by
  rw [pow_mul,pow_mul,← mul_pow,← mul_pow,← h,← h',← pow_mul,← pow_mul,mul_comm n]

theorem cross_two {n m l k : ℕ} {b : K} (h : b ^ n = 2 * 2 ^ l)
    (h' : b ^ m = 2 * 2 ^ k) : m + l*m = n + k*n := by
  have he : (2 : K) ^ (m+l*m) = 2 ^ (n+k*n) := by
    rw [pow_add,pow_add]
    exact cross_power h h'
  have hd : (2 : ℕ) ^ (m+l*m) = 2 ^ (n+k*n) := by
    apply Nat.cast_injective (R := K)
    simpa using he
  exact (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).injective hd

omit [NumberField K] in
theorem cross_torsion {n m l k : ℕ} {a : K} (lt : n < m) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : a ^ n = y * x ^ l) (h' : a ^ m = y * x ^ k) (eq : m + l*m = n + k*n) :
    (y / x) ^ (m-n) = 1 := by
  have e := cross_power h h'
  have hk : k*n = (m-n)+l*m := by omega
  have hp : y ^ m = y ^ n * y ^ (m-n) := by rw [← pow_add,Nat.add_sub_of_le lt.le]
  rw [hp,hk,pow_add x (m-n),← mul_assoc] at e
  have e' := mul_right_cancel₀ (pow_ne_zero _ hx) e
  rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ hx)]
  exact mul_left_cancel₀ (pow_ne_zero _ hy) e'

end Rigidity
end BUFM.Reduction.FieldView

end
end


-- Positive.ComparingAllRadicalsWithTheRadicalsOfTwo
section


/-! # A common exponent in the two radical equations forces a torsion ratio -/
noncomputable section
namespace BUFM.Reduction.FieldView
open Primes Module NumberField
open scoped Classical
universe u
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 325000

namespace Rigidity
variable {K : Type u} [Field K] [NumberField K] {x y : K} {n : ℕ}

theorem torsion_ratio (hx : x ≠ 0) (hy : y ≠ 0) (ax : IsIntegral ℤ x) (ay : IsIntegral ℤ y)
    (h : ∀ n : ℕ, 0 < n → ∃ l ≤ n, ∃ a b : K,
      a ^ n = y * x ^ l ∧ b ^ n = 2 * 2 ^ l) :
    ∃ n : ℕ, 0 < n ∧ (y / x) ^ n = 1 := by
  have atwo : IsIntegral ℤ (2 : K) := by
    simpa using (isIntegral_algebraMap (R := ℤ) (A := K) (x := 2))
  let S := radicals x y ×ˢ radicals (2 : K) 2
  haveI : Finite S := (finite_radicals ax ay).prod (finite_radicals atwo atwo)
  have he (i : ℕ) : ∃ l : ℕ, ∃ z : S, z.val.1 ^ (i+1) = y * x ^ l ∧
      z.val.2 ^ (i+1) = 2 * 2 ^ l := by
    obtain ⟨l,hl,a,b,ha,hb⟩ := h (i+1) (by omega)
    exact ⟨l,⟨(a,b),⟨i+1,l,by omega,hl,ha⟩,⟨i+1,l,by omega,hl,hb⟩⟩,ha,hb⟩
  choose l z hz using he
  obtain ⟨i,j,hne,heq⟩ := Finite.exists_ne_map_eq_of_infinite z
  obtain ⟨ha,hb⟩ := hz i
  obtain ⟨ha',hb'⟩ := hz j
  rw [heq] at ha hb
  rcases lt_or_gt_of_ne hne with lt | lt
  · exact ⟨j+1-(i+1),by omega,cross_torsion (by omega) hx hy ha ha' (cross_two hb hb')⟩
  exact ⟨i+1-(j+1),by omega,cross_torsion (by omega) hx hy ha' ha (cross_two hb' hb)⟩

end Rigidity
end BUFM.Reduction.FieldView

end
end


-- Positive.CyclotomicCorrectionOfARadical
section



/-! # A cyclotomic correction fixing every radical of the given degree -/
noncomputable section
namespace BUFM.Reduction.FieldView
open Primes Module NumberField
open scoped Classical
universe u
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 325000

namespace Rigidity
variable {K : Type u} [Field K] [NumberField K] {x y : K} {n : ℕ}

variable (s : AlgebraicClosure K ≃+* AlgebraicClosure K)

def Central (s : AlgebraicClosure K ≃+* AlgebraicClosure K) : Prop :=
  ∀ (g : GK K) a, s (actOn g a) = actOn g (s a)

theorem descends (a : AlgebraicClosure K) (h : ∀ g : GK K, actOn g a = a) :
    ∃ b : K, algebraMap K _ b = a := by
  apply IntermediateField.mem_bot.mp
  rw [← InfiniteGalois.fixedField_fixingSubgroup
    (⊥ : IntermediateField K (AlgebraicClosure K)),IntermediateField.mem_fixedField_iff]
  exact fun g _ ↦ h g

theorem correction (hn : 0 < n) : ∃ l ≤ n, ∀ z, z ^ n = 1 → s z * z ^ l = 1 := by
  haveI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) n
  obtain ⟨l,hl,he⟩ := hζ.eq_pow_of_pow_eq_one
    (ξ := (s ζ)⁻¹) (by rw [inv_pow,← map_pow,hζ.pow_eq_one,map_one,inv_one])
  have hz : s ζ * ζ ^ l = 1 := by
    rw [he,mul_inv_cancel₀ ((map_ne_zero_iff s s.injective).mpr (hζ.ne_zero hn.ne'))]
  refine ⟨l,hl.le,?_⟩
  intro z h
  obtain ⟨i,_,rfl⟩ := hζ.eq_pow_of_pow_eq_one h
  rw [map_pow,← pow_mul,mul_comm i,pow_mul,← mul_pow,hz,one_pow]

theorem adjusted (hs : Central s) (hn : 0 < n) {l : ℕ}
    (he : ∀ z, z ^ n = 1 → s z * z ^ l = 1) (hx : x ≠ 0)
    (hy : s (algebraMap K _ x) = algebraMap K _ y) :
    ∃ a : K, a ^ n = y * x ^ l := by
  let j := algebraMap K (AlgebraicClosure K)
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (j x) hn
  have hr' : r ≠ 0 := fun h ↦ by
    rw [h,zero_pow hn.ne'] at hr
    exact hx (j.injective (hr.symm.trans (map_zero j).symm))
  obtain ⟨a,ha⟩ := descends (s r * r ^ l) (by
    intro g
    let z := actOn g r / r
    have hz : z ^ n = 1 := by
      rw [show z = _ from rfl,div_pow,← map_pow,hr,(actOn g).commutes,div_self ((map_ne_zero j).mpr hx)]
    have ht : actOn g r = z * r := (div_mul_cancel₀ _ hr').symm
    rw [map_mul,map_pow,← hs,ht,map_mul,mul_pow,mul_mul_mul_comm,he z hz,one_mul])
  refine ⟨a,j.injective ?_⟩
  change j a = _ at ha
  rw [map_pow,ha,mul_pow,← map_pow,← pow_mul,mul_comm l n,pow_mul,hr,map_mul,map_pow]
  exact congrArg (fun t ↦ t * (j x)^l) hy

end Rigidity
end BUFM.Reduction.FieldView

end
end


-- Positive.RigidityFromTorsionRatiosOfIntegralTranslates
section


/-! # Rigidity on algebraic integers from the ratios of their translates -/
noncomputable section
namespace BUFM.Reduction.FieldView
open Primes Module NumberField
open scoped Classical
universe u
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 325000

namespace Rigidity
variable {K : Type u} [Field K] [NumberField K] {x y : K} {n : ℕ}

theorem translates (h : ∀ i : ℕ, ∃ r : K, (∃ n : ℕ, 0 < n ∧ r ^ n = 1) ∧
    y + i = r * (x + i)) : y = x := by
  let S := {r : K | ∃ n : ℕ, 0 < n ∧ r ^ n = 1}
  haveI : Finite S := finite_torsion K
  have e (i : ℕ) : ∃ r : S, y + i = r.val * (x + i) := by
    obtain ⟨r,hr,h₁⟩ := h i
    exact ⟨⟨r,hr⟩,h₁⟩
  choose f hf using e
  obtain ⟨i,j,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite f
  have h₁ := hf i
  rw [he] at h₁
  have h₂ := hf j
  have h₃ : ((i : K) - j) = (f j).val * (i - (j : K)) := by
    calc
      _ = (y + i) - (y + j) := by ring
      _ = _ := by rw [h₁,h₂];ring
  have nd : ((i : K) - j) ≠ 0 := sub_ne_zero.mpr fun h ↦ hne (Nat.cast_injective h)
  have he' := mul_right_cancel₀ nd (h₃.symm.trans (one_mul _).symm)
  rw [he',one_mul] at h₂
  exact add_right_cancel h₂

omit [NumberField K] in
theorem mapped_integral (s : AlgebraicClosure K ≃+* AlgebraicClosure K)
    (h : s (algebraMap K _ x) = algebraMap K _ y) (hx : IsIntegral ℤ x) : IsIntegral ℤ y := by
  have h₀ (t : K) := isIntegral_algebraMap_iff (x := t) (R := ℤ) (algebraMap K (AlgebraicClosure K)).injective
  rw [← h₀,← h]
  exact IsIntegral.map s.toRingHom.toIntAlgHom ((h₀ x).mpr hx)

theorem torsion_at (s : AlgebraicClosure K ≃+* AlgebraicClosure K) (hs : Central s)
    (h : s (algebraMap K _ x) = algebraMap K _ y) (hx : IsIntegral ℤ x) :
    ∃ r : K, (∃ n : ℕ, 0 < n ∧ r ^ n = 1) ∧ y = r * x := by
  have iff : y = 0 ↔ x = 0 := by
    rw [← map_eq_zero_iff (algebraMap K (AlgebraicClosure K)) (algebraMap K _).injective,
      ← h,map_eq_zero_iff s s.injective,map_eq_zero_iff _ (algebraMap K _).injective]
  by_cases hz : x = 0
  · exact ⟨1,⟨1,by decide,one_pow _⟩,by rw [iff.mpr hz,hz,mul_zero]⟩
  refine ⟨y / x,torsion_ratio hz (iff.not.mpr hz) hx (mapped_integral s h hx) ?_,
    (div_mul_cancel₀ _ hz).symm⟩
  intro n hn
  obtain ⟨l,hl,he⟩ := correction s hn
  obtain ⟨a,ha⟩ := adjusted s hs hn he hz h
  obtain ⟨b,hb⟩ := adjusted s hs hn he (x := 2) (y := 2) (by norm_num) (by rw [map_ofNat,map_ofNat])
  exact ⟨l,hl,a,b,ha,hb⟩

end Rigidity
end BUFM.Reduction.FieldView

end
end


-- Positive.TheCentralizerActsTriviallyOnTheBase
section


/-! # An automorphism centralizing the absolute Galois group fixes the base -/
noncomputable section
namespace BUFM.Reduction.FieldView
open Primes Module NumberField
open scoped Classical
universe u
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 325000

namespace Rigidity
variable {K : Type u} [Field K] [NumberField K] {x y : K} {n : ℕ}

variable {s : AlgebraicClosure K ≃+* AlgebraicClosure K}

theorem Central.integral (hs : Central s) (hx : IsIntegral ℤ x) :
    s (algebraMap K _ x) = algebraMap K _ x := by
  obtain ⟨y,hy⟩ := descends (s (algebraMap K _ x)) (fun g ↦ by rw [← hs,(actOn g).commutes])
  have he : y = x := by
    apply translates
    intro i
    have hi : IsIntegral ℤ (i : K) := by
      simpa using (isIntegral_algebraMap (R := ℤ) (A := K) (x := i))
    exact torsion_at s hs (by rw [map_add,map_add,map_add,← hy,map_natCast,map_natCast])
      (hx.add hi)
  exact hy.symm.trans (congrArg _ he)

theorem Central.base (hs : Central s) (x : K) :
    s (algebraMap K _ x) = algebraMap K _ x := by
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
  rw [map_div₀,map_div₀]
  exact congrArg₂ (· / ·) (hs.integral a.prop) (hs.integral b.prop)

omit [NumberField K] in
theorem Central.extension {A : Type u} [Field A] [Algebra K A] (hs : Central s)
    (W : FieldView K A) :
    Central ((W.e.symm.toRingEquiv.trans s).trans W.e.toRingEquiv) := by
  intro g a
  obtain ⟨x,rfl⟩ := W.e.surjective a
  change W.e (s (W.e.symm (actOn g (W.e x)))) = actOn g (W.e (s (W.e.symm (W.e x))))
  rw [← W.compat,W.e.symm_apply_apply,W.e.symm_apply_apply,hs,W.compat]

theorem Central.trivial (hs : Central s) (z : AlgebraicClosure K) : s z = z := by
  let H := IntermediateField.adjoin K {z}
  haveI : FiniteDimensional K H :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral z)
  haveI : NumberField H := NumberField.of_module_finite K H
  let t : H := ⟨z,IntermediateField.mem_adjoin_simple_self K z⟩
  haveI : IsAlgClosure H (AlgebraicClosure K) := ⟨inferInstance,inferInstance⟩
  let e := IsAlgClosure.equiv H (AlgebraicClosure K) (AlgebraicClosure H)
  let W : FieldView K H := ⟨e.restrictScalars K⟩
  have h₀ := (hs.extension W).base t
  change e (s (e.symm (algebraMap H _ t))) = algebraMap H _ t at h₀
  rw [← e.commutes t,e.symm_apply_apply] at h₀
  exact e.injective h₀

end Rigidity
end BUFM.Reduction.FieldView

end
end


-- Positive.RecoveringTheEmbeddingFromItsActionOnGaloisGroups
section



/-! # Galois restriction determines the identification of algebraic closures -/
noncomputable section
namespace BUFM.Reduction.FieldView
open Primes Module NumberField
open scoped Classical
universe u
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 325000

namespace Rigidity
variable {K : Type u} [Field K] [NumberField K] {x y : K} {n : ℕ}

variable {F N H : Type u} [Field F] [Field N] [Field H]
    [Algebra F K] [Algebra F N] [Algebra F H] [Algebra N K] [Algebra H K]
    [IsScalarTower F N K] [IsScalarTower F H K]

/-- Equality on the absolute groups already determines the maps on the
algebraic closures, even if the maps have been chosen independently. -/
theorem faithful {V W : FieldView F K} (h : ∀ g, V.emb g = W.emb g)
    (x : AlgebraicClosure F) : V.e x = W.e x := by
  let s := W.e.symm.toRingEquiv.trans V.e.toRingEquiv
  have hs : Central s := by
    intro g a
    obtain ⟨y,rfl⟩ := W.e.surjective a
    change V.e (W.e.symm (actOn g (W.e y))) = actOn g (V.e (W.e.symm (W.e y)))
    rw [← W.compat,W.e.symm_apply_apply,W.e.symm_apply_apply,← h,V.compat]
  have he := hs.trivial (W.e x)
  change V.e (W.e.symm (W.e x)) = W.e x at he
  rwa [W.e.symm_apply_apply] at he

theorem square {Q : FieldView F N} {Z : FieldView N K}
    {W : FieldView F H} {D : FieldView H K}
    (h : ∀ g, Q.emb (Z.emb g) = W.emb (D.emb g)) (x : AlgebraicClosure F) :
    Z.e (Q.e x) = D.e (W.e x) := by
  exact faithful (V := Q.tower Z) (W := W.tower D)
    (fun g ↦ by rw [← tower_emb,← tower_emb,h]) x

theorem square_label {Q : FieldView F N} {Z : FieldView N K}
    {W : FieldView F H} {D : FieldView H K}
    (h : ∀ g, Q.emb (Z.emb g) = W.emb (D.emb g)) (ζ : N) :
    D.e (W.e (Q.subfield ζ)) = algebraMap K _ (algebraMap N K ζ) := by
  rw [← square h,Q.over,Z.e.commutes]
  exact IsScalarTower.algebraMap_apply N K (AlgebraicClosure K) ζ

end Rigidity
end BUFM.Reduction.FieldView

end
end
