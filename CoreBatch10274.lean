import CoreBatch10269
import Positive.RationalMultiplier
import CoreBatch00201
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dual.Lemmas
import CoreBatch00209
import CoreBatch00741
import CoreBatch00202
import BUFM.IntegralRootExtension
import BUFM.RootsUnchanged


-- Positive.SymplecticPoint
section



/-! # An arbitrary residual symplectic representation over the rational field -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock Dwork.Correction Avoidance Completions AtCoefficient OrderedFlag
namespace SinglePlace
variable {p : ℕ} [Fact p.Prime] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {k F : Type u} [Field k] [Finite k] [CharP k p] [Field F] [NumberField F]
    {s : GK F →* GL ι k} {P : GL ι k} {A₀ : Spectra.{u}}

inductive SymplecticPoint (p : ℕ) [Fact p.Prime] (A₀ : Spectra.{u})
    (s : GK F →* GL ι k) (P : GL ι k) (C : AlgebraicField F) : Prop
  | point {L : Type u} [Field L] [NumberField L] [Algebra F L] (W : FieldView F L)
      (hr : RealBase L) (hd : W.subfield.fieldRange ⊓ C = ⊥)
      {R : Curves.Valuation.{u} p} [CharZero R.D] (κ : ℤ_[p] →+* R.D)
      (f : k →+* ResidueField R.D) (h : ℕ) (roots : RootList p h ι R.D)
      (large : 2 * Fintype.card ι + 1 < Nat.card (ResidueField R.D))
      (w : GK L →* GL ι R.D) (J : GL ι R.D) (u : GL ι (ResidueField R.D))
      (hw : Equation id w J (cyclicPower L κ ((Fintype.card ι:ℤ)-1)))
      (ha : J.valᵀ = -J.val)
      (hrep : ∀ g, (u⁻¹ * GeneralLinearGroup.map (residue R.D) (w g) * u).val =
        f.mapMatrix (s (W.emb g)).val)
      (hform : u.inv * (residue R.D).mapMatrix J.val * u.invᵀ = f.mapMatrix P.val)
      {E : Type u} [Field E] [CharZero E] [IsAlgClosed E] [TopologicalSpace E] [T2Space E]
      (j : FractionRing R.D →+* E) (T : GK L →* GL ι E)
      (ht : GoodTraces j w T) (hs : Semisimple T.range)
      (Z : Parameter T (epsilon L p).ker) (hT : A₀.real (j.comp ((inc R).comp κ)) T)

/-- This asks for the specialization occurring inside the odd Dwork proof,
including the additional negative valuation and the actual residual isometry.
The residual semisimplification alone would not supply this assertion. -/
def SymplecticSpecialization (A₀ : Spectra.{u}) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
    ∀ (F : Type u) [Field F] [NumberField F], finrank ℚ F = 1 →
    ∀ (ι k : Type u) [Fintype ι] [LinearOrder ι] [Field k] [Finite k] [CharP k p],
    0 < Fintype.card ι → Even (Fintype.card ι) →
    ∀ (s : GK F →* GL ι k) (P : GL ι k),
    IsLocallyConstant s → Equation id s P (oddChar p (Fintype.card ι) k (MonoidHom.id (GK F))) →
    P.valᵀ = -P.val → (∀ i, P.val i i = 0) →
    ∀ B : AlgebraicField F, FiniteDimensional F B → IsGalois F B → SymplecticPoint p A₀ s P B

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.DualAlternating
section



/-! # The inverse matrix of an alternating pairing as a polarization -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock Dwork.Correction
namespace SinglePlace
variable {ι R : Type u} [Fintype ι] [DecidableEq ι] [CommRing R]
    {A B C : GL ι R} {c : R}

theorem inverse_similitude (h : A.valᵀ * B.val * A.val = c • B.val) :
    A.val * B.inv * A.valᵀ = c • B.inv := by
  apply B.isUnit.mul_right_inj.mp
  apply ((isUnit_transpose _).mpr A.isUnit).mul_right_inj.mp
  simp only [← mul_assoc,h,Matrix.smul_mul,Matrix.mul_smul]
  rw [B.val_inv,one_mul,mul_assoc,B.val_inv,mul_one]

theorem inverse_alternating (h : B.valᵀ = -B.val) : B.invᵀ = -B.inv := by
  apply B.isUnit.mul_right_inj.mp
  rw [mul_neg,B.val_inv,← neg_eq_iff_eq_neg,← neg_mul,← h,← transpose_mul,B.inv_val,transpose_one]

theorem inverse_isometry (h : A.valᵀ * B.val * A.val = C.inv) :
    A.inv * B.inv * A.invᵀ = C.val := by
  apply (C⁻¹).isUnit.mul_right_inj.mp
  change C.inv * _ = C.inv * C.val
  rw [C.inv_val,← h,← mul_assoc,← mul_assoc,mul_assoc _ A.val A.inv,A.val_inv,mul_one,
    mul_assoc _ B.val B.inv,B.val_inv,mul_one,← transpose_mul,A.inv_val,transpose_one]

theorem conjugate_intertwiner (h : B.val * A.val = A.val * C.val) :
    (A⁻¹ * B * A).val = C.val := by
  change A.inv * B.val * A.val = _
  rw [mul_assoc,h,← mul_assoc,A.inv_val,one_mul]

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.AntiInvolution
section



/-! # The fixed Lagrangian of an anti-symplectic involution -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace Anti
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]

structure Datum (k V : Type u) [Field k] [AddCommGroup V] [Module k V] where
  C : V →ₗ[k] V
  B : LinearMap.BilinForm k V
  odd : (2 : k) ≠ 0
  inv : ∀ x, C (C x) = x
  perfect : B.Nondegenerate
  skew : ∀ x y, B x y = -B y x
  anti : ∀ x y, B (C x) (C y) = -B x y

namespace Datum
variable (D : Datum k V)

def fixed := LinearMap.ker (D.C - LinearMap.id)

theorem fixed_iff {x : V} : x ∈ D.fixed ↔ D.C x = x := by
  simp only [fixed,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,sub_eq_zero]

def average : V →ₗ[k] D.fixed :=
  ((2 : k)⁻¹ • (LinearMap.id + D.C)).codRestrict D.fixed (by
    intro x
    apply D.fixed_iff.mpr
    simp only [LinearMap.smul_apply,LinearMap.add_apply,LinearMap.id_apply,map_smul,map_add,
      D.inv,add_comm (D.C x)])

theorem avg (x : V) : (D.average x).val = (2 : k)⁻¹ • (x + D.C x) := rfl

theorem on_fixed (x : D.fixed) : D.average x = x := by
  apply Subtype.ext
  rw [D.avg,D.fixed_iff.mp x.property,← two_smul k,inv_smul_smul₀ D.odd]

theorem exchanged (x y : V) : D.B (D.C x) y = -D.B x (D.C y) := by
  rw [← D.anti,D.inv]

theorem vanishes (x y : D.fixed) : D.B x y = 0 := by
  have he := D.anti x y
  rw [D.fixed_iff.mp x.property,D.fixed_iff.mp y.property] at he
  have hd : 2 * D.B x y = 0 := by rw [two_mul,← sub_neg_eq_add,← he,sub_self]
  exact (mul_eq_zero.mp hd).resolve_left D.odd

end Datum

end Anti

end BUFM.PositiveBG

end
end


-- Positive.LagrangianChart
section


/-! # Hyperbolic coordinates attached to the fixed subspace -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace Anti
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]

namespace Datum
variable (D : Datum k V)

def pairing : V →ₗ[k] Dual k D.fixed where
  toFun x := (D.B x).domRestrict D.fixed
  map_add' x y := by ext z; simp
  map_smul' a x := by ext z; simp

theorem eval_pairing (x : V) (y : D.fixed) : D.pairing x y = D.B x y := rfl

def chart := D.average.prod D.pairing

theorem formula (x y : V) : D.B x y =
    (D.chart x).2 (D.chart y).1 - (D.chart y).2 (D.chart x).1 := by
  symm
  change D.B x (D.average y).val - D.B y (D.average x).val = D.B x y
  rw [D.avg,D.avg,map_smul,map_smul,map_add,map_add,D.skew y x,
    D.skew y (D.C x),D.exchanged,neg_neg,smul_eq_mul,smul_eq_mul,
    ← mul_sub,add_sub_add_right_eq_sub,sub_neg_eq_add,← two_mul,inv_mul_cancel_left₀ D.odd]

theorem chart_injective : Function.Injective D.chart := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply D.perfect
  intro y
  rw [D.formula,hx]
  simp

theorem chart_conj (x : V) : D.chart (D.C x) = ((D.chart x).1, -(D.chart x).2) := by
  apply Prod.ext
  · change D.average (D.C x) = D.average x
    apply Subtype.ext
    rw [D.avg,D.inv,D.avg,add_comm]
  change D.pairing (D.C x) = -D.pairing x
  ext y
  rw [D.eval_pairing,D.exchanged,D.fixed_iff.mp y.property]
  rfl

end Datum

end Anti

end BUFM.PositiveBG

end
end


-- Positive.FixedDuality
section



/-! # Every functional on the fixed Lagrangian is represented -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace Anti
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]

namespace Datum
variable (D : Datum k V)

variable [FiniteDimensional k V]

theorem chart_surjective : Function.Surjective D.chart := by
  rintro ⟨x,φ⟩
  obtain ⟨a,ha⟩ := LinearMap.exists_extend φ
  obtain ⟨y,hy⟩ := (D.B.toDual D.perfect).surjective a
  refine ⟨y + (x - D.average y).val,Prod.ext ?_ ?_⟩
  · change D.average (y + (x - D.average y).val) = x
    rw [map_add,D.on_fixed,add_sub_cancel]
  change D.pairing (y + (x - D.average y).val) = φ
  ext z
  rw [D.eval_pairing,map_add,LinearMap.add_apply,D.vanishes,add_zero]
  change D.B y z = φ z
  rw [← LinearMap.BilinForm.toDual_def D.perfect,hy,← ha]
  rfl

def coordinates : V ≃ₗ[k] D.fixed × Dual k D.fixed :=
  LinearEquiv.ofBijective D.chart ⟨D.chart_injective,D.chart_surjective⟩

theorem half_rank : finrank k V = finrank k D.fixed + finrank k D.fixed := by
  have h := D.coordinates.finrank_eq
  rw [finrank_prod,Subspace.dual_finrank_eq] at h
  exact h

def same_rank (D' : Datum k V) : D.fixed ≃ₗ[k] D'.fixed :=
  LinearEquiv.ofFinrankEq _ _ (by have h := D.half_rank; have g := D'.half_rank; omega)

end Datum

end Anti

end BUFM.PositiveBG

end
end


-- Positive.AntiConjugacy
section


/-! # Conjugacy of pairs with an anti-symplectic involution -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace Anti
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]

namespace Datum
variable (D : Datum k V)

variable [FiniteDimensional k V] (E : Datum k V)

def transport : V ≃ₗ[k] V :=
  D.coordinates.trans (((D.same_rank E).prodCongr (D.same_rank E).symm.dualMap).trans
    E.coordinates.symm)

theorem transport_coordinates (x : V) :
    E.chart (D.transport E x) =
    (D.same_rank E (D.chart x).1,(D.same_rank E).symm.dualMap (D.chart x).2) :=
  E.coordinates.apply_symm_apply _

theorem conjugate (x : V) : D.transport E (D.C x) = E.C (D.transport E x) := by
  apply E.chart_injective
  rw [D.transport_coordinates,D.chart_conj,E.chart_conj,D.transport_coordinates]
  simp only [map_neg]

theorem isometry (x y : V) : E.B (D.transport E x) (D.transport E y) = D.B x y := by
  rw [E.formula,D.formula,D.transport_coordinates,D.transport_coordinates]
  simp only [LinearEquiv.dualMap_apply,LinearEquiv.symm_apply_apply]

end Datum

end Anti

end BUFM.PositiveBG

end
end


-- Positive.AntiMatrix
section


/-! # Passage from symplectic involution matrices to perfect forms -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace Anti
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {C B : GL ι k}

structure Negative (C B : GL ι k) : Prop where
  odd : (2 : k) ≠ 0
  involution : C * C = 1
  skew : B.valᵀ = -B.val
  relation : C.valᵀ * B.val * C.val = -B.val

def Negative.data (h : Negative C B) : Datum k (ι → k) where
  C := toLin' C.val
  B := toBilin' B.val
  odd := h.odd
  inv x := by
    have he : C.val * C.val = 1 := congrArg Units.val h.involution
    rw [← LinearMap.comp_apply,← toLin'_mul,he,toLin'_one,LinearMap.id_apply]
  perfect := nondegenerate_toBilin'_iff.mpr (nondegenerate_iff_det_ne_zero.mpr
    (GeneralLinearGroup.det B).ne_zero)
  skew x y := by
    rw [toBilin'_apply',toBilin'_apply',dotProduct_mulVec,dotProduct_comm,← mulVec_transpose,
      h.skew,neg_mulVec,dotProduct_neg]
  anti x y := by
    rw [← LinearMap.BilinForm.comp_apply,toBilin'_comp,h.relation,map_neg]
    rfl

def matrix (e : (ι → k) ≃ₗ[k] (ι → k)) : GL ι k where
  val := LinearMap.toMatrix' e.toLinearMap
  inv := LinearMap.toMatrix' e.symm.toLinearMap
  val_inv := by rw [← LinearMap.toMatrix'_comp,← LinearMap.toMatrix'_id]; congr 1; ext x; simp
  inv_val := by rw [← LinearMap.toMatrix'_comp,← LinearMap.toMatrix'_id]; congr 1; ext x; simp

theorem matrix_map (e : (ι → k) ≃ₗ[k] (ι → k)) :
    toLin' (matrix e).val = e.toLinearMap := toLin'_toMatrix' _

end Anti

end BUFM.PositiveBG

end
end


-- Positive.AntiIsometry
section


/-! # The real points on a simultaneous symplectic isomorphism cover -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace Anti
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {C B : GL ι k}

variable {C' B' : GL ι k}

def Intertwining (C B C' B' : GL ι k) : Prop :=
  ∃ U : GL ι k, C'.val * U.val = U.val * C.val ∧ U.valᵀ * B'.val * U.val = B.val

theorem Negative.isometry (h : Negative C B) (h' : Negative C' B') :
    Intertwining C B C' B' := by
  let e := h.data.transport h'.data
  refine ⟨matrix e,?_,?_⟩
  · apply toLin'.injective
    rw [toLin'_mul,toLin'_mul,matrix_map]
    exact LinearMap.ext fun x ↦ (h.data.conjugate h'.data x).symm
  apply toBilin'.injective
  rw [← toBilin'_comp,matrix_map]
  exact LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ h.data.isometry h'.data x y

def AllReal (k : Type u) [Field k] (ι : Type u) [Fintype ι] [DecidableEq ι] :=
  ∀ C B C' B' : GL ι k, Negative C B → Negative C' B' → Intertwining C B C' B'

theorem all_real : AllReal k ι :=
  fun _ _ _ _ h h' ↦ h.isometry h'

end Anti

end BUFM.PositiveBG

end
end


-- Positive.DualSymplectic
section



/-! # The prescribed alternating form and the similitude in the original representation -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock Dwork.Correction
namespace SinglePlace
variable {ι R : Type u} [Fintype ι] [DecidableEq ι] [CommRing R]
    {A B C : GL ι R} {c : R}

def transposed (A : GL ι R) : GL ι R where
  val := A.valᵀ
  inv := A.invᵀ
  val_inv := by rw [← transpose_mul,A.inv_val,transpose_one]
  inv_val := by rw [← transpose_mul,A.val_inv,transpose_one]

theorem covariant (h : A.val * B.val * A.valᵀ = c • B.val) :
    A.valᵀ * B.inv * A.val = c • B.inv := by
  have he : (transposed A).valᵀ = A.val := transpose_transpose _
  have hh : (transposed A).valᵀ * B.val * (transposed A).val = c • B.val := by
    rw [he]
    exact h
  have hd := inverse_similitude (A := transposed A) (B := B) hh
  rw [he] at hd
  exact hd

variable {k : Type u} [Field k] {G : Type u} [Group G] {s : G →* GL ι k} {P : GL ι k}
    {χ : G →* kˣ}

theorem form_equation (h : Equation id s P χ) (g : G) :
    (s g).valᵀ * P.inv * (s g).val = (χ g).val • P.inv :=
  covariant (A := s g) (B := P) (h g)

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.SymplecticInput
section



/-! # Actual alternating data for the rational symplectic input -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock Dwork.Correction Avoidance Completions AtCoefficient OrderedFlag
namespace SinglePlace
variable {p : ℕ} [Fact p.Prime] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {k F : Type u} [Field k] [Finite k] [CharP k p] [Field F] [NumberField F]
    {s : GK F →* GL ι k} {P : GL ι k} {A₀ : Spectra.{u}}

structure SymplecticInput (p : ℕ) [Fact p.Prime] (s : GK F →* GL ι k) (P : GL ι k)
    [CharP k p] : Prop where
  locally : IsLocallyConstant s
  skew : P.invᵀ = -P.inv
  alternates : ∀ i, P.inv i i = 0
  form : ∀ g, (s g).valᵀ * P.inv * (s g).val =
    (oddChar p (Fintype.card ι) k (MonoidHom.id (GK F)) g).val • P.inv
  real : ∀ (φ : F →+* ℂ) (c : GK F), RealLift φ c → Anti.Negative (s c) P⁻¹

omit [Finite k] in
theorem symplectic_input (hp : p ≠ 2) (he : Even (Fintype.card ι))
    (hl : IsLocallyConstant s)
    (hs : Equation id s P (oddChar p (Fintype.card ι) k (MonoidHom.id (GK F))))
    (ha : P.valᵀ = -P.val) : SymplecticInput p s P := by
  have ht := odd_residue_two k hp
  have hk := inverse_alternating (B := P) ha
  refine ⟨hl,hk,even_skew (P := P⁻¹) ht hk,form_equation hs,?_⟩
  intro φ c hc
  refine ⟨ht,by rw [← map_mul,hc.square,map_one],hk,?_⟩
  have hd := form_equation hs c
  rw [odd_residue_sign he hc,Units.val_neg,Units.val_one,neg_one_smul] at hd
  exact hd

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.RealSymplecticCover
section




/-! # Real points of the symplectic isomorphism scheme -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Completions Avoidance
open scoped TensorProduct
namespace Specialization
variable {K L : Type u} [Field K] [Field L]

open SinglePlace
variable {p : ℕ} [Fact p.Prime] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {k F : Type u} [Field k] [CharP k p] [Field F] [NumberField F]
    {s : GK F →* GL ι k} {P : GL ι k} [Algebra F K] {W : FieldView F K} {X : Family K}

omit [Fact p.Prime] [CharP k p] in
theorem mapped_sign {C B : GL ι k} (h : Anti.Negative C B) (f : k →+* L) :
    Anti.Negative (GeneralLinearGroup.map f C) (GeneralLinearGroup.map f B) := by
  refine ⟨?_,?_,Dwork.Correction.skew_extend h.skew f,?_⟩
  · simpa only [map_ofNat] using (map_ne_zero_iff f f.injective).mpr h.odd
  · rw [← map_mul,h.involution,map_one]
  have he := congrArg f.mapMatrix h.relation
  rw [map_mul,map_mul,map_neg] at he
  exact he

/-- On the real fibre, Galois acts on each isomorphism by left
composition by the target and right composition by the inverse source. -/
inductive RealIsomorphisms (X : Family K) (c : GK K) (C B : GL ι k) : Prop
  | fibre {k₀ k₁ : Type u} [Field k₀] [Field k₁] (f : k →+* k₀)
      (D J : GL ι k₀) (C' B' D' J' : GL ι k₁)
      (h₀ : Anti.Negative D J) (h₁ : Anti.Negative C' B') (h₂ : Anti.Negative D' J')
      (point : ∀ U : GL ι k₀, U.valᵀ * J.val * U.val = f.mapMatrix B.val →
        ∀ V : GL ι k₁, V.valᵀ * J'.val * V.val = B'.val →
        D.val * U.val = U.val * f.mapMatrix C.val → D'.val * V.val = V.val * C'.val →
        ∃ z : X.A →ₐ[K] AlgebraicClosure K, ∀ a, actOn c (z a) = z a)

omit [NumberField F] in
theorem real_isomorphisms [NumberField K] (hK : RealBase K) (h : SymplecticInput p s P)
    (hf : ∀ (σ : K →+* ℂ) (c : GK K), RealLift σ c → RealIsomorphisms X c (s (W.emb c)) P⁻¹) :
    RealPoints K X.A := by
  apply real_points hK
  intro σ c hc
  have hs := h.real _ _ (W.descends_real hc)
  cases hf σ c hc with
  | fibre f D J C' B' D' J' h₀ h₁ h₂ point =>
    obtain ⟨U,hU,hu⟩ := (mapped_sign hs f).isometry h₀
    obtain ⟨V,hV,hv⟩ := h₁.isometry h₂
    exact point U hu V hv hU hV

end Specialization

end BUFM.PositiveBG

end
end


-- Positive.IsometrySet
section



/-! # The finite set of isometries and its fundamental group action -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000
open Primes Completions SinglePlace
namespace Isometries

variable {ι k k' : Type u} [Fintype ι] [LinearOrder ι] [Field k] [Field k']
    {Γ : Type v} [Group Γ] {G : Type w} [Group G] {pr : Γ →* G}
    {B J : GL ι k} {B' J' : GL ι k'}
    {s : G →* GL ι k} {t : Γ →* GL ι k} {s' : G →* GL ι k'} {t' : Γ →* GL ι k'}

def Space (B J : GL ι k) :=
  {U : GL ι k // U.valᵀ * J.val * U.val = B.val}

instance [Finite k] : Finite (Space B J) := by
  unfold Space
  infer_instance

def pull (J U : GL ι k) := U.valᵀ * J.val * U.val

theorem pull_mul (J U V : GL ι k) :
    pull J (U * V) = V.valᵀ * pull J U * V.val := by
  simp only [pull,Units.val_mul,transpose_mul,Matrix.mul_assoc]

theorem pull_eq {U V : GL ι k} (h : pull J U = pull B V) :
    pull J (U * V⁻¹) = B.val := by
  rw [pull_mul,h,← pull_mul,mul_inv_cancel]
  simp only [pull,Units.val_one,transpose_one,Matrix.one_mul,Matrix.mul_one]

def quotient (a b : Space B J) : Space J J :=
  ⟨b.val * a.val⁻¹,pull_eq (b.property.trans a.property.symm)⟩

def Together (pr : Γ →* G) (s : G →* GL ι k) (B : GL ι k)
    (t : Γ →* GL ι k) (J : GL ι k) : Prop :=
  ∀ g : Γ, ∃ a : k, pull B (s (pr g)) = a • B.val ∧ pull J (t g) = a • J.val

namespace Together

def move (h : Together pr s B t J) (g : Γ) (x : Space B J) : Space B J := by
  refine ⟨t g * x.val * (s (pr g))⁻¹,pull_eq ?_⟩
  obtain ⟨a,hB,hJ⟩ := h g
  rw [pull_mul,hJ,hB,Matrix.mul_smul,Matrix.smul_mul,x.property]

theorem move_one (h : Together pr s B t J) (x : Space B J) : h.move 1 x = x := by
  apply Subtype.ext
  simp [move]

theorem move_mul (h : Together pr s B t J) (a b : Γ) (x : Space B J) :
    h.move (a*b) x = h.move a (h.move b x) := by
  apply Subtype.ext
  simp [move,mul_assoc]

end Together

end Isometries

end BUFM.PositiveBG

end
end


-- Positive.IsometryAction
section


/-! # Simultaneous isometries, fixed points and geometric transitivity -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000
open Primes Completions SinglePlace
namespace Isometries

variable {ι k k' : Type u} [Fintype ι] [LinearOrder ι] [Field k] [Field k']
    {Γ : Type v} [Group Γ] {G : Type w} [Group G] {pr : Γ →* G}
    {B J : GL ι k} {B' J' : GL ι k'}
    {s : G →* GL ι k} {t : Γ →* GL ι k} {s' : G →* GL ι k'} {t' : Γ →* GL ι k'}

variable (h : Together pr s B t J) (h' : Together pr s' B' t' J')
    {g : Γ} {x y : Space B J} {x' y' : Space B' J'}

theorem Together.move_fixed :
    h.move g x = x ↔ (t g).val * x.val.val = x.val.val * (s (pr g)).val := by
  rw [← Subtype.val_inj]
  change t g * x.val * (s (pr g))⁻¹ = x.val ↔ _
  rw [mul_inv_eq_iff_eq_mul]
  exact ⟨fun hm ↦ congrArg Units.val hm,fun hm ↦ Units.ext hm⟩

theorem Together.move_quotient (hg : pr g = 1) (ht : t g = (quotient x y).val) :
    h.move g x = y := by
  apply Subtype.ext
  change t g * x.val * (s (pr g))⁻¹ = y.val
  rw [ht,hg,map_one,inv_one,mul_one]
  exact inv_mul_cancel_right _ _

def simultaneous : Γ →* Equiv.Perm (Space B J × Space B' J') where
  toFun g :=
    { toFun := fun x ↦ (h.move g x.1,h'.move g x.2)
      invFun := fun x ↦ (h.move g⁻¹ x.1,h'.move g⁻¹ x.2)
      left_inv := by intro x; simp [← Together.move_mul,Together.move_one]
      right_inv := by intro x; simp [← Together.move_mul,Together.move_one] }
  map_one' := by
    apply Equiv.ext
    exact fun _ ↦ Prod.ext (h.move_one _) (h'.move_one _)
  map_mul' a b := by
    apply Equiv.ext
    exact fun _ ↦ Prod.ext (h.move_mul a b _) (h'.move_mul a b _)

/-- The joint geometric image in the product of symplectic groups. -/
def Full (pr : Γ →* G) (t : Γ →* GL ι k) (J : GL ι k)
    (t' : Γ →* GL ι k') (J' : GL ι k') : Prop :=
  ∀ a : Space J J, ∀ b : Space J' J', ∃ g ∈ pr.ker, t g = a.val ∧ t' g = b.val

theorem Full.transitive (F : Full pr t J t' J') (X Y : Space B J × Space B' J') :
    ∃ g ∈ pr.ker, simultaneous h h' g X = Y := by
  obtain ⟨g,hg,h₁,h₂⟩ := F (quotient X.1 Y.1) (quotient X.2 Y.2)
  exact ⟨g,hg,Prod.ext (h.move_quotient hg h₁) (h'.move_quotient hg h₂)⟩

end Isometries

end BUFM.PositiveBG

end
end


-- Positive.IsometryContinuity
section


/-! # Local constancy and real points of the double isometry scheme -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000
open Primes Completions SinglePlace
namespace Isometries

variable {ι k k' : Type u} [Fintype ι] [LinearOrder ι] [Field k] [Field k']
    {Γ : Type v} [Group Γ] {G : Type w} [Group G] {pr : Γ →* G}
    {B J : GL ι k} {B' J' : GL ι k'}
    {s : G →* GL ι k} {t : Γ →* GL ι k} {s' : G →* GL ι k'} {t' : Γ →* GL ι k'}

variable (h : Together pr s B t J) (h' : Together pr s' B' t' J')
    {g : Γ} {x y : Space B J} {x' y' : Space B' J'}

theorem locally [TopologicalSpace Γ] [TopologicalSpace G]
    (hp : Continuous pr) (hs : IsLocallyConstant s) (ht : IsLocallyConstant t)
    (hs' : IsLocallyConstant s') (ht' : IsLocallyConstant t') :
    IsLocallyConstant (simultaneous h h') := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  filter_upwards [(hs.comp_continuous hp).eventually_eq g,ht.eventually_eq g,
    (hs'.comp_continuous hp).eventually_eq g,ht'.eventually_eq g] with a ha hb hc hd
  apply Equiv.ext
  intro z
  simp only [Function.comp_apply] at ha hc
  apply Prod.ext <;> apply Subtype.ext
  · change t a * z.1.val * (s (pr a))⁻¹ = t g * z.1.val * (s (pr g))⁻¹
    rw [ha,hb]
  change t' a * z.2.val * (s' (pr a))⁻¹ = t' g * z.2.val * (s' (pr g))⁻¹
  rw [hc,hd]

theorem inhabited (a : Anti.Negative (s (pr g)) B) (b : Anti.Negative (t g) J) :
    Nonempty (Space B J) := by
  obtain ⟨U,_,he⟩ := a.isometry b
  exact ⟨⟨U,he⟩⟩

theorem fixed (X : Space B J × Space B' J') :
    simultaneous h h' g X = X ↔
    ((t g).val * X.1.val.val = X.1.val.val * (s (pr g)).val ∧
     (t' g).val * X.2.val.val = X.2.val.val * (s' (pr g)).val) := by
  change (h.move g X.1,h'.move g X.2) = X ↔ _
  rw [Prod.ext_iff]
  exact and_congr h.move_fixed h'.move_fixed

end Isometries

end BUFM.PositiveBG

end
end


-- Positive.PolarizedIsometry
section


/-! # Transport of an actual isometry on the residual representations -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock Dwork.Correction Avoidance Completions AtCoefficient OrderedFlag
namespace SinglePlace
variable {p : ℕ} [Fact p.Prime] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {k F : Type u} [Field k] [Finite k] [CharP k p] [Field F] [NumberField F]
    {s : GK F →* GL ι k} {P : GL ι k} {A₀ : Spectra.{u}}

variable {V W : Curves.Valuation.{u} p} {E : Type u} [Field E]
    {j : FractionRing V.D →+* E} {j' : FractionRing W.D →+* E}
    {f : V.D →+* W.D}

variable {φ : k →+* ResidueField V.D} {w : GK F →* GL ι V.D} {B : GL ι V.D}
   {U : GL ι (ResidueField V.D)} {κ : ℤ_[p] →+* V.D}

structure PolarizedIsometry (φ : k →+* ResidueField V.D) (s : GK F →* GL ι k) (P : GL ι k)
    (w : GK F →* GL ι V.D) (B : GL ι V.D) (U : GL ι (ResidueField V.D)) : Prop where
  equivariant : ∀ g, (residue V.D).mapMatrix (w g).val * U.val =
    U.val * φ.mapMatrix (s g).val
  isometric : U.valᵀ * (residue V.D).mapMatrix B.val * U.val = φ.mapMatrix P.inv

omit [Fact p.Prime] in
theorem reduced_matrix (f : V.D →+* W.D) [IsLocalHom f] (M : Matrix ι ι V.D) :
    (ResidueField.map f).mapMatrix ((residue V.D).mapMatrix M) =
    (residue W.D).mapMatrix (f.mapMatrix M) :=
  Matrix.ext fun i k ↦ ResidueField.map_residue f (M i k)

omit [Finite k] [CharP k p] [Fact p.Prime] [NumberField F] in
theorem PolarizedIsometry.extend (h : PolarizedIsometry φ s P w B U)
    (f : V.D →+* W.D) [IsLocalHom f] :
    PolarizedIsometry ((ResidueField.map f).comp φ) s P
      ((GeneralLinearGroup.map f).comp w) (GeneralLinearGroup.map f B)
      (GeneralLinearGroup.map (ResidueField.map f) U) := by
  constructor
  · intro g
    have he := congrArg (ResidueField.map f).mapMatrix (h.equivariant g)
    rw [map_mul,map_mul,reduced_matrix] at he
    exact he
  have he := congrArg (ResidueField.map f).mapMatrix h.isometric
  rw [map_mul,map_mul,reduced_matrix] at he
  exact he

omit [Finite k] [CharP k p] [Fact p.Prime] [NumberField F] in
theorem PolarizedIsometry.inverse_form (h : PolarizedIsometry φ s P w B U) :
    U.inv * (residue V.D).mapMatrix (B⁻¹).val * U.invᵀ = φ.mapMatrix P.val :=
  inverse_isometry (A := U) (B := GeneralLinearGroup.map (residue V.D) B)
    (C := GeneralLinearGroup.map φ P) h.isometric

omit [Finite k] [CharP k p] [Fact p.Prime] [NumberField F] in
theorem PolarizedIsometry.representation (h : PolarizedIsometry φ s P w B U) (g : GK F) :
    (U⁻¹ * GeneralLinearGroup.map (residue V.D) (w g) * U).val = φ.mapMatrix (s g).val :=
  conjugate_intertwiner (C := GeneralLinearGroup.map φ (s g)) (h.equivariant g)

end SinglePlace

end BUFM.PositiveBG

end
end


-- Positive.SimultaneousRoots
section




/-! # Two roots in one extension of the original coefficient field -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes SingleBlock Dwork.Correction Avoidance Completions AtCoefficient OrderedFlag
namespace SinglePlace
variable {p : ℕ} [Fact p.Prime] {ι : Type u} [Fintype ι] [LinearOrder ι]
    {k F : Type u} [Field k] [Finite k] [CharP k p] [Field F] [NumberField F]
    {s : GK F →* GL ι k} {P : GL ι k} {A₀ : Spectra.{u}}

variable {V W : Curves.Valuation.{u} p} {E : Type u} [Field E]
    {j : FractionRing V.D →+* E} {j' : FractionRing W.D →+* E}
    {f : V.D →+* W.D}

omit [Fact p.Prime] in
theorem adjoin_two [CharZero V.D] [IsAlgClosed E] (X : FiniteExtensions.{u} p)
    (j : FractionRing V.D →+* E) (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ∃ (W : Curves.Valuation.{u} p) (f : V.D →+* W.D) (j' : FractionRing W.D →+* E),
    Function.Injective f ∧ IsLocalHom f ∧
    (∀ x : V.D, j' (inc W (f x)) = j (inc V x)) ∧
      (∃ z : W.D, IsPrimitiveRoot z a) ∧ (∃ z : W.D, IsPrimitiveRoot z b) := by
  haveI : NeZero a := ⟨ha.ne'⟩
  haveI : NeZero b := ⟨hb.ne'⟩
  haveI : CharZero (closedField V) := charZero_of_injective_ringHom
    (f := closedMap V) ((algebraMap (FractionRing V.D) (closedField V)).injective.comp
      (IsFractionRing.injective _ _))
  obtain ⟨α,hα⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (closedField V) a
  obtain ⟨β,hβ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (closedField V) b
  obtain ⟨W,f,g,hf,hl,hg,hs⟩ := X V {α,β} (Set.finite_singleton β |>.insert α)
  letI := j.toAlgebra
  let σ : closedField V →ₐ[FractionRing V.D] E := IsAlgClosed.lift
  refine ⟨W,f,σ.toRingHom.comp g,hf,hl,?_,?_,?_⟩
  · intro x
    change σ (((g.comp (inc W)).comp f) x) = _
    rw [hg]
    exact σ.commutes _
  · obtain ⟨z,hz⟩ := hs (Set.mem_insert α _)
    obtain ⟨u,hu⟩ := lift_primitive (W := W) z
      (IsPrimitiveRoot.of_map_of_injective (f := g) (hz.symm ▸ hα) g.injective) ha
    exact ⟨_,IsPrimitiveRoot.coe_units_iff.mpr hu⟩
  obtain ⟨z,hz⟩ := hs (Set.mem_insert_of_mem α (Set.mem_singleton β))
  obtain ⟨u,hu⟩ := lift_primitive (W := W) z
    (IsPrimitiveRoot.of_map_of_injective (f := g) (hz.symm ▸ hβ) g.injective) hb
  exact ⟨_,IsPrimitiveRoot.coe_units_iff.mpr hu⟩

end SinglePlace

end BUFM.PositiveBG

end
end
