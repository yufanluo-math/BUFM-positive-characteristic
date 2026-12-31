import CoreBatch10363
import CoreBatch10361
import CoreBatch10340
import CoreBatch10349
import CoreBatch10007
import CoreBatch10272
import Mathlib.Analysis.Complex.Polynomial.Basic
import CoreBatch00414
import CoreBatch00424
import CoreBatch00303
import CoreBatch00315
import CoreBatch00744
import CoreBatch00256
import CoreBatch00339
import CoreBatch00738


-- Positive.BettiSurjectivityAtSquareFreeLevel
section



/-! # Integral monodromy on a square-free quotient -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 380000
variable {m p : ℕ} [NeZero m]

open Middle Mirror
namespace RealOrder
variable {K : Type u} [Field K] {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
open Dwork.DualPair.Integral
open Dwork.DualPair.Integral.Diagonal
variable [CharZero K] (C : Betti m K) {n : ℕ}
    {Δ : Type u} [Group Δ] {r : Δ →* Matrix C.W C.W ℤ}

/-- BLGHT, Corollary 4.8. The action is the integral Betti action
and the projector does not depend on the ideal. -/
def all_quotients (n : ℕ) (r : Δ →* Matrix C.W C.W ℤ) : Prop :=
  ∀ J : Ideal (coeff m ω), Good J →
    symplectic C.Q ((Ideal.Quotient.mk J).mapMatrix (projector hω C n)) r

theorem matrices (dim : n+2 < m) (s : all_quotients hω C n r)
    {J : Ideal (coeff m ω)} (hJ : Good J) :
    BettiSurjective C.Q ((Ideal.Quotient.mk J).mapMatrix (projector hω C n)) r := by
  letI := hJ.finite
  refine symplectic.on_image ?_ ?_ (s J hJ)
  · rw [← map_mul,idem hω C dim]
  let j := Ideal.Quotient.mk J
  have hq : j.mapMatrix (formAt (coeff m ω) C.Q).val =
      (formAt _ C.Q).val := Matrix.ext (fun i k ↦ map_intCast j (C.Q.val i k))
  have ht (M : Matrix C.W C.W (coeff m ω)) : j.mapMatrix Mᵀ = (j.mapMatrix M)ᵀ := rfl
  have he := congrArg j.mapMatrix (adjoint hω C dim)
  rw [map_mul,map_mul,hq,ht] at he
  exact he
end RealOrder
end BUFM.PositiveBG.RealCohomology.IntegralPencil

end
end


-- Positive.IntegralBettiMonodromy
section



/-! # The integral form of the real Betti monodromy theorem -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 380000
variable {m p : ℕ} [NeZero m]

open Middle Mirror
namespace RealOrder
variable {K : Type u} [Field K] {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
open Dwork.DualPair.Integral
variable [CharZero K] (C : Betti m K) {n : ℕ}
    {Δ : Type u} [Group Δ] {r : Δ →* Matrix C.W C.W ℤ}

/-- BLGHT, Corollary 4.8, stated directly on the quotient of the
integral Betti summand by the square-free coefficient ideal. -/
def integral_image (n : ℕ) (r : Δ →* Matrix C.W C.W ℤ) : Prop :=
  ∀ J : Ideal (coeff m ω), Good J →
    ReductionMap.ontoSp (projector hω C n) J C.Q r

theorem integral_image.specializes (dim : n+2 < m) (s : integral_image hω C n r) :
    all_quotients hω C n r :=
  fun J hJ ↦ ReductionMap.ontoSp.on_image _ _ (idem hω C dim) (s J hJ)
end RealOrder
end BUFM.PositiveBG.RealCohomology.IntegralPencil

end
end


-- Positive.ProjectiveDiagonalRepresentatives
section


/-! # Removing the scalar subgroup on the projective Fermat fibre -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 380000
variable {m p : ℕ} [NeZero m]

open Middle Mirror
namespace RealOrder.Projective
variable {K : Type u} [Field K] 
open Dwork.DualPair.Integral Dwork.DualPair.Integral.Diagonal
/-- Scalars on the hypersurface are product-one tuples because the
number of coordinates and the degree coincide. -/
def scalar : rootsOfUnity m K →* diagonals m K where
  toFun t := ⟨fun _ ↦ t,by
    change (∏ _ : Fin m, t) = 1
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact Subtype.ext ((mem_rootsOfUnity m t.val).mp t.property)⟩
  map_one' := by rfl
  map_mul' _ _ := by rfl

def middle : diagonals m K →* rootsOfUnity m K where
  toFun d := d.val (Mirror.center m)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem middle_scalar (u : rootsOfUnity m K) : middle (scalar u) = u := rfl

/-- Each class modulo projective scalars has a unique representative
whose middle entry is one. -/
abbrev H₀ (m : ℕ) [NeZero m] (K : Type u) [Field K] :=
  (middle (m:=m) (K:=K)).ker

def split : diagonals m K ≃ H₀ m K × rootsOfUnity m K where
  toFun t := (⟨t / scalar (middle t), by
    rw [MonoidHom.mem_ker,map_div,middle_scalar,div_self']⟩,middle t)
  invFun t := t.1.val * scalar t.2
  left_inv t := div_mul_cancel _ _
  right_inv := by
    rintro ⟨t,u⟩
    have e : middle (t.val * scalar u) = u := by
      rw [map_mul,middle_scalar,show middle t.val = 1 from t.property,one_mul]
    exact Prod.ext (Subtype.ext (show t.val * scalar u / scalar (middle (t.val * scalar u)) = t.val from by
      rw [e,mul_div_cancel_right])) e
end RealOrder.Projective
end BUFM.PositiveBG.RealCohomology.IntegralPencil

end
end


-- Positive.PairOfRealCyclotomicPlaces
section


/-! # The joint image at two distinct residue characteristics -/
noncomputable section
namespace BUFM.PositiveBG.RealCohomology.IntegralPencil
open Matrix Module IsLocalRing Primes SinglePlace Coefficient Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 380000
variable {m p : ℕ} [NeZero m]

open Middle Mirror
namespace RealOrder
variable {K : Type u} [Field K] {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
open Dwork.DualPair.Integral
variable [CharZero K] {C : Betti m K} {ι : Type u} [Fintype ι]
    {Δ : Type u} [Group Δ] {r : Δ →* Matrix C.W C.W ℤ}
    {ℓ : ℕ} {V : Curves.Valuation.{u} p} {W : Curves.Valuation.{u} ℓ}
    {j : AlgebraicClosure K →+* world V} {j' : AlgebraicClosure K →+* world W}

theorem at_the_pair (hp : p ≠ ℓ) (Z : Place (V:=V) m ω j) (Z' : Place (V:=W) m ω j')
    (s : all_quotients hω C (Fintype.card ι) r)
    (U : Projected C V hω (Betti.primitiveAt j hω) ι)
    (U' : Projected C W hω (Betti.primitiveAt j' hω) ι) :
    BettiSurjective C.Q (both U.reduced U'.reduced) r := by
  let e := Z.chinese Z'.toAtIdeal hp
  have he : e.mapMatrix ((Ideal.Quotient.mk (Z.I * Z'.I)).mapMatrix
      (projector hω C (Fintype.card ι))) = both U.reduced U'.reduced := by
    rw [← Z.reduction hω U,← Z'.reduction hω U']
    exact Matrix.ext fun i k ↦ Z.chinese_mk Z'.toAtIdeal hp (projector hω C (Fintype.card ι) i k)
  rw [← he]
  exact change_quotient e (matrices hω C U.dim s (Z.good Z'.toAtIdeal hp))
end RealOrder
end BUFM.PositiveBG.RealCohomology.IntegralPencil

end
end


-- Positive.RealModelsFromClasses
section


/-! # Power traces and the prime-to-coefficient level of the initial form -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes SingleBlock Specialization
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Dwork.Hecke Conjugation
namespace Satake
namespace Cuspidal


open Completions



open LocalComparison.Common Form.Normalized

namespace Classes
variable (Y : Classes.{u})

open Induction Induction.CyclicTransfer Dwork.Binary AuxiliaryPrime ScalarTransport
variable {ℓ : ℕ} [Fact ℓ.Prime] {H : Subgroup (GK K)}
    {a : Labelling K ℓ n}


theorem real_models (E : Arithmetic.{u}) : RealModels Y.space Y.forms Y.tower.space where
  regular := by
    rintro N _ _ ℓ n hℓ F _ _ ⟨_,j,A,hj,ha,hF⟩
    obtain ⟨π,hπ,hl,hp⟩ := (Y.final_level (H:=(⊤ : Subgroup (GK N))) (j:=j)
      (a:=fun _ _ ↦ Set.univ) (n:=n) ⟨rfl,fun _ _ ↦ rfl⟩ A).mp ha
    obtain ⟨D,hD,hd⟩ := AtGood.pair hF hp
    refine ⟨π,_,hπ,hl,(Y.classes N n).records π,D,hD,fun v hv m hm ↦ ?_⟩
    obtain ⟨w,hw⟩ := prime_above v
    obtain ⟨g,hg⟩ := E.fields.frobenius N v w hw
    obtain ⟨he,h⟩ := hd ⟨v,w,g,hg⟩ hv
    exact (congrArg Y.complex (he m hm)).trans (h m hm)
  selfDual := by
    intro N ι _ _ _ _ ℓ _ π hr hw hl hπ
    have h := Y.read_ok ι (K:=N) π
    exact ⟨_,_,⟨hr,π,hw,hπ,h⟩,⟨π,hl,hw,hπ,rfl⟩,
      (Y.classes N _).records π,h⟩

end Classes
end Cuspidal
end Satake
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.AllInfinityLabels
section




/-! # All embeddings and their labelled multiplicities at the terminal class -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes SingleBlock Specialization
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Dwork.Hecke Conjugation
namespace Satake
namespace Cuspidal


open Completions



open LocalComparison.Common Form.Normalized

namespace Classes
variable (Y : Classes.{u})

open Induction Induction.CyclicTransfer Dwork.Binary AuxiliaryPrime ScalarTransport
variable {ℓ : ℕ} [Fact ℓ.Prime] {H : Subgroup (GK K)}
    {a : Labelling K ℓ n}

variable {D : Type u} [Field D] [NumberField D] [Algebra K D]
    {z : Frobenius K} {m : ℕ} {A : Values Y.forms H}
set_option maxHeartbeats 3400000



theorem along_identity (τ : K →ₐ[ℚ] Y.C) :
    ∃ f : AlgebraicClosure K →+* Y.C, Y.along (FieldView.identity K) f 1 = τ := by
  letI : Algebra K Y.C := τ.toRingHom.toAlgebra
  let F : AlgebraicClosure K →ₐ[K] Y.C := IsAlgClosed.lift
  exact ⟨F.toRingHom,AlgHom.ext fun x ↦ F.commutes x⟩

omit [LinearOrder ι] [Fact ℓ.Prime] in
theorem zero_at_terminal {b : (K →ₐ[ℚ] Y.C) → ι → ℤ}
    (hh : terminal H a) (h : Y.labelled (FieldView.identity K) a b) :
    Fintype.card ι = n ∧ weightZero b := by
  have hτ (τ : K →ₐ[ℚ] Y.C) : ∃ e : ι ≃ Fin n, ∀ i, b τ i = ((e i).val : ℤ) := by
    obtain ⟨f,rfl⟩ := Y.along_identity τ
    obtain ⟨v,hv⟩ := h f
    obtain ⟨e,he⟩ := hv 1
    exact ⟨e.trans ((Equiv.setCongr (hh.2 v 1)).trans (Equiv.Set.univ _)),he⟩
  obtain ⟨e,_⟩ := hτ (IsAlgClosed.lift : K →ₐ[ℚ] Y.C)
  have hn : Fintype.card ι = n := (Fintype.card_congr e).trans (Fintype.card_fin n)
  exact ⟨hn,fun τ ↦ hn.symm ▸ hτ τ⟩

end Classes
end Cuspidal
end Satake
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.ReadsAtOriginalField
section


/-! # Recovering the original representation from the terminal weights -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000


open Primes SingleBlock Specialization
namespace SinglePlace
open AtCoefficient Polar Pattern CyclicTower
namespace BaseChange
variable {K L N A : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field N] [NumberField N] [Field A] [NumberField A] [Algebra L N] [Algebra N K] [Algebra A K]
    {n : ℕ} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {p : ℕ} [Fact p.Prime] {V : Curves.Valuation.{u} p} [CharZero V.D]
    {κ : ℤ_[p] →+* V.D} {Q : FieldView L N} {W : FieldView A K} {Z : FieldView N K}
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2600000

open Dwork.Hecke Conjugation
namespace Satake
namespace Cuspidal


open Completions



open LocalComparison.Common Form.Normalized

namespace Classes
variable (Y : Classes.{u})

open Induction Induction.CyclicTransfer Dwork.Binary AuxiliaryPrime ScalarTransport
variable {ℓ : ℕ} [Fact ℓ.Prime] {H : Subgroup (GK K)}
    {a : Labelling K ℓ n}

variable {D : Type u} [Field D] [NumberField D] [Algebra K D]
    {z : Frobenius K} {m : ℕ} {A : Values Y.forms H}
set_option maxHeartbeats 3400000



omit [Fact ℓ.Prime] in
theorem reads_identity (hh : terminal H a) {R : Data K n} (h : Y.readsOver (FieldView.identity K) R A) :
    AtGood fun z : Frobenius K ↦ ∀ m, 0 < m →
      Y.complex (A.atPrime z m) = R.packet.powerSum z.v m := by
  obtain ⟨S,hS,hs⟩ := h
  refine ⟨S,hS,fun z hz m hm ↦ ?_⟩
  obtain ⟨w,d,hw,_,he,ht⟩ := hs z hz m hm (hh.1.symm ▸ Subgroup.mem_top _)
  have hv : (FieldView.identity K).transfer z.w = z.w := Ideal.ext fun _ ↦ Iff.rfl
  rw [hv] at hw
  obtain rfl := same_place z.frob.1 hw
  have hd : d = m := Nat.pow_right_injective (positive_norm z.v) he
  rwa [hd] at ht

omit [Fact ℓ.Prime] in
theorem cusp_original (hY : Y.Weights) (hh : terminal H a)
    {b : (K →ₐ[ℚ] Y.C) → ι → ℤ} {π : (Y.classes K (Fintype.card ι)).Rep}
    (hl : (Y.classes K _).unramifiedAt ℓ π) (hw : Y.labels π b)
    (hb : Y.labelled (FieldView.identity K) a b)
    (hr : Y.readsOver (FieldView.identity K) ((Y.classes K _).parameter π) A) :
    Y.original n ℓ A := by
  obtain ⟨hn,h⟩ := Y.zero_at_terminal hh hb
  subst n
  exact ⟨π,hY.zero π b hw h,hl,Y.reads_identity hh hr⟩

end Classes
end Cuspidal
end Satake
end BaseChange
end SinglePlace
end BUFM.PositiveBG

end
end


-- Positive.BorelFromGeometricLemma
section




/-! # The geometric lemma as the sole Borel input -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

namespace PlaceRing
variable {R : Type u} [CommRing R] {I : Ideal R} {n m : ℕ}

open Control Primes.Marking.Ambient.Projection Topology
variable {P : Panel.Place.{u}} {ι : Type u} [Fintype ι] [LinearOrder ι]
    {F : Type u} [Field F] {K : Type u} [Field K] [NumberField K]
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 220000

def GeometricFiltration (t : PanelTopology P) (d : P.Valuation) (w : Fˣ) : Prop :=
  letI := t.top
  letI := t.ring
  ∀ (ι : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι] {n : ℕ}
    (D : Panel.Frame P ι n), D.GeometricalLemma d w.ne_zero

theorem GeometricFiltration.results {t : PanelTopology P} {d : P.Valuation} {w : Fˣ}
    (j : ℂ ≃+* F) (h : GeometricFiltration t d w) : BorelResults t d w := by
  letI := t.top
  letI := t.ring
  letI : IsAlgClosed F := IsAlgClosed.of_exists_root F fun p _ hp ↦ by
    obtain ⟨c,hc⟩ := IsAlgClosed.exists_eval₂_eq_zero j.symm.toRingHom p
      (Polynomial.degree_pos_of_irreducible hp).ne'
    obtain ⟨x,rfl⟩ := j.symm.surjective c
    exact ⟨x,j.symm.injective ((Polynomial.eval₂_at_apply j.symm.toRingHom x).symm.trans
      (hc.trans (map_zero j.symm).symm))⟩
  intro ι _ _ _ n D
  exact ⟨D.principal_of_nonzero d w.ne_zero (t.compact_gl ι) (t.unit_open d),h ι D⟩

/-- Bernstein and Zelevinsky (1977), Geometrical Lemma 2.12, applied to two
upper Borels. The full normalized torus action is used in the filtration. -/
def GeometricLemmaAtPlaces : Prop :=
  ∀ {K F : Type u} [Field K] [NumberField K] [Field F] (j : ℂ ≃+* F) (v : Place K),
    GeometricFiltration (placeTopology v) (panelVal v) (ComplexRoots.root j.toRingHom v) ∧
    ∀ u, GeometricFiltration ((placeTopology v).scale u) (scaleVal (panelVal v) u)
      (ComplexRoots.root j.toRingHom v)

theorem GeometricLemmaAtPlaces.borel (h : GeometricLemmaAtPlaces.{u}) : BZ.{u} := by
  intro K F _ _ _ j v
  exact ⟨(h j v).1.results j, fun a ↦ ((h j v).2 a).results j⟩

end PlaceRing
end BUFM.PositiveBG

end
end


-- Positive.UnramifiedOrdinaryClass
section






/-! # The weight zero ordinary condition on an unramified local class -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.OrdinaryOperators
open Matrix Module Control Jacquet
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 340000
variable {I F W : Type u} [Field F] [AddCommGroup W] [Module F W]
    {T : I → Module.End F W} {Y : Submodule F W}

open Primes PlaceRing OrdinaryGroup UpperPoints
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {ι : Type u} [Fintype ι] [LinearOrder ι] {b : ℕ}
    {r : GL ι (panel v).F →* Module.End F W} {x : W}

open Coefficient Primes.Marking.Ambient.Projection Isobaric.Chamber
variable {n ℓ : ℕ} [Fact ℓ.Prime] {V : Curves.Valuation.{u} ℓ} [CharZero V.D]
    {j : ℂ ≃+* Closure V.D} {M : GL (Fin n) ℂ}

/-- The coefficient valuation ring in the algebraic closure is the
integral closure of the original DVR. -/
def UnitValue (V : Curves.Valuation.{u} ℓ) (a : Closure V.D) : Prop :=
  a ≠ 0 ∧ IsIntegral V.D a ∧ IsIntegral V.D a⁻¹

/-- A spherical irreducible subquotient with the indicated Satake
polynomial, before multiplication by the Galois normalization. -/
def Spherical (v : Place K) (j : ℂ ≃+* F) (M : GL (Fin n) ℂ)
    (r : GL ι (panel v).F →* Module.End F W) : Prop :=
  letI := (placeTopology v).top
  letI := (placeTopology v).ring
  Panel.Frame.IrreducibleSmooth (P:=panel v) r ∧
    FixSpace (r.comp ((panel v).hyp ι).subtype) ≠ ⊥ ∧
    ∃ (x : ι → F) (hx : ∀ i, x i ≠ 0),
      (diagonal x).charpoly = M.val.charpoly.map j.toRingHom ∧
      Panel.Frame.SubquotientOf r (Series.action
        ((standard v ι).borelCharacter (panelVal v) (ComplexRoots.root j.toRingHom v).ne_zero
          (fun i ↦ (panelVal v).unramified (hx i))))

inductive Test
  | stable
  | simultaneous

def Local (m : Test) (V : Curves.Valuation.{u} ℓ) (j : ℂ ≃+* Closure V.D)
    (v : Place K) (M : GL (Fin n) ℂ) : Prop :=
  ∃ (ι : Type u) (_ : Fintype ι) (_ : LinearOrder ι), Fintype.card ι = n ∧
    ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module (Closure V.D) W)
      (r : GL ι (panel v).F →* Module.End (Closure V.D) W), Spherical v j M r ∧
      ∃ b : ℕ, 0 < b ∧ match m with
        | .stable => Part r b (UnitValue V)
        | .simultaneous => Eigen r b (UnitValue V)

omit [CharZero V.D] [Fact ℓ.Prime] in
theorem local_iff : Local .stable V j v M ↔ Local .simultaneous V j v M := by
  constructor
  · rintro ⟨ι,_,_,hn,W,_,_,r,hs,b,hb,ha⟩
    exact ⟨ι,inferInstance,inferInstance,hn,W,inferInstance,inferInstance,r,hs,b,hb,
      Part.eigen hb ha⟩
  · rintro ⟨ι,_,_,hn,W,_,_,r,hs,b,hb,ha⟩
    exact ⟨ι,inferInstance,inferInstance,hn,W,inferInstance,inferInstance,r,hs,b,hb,
      Eigen.part ha⟩

end BUFM.PositiveBG.SinglePlace.OrdinaryOperators

end
end


-- Positive.GeometricLemmaStandardFrame
section




/-! # Independence of the torus filtration from a frame and a local uniformizer -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing
open Matrix Module Control Jacquet Jacquet.FieldChange Primes.Marking.Ambient.Projection
universe u
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 310000
variable {A : Panel.Place.{u}} {ι : Type u} [Fintype ι] [LinearOrder ι] {n : ℕ}
    {E F K : Type u} [Field E] [Field F] [Field K] [NumberField K]
    {t : PanelTopology A} {d : A.Valuation} {w : Fˣ}

theorem other_frame [TopologicalSpace A.Fˣ] [TopologicalSpace (GL ι A.F)]
    [IsTopologicalGroup (GL ι A.F)] {D : Panel.Frame A ι (Fintype.card ι)}
    (h : D.GeometricalLemma d w.ne_zero) (D' : Panel.Frame A ι n) :
    D'.GeometricalLemma d w.ne_zero := by
  have hn : Fintype.card ι = n := (Fintype.card_congr D'.e.toEquiv).trans (Fintype.card_fin n)
  subst n
  obtain ⟨e,N,H,hs,hh,hc,u⟩ := D
  obtain ⟨f,M,R,hs',hh',hc',v⟩ := D'
  have hr : R = H := Subgroup.ext fun x ↦ (hh' x).trans (hh x).symm
  have he : f = e := Subsingleton.elim _ _
  subst R f
  intro χ hχ
  obtain ⟨z⟩ := h χ hχ
  exact ⟨z.space,z.length,z.perm,z.unique,z.zero,z.top,z.quotient⟩

theorem other_uniformizer (h : GeometricFiltration t d w)
    (hc : ∀ x : A.F, ∃ m : ℕ, A.π^m * x ∈ A.O) (u : A.Oˣ) :
    GeometricFiltration (t.scale u) (scaleVal d u) w := by
  letI := t.top
  letI := t.ring
  intro ι _ _ _ n D χ hχ
  let D₀ : Panel.Frame A ι n := ⟨D.e,D.N,D.H,D.small,D.large,hc,D.unit⟩
  obtain ⟨z⟩ := h ι D₀ χ hχ
  exact ⟨z.space,z.length,z.perm,z.unique,z.zero,z.top,z.quotient⟩

end BUFM.PositiveBG.PlaceRing

end
end


-- Positive.FiniteLevelSpacesInTheSphericalClass
section





/-! # The weight zero levels of spherical representations are finite dimensional -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.OrdinaryOperators
open Matrix Module Control Jacquet
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 340000
variable {I F W : Type u} [Field F] [AddCommGroup W] [Module F W]
    {T : I → Module.End F W} {Y : Submodule F W}

open Primes PlaceRing OrdinaryGroup UpperPoints
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {ι : Type u} [Fintype ι] [LinearOrder ι] {b : ℕ}
    {r : GL ι (panel v).F →* Module.End F W} {x : W}

open Coefficient Primes.Marking.Ambient.Projection Isobaric.Chamber
variable {n ℓ : ℕ} [Fact ℓ.Prime] {V : Curves.Valuation.{u} ℓ} [CharZero V.D]
    {j : ℂ ≃+* Closure V.D} {M : GL (Fin n) ℂ}


open Jacquet.Series

theorem level_open :
    letI := (placeTopology v).top
    IsOpen (iw v ι b : Set (GL ι (panel v).F)) := by
  letI := (placeTopology v).top
  letI := (placeTopology v).ring
  apply (iw v ι b).isOpen_of_mem_nhds (g:=1)
  filter_upwards [(placeTopology v).principal_near b ι] with g hg
  exact hg.matrix

theorem Spherical.finite [CharZero F] {j₀ : ℂ ≃+* F} (h : Spherical v j₀ M r) :
    FiniteDimensional F (FixSpace (r.comp (iw v ι b).subtype)) := by
  letI := (placeTopology v).top
  letI := (placeTopology v).ring
  obtain ⟨_,_,z,hz,_,D,hD,f,hf,he⟩ := h
  exact Largest.finite_subquotient _
    ((placeTopology v).compact_gl ι) level_open OrdinaryGroup.below
    (Isobaric.Chamber.iwasawa (panelVal v) ι) D hD f hf he

end BUFM.PositiveBG.SinglePlace.OrdinaryOperators

end
end


-- Positive.TheMaximalOrdinarySubspaceAtEverySphericalLevel
section


/-! # The maximal ordinary subspace at a positive depth in weight zero -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.OrdinaryOperators
open Matrix Module Control Jacquet
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 340000
variable {I F W : Type u} [Field F] [AddCommGroup W] [Module F W]
    {T : I → Module.End F W} {Y : Submodule F W}

open Primes PlaceRing OrdinaryGroup UpperPoints
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {ι : Type u} [Fintype ι] [LinearOrder ι] {b : ℕ}
    {r : GL ι (panel v).F →* Module.End F W} {x : W}

open Coefficient Primes.Marking.Ambient.Projection Isobaric.Chamber
variable {n ℓ : ℕ} [Fact ℓ.Prime] {V : Curves.Valuation.{u} ℓ} [CharZero V.D]
    {j : ℂ ≃+* Closure V.D} {M : GL (Fin n) ℂ}


open Jacquet.Series

def ordinarySubspace (r : GL ι (panel v).F →* Module.End F W) (b : ℕ)
    (unit : F → Prop) : Submodule F W :=
  sSup (Largest.spaces (op r) unit (FixSpace (r.comp (iw v ι b).subtype)))

variable {unit : F → Prop}

theorem Spherical.greatest [CharZero F] {j₀ : ℂ ≃+* F} (h : Spherical v j₀ M r) :
    IsGreatest (Largest.spaces (op r) unit (FixSpace (r.comp (iw v ι b).subtype)))
      (ordinarySubspace r b unit) := by
  haveI := h.finite (b:=b)
  exact Largest.greatest _ _ _

theorem Spherical.nonzero_iff [CharZero F] {j₀ : ℂ ≃+* F} (h : Spherical v j₀ M r) :
    ordinarySubspace r b unit ≠ ⊥ ↔ Part r b unit := by
  haveI := h.finite (b:=b)
  obtain ⟨⟨hle,ho⟩,hi⟩ := h.greatest (unit:=unit) (b:=b)
  constructor
  · intro hn
    exact ⟨_,Submodule.finiteDimensional_of_le hle,hn,fun _ hx ↦ hle hx,ho⟩
  rintro ⟨Z,_,hne,hf,hs⟩ he
  have hz := hi (a:=Z) ⟨fun {x} hx ↦ hf x hx,hs⟩
  exact hne (le_bot_iff.mp (he ▸ hz))

end BUFM.PositiveBG.SinglePlace.OrdinaryOperators

end
end


-- Positive.OrdinaryEigenvaluesAsUnitsOfTheIntegralClosure
section


/-! # The eigenvalue test is membership in the unit group of the integral closure -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.OrdinaryOperators
open Matrix Module Control Jacquet
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 340000
variable {I F W : Type u} [Field F] [AddCommGroup W] [Module F W]
    {T : I → Module.End F W} {Y : Submodule F W}

open Primes PlaceRing OrdinaryGroup UpperPoints
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {ι : Type u} [Fintype ι] [LinearOrder ι] {b : ℕ}
    {r : GL ι (panel v).F →* Module.End F W} {x : W}

open Coefficient Primes.Marking.Ambient.Projection Isobaric.Chamber
variable {n ℓ : ℕ} [Fact ℓ.Prime] {V : Curves.Valuation.{u} ℓ} [CharZero V.D]
    {j : ℂ ≃+* Closure V.D} {M : GL (Fin n) ℂ}


open Jacquet.Series

def IntegralUnit (V : Curves.Valuation.{u} ℓ) (a : Closure V.D) : Prop :=
  ∃ u : (integralClosure V.D (Closure V.D))ˣ, u.val.val = a

omit [Fact ℓ.Prime] [CharZero V.D] in
theorem integralUnit_iff {a : Closure V.D} : IntegralUnit V a ↔ UnitValue V a := by
  constructor
  · rintro ⟨u,rfl⟩
    let ι₀ := (integralClosure V.D (Closure V.D)).val
    refine ⟨(u.isUnit.map ι₀).ne_zero,u.val.prop,?_⟩
    change IsIntegral V.D (ι₀ u.val)⁻¹
    rw [← map_units_inv]
    exact (u⁻¹).val.prop
  rintro ⟨hn,ha,hb⟩
  exact ⟨⟨⟨a,ha⟩,⟨a⁻¹,hb⟩,Subtype.ext (mul_inv_cancel₀ hn),
    Subtype.ext (inv_mul_cancel₀ hn)⟩,rfl⟩

end BUFM.PositiveBG.SinglePlace.OrdinaryOperators

end
end


-- Positive.MaximalOrdinarySpacesForAnUnramifiedLocalClass
section


/-! # The maximal ordinary subspace and the local ordinary test -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.OrdinaryOperators
open Matrix Module Control Jacquet
universe u
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 340000
variable {I F W : Type u} [Field F] [AddCommGroup W] [Module F W]
    {T : I → Module.End F W} {Y : Submodule F W}

open Primes PlaceRing OrdinaryGroup UpperPoints
variable {K : Type u} [Field K] [NumberField K] {v : Place K} {ι : Type u} [Fintype ι] [LinearOrder ι] {b : ℕ}
    {r : GL ι (panel v).F →* Module.End F W} {x : W}

open Coefficient Primes.Marking.Ambient.Projection Isobaric.Chamber
variable {n ℓ : ℕ} [Fact ℓ.Prime] {V : Curves.Valuation.{u} ℓ} [CharZero V.D]
    {j : ℂ ≃+* Closure V.D} {M : GL (Fin n) ℂ}


open Jacquet.Series

omit [Fact ℓ.Prime] [CharZero V.D] in
theorem unit_test : IntegralUnit V = UnitValue V :=
  funext fun _ ↦ propext integralUnit_iff

def Maximal (V : Curves.Valuation.{u} ℓ) (j : ℂ ≃+* Closure V.D)
    (v : Place K) (M : GL (Fin n) ℂ) : Prop :=
  ∃ (ι : Type u) (_ : Fintype ι) (_ : LinearOrder ι), Fintype.card ι = n ∧
    ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module (Closure V.D) W)
      (r : GL ι (panel v).F →* Module.End (Closure V.D) W), Spherical v j M r ∧
      ∃ b : ℕ, 0 < b ∧ ordinarySubspace r b (IntegralUnit V) ≠ ⊥

omit [Fact ℓ.Prime] in
theorem maximal_iff : Maximal V j v M ↔ Local .stable V j v M := by
  unfold Maximal
  rw [unit_test (V:=V)]
  constructor
  · rintro ⟨I,hI,hL,hi,U,hU,hM,t,ht,d,hd,h⟩
    exact ⟨I,hI,hL,hi,U,hU,hM,t,ht,d,hd,ht.nonzero_iff.mp h⟩
  rintro ⟨I,hI,hL,hi,U,hU,hM,t,ht,d,hd,h⟩
  exact ⟨I,hI,hL,hi,U,hU,hM,t,ht,d,hd,ht.nonzero_iff.mpr h⟩

end BUFM.PositiveBG.SinglePlace.OrdinaryOperators

end
end


-- Positive.ContinuousTameDigits
section




/-! # Continuous p-adic coordinates from dense tame words -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.LocalComparison.WD
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil
open scoped Classical
universe u v
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 330000

namespace TameCoordinate
variable {K : Type u} [Field K] [NumberField K] {v : Place K}
    {w : RootIdeal K} {z f : Frobenius K}
    {p q : ℕ} [Fact p.Prime]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {σ τ : G}


open PadicInt Polynomial

theorem padic_value (d : ∀ n : ℕ, ZMod (p^n))
    (h : ∀ a b (e : a ≤ b), ZMod.castHom (pow_dvd_pow p e) _ (d b) = d a) :
    ∃ x : ℤ_[p], ∀ n, toZModPow n x = d n := by
  let f : ∀ n, ℤ[X] →+* ZMod (p^n) := fun n ↦ (aeval (d n)).toRingHom
  have hf : ∀ a b (e : a ≤ b), (ZMod.castHom (pow_dvd_pow p e) _).comp (f b) = f a := by
    intro a b e
    apply Polynomial.ringHom_ext'
    · exact Subsingleton.elim _ _
    simp only [f,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
      aeval_X]
    exact h a b e
  refine ⟨PadicInt.lift hf X,fun n ↦ ?_⟩
  have h₀ := DFunLike.congr_fun (PadicInt.lift_spec hf n) X
  simpa only [RingHom.comp_apply,f,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_X] using h₀

omit [Group G] [IsTopologicalGroup G] in
theorem continuous_limit {d : G → ℤ_[p]}
    (hd : ∀ n, IsLocallyConstant (fun t ↦ toZModPow n (d t))) : Continuous d := by
  rw [continuous_iff_continuousAt]
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := PadicInt.exists_pow_neg_lt p hε
  filter_upwards [((IsLocallyConstant.iff_eventually_eq _).mp (hd n)) x] with y hy
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ hn
  rw [norm_le_pow_iff_mem_span_pow,← ker_toZModPow,RingHom.mem_ker,map_sub,sub_eq_zero]
  exact hy

end TameCoordinate
end BUFM.PositiveBG.SinglePlace.BaseChange.LocalComparison.WD

end
end


-- Positive.FirstTameCoordinate
section


/-! # The first p-adic tame coordinate on the whole decomposition quotient -/
noncomputable section
namespace BUFM.PositiveBG.SinglePlace.BaseChange.LocalComparison.WD
open Matrix Module IsLocalRing Reduction Primes Completions Topology Filter
open PlaceRing PlaceRing.LocalWeil
open scoped Classical
universe u v
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 330000

namespace TameCoordinate
variable {K : Type u} [Field K] [NumberField K] {v : Place K}
    {w : RootIdeal K} {z f : Frobenius K}
    {p q : ℕ} [Fact p.Prime]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {σ τ : G}


open PadicInt Tame

omit [IsTopologicalGroup G] in
theorem first (h : Tame.Coordinates p q σ τ) :
    ∃ d : G → ℤ_[p], Continuous d ∧ ∀ a, d (word σ τ a) = (a.1 : ℤ_[p]) := by
  choose r hr hd using fun n ↦ h.residues n 1 Nat.one_pos
  let v : ∀ n, G → ZMod (p^n) := fun n g ↦ (r n g).1
  have hv (n : ℕ) : IsLocallyConstant (v n) := (hr n).comp Prod.fst
  have hw (n : ℕ) (a) : v n (word σ τ a) = (a.1 : ZMod (p^n)) := by simp only [v,hd]
  have ht (g : G) (a b : ℕ) (e : a ≤ b) :
      ZMod.castHom (pow_dvd_pow p e) _ (v b g) = v a g := by
    let ρ := ZMod.castHom (pow_dvd_pow p e) (ZMod (p^a))
    have hh : IsLocallyConstant (fun x ↦ ρ (v b x) - v a x) :=
      ((hv b).comp ρ).sub (hv a)
    apply sub_eq_zero.mp
    exact h.dense.induction_on (p:=fun x ↦ ρ (v b x) - v a x = 0) g
      (hh.isClosed_fiber 0) (fun i ↦ by simp only [hw,map_natCast,sub_self])
  choose d he using fun g ↦ padic_value (fun n ↦ v n g) (ht g)
  refine ⟨d,continuous_limit (fun n ↦ ?_),fun a ↦ PadicInt.ext_of_toZModPow.mp (fun n ↦ ?_)⟩
  · simpa only [he] using (show IsLocallyConstant (fun g ↦ v n g) from hv n)
  rw [he,hw,map_natCast]

structure Logarithm (p q : ℕ) [Fact p.Prime] (σ τ : G) where
  data : Tame.Coordinates p q σ τ
  value : G → ℤ_[p]
  cont : Continuous value
  words : ∀ a, value (word σ τ a) = (a.1 : ℤ_[p])

def logarithm (h : Tame.Coordinates p q σ τ) : Logarithm p q σ τ :=
  ⟨h,(first h).choose,(first h).choose_spec.1,(first h).choose_spec.2⟩

end TameCoordinate
end BUFM.PositiveBG.SinglePlace.BaseChange.LocalComparison.WD

end
end
