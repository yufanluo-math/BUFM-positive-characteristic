import CoreBatch10313
import Mathlib.FieldTheory.Finite.Basic
import CoreBatch10356


-- Positive.TheLefschetzNumberOfTheGeometricProjectiveFixedLocus
section



/-! # The projective fixed point formula gives the rational trace comparison -/
noncomputable section
namespace BUFM.PositiveBG.Hypersurface
open Matrix Module Finset BUFM.Dwork.Fermat
universe u v w b t
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 310000
variable {E : Type u} [Field E] {V : Type v} [Fintype V] [DecidableEq V]
    {G : Type w} {n q d j l : ℕ}
    {F : Type t} {I : Type b} [Field F] [Fintype I] [DecidableEq I] {m : ℕ}
    {R : Matrix V V E} {a : G → Matrix V V E} {w : G → Twist I F} {x : F}

namespace Geometric
structure Formula (outer : Bool) (m q : ℕ) (x : F) (w : G → Twist I F)
    (R : Matrix V V E) (a : G → Matrix V V E) where
  spaces : Groups (m-2) q R a
  fixed : Nonsingular I m x → ∀ d : ℕ, 0 < d → ∀ g : G,
    Finite ((w g).geometric m x (q^d)) → (w g).ZeroDifferential (q^d) →
    (Nat.card ((w g).geometric m x (q^d)) : E) = spaces.lefschetz outer d g

def Formula.rational {outer : Bool} (C : Formula outer m q x w R a)
    (hq : (q:F) = 0) : RationalFibre m q x w R a where
  spaces := C.spaces.matrices
  fixed hn d hd g hf _ := by
    let e : (w g).geometric m x (q^d) ≃ (w g).Points m x (q^d) :=
      Equiv.ofBijective _ ((w g).bijective)
    have hg : Finite ((w g).geometric m x (q^d)) := Finite.of_injective e e.injective
    rw [← Nat.card_congr e,C.fixed hn d hd g hg ((w g).differential hq hd),
      C.spaces.alternating]
end Geometric
end BUFM.PositiveBG.Hypersurface

end
end


-- Positive.ProjectiveHomogeneityAndAbsenceOfBasePoints
section



/-! # Homogeneity and the absence of base points in monomial coordinates -/
noncomputable section
namespace BUFM.PositiveBG.Hypersurface
open Matrix Module Finset BUFM.Dwork.Fermat
open Reduction Primes
universe u v w b t
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
variable {E : Type u} [Field E] {V : Type v} [Fintype V] [DecidableEq V]
    {G : Type w} {n q d j l : ℕ}
    {F : Type t} {I : Type b} [Field F] [Fintype I] [DecidableEq I] {m : ℕ}
    {R : Matrix V V E} {a : G → Matrix V V E} {w : G → Twist I F} {x : F}
namespace Twist

variable (T : Twist I F)

def Homogeneous (d : ℕ) : Prop :=
  ∀ {B : Type t} [CommRing B] (f : F →+* B) (c : B) (y : I → B),
    T.extend d f (c • y) = c^d • T.extend d f y

def Everywhere : Prop :=
  ∀ {K : Type t} [Field K] (f : F →+* K) (y : I → K), y ≠ 0 →
    ∀ d, T.extend d f y ≠ 0

omit [Fintype I] [DecidableEq I] in
theorem homogeneous (d : ℕ) : T.Homogeneous d := by
  intro B _ f c y
  ext i
  simp only [extend,Pi.smul_apply,smul_eq_mul]
  rw [mul_left_comm (f (T.pre i)) c,mul_pow,mul_left_comm (f (T.post i))]

omit [Fintype I] [DecidableEq I] in
theorem everywhere (hi : Function.Surjective T.index)
    (ha : ∀ i, T.post i ≠ 0) (hb : ∀ i, T.pre i ≠ 0) : T.Everywhere := by
  intro K _ f y hy d h
  apply hy
  funext j
  obtain ⟨i,rfl⟩ := hi j
  by_contra e
  exact mul_ne_zero ((map_ne_zero f).mpr (ha i))
    (pow_ne_zero d (mul_ne_zero ((map_ne_zero f).mpr (hb i)) e)) (congrFun h i)

end Twist
end BUFM.PositiveBG.Hypersurface

end
end


-- Positive.TheDefiningFormUnderAnyPowerOfRelativeFrobenius
section



/-! # The equation of the pencil under relative Frobenius in arbitrary algebras -/
noncomputable section
namespace BUFM.PositiveBG.Hypersurface
open Matrix Module Finset BUFM.Dwork.Fermat
open Reduction Primes
universe u v w b t
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
variable {E : Type u} [Field E] {V : Type v} [Fintype V] [DecidableEq V]
    {G : Type w} {n q d j l : ℕ}
    {F : Type t} {I : Type b} [Field F] [Fintype I] [DecidableEq I] {m : ℕ}
    {R : Matrix V V E} {a : G → Matrix V V E} {w : G → Twist I F} {x : F}
namespace Twist

variable {k : Type v} [Field k] [Finite k] {B : Type t} [CommRing B]

def form (m : ℕ) (a : B) (y : I → B) : B :=
  (∑ i, y i ^ m) - (m:B)*a*∏ i, y i

omit [DecidableEq I] in
theorem form_frobenius (m : ℕ) (f : k →+* B) (a : k) (y : I → B) (d : ℕ) :
    form m (f a) (fun i ↦ y i ^ (Nat.card k ^ d)) =
      form m (f a) y ^ (Nat.card k ^ d) := by
  letI : Algebra k B := f.toAlgebra
  letI := Fintype.ofFinite k
  let φ := (FiniteField.frobeniusAlgHom k B)^d
  have eq : ∀ b : B, b ^ (Nat.card k ^ d) = φ b := by
    intro b
    rw [Nat.card_eq_fintype_card]
    have h : ⇑φ = fun x : B ↦ x ^ (Fintype.card k ^ d) := by
      dsimp only [φ]
      rw [AlgHom.coe_pow,FiniteField.coe_frobeniusAlgHom,pow_iterate]
    exact (congrFun h b).symm
  have fix : φ (f a) = f a := φ.commutes a
  simp only [form,eq,map_sub,map_sum,map_mul,map_natCast,map_prod,map_pow,fix]

end Twist
end BUFM.PositiveBG.Hypersurface

end
end


-- Positive.EveryAffineChartHasRigidFixedPoints
section


/-! # There is no tangent vector to a geometrically fixed point on any affine chart -/
noncomputable section
namespace BUFM.PositiveBG.Hypersurface
open Matrix Module Finset BUFM.Dwork.Fermat
open Reduction Primes
universe u v w b t
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
variable {E : Type u} [Field E] {V : Type v} [Fintype V] [DecidableEq V]
    {G : Type w} {n q d j l : ℕ}
    {F : Type t} {I : Type b} [Field F] [Fintype I] [DecidableEq I] {m : ℕ}
    {R : Matrix V V E} {a : G → Matrix V V E} {w : G → Twist I F} {x : F}
namespace Twist

variable (T : Twist I F)

/-- Normalize the same coordinate to one in both lifts of a fixed point. -/
def Transverse (q : ℕ) : Prop :=
  ∀ {B : Type t} [CommRing B] (f : F →+* B) (y δ : I → B) (i : I),
    y i = 1 → δ i = 0 → (∀ j, δ j ^ 2 = 0) →
    ∀ c c' : Bˣ, T.extend q f y = c • y → T.extend q f (y+δ) = c' • (y+δ) → δ = 0

omit [Fintype I] [DecidableEq I] in
theorem transverse (hq : (q:F) = 0) (hd : 0 < d) : T.Transverse (q^d) := by
  intro B _ f y δ i hi hδ hs c c' h h'
  obtain ⟨a,ha⟩ := T.rigid hq hd f y δ hs c c' h h'
  have e := congrFun ha i
  simp only [Pi.add_apply,hi,hδ,add_zero,Pi.smul_apply,Units.smul_def,smul_eq_mul,mul_one] at e
  have he : a = 1 := Units.ext e.symm
  rw [he,one_smul] at ha
  exact add_left_cancel (ha.trans (add_zero y).symm)

end Twist
end BUFM.PositiveBG.Hypersurface

end
end


-- Positive.TheDefiningFormUnderDiagonalAndPermutationSymmetries
section


/-! # Invariance under permutation and diagonal transformations in every test algebra -/
noncomputable section
namespace BUFM.PositiveBG.Hypersurface
open Matrix Module Finset BUFM.Dwork.Fermat
open Reduction Primes
universe u v w b t
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
variable {E : Type u} [Field E] {V : Type v} [Fintype V] [DecidableEq V]
    {G : Type w} {n q d j l : ℕ}
    {F : Type t} {I : Type b} [Field F] [Fintype I] [DecidableEq I] {m : ℕ}
    {R : Matrix V V E} {a : G → Matrix V V E} {w : G → Twist I F} {x : F}
namespace Twist

variable {B : Type t} [CommRing B]

omit [DecidableEq I] in
theorem form_permute (m : ℕ) (a : B) (y : I → B) (e : Equiv.Perm I) :
    form m a (fun i ↦ y (e i)) = form m a y := by
  unfold form
  exact congrArg₂ (· - ·) (Equiv.sum_comp e (fun i ↦ y i ^ m))
    (congrArg ((m:B)*a * ·) (Equiv.prod_comp e y))

omit [DecidableEq I] in
theorem form_diagonal (f : F →+* B) (z : I → rootsOfUnity m F)
    (h : x = 0 ∨ ∏ i, z i = 1) (y : I → B) :
    form m (f x) (fun i ↦ f (z i).val.val * y i) = form m (f x) y := by
  let ψ : rootsOfUnity m F →* B := f.toMonoidHom.comp
    ((Units.coeHom F).comp (rootsOfUnity m F).subtype)
  have hp (i : I) : ψ (z i) ^ m = 1 := by
    have hz : z i ^ m = 1 := Subtype.ext (z i).property
    rw [← map_pow,hz,map_one]
  change form m (f x) (fun i ↦ ψ (z i) * y i) = _
  simp only [form,mul_pow,hp,one_mul,Finset.prod_mul_distrib]
  rcases h with he|he
  · rw [he,map_zero,mul_zero,zero_mul,zero_mul]
  · rw [← map_prod,he,map_one,one_mul]

end Twist
end BUFM.PositiveBG.Hypersurface

end
end


-- Positive.CheckingTheProjectiveMorphismsBeforeApplyingLefschetz
section



/-! # The projective hypotheses and the order of composition in the trace formula -/
noncomputable section
namespace BUFM.PositiveBG.Hypersurface
open Matrix Module Finset BUFM.Dwork.Fermat
open Reduction Primes
universe u v w b t
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
variable {E : Type u} [Field E] {V : Type v} [Fintype V] [DecidableEq V]
    {G : Type w} {n q d j l : ℕ}
    {F : Type t} {I : Type b} [Field F] [Fintype I] [DecidableEq I] {m : ℕ}
    {R : Matrix V V E} {a : G → Matrix V V E} {w : G → Twist I F} {x : F}
namespace Twist

variable (T : Twist I F)

def Ordered (outer : Bool) (m : ℕ) (x : F) (r : ℕ) : Prop :=
  ∃ (e : Equiv.Perm I) (z : I → rootsOfUnity m F), (x = 0 ∨ ∏ i, z i = 1) ∧
  ∀ {B : Type t} [CommRing B] (f : F →+* B) (y : I → B),
    T.extend r f y = fun i ↦ if outer then f (z i).val.val * y (e i) ^ r
      else (f (z i).val.val * y (e i)) ^ r

def Preserves (m : ℕ) (x : F) (r : ℕ) : Prop :=
  ∀ {B : Type t} [CommRing B] (f : F →+* B) (y : I → B),
    form m (f x) (T.extend r f y) = (form m (f x) y)^r

structure Projective (outer : Bool) (m : ℕ) (x : F) (r : ℕ) : Prop where
  positive : 0 < r
  ordered : T.Ordered outer m x r
  homogeneous : T.Homogeneous r
  everywhere : T.Everywhere
  preserves : T.Preserves m x r
  transverse : T.Transverse r

end Twist
end BUFM.PositiveBG.Hypersurface

end
end


-- Positive.BothOrdersOfRelativeFrobeniusPreserveThePencil
section


/-! # The scheme equation for both orders of the relative Frobenius and the symmetry -/
noncomputable section
namespace BUFM.PositiveBG.Hypersurface
open Matrix Module Finset BUFM.Dwork.Fermat
open Reduction Primes
universe u v w b t
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
variable {E : Type u} [Field E] {V : Type v} [Fintype V] [DecidableEq V]
    {G : Type w} {n q d j l : ℕ}
    {F : Type t} {I : Type b} [Field F] [Fintype I] [DecidableEq I] {m : ℕ}
    {R : Matrix V V E} {a : G → Matrix V V E} {w : G → Twist I F} {x : F}
namespace Twist

variable {k : Type v} [Field k] [Finite k] {outer : Bool} {T : Twist I F}

omit [DecidableEq I] in
theorem Ordered.equation (j : k →+* F) (a : k)
    (h : T.Ordered outer m (j a) (Nat.card k ^ d)) :
    T.Preserves m (j a) (Nat.card k ^ d) := by
  obtain ⟨e,z,hz,h⟩ := h
  intro B _ f y
  have hf (v : I → B) : form m (f (j a)) (fun i ↦ v i ^ (Nat.card k ^ d)) =
      form m (f (j a)) v ^ (Nat.card k ^ d) := form_frobenius m (f.comp j) a v d
  rw [h]
  cases outer
  · exact (hf (fun i ↦ f (z i).val.val * y (e i))).trans
      (congrArg (· ^ (Nat.card k ^ d))
        ((form_diagonal f z hz (fun i ↦ y (e i))).trans (form_permute m _ y e)))
  · exact (form_diagonal f z hz (fun i ↦ y (e i) ^ (Nat.card k ^ d))).trans
      ((hf (fun i ↦ y (e i))).trans (congrArg (· ^ (Nat.card k ^ d)) (form_permute m _ y e)))

end Twist
end BUFM.PositiveBG.Hypersurface

end
end


-- Positive.FrobeniusAndSymmetriesGiveTransverseProjectiveMaps
section


/-! # All projective hypotheses follow from the explicit coordinates -/
noncomputable section
namespace BUFM.PositiveBG.Hypersurface
open Matrix Module Finset BUFM.Dwork.Fermat
open Reduction Primes
universe u v w b t
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
variable {E : Type u} [Field E] {V : Type v} [Fintype V] [DecidableEq V]
    {G : Type w} {n q d j l : ℕ}
    {F : Type t} {I : Type b} [Field F] [Fintype I] [DecidableEq I] {m : ℕ}
    {R : Matrix V V E} {a : G → Matrix V V E} {w : G → Twist I F} {x : F}
namespace Twist

variable {k : Type v} [Field k] [Finite k] {outer : Bool} {T : Twist I F}

omit [DecidableEq I] in
theorem Ordered.projective (j : k →+* F) (a : k) (hd : 0 < d)
    (h : T.Ordered outer m (j a) (Nat.card k ^ d)) (he : T.Everywhere) :
    T.Projective outer m (j a) (Nat.card k ^ d) := by
  have hz : (Nat.card k : F) = 0 := by
    letI := Fintype.ofFinite k
    rw [Nat.card_eq_fintype_card,← map_natCast j,FiniteField.cast_card_eq_zero,map_zero]
  exact ⟨pow_pos Nat.card_pos _,h,T.homogeneous _,he,
    h.equation j a,T.transverse hz hd⟩

omit [DecidableEq I] in
theorem diagonal_projective (j : k →+* F) (a : k) (hd : 0 < d)
    (z : I → rootsOfUnity m F) (h : j a = 0 ∨ ∏ i, z i = 1) :
    (diagonal z).Projective true m (j a) (Nat.card k ^ d) := by
  apply Ordered.projective j a hd
  · refine ⟨Equiv.refl I,z,h,?_⟩
    intro B _ f y
    ext i
    simp [extend,diagonal]
  · exact everywhere _ Function.surjective_id (fun i ↦ (z i).val.ne_zero) (fun _ ↦ one_ne_zero)

end Twist
end BUFM.PositiveBG.Hypersurface

end
end


-- Positive.TheMovingTraceOverTheActualResidueField
section



/-! # The moving fibre over its residue field with the product-one symmetries -/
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
variable {B : Rings.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

namespace IntegralStalk
variable {X : Betti A e hz}

open Integral Integral.Diagonal Hypersurface
open RealCohomology.IntegralPencil.PrimeAction
open scoped Classical
variable (T : IntegralStalk X δ p) (C : ScalarChoice hz k p)

open GoodPencil
variable {β t : K} {v : Place K} (J : Path δ pr Q')
attribute [local instance] Middle.movingResidue

def geometricMoving (hb : IsPrimitiveRoot β D.m) (r : ReductionAt v t D.m) (g : GK K) :
    Prop := by
  haveI := res_max v
  exact Nonempty (Geometric.Formula true D.m (Primes.norm v) r.geometric
    (fun z : Diagonal.symmetry (labels D e) _ ↦ Hypersurface.diagonal z.val)
    (T.matrixAt (J.inside g)) (fun z ↦ symAt X p (PositiveBG.Orientation.tag_primitive hb r.good) z.val))

omit [NumberField L] [NumberField N] [NumberField H] [Algebra L N] [Algebra L H] [Algebra N K] in
theorem geometricMoving.rational (hb : IsPrimitiveRoot β D.m) (r : ReductionAt v t D.m) (g : GK K)
    (h : T.geometricMoving J hb r g) : T.rationalMoving J hb r (Primes.norm v) g := by
  haveI := res_max v
  obtain ⟨U⟩ := h
  exact ⟨U.rational (cast_zero (v:=v)
    (algebraMap (residueAt v) (AlgebraicClosure (residueAt v))))⟩
end IntegralStalk
end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.TheReversalAndTheDiagonalPrecedeRelativeFrobenius
section


/-! # Transversality for the morphism with coordinate reversal -/
noncomputable section
namespace BUFM.PositiveBG.Hypersurface
open Matrix Module Finset BUFM.Dwork.Fermat
open Reduction Primes
universe u v w b t
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
variable {E : Type u} [Field E] {V : Type v} [Fintype V] [DecidableEq V]
    {G : Type w} {n q d j l : ℕ}
    {F : Type t} {I : Type b} [Field F] [Fintype I] [DecidableEq I] {m : ℕ}
    {R : Matrix V V E} {a : G → Matrix V V E} {w : G → Twist I F} {x : F}
namespace Twist

open RealCohomology

theorem reversed_projective {k : Type v} [Field k] [Finite k]
    (j : k →+* F) (a : k) (hd : 0 < d) (g : Bool × Mirror.diagonals m F) :
    (reversed g).Projective false m (j a) (Nat.card k ^ d) := by
  let e : Equiv.Perm (Fin m) := ⟨Mirror.perm g.1,Mirror.perm g.1,
    Mirror.perm_twice g.1,Mirror.perm_twice g.1⟩
  apply Ordered.projective j a hd
  · refine ⟨e,g.2.val,.inr g.2.property,?_⟩
    intro B _ f y
    ext i
    simp [extend,reversed,e]
  · exact everywhere _ e.surjective (fun _ ↦ one_ne_zero) (fun i ↦ (g.2.val i).val.ne_zero)

end Twist
end BUFM.PositiveBG.Hypersurface

end
end


-- Positive.LefschetzWithProjectiveAndTransversalityHypotheses
section


/-! # The fixed point formula with the geometric hypotheses stated explicitly -/
noncomputable section
namespace BUFM.PositiveBG.Hypersurface
open Matrix Module Finset BUFM.Dwork.Fermat
open Reduction Primes
universe u v w b t
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
variable {E : Type u} [Field E] {V : Type v} [Fintype V] [DecidableEq V]
    {G : Type w} {n q d j l : ℕ}
    {F : Type t} {I : Type b} [Field F] [Fintype I] [DecidableEq I] {m : ℕ}
    {R : Matrix V V E} {a : G → Matrix V V E} {w : G → Twist I F} {x : F}
namespace Geometric

/-- The cohomological comparison and the transverse case of the
Grothendieck–Lefschetz trace formula. The argument supplies the
projective maps, their equations, the order and transversality. -/
structure TransverseTrace (outer : Bool) (m q : ℕ) (x : F) (w : G → Twist I F)
    (R : Matrix V V E) (a : G → Matrix V V E) where
  spaces : Groups (m-2) q R a
  fixed : Nonsingular I m x → ∀ d : ℕ, 0 < d → ∀ g : G,
    Finite ((w g).geometric m x (q^d)) → (w g).Projective outer m x (q^d) →
    (Nat.card ((w g).geometric m x (q^d)) : E) = spaces.lefschetz outer d g

omit [DecidableEq V] in
theorem TransverseTrace.toFormula {outer : Bool} (h : Nonempty (TransverseTrace outer m q x w R a))
    (he : ∀ d : ℕ, 0 < d → ∀ g : G, (w g).Projective outer m x (q^d)) :
    Nonempty (Formula outer m q x w R a) := by
  obtain ⟨C⟩ := h
  exact ⟨⟨C.spaces,fun hn d hd g hf _ ↦ C.fixed hn d hd g hf (he d hd g)⟩⟩

end Geometric
end BUFM.PositiveBG.Hypersurface

end
end


-- Positive.TheMovingRationalTracesFromProjectiveSpace
section



/-! # The moving pencil has the prescribed rational traces at all good places -/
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
variable {B : Rings.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

namespace IntegralStalk
variable {X : Betti A e hz}

open Integral Integral.Diagonal Hypersurface
open RealCohomology.IntegralPencil.PrimeAction
open scoped Classical
variable (T : IntegralStalk X δ p) (C : ScalarChoice hz k p)

open GoodPencil
variable {β t : K} {v : Place K} (J : Path δ pr Q')
attribute [local instance] Middle.movingResidue

def geometryAlong (hb : IsPrimitiveRoot β D.m) (t : K) : Prop :=
  AtGood fun z : Frobenius K ↦
    (∀ w, Above w z.v → ∀ g, InertiaAt w g → T.s (J.inside g) = 1) ∧
      ∀ r : ReductionAt z.v t D.m, T.geometricMoving J hb r z.φ⁻¹

omit [NumberField L] [NumberField N] [NumberField H] [Algebra L N] [Algebra L H] [Algebra N K] in
theorem geometryAlong.rational (hb : IsPrimitiveRoot β D.m) (h : T.geometryAlong J hb t) :
    T.along J hb t := by
  obtain ⟨S,hS,hs⟩ := h
  exact ⟨S,hS,fun z hv ↦ ⟨(hs z hv).1,fun r ↦
    geometricMoving.rational T J hb r _ ((hs z hv).2 r)⟩⟩
end IntegralStalk
end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.ComposingPowersOfFrobeniusWithSymmetriesOnHomogeneousCoordinates
section


/-! # Words in Frobenius and projective symmetries -/
noncomputable section
namespace BUFM.PositiveBG.Hypersurface
open Matrix Module Finset BUFM.Dwork.Fermat
open Reduction Primes
universe u v w b t
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
variable {E : Type u} [Field E] {V : Type v} [Fintype V] [DecidableEq V]
    {G : Type w} {n q d j l : ℕ}
    {F : Type t} {I : Type b} [Field F] {m : ℕ}
    {R : Matrix V V E} {a : G → Matrix V V E} {w : G → Twist I F} {x : F}
namespace Geometric

def applyWord (w : G → Twist I F) (q : ℕ) {B : Type t} [CommRing B] (φ : F →+* B)
    (y : I → B) : List (Option G) → I → B
  | [] => y
  | none :: u => fun i ↦ applyWord w q φ y u i ^ q
  | some g :: u => (w g).extend 1 φ (applyWord w q φ y u)

def twists (outer : Bool) (d : ℕ) (g : G) : List (Option G) :=
  if outer then some g :: List.replicate d none
  else List.replicate d none ++ [some g]

theorem front (w : G → Twist I F) (q : ℕ) {B : Type t} [CommRing B]
    (φ : F →+* B) (y : I → B) (u : List (Option G)) (d : ℕ) (i : I) :
    applyWord w q φ y (List.replicate d none ++ u) i = (applyWord w q φ y u i) ^ (q^d) := by
  induction d with
  | zero => simp [applyWord]
  | succ d hd =>
    simp only [List.replicate_succ,List.cons_append,applyWord,hd,pow_succ,pow_mul]

end Geometric
end BUFM.PositiveBG.Hypersurface

end
end


-- Positive.TheIndependentFixedPointTestsOnTheSectionsOverCMConstants
section



/-! # The Fermat and moving comparisons imply the section tests -/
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
variable {B : Rings.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

namespace IntegralStalk
variable {X : Betti A e hz}

open Integral Integral.Diagonal Hypersurface
open RealCohomology.IntegralPencil.PrimeAction
open scoped Classical
variable (T : IntegralStalk X δ p) (C : ScalarChoice hz k p)

def geometricSections (hn : Nonreal N) (P : LinePaths pr D.m)
    (T : IntegralStalk X (quadraticSign Q d) p) : Prop :=
  ∀ {H K : Type u} [Field H] [NumberField H] [Field K] [NumberField K]
    [Algebra L H] [IsGalois L H] [Algebra N K] [Algebra H K] [Algebra L K]
    [IsScalarTower L H K] [IsScalarTower L N K]
    (w : FieldView L H) (Q' : FieldView H K),
    RealBase H → finrank H K = 2 →
    ∀ hs : FieldView.Rigidity.Constants Q w Q',
    ∀ (t : H) (ht : t ^ D.m ≠ 1),
      letI := matrixOrder ι
      let J := sectionAt P Q d hn w (FieldView.Rigidity.vertical hs) Q' hs.restriction t ht
      let ht' := hz.map_of_injective (algebraMap N K).injective
      T.geometryAlong J ht' (algebraMap H K t)

theorem geometricSections.traces {T : IntegralStalk X (quadraticSign Q d) p}
    (h : T.geometricSections hn P) (h₀ : T.atZero Q P) :
    T.tracesOnConstants hn P := by
  refine ⟨h₀,?_⟩
  intro H K _ _ _ _ _ _ _ _ _ _ _ w z hr hd hs t ht
  exact geometryAlong.rational T _ _ (h w z hr hd hs t ht)
end IntegralStalk
end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.TheRationalTraceAtZeroFromGeometricFixedPoints
section



/-! # Geometric Frobenius followed by a diagonal at the Fermat fibre -/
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
variable {B : Rings.{u}}
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 620000

namespace IntegralStalk
variable {X : Betti A e hz}

open Integral Integral.Diagonal Hypersurface
open RealCohomology.IntegralPencil.PrimeAction
open scoped Classical
variable (T : IntegralStalk X δ p) (C : ScalarChoice hz k p)

variable {v : Place N}
attribute [local instance] Middle.fullResidue

def geometricOrigin (g : Γ) (hv : v ∉ atPrime N D.m) : Prop := by
  haveI := res_max v
  exact Nonempty (Geometric.Formula true D.m (Primes.norm v) (0 : AlgebraicClosure (residueAt v))
    (Hypersurface.diagonal (m:=D.m) (I:=Slots (labels D e))) (T.matrixAt g)
    (symAt X p (PositiveBG.Orientation.tag_primitive hz hv)))

omit [NumberField L] [Algebra L N] in
theorem geometricOrigin.rational (g : Γ) (hv : v ∉ atPrime N D.m) (h : T.geometricOrigin g hv) :
    T.rationalOrigin g hv := by
  haveI := res_max v
  obtain ⟨U⟩ := h
  exact ⟨U.rational (cast_zero (v:=v)
    (algebraMap (residueAt v) (AlgebraicClosure (residueAt v))))⟩
end IntegralStalk
end CharacterPair
end BUFM.PositiveBG

end
end


-- Positive.ThePullbacksAndMultiplicationByTheHyperplaneClassOnASmoothFibre
section


/-! # Cohomology of the complete intersection and pullbacks on the hyperplane line -/
noncomputable section
namespace BUFM.PositiveBG.Hypersurface
open Matrix Module Finset BUFM.Dwork.Fermat
open Reduction Primes
universe u v w b t
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 420000
variable {E : Type u} [Field E] {V : Type v} [Fintype V] [DecidableEq V]
    {G : Type w} {n q d j l : ℕ}
    {F : Type t} {I : Type b} [Field F] {m : ℕ}
    {R : Matrix V V E} {a : G → Matrix V V E} {w : G → Twist I F} {x : F}
namespace Geometric

structure Pullbacks (n q : ℕ) (R : Matrix V V E) (a : G → Matrix V V E) where
  H : ℕ → Type v
  [add : ∀ i, AddCommGroup (H i)]
  [mod : ∀ i, Module E (H i)]
  [finite : ∀ i, FiniteDimensional E (H i)]
  pull : ∀ i, List (Option G) → Module.End E (H i)
  identity : ∀ i, pull i [] = 1
  comp : ∀ i u v, pull i (u ++ v) = pull i v * pull i u
  beta : (V → E) ≃ₗ[E] H n
  frobenius : ∀ x, pull n [none] (beta x) = beta (R *ᵥ x)
  symmetry : ∀ g x, pull n [some g] (beta x) = beta (a g *ᵥ x)
  power : ∀ j : ℕ, H (2*j)
  spans : ∀ j ≤ n, power j ≠ 0 ∧ ∀ x, ∃ c : E, c • power j = x
  odd : ∀ i < 2*n+1, Odd i → i ≠ n → Subsingleton (H i)
  hyperplane : ∀ j : ℕ, H (2*j) →ₗ[E] H (2*(j+1))
  step : ∀ j < n, hyperplane j (power j) = power (j+1)
  unit : ∀ v, pull 0 v (power 0) = power 0
  degree : ∀ j < n, ∀ (b : Option G) x, pull (2*(j+1)) [b] (hyperplane j x) =
    (if b.isSome then (1:E) else q) • hyperplane j (pull (2*j) [b] x)

attribute [instance] Pullbacks.add Pullbacks.mod Pullbacks.finite

end Geometric
end BUFM.PositiveBG.Hypersurface

end
end
