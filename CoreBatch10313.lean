import CoreBatch10304
import CoreBatch10305
import Mathlib.LinearAlgebra.Projectivization.Basic


-- Positive.CommonFrobeniusAndSymmetries
section




/-! # A common comparison for an automorphism and each power of Frobenius -/
noncomputable section
namespace BUFM.PositiveBG.Hypersurface
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 290000
variable {E : Type u} [Field E] {V : Type v} [Fintype V] [DecidableEq V]
    {G : Type w} {n q d j l : ℕ}

variable {I : Type} [Fintype I] [DecidableEq I]
    {R : Matrix I I E} {S : Matrix V V E}
    {a : G → Matrix I I E} {b : G → Matrix V V E}

structure Comparison (R : Matrix I I E) (a : G → Matrix I I E)
    (S : Matrix V V E) (b : G → Matrix V V E) where
  U : Matrix I V E
  L : Matrix V I E
  lu : L * U = 1
  ul : U * L = 1
  frobenius : R * U = U * S
  automorphism : ∀ g, a g * U = U * b g

namespace Comparison
variable (C : Comparison R a S b)

theorem iterates (d : ℕ) : R ^ d * C.U = C.U * S ^ d := by
  induction d with
  | zero => rw [pow_zero,pow_zero,Matrix.one_mul,Matrix.mul_one]
  | succ d ih =>
    rw [pow_succ,Matrix.mul_assoc,C.frobenius,← Matrix.mul_assoc,ih,Matrix.mul_assoc,pow_succ]

include C in
theorem character (d : ℕ) (g : G) :
    Matrix.trace (a g * R ^ d) = Matrix.trace (b g * S ^ d) := by
  have he : (a g * R ^ d) * C.U = C.U * (b g * S ^ d) := by
    rw [Matrix.mul_assoc,C.iterates,← Matrix.mul_assoc,C.automorphism,Matrix.mul_assoc]
  calc
    _ = Matrix.trace ((a g * R ^ d) * C.U * C.L) := by
      rw [Matrix.mul_assoc _ C.U,C.ul,Matrix.mul_one]
    _ = _ := by rw [he,Matrix.trace_mul_cycle,C.lu,Matrix.one_mul]

end Comparison
end BUFM.PositiveBG.Hypersurface

end
end


-- Positive.HyperplaneAndMiddleCohomology
section


/-! # Hyperplane powers in odd dimensional smooth hypersurfaces -/
noncomputable section
namespace BUFM.PositiveBG.Hypersurface
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 290000
variable {E : Type u} [Field E] {V : Type v} [Fintype V] [DecidableEq V]
    {G : Type w} {n q d j l : ℕ}

variable {R : Matrix V V E} {a : G → Matrix V V E}

/-- The geometric Frobenius and the pullbacks by the geometric
automorphisms are recorded in all degrees before taking a trace. -/
structure Cohomology (n q : ℕ) (R : Matrix V V E) (a : G → Matrix V V E) where
  dim : ℕ → ℕ
  f : ∀ i, Matrix (Fin (dim i)) (Fin (dim i)) E
  h : ∀ i, G → Matrix (Fin (dim i)) (Fin (dim i)) E
  middle : Comparison (f n) (h n) R a
  hyperplane : ∀ j ≤ n, Comparison (f (2*j)) (h (2*j))
    (((q:E)^j) • (1 : Matrix (Fin 1) (Fin 1) E)) (fun _ ↦ 1)
  vanishing : ∀ i < 2*n+1, Odd i → i ≠ n → dim i = 0

namespace Cohomology
variable (C : Cohomology n q R a)

def localTrace (d : ℕ) (g : G) (i : ℕ) : E :=
  Matrix.trace (C.h i g * C.f i ^ d)

def alternating (d : ℕ) (g : G) : E :=
  ∑ i ∈ range (2*n+1), (-1:E)^i * C.localTrace d g i

theorem even_trace (d : ℕ) (g : G) (hj : j ≤ n) :
    C.localTrace d g (2*j) = ((q:E)^d)^j := by
  rw [localTrace,(C.hyperplane j hj).character,Matrix.one_mul,smul_pow,one_pow,
    Matrix.trace_smul,Matrix.trace_one,Fintype.card_fin,Nat.cast_one,smul_eq_mul,mul_one,
    ← pow_mul,← pow_mul,mul_comm j]

theorem odd_trace (d : ℕ) (g : G) (hl : l < 2*n+1) (ho : Odd l) (h : l ≠ n) :
    C.localTrace d g l = 0 := by
  haveI : IsEmpty (Fin (C.dim l)) := by rw [C.vanishing l hl ho h]; infer_instance
  simp [localTrace,Matrix.trace]

end Cohomology
end BUFM.PositiveBG.Hypersurface

end
end


-- Positive.OddMiddleAlternatingTrace
section


/-! # Isolation of the middle term in the alternating trace formula -/
noncomputable section
namespace BUFM.PositiveBG.Hypersurface
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 290000
variable {E : Type u} [Field E] {V : Type v} [Fintype V] [DecidableEq V]
    {G : Type w} {n q d j l : ℕ}

theorem ambient_sum (x : E) (n : ℕ) :
    (∑ i ∈ range (2*n+1), if Even i then x^(i/2) else 0) =
      ∑ j ∈ range (n+1), x^j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)+1 = 2*n+1+1+1 by omega,
      sum_range_succ,sum_range_succ,ih,if_neg (show ¬ Even (2*n+1) by
        rw [Nat.even_iff]; omega),
      if_pos (show Even (2*n+1+1) by rw [Nat.even_iff]; omega),
      show (2*n+1+1)/2 = n+1 by omega,add_zero,sum_range_succ _ (n+1)]

namespace Cohomology
variable {R : Matrix V V E} {a : G → Matrix V V E} (C : Cohomology n q R a)

theorem alternating_eq (hn : Odd n) (d : ℕ) (g : G) :
    C.alternating d g = (∑ j ∈ range (n+1), ((q:E)^d)^j) - Matrix.trace (a g * R ^ d) := by
  rw [alternating,← ambient_sum]
  have hn' : n ∈ range (2*n+1) := mem_range.mpr (by omega)
  have ht : Matrix.trace (a g * R ^ d) =
      ∑ i ∈ range (2*n+1), if n = i then Matrix.trace (a g * R ^ d) else 0 := by
    rw [Finset.sum_ite_eq,if_pos hn']
  rw [ht,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' := mem_range.mp hi
  by_cases he : n = i
  · subst i
    rw [if_neg (Nat.not_even_iff_odd.mpr hn),if_pos rfl,zero_sub,hn.neg_one_pow,neg_one_mul,
      localTrace,C.middle.character]
  rw [if_neg he,sub_zero]
  rcases Nat.even_or_odd i with h|h
  · rw [if_pos h,h.neg_one_pow,one_mul]
    obtain ⟨k,hk⟩ := h
    rw [show i = 2*k by omega,show 2*k/2 = k by omega]
    exact C.even_trace d g (by omega)
  rw [if_neg (Nat.not_even_iff_odd.mpr h),C.odd_trace d g hi' h (Ne.symm he),mul_zero]

end Cohomology
end BUFM.PositiveBG.Hypersurface

end
end


-- Positive.DifferentialOfTwistedFrobenius
section


/-! # The first order effect of a twisted Frobenius on homogeneous coordinates -/
noncomputable section
namespace BUFM.PositiveBG.Hypersurface
open Matrix Module Finset
universe u v w b
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 290000
variable {E : Type u} [Field E] {V : Type v} [Fintype V] [DecidableEq V]
    {G : Type w} {n q d j l : ℕ}

variable {B : Type u} [CommRing B]

theorem power_on_square_zero (x y : B) (hy : y^2 = 0) (hq : (q : B) = 0) :
    (x+y)^q = x^q := by
  rw [add_comm x,add_pow,Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    by_cases he : i = 1
    · rw [he,Nat.choose_one_right,hq,mul_zero]
    rw [pow_eq_zero_of_le (show 2 ≤ i by omega) hy,zero_mul,zero_mul]
  · simp

variable {F : Type u} {I : Type b} [Field F]

/-- Both orders of composition occur. The two scalar factors act
outside and inside the Frobenius power respectively. -/
structure Twist (I : Type b) (F : Type u) where
  post : I → F
  pre : I → F
  index : I → I

namespace Twist
variable (u : Twist I F)

def transform (q : ℕ) (x : I → F) (i : I) :=
  u.post i * (u.pre i * x (u.index i))^q

def extend (q : ℕ) (f : F →+* B) (x : I → B) (i : I) :=
  f (u.post i) * (f (u.pre i) * x (u.index i))^q

def ZeroDifferential (q : ℕ) : Prop :=
  ∀ {B : Type u} [CommRing B] (f : F →+* B) (x δ : I → B),
    (∀ i, δ i ^ 2 = 0) → u.extend q f (x+δ) = u.extend q f x

theorem differential (hq : (q:F) = 0) (hd : 0 < d) : u.ZeroDifferential (q^d) := by
  intro B _ f x δ hδ
  have ht : ((q^d : ℕ):B) = 0 := by
    rw [Nat.cast_pow,← map_natCast f,hq,map_zero,zero_pow hd.ne']
  funext i
  simp only [extend,Pi.add_apply,mul_add]
  rw [power_on_square_zero _ _ (by rw [mul_pow,hδ,mul_zero]) ht]

end Twist
end BUFM.PositiveBG.Hypersurface

end
end


-- Positive.RigidityAtProjectiveFixedPoints
section


/-! # First order rigidity for a projective fixed point -/
noncomputable section
namespace BUFM.PositiveBG.Hypersurface
open Matrix Module Finset
universe u v w b
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 290000
variable {E : Type u} [Field E] {V : Type v} [Fintype V] [DecidableEq V]
    {G : Type w} {n q d j l : ℕ}

variable {F : Type u} {I : Type b} [Field F]

namespace Twist
variable (u : Twist I F)

/-- A first order variation of a fixed homogeneous representative is
again on its original line if its projective point remains fixed. -/
def Rigid (q : ℕ) : Prop :=
  ∀ {B : Type u} [CommRing B] (f : F →+* B) (x δ : I → B), (∀ i, δ i ^ 2 = 0) →
    ∀ c c' : Bˣ, u.extend q f x = c • x → u.extend q f (x+δ) = c' • (x+δ) →
      ∃ a : Bˣ, x+δ = a • x

theorem rigid (hq : (q:F) = 0) (hd : 0 < d) : u.Rigid (q^d) := by
  intro B _ f x δ hδ c c' h h'
  have he : c' • (x+δ) = c • x := h'.symm.trans ((u.differential hq hd f x δ hδ).trans h)
  exact ⟨c'⁻¹*c,by rw [MulAction.mul_smul,← he,inv_smul_smul]⟩

open Dwork.Fermat
variable [Fintype I]

abbrev Points (m : ℕ) (t : F) (q : ℕ) :=
  {l : Submodule F (I → F) // ∃ x : I → F, x ≠ 0 ∧
    (∑ i, (x i)^m) = (m:F)*t*∏ i, x i ∧ ray x = l ∧ ray (u.transform q x) = l}

end Twist
end BUFM.PositiveBG.Hypersurface

end
end


-- Positive.JacobianOfThePencil
section


/-! # The Jacobian test away from the singular parameters -/
noncomputable section
namespace BUFM.PositiveBG.Hypersurface
open Matrix Module Finset
universe u v w b
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 290000
variable {E : Type u} [Field E] {V : Type v} [Fintype V] [DecidableEq V]
    {G : Type w} {n q d j l : ℕ}

variable {F : Type u} {I : Type b} [Field F] [Fintype I] [DecidableEq I] {m : ℕ} {t : F}

def Nonsingular (I : Type b) [Fintype I] [DecidableEq I] (m : ℕ) (t : F) : Prop :=
  ∀ x : I → F, x ≠ 0 → ∃ i,
    m * x i ^ (m-1) ≠ (m:F) * t * ∏ k ∈ univ.erase i, x k

theorem jacobian (hI : Fintype.card I = m) (hm : (m:F) ≠ 0) (ht : t^m ≠ 1) :
    Nonsingular I m t := by
  intro x hx
  by_contra! ha
  have hp : 0 < m := Nat.pos_of_ne_zero (fun e ↦ hm (by rw [e,Nat.cast_zero]))
  have he (i : I) : x i ^ m = t * ∏ k, x k := by
    have h := ha i
    rw [mul_assoc] at h
    have hc := mul_left_cancel₀ hm h
    calc
      _ = x i * x i ^ (m-1) := by rw [← pow_succ',Nat.sub_add_cancel hp]
      _ = _ := by rw [hc,mul_left_comm,Finset.mul_prod_erase _ _ (mem_univ i)]
  have h₀ : ∏ k, x k ≠ 0 := by
    intro h
    apply hx
    funext k
    exact pow_eq_zero ((he k).trans (by rw [h,mul_zero]))
  have h₁ := Finset.prod_congr (s₁:=univ) rfl (fun i _ ↦ he i)
  rw [Finset.prod_pow,Finset.prod_const,card_univ,hI,mul_pow] at h₁
  apply ht
  apply mul_right_cancel₀ (pow_ne_zero m h₀)
  rw [one_mul]
  exact h₁.symm
end BUFM.PositiveBG.Hypersurface

end
end


-- Positive.LefschetzForTheWholeFibre
section


/-! # The geometric fixed point formula in all degrees -/
noncomputable section
namespace BUFM.PositiveBG.Hypersurface
open Matrix Module Finset
universe u v w b
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 290000
variable {E : Type u} [Field E] {V : Type v} [Fintype V] [DecidableEq V]
    {G : Type w} {n q d j l : ℕ}

variable {F : Type u} {I : Type b} [Field F] [Fintype I] [DecidableEq I] {m : ℕ} {t : F}
    {R : Matrix V V E} {a : G → Matrix V V E} {w : G → Twist I F}

/-- The inputs are smooth proper base change in the middle degree,
the hyperplane classes and vanishing elsewhere, and the fixed point
theorem for a finite transverse intersection. -/
structure Fibre (m q : ℕ) (t : F) (w : G → Twist I F)
    (R : Matrix V V E) (a : G → Matrix V V E) where
  spaces : Cohomology (m-2) q R a
  lefschetz : Nonsingular I m t → ∀ d : ℕ, 0 < d → ∀ g : G,
    Finite ((w g).Points m t (q^d)) → (w g).Rigid (q^d) →
    (Nat.card ((w g).Points m t (q^d)) : E) = spaces.alternating d g

namespace Fibre
variable (C : Fibre m q t w R a)

include C in
theorem middle_trace (hI : Fintype.card I = m) (hm : (m:F) ≠ 0) (hl : 2 < m) (ho : Odd m)
    (ht : t^m ≠ 1) (hq : (q:F) = 0) (hd : 0 < d) (g : G)
    (hf : Finite ((w g).Points m t (q^d))) :
    (Nat.card ((w g).Points m t (q^d)) : E) =
      (∑ i ∈ range (m-2+1), ((q:E)^d)^i) - Matrix.trace (a g * R^d) := by
  have hodd : Odd (m-2) := by
    rw [Nat.odd_iff] at ho ⊢
    omega
  rw [C.lefschetz (jacobian hI hm ht) d hd g hf ((w g).rigid hq hd)]
  exact C.spaces.alternating_eq hodd d g

end Fibre
end BUFM.PositiveBG.Hypersurface

end
end


-- Positive.ResidueCardinalityAndTwists
section


/-! # Residue cardinalities and the two orders of composition -/
noncomputable section
namespace BUFM.PositiveBG.Hypersurface
open Matrix Module Finset
universe u v w
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 290000
variable {E : Type u} [Field E] {V : Type v} [Fintype V] [DecidableEq V]
    {G : Type w} {n q d j l : ℕ}

open Primes Reduction Dwork.Fermat GoodPencil
variable {F : Type u} [Field F] {I : Type v} [Fintype I] {m : ℕ}
    {K : Type u} [Field K] [NumberField K] {v : Place K}

local instance finiteField (v : Place K) [v.val.IsMaximal] : Field (residueAt v) :=
  Ideal.Quotient.field v.val

theorem cast_zero [v.val.IsMaximal] (f : residueAt v →+* F) :
    (Primes.norm v : F) = 0 := by
  haveI := res_finite v
  letI := Fintype.ofFinite (residueAt v)
  change (Nat.card (residueAt v) : F) = 0
  rw [Nat.card_eq_fintype_card,← map_natCast f,FiniteField.cast_card_eq_zero,map_zero]

omit [NumberField K] in
theorem degree_nonzero [v.val.IsMaximal] (f : residueAt v →+* F)
    (hv : v ∉ atPrime K m) : (m:F) ≠ 0 := by
  have hn : (m : residueAt v) ≠ 0 := by
    rw [← map_natCast (Ideal.Quotient.mk v.val),Ne,Ideal.Quotient.eq_zero_iff_mem]
    exact hv
  rw [← map_natCast f]
  exact (map_ne_zero f).mpr hn

def reversed (g : Bool × Mirror.diagonals m F) : Twist (Fin m) F :=
  ⟨fun _ ↦ 1,fun i ↦ (g.2.val i).val.val,Mirror.perm g.1⟩

theorem reversed_points (g : Bool × Mirror.diagonals m F) (t : F) (q : ℕ) :
    (reversed g).Points m t q = Mirror.Lines t q g := by
  have ht (x : Fin m → F) : (reversed g).transform q x = Mirror.transformed q g x := by
    ext i
    simp only [Twist.transform,reversed,one_mul,Mirror.transformed]
  simp only [Twist.Points,ht]

def diagonal (z : I → rootsOfUnity m F) : Twist I F :=
  ⟨fun i ↦ (z i).val.val,fun _ ↦ 1,id⟩

omit [Fintype I] in
theorem diagonal_transform (z : I → rootsOfUnity m F) (x : I → F) (q : ℕ) :
    (diagonal z).transform q x = frob q z x := by
  ext i
  simp only [Twist.transform,diagonal,frob,id_eq,one_mul]
end BUFM.PositiveBG.Hypersurface

end
end


-- Positive.RealPencilInAllDegrees
section


/-! # The ordinary Dwork family with cohomology in every degree -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes Completions Specialization SingleBlock OrderedFlag AtCoefficient
    CutAt Reduction.Avoidance Dwork.Binary AuxiliaryPrime Isometries SinglePlace
namespace RealCohomology
variable {p ℓ m : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {K L ι : Type u}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Fintype ι] [LinearOrder ι]
    {V : Curves.Valuation.{u} p} {W : Curves.Valuation.{u} ℓ}
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K} {Z : LinePaths π m}
    {R : RealParameters.{u}} {U : Parameters.{u}} {Q : FieldView K L}
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 3600000

namespace Sheaf
variable (S : Sheaf π ι V) (S' : Sheaf π ι W) (Z : LinePaths π m)
open Coefficient
variable [CharZero V.D] [CharZero W.D] [NeZero m]
    {ω : AlgebraicClosure K} {u : (world V)ˣ} {v : (world W)ˣ}
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 450000
open Middle Mirror GoodPencil RelativeFrobenius
open Dwork.DualPair.Integral
set_option synthInstance.maxHeartbeats 540000
variable {S} {hω : IsPrimitiveRoot ω m} (M : S.Ambient hω u)
    (Y : FieldView K L) (x : L) (hx : x ^ m ≠ 1)

attribute [local instance] atPrimeField residueField

open Hypersurface

def Ambient.allDegrees : Prop :=
  ∀ {L : Type u} [Field L] [NumberField L] [Algebra K L] (Y : FieldView K L),
    RealBase L → ∀ (x : L) (hx : x ^ m ≠ 1),
      AtGood fun z : Frobenius L ↦
        (∀ w, Above w z.v → ∀ g, InertiaAt w g → M.r (Z.path Y x hx g) = 1) ∧
        ∀ h : ReductionAt z.v x m,
          Nonempty (Hypersurface.Fibre m (Primes.norm z.v) (down z h.value)
            (reversed (m:=m)) (M.r (Z.path Y x hx z.φ⁻¹))
            (fun g ↦ M.C.act (Mirror.reindex (primitive z h (hω.map_of_injective Y.e.injective))
              hω g)))

omit [CharZero V.D] [NumberField K] in
theorem Ambient.good_reduction (hm : 2 < m) (ho : Odd m)
    (hf : M.allDegrees Z) : M.good Z := by
  intro L _ _ _ Y hr x hx
  obtain ⟨T,hT,ht⟩ := hf Y hr x hx
  refine ⟨T,hT,fun z hz ↦ ⟨(ht z hz).1,?_⟩⟩
  intro h d hd g
  obtain ⟨C⟩ := (ht z hz).2 h
  have hn := degree_nonzero (down z) h.good
  have hfinite : Finite ((reversed g).Points m (down z h.value) (Primes.norm z.v ^ d)) := by
    rw [reversed_points]
    exact Mirror.finite (norm_power z.v hd)
  have hh := C.middle_trace (Fintype.card_fin _) hn hm ho (Mirror.smooth z h)
    (cast_zero (down z)) hd g hfinite
  rw [reversed_points] at hh
  rw [map_pow,map_pow]
  exact hh

end Sheaf
end RealCohomology
end BUFM.PositiveBG

end
end


-- Positive.ExtendingGradedCohomology
section


/-! # Extension of Frobenius, geometric symmetries and hyperplane classes -/
noncomputable section
namespace BUFM.PositiveBG.Hypersurface
open Matrix Module Finset
universe u v w b t
set_option maxHeartbeats 1850000
set_option synthInstance.maxHeartbeats 290000
variable {E : Type u} [Field E] {V : Type v} [Fintype V] [DecidableEq V]
    {G : Type w} {n q d j l : ℕ}
    {L : Type t} [Field L] (i : E →+* L)

variable {R : Matrix V V E} {a : G → Matrix V V E}

def Comparison.push {I : Type} [Fintype I] [DecidableEq I]
    {S : Matrix I I E} {b : G → Matrix I I E} (C : Comparison S b R a) :
    Comparison (i.mapMatrix S) (fun g ↦ i.mapMatrix (b g))
      (i.mapMatrix R) (fun g ↦ i.mapMatrix (a g)) where
  U := C.U.map i
  L := C.L.map i
  lu := by rw [← Matrix.map_mul,C.lu]; exact map_one i.mapMatrix
  ul := by rw [← Matrix.map_mul,C.ul]; exact map_one i.mapMatrix
  frobenius := by
    simp only [RingHom.mapMatrix_apply,← Matrix.map_mul,C.frobenius]
  automorphism g := by
    simp only [RingHom.mapMatrix_apply,← Matrix.map_mul,C.automorphism]

def Cohomology.push (C : Cohomology n q R a) :
    Cohomology n q (i.mapMatrix R) (fun g ↦ i.mapMatrix (a g)) where
  dim := C.dim
  f l := i.mapMatrix (C.f l)
  h l g := i.mapMatrix (C.h l g)
  middle := C.middle.push i
  hyperplane j hj := by
    have h := (C.hyperplane j hj).push i
    have e : i.mapMatrix ((q:E)^j • (1 : Matrix (Fin 1) (Fin 1) E)) =
        (q:L)^j • (1 : Matrix (Fin 1) (Fin 1) L) := by
      rw [RingHom.mapMatrix_apply,Matrix.map_smul' i _ _ (map_mul i),map_pow,map_natCast,
        Matrix.map_one i (map_zero i) (map_one i)]
    rw [e] at h
    simpa only [map_one] using h
  vanishing := C.vanishing

theorem Cohomology.alternating_push (C : Cohomology n q R a) (d : ℕ) (g : G) :
    (C.push i).alternating d g = i (C.alternating d g) := by
  simp only [alternating,localTrace,Cohomology.push,map_sum,map_mul,map_pow,map_neg,map_one]
  apply sum_congr rfl
  intro j _
  rw [← map_pow,← map_mul]
  simp only [Matrix.trace,Matrix.diag_apply,map_sum,RingHom.mapMatrix_apply,Matrix.map_apply]

end BUFM.PositiveBG.Hypersurface

end
end


-- Positive.ExtendingLefschetzOverTheRationals
section


/-! # From the rational coefficient fixed point formula to any extension field -/
noncomputable section
namespace BUFM.PositiveBG.Hypersurface
open Matrix Module Finset
universe u v w b t
set_option maxHeartbeats 1850000
set_option synthInstance.maxHeartbeats 290000
variable {E : Type u} [Field E] {V : Type v} [Fintype V] [DecidableEq V]
    {G : Type w} {n q d j l : ℕ}
    {L : Type t} [Field L] (i : E →+* L)

variable {F : Type t} {I : Type b} [Field F] [Fintype I] [DecidableEq I] {m : ℕ}
    {R : Matrix V V E} {a : G → Matrix V V E} {w : G → Twist I F} {x : F}

/-- The characteristic of the geometric fibre and the coefficient field are independent. -/
structure RationalFibre (m q : ℕ) (x : F) (w : G → Twist I F)
    (R : Matrix V V E) (a : G → Matrix V V E) where
  spaces : Cohomology (m-2) q R a
  fixed : Nonsingular I m x → ∀ d : ℕ, 0 < d → ∀ g : G,
    Finite ((w g).Points m x (q^d)) → (w g).Rigid (q^d) →
    (Nat.card ((w g).Points m x (q^d)) : E) = spaces.alternating d g

def RationalFibre.push (C : RationalFibre m q x w R a) :
    Fibre m q x w (i.mapMatrix R) (fun g ↦ i.mapMatrix (a g)) where
  spaces := C.spaces.push i
  lefschetz hn d hd g hf hr := by
    rw [C.spaces.alternating_push,← C.fixed hn d hd g hf hr,map_natCast]

end BUFM.PositiveBG.Hypersurface

end
end


-- Positive.MatrixIntertwinersFromTheGeometricComparison
section



/-! # Writing a geometric comparison in arbitrary bases -/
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
variable {M : Type t} [AddCommGroup M] [Module E M]
    {J : Type} [Fintype J] [DecidableEq J] (b : Basis J E M)
    (e : (V → E) ≃ₗ[E] M)

def columns := LinearMap.toMatrix' (e.trans b.equivFun).toLinearMap

theorem intertwines (φ : Module.End E M) (h : ∀ x, φ (e x) = e (R *ᵥ x)) :
    LinearMap.toMatrix b b φ * columns b e = columns b e * R := by
  apply Matrix.toLin'.injective
  rw [columns,toLin'_mul,toLin'_mul,toLin'_toMatrix']
  apply LinearMap.ext
  intro x
  change LinearMap.toMatrix b b φ *ᵥ b.equivFun (e x) = b.equivFun (e (R *ᵥ x))
  rw [Basis.equivFun_apply,LinearMap.toMatrix_mulVec_repr,h,Basis.equivFun_apply]

def compare (φ : Module.End E M) (u : G → Module.End E M)
    (h : ∀ x, φ (e x) = e (R *ᵥ x)) (k : ∀ g x, u g (e x) = e (a g *ᵥ x)) :
    Comparison (LinearMap.toMatrix b b φ) (fun g ↦ LinearMap.toMatrix b b (u g)) R a where
  U := columns b e
  L := LinearMap.toMatrix' (e.trans b.equivFun).symm.toLinearMap
  lu := by
    apply Matrix.toLin'.injective
    rw [columns,toLin'_mul,toLin'_toMatrix',toLin'_toMatrix',toLin'_one]
    exact LinearMap.ext fun y ↦ LinearEquiv.symm_apply_apply (e.trans b.equivFun) y
  ul := by
    apply Matrix.toLin'.injective
    rw [columns,toLin'_mul,toLin'_toMatrix',toLin'_toMatrix',toLin'_one]
    exact LinearMap.ext fun y ↦ LinearEquiv.apply_symm_apply (e.trans b.equivFun) y
  frobenius := intertwines b e φ h
  automorphism g := intertwines b e (u g) (k g)
end Geometric
end BUFM.PositiveBG.Hypersurface

end
end


-- Positive.TheCommutingOperatorsOnAChosenHyperplanePower
section


/-! # A nonzero hyperplane power spanning its cohomology group -/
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
variable {M : Type t} [AddCommGroup M] [Module E M]
    {J : Type} [Fintype J] [DecidableEq J] (b : Basis J E M)

def atClass (z : M) : (Fin 1 → E) →ₗ[E] M :=
  (LinearMap.toSpanSingleton E M z).comp (LinearMap.proj 0)

theorem bijective {z : M} (hz : z ≠ 0) (hs : ∀ x, ∃ a : E, a • z = x) :
    Function.Bijective (atClass (E:=E) z) := by
  constructor
  · intro x y h
    have h₀ : x 0 = y 0 := smul_left_injective E hz h
    funext i
    exact (Subsingleton.elim i (0 : Fin 1)) ▸ h₀
  · intro x
    obtain ⟨a,ha⟩ := hs x
    exact ⟨fun _ ↦ a,ha⟩

def fromClass (φ : Module.End E M) (u : G → Module.End E M) (c : E) (z : M)
    (hz : z ≠ 0) (hs : ∀ x, ∃ a : E, a • z = x)
    (hf : φ z = c • z) (hu : ∀ g, u g z = z) :
    Comparison (LinearMap.toMatrix b b φ) (fun g ↦ LinearMap.toMatrix b b (u g))
      (c • (1 : Matrix (Fin 1) (Fin 1) E)) (fun _ ↦ 1) := by
  let e := LinearEquiv.ofBijective _ (bijective hz hs)
  refine compare b e φ u ?_ ?_
  · intro x
    rw [smul_mulVec_assoc,one_mulVec,map_smul]
    change φ (x 0 • z) = c • (x 0 • z)
    rw [map_smul,hf,smul_comm]
  · intro g x
    rw [one_mulVec]
    change u g (x 0 • z) = x 0 • z
    rw [map_smul,hu]
end Geometric
end BUFM.PositiveBG.Hypersurface

end
end


-- Positive.LinearActionsOnAllTheGeometricCohomologyGroups
section


/-! # Cohomology groups with a middle comparison and the powers of a hyperplane class -/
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
structure Groups (n q : ℕ) (R : Matrix V V E) (a : G → Matrix V V E) where
  H : ℕ → Type v
  [add : ∀ i, AddCommGroup (H i)]
  [moduleH : ∀ i, Module E (H i)]
  [finite : ∀ i, FiniteDimensional E (H i)]
  f : ∀ i, Module.End E (H i)
  h : ∀ i, G → Module.End E (H i)
  beta : (V → E) ≃ₗ[E] H n
  frobenius : ∀ x, f n (beta x) = beta (R *ᵥ x)
  symmetry : ∀ g x, h n g (beta x) = beta (a g *ᵥ x)
  hyperplane : ∀ j ≤ n, ∃ z : H (2*j),
    z ≠ 0 ∧ (∀ x, ∃ a : E, a • z = x) ∧
    f (2*j) z = (q:E)^j • z ∧ ∀ g, h (2*j) g z = z
  odd : ∀ i < 2*n+1, Odd i → i ≠ n → Subsingleton (H i)

attribute [instance] Groups.add Groups.moduleH Groups.finite

namespace Groups
variable (C : Groups n q R a)

def matrices : Cohomology n q R a where
  dim i := finrank E (C.H i)
  f i := LinearMap.toMatrix (finBasis E _) (finBasis E _) (C.f i)
  h i g := LinearMap.toMatrix (finBasis E _) (finBasis E _) (C.h i g)
  middle := compare (finBasis E _) C.beta _ _ C.frobenius C.symmetry
  hyperplane j hj := by
    choose z hz using C.hyperplane j hj
    exact fromClass _ _ _ _ z hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
  vanishing i hi ho hn := by
    haveI := C.odd i hi ho hn
    exact finrank_zero_of_subsingleton

end Groups
end Geometric
end BUFM.PositiveBG.Hypersurface

end
end


-- Positive.TheProjectiveFixedPointsOfTheSpecifiedMorphisms
section



/-! # Fixed points as points of projective space -/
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

namespace Twist
variable (T : Twist I F)

def geometric (m : ℕ) (t : F) (r : ℕ) :=
  {z : Projectivization F (I → F) // ∃ (y : I → F) (hy : y ≠ 0)
    (ht : T.transform r y ≠ 0), (∑ i, y i ^ m) = (m:F)*t*∏ i, y i ∧
      Projectivization.mk F y hy = z ∧ Projectivization.mk F (T.transform r y) ht = z}

def line (z : T.geometric m x q) : T.Points m x q := by
  refine ⟨z.val.submodule,?_⟩
  obtain ⟨y,hy,ht,he,e₁,e₂⟩ := z.property
  exact ⟨y,hy,he,by rw [← e₁,Projectivization.submodule_mk]; rfl,
    by rw [← e₂,Projectivization.submodule_mk]; rfl⟩

omit [DecidableEq I] in
theorem bijective : Function.Bijective (T.line (m:=m) (x:=x) (q:=q)) := by
  constructor
  · exact fun _ _ h ↦ Subtype.ext (Projectivization.submodule_injective (congrArg Subtype.val h))
  rintro ⟨U,y,hy,he,rfl,hU⟩
  have ht : T.transform q y ≠ 0 := by
    intro h
    apply hy
    exact Submodule.span_singleton_eq_bot.mp (hU.symm.trans (Submodule.span_singleton_eq_bot.mpr h))
  have hz : Projectivization.mk F (T.transform q y) ht = Projectivization.mk F y hy := by
    apply Projectivization.submodule_injective
    rw [Projectivization.submodule_mk,Projectivization.submodule_mk]
    exact hU
  exact ⟨⟨_,y,hy,ht,he,rfl,hz⟩,Subtype.ext (Projectivization.submodule_mk y hy)⟩

end Twist
end BUFM.PositiveBG.Hypersurface

end
end


-- Positive.TheTwoOrdersOfPullbackByTwistedFrobenius
section


/-! # Cyclic trace in the two orders of pullback -/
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

namespace Geometric.Groups
variable (C : Groups n q R a)

def pullback (outer : Bool) (d : ℕ) (g : G) (i : ℕ) : Module.End E (C.H i) :=
  if outer then C.f i ^ d * C.h i g else C.h i g * C.f i ^ d

def lefschetz (outer : Bool) (d : ℕ) (g : G) : E :=
  ∑ i ∈ range (2*n+1), (-1:E)^i *
    LinearMap.trace E (C.H i) (C.pullback outer d g i)

theorem alternating (outer : Bool) (d : ℕ) (g : G) :
    C.lefschetz outer d g = C.matrices.alternating d g := by
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  have h : LinearMap.trace E (C.H i) (C.pullback outer d g i) =
      LinearMap.trace E (C.H i) (C.h i g * C.f i ^ d) := by
    unfold pullback
    split
    · exact LinearMap.trace_mul_comm _ _ _
    · rfl
  rw [h,LinearMap.trace_eq_matrix_trace E (finBasis E _),LinearMap.toMatrix_mul,
    ← LinearMap.toMatrix_pow]
  rfl

end Geometric.Groups
end BUFM.PositiveBG.Hypersurface

end
end
