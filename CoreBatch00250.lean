import CoreBatch00230
import BUFM.TameBranch
import BUFM.InertiaPowers
import Positive.IntegralEigenvalue
import Mathlib.LinearAlgebra.FreeModule.PID
import Positive.AdelicTranslations
import BUFM.TranslationSum
import BUFM.LevelNorm
import CoreBatch00113
import Mathlib.Algebra.DirectSum.Module
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.NumberTheory.GaussSum


-- Positive.CyclicRetention
section


/-! # A cyclic quotient normalized at a prescribed tame generator -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 240000

open Multiplicative
variable {p n : ℕ} {G : Type u} [CommGroup G] {t : G}

/-- Generation modulo p-th powers only. -/
def Primitive (p : ℕ) (t : G) := ∀ x : G, ∃ (a : ℕ) (y : G), t ^ a * y ^ p = x

theorem Primitive.lift (h : Primitive p t) (n : ℕ) (x : G) :
    ∃ (a : ℕ) (y : G), t ^ a * y ^ (p ^ n) = x := by
  induction n with
  | zero => exact ⟨0,x,by rw [pow_zero,pow_zero,pow_one,one_mul]⟩
  | succ n ih =>
    obtain ⟨a,y,rfl⟩ := ih
    obtain ⟨b,z,rfl⟩ := h y
    refine ⟨a + b * p^n,z,?_⟩
    rw [mul_pow,pow_add,pow_mul,mul_assoc, pow_succ',pow_mul]

abbrev cycle (p n : ℕ) : Multiplicative (ZMod (p ^ n)) := ofAdd 1

theorem cycle_order (p n : ℕ) : orderOf (cycle p n) = p ^ n := by
  rw [cycle,orderOf_ofAdd_eq_addOrderOf,ZMod.addOrderOf_one]

theorem cycle_power (x : Multiplicative (ZMod (p^n))) : x ^ (p^n) = 1 := by
  have c : Nat.card (Multiplicative (ZMod (p^n))) = p^n :=
    (Nat.card_congr toAdd).trans (Nat.card_zmod _)
  exact (congrArg (fun m : ℕ ↦ x^m) c.symm).trans pow_card_eq_one'

theorem Primitive.retention [IsCyclic G] (h : Primitive p t)
    (hd : p^n ∣ Nat.card G) :
    ∃! f : G →* Multiplicative (ZMod (p^n)), f t = cycle p n := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α:=G)
  have h₀ : orderOf (cycle p n) ∣ orderOf g := by
    rw [cycle_order,orderOf_eq_card_of_forall_mem_zpowers hg]
    exact hd
  let r := monoidHomOfForallMemZpowers hg h₀
  have hr : r g = cycle p n := monoidHomOfForallMemZpowers_apply_gen hg h₀
  obtain ⟨a,y,hy⟩ := h.lift n g
  have hf : (r ^ a) t = cycle p n := by
    rw [← hy,map_mul,map_pow,map_pow,cycle_power,mul_one] at hr
    exact hr
  refine ⟨r^a,hf,?_⟩
  intro q hq
  ext x
  obtain ⟨b,z,rfl⟩ := h.lift n x
  change q (t^b * z^(p^n)) = (r^a) (t^b * z^(p^n))
  rw [map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,cycle_power,cycle_power,hq,hf]


end BUFM.Control.Panel

end
end


-- Positive.RetentionKernel
section


/-! # Exact kernel and image of the normalized cyclic quotient -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 240000

open Multiplicative
variable {p n : ℕ} {G : Type u} [CommGroup G] {t : G}

variable {f : G →* Multiplicative (ZMod (p^n))}

theorem cycle_onto [Fact p.Prime] (hf : f t = cycle p n) : Function.Surjective f := by
  intro x
  refine ⟨t ^ x.toAdd.val,?_⟩
  rw [map_pow,hf,cycle,← ofAdd_nsmul,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]
  rfl

theorem Primitive.kernel (h : Primitive p t) (hf : f t = cycle p n) (x : G) :
    f x = 1 ↔ ∃ y : G, y ^ (p ^ n) = x := by
  constructor
  · obtain ⟨a,y,rfl⟩ := h.lift n x
    rw [map_mul,map_pow,map_pow,cycle_power,mul_one,hf,
      ← orderOf_dvd_iff_pow_eq_one,cycle_order]
    rintro ⟨d,rfl⟩
    exact ⟨t^d*y,by rw [mul_pow,← pow_mul,Nat.mul_comm d]⟩
  · rintro ⟨y,rfl⟩
    rw [map_pow,cycle_power]

theorem Primitive.normal [IsCyclic G] [Fact p.Prime] (h : Primitive p t)
    (hd : p^n ∣ Nat.card G) :
    ∃! f : G →* Multiplicative (ZMod (p^n)), f t = cycle p n ∧ Function.Surjective f ∧
      ∀ x, f x = 1 ↔ ∃ y : G, y ^ (p ^ n) = x := by
  obtain ⟨f,hf,hu⟩ := h.retention hd
  exact ⟨f,⟨hf,cycle_onto hf,h.kernel hf⟩,fun g hg ↦ hu g hg.1⟩

end BUFM.Control.Panel

end
end


-- Positive.TameRetention
section




/-! # Identifying a tame generator by local reciprocity -/
noncomputable section
namespace BUFM.Control.Panel
open Matrix Iwahori Iwahori.Alcove Diagonal Patch
universe u v w
set_option maxHeartbeats 240000

open Multiplicative
variable {p n : ℕ} {G : Type u} [CommGroup G] {t : G}

open Primes
variable {K : Type u} [Field K] {z : Frobenius K} {b : Primes.Pair z}

theorem primitive_inertia [Finite G] (U : TameBranch p b) (r : decomp z.w →* G)
    (lc : IsLocallyConstant r) (onto : ∀ x, ∃ g, InertiaAt z.w g.val ∧ r g = x) :
    Primitive p (r b.tau) := by
  let H : Subgroup G := (powMonoidHom (α:=G) p).range
  let q := QuotientGroup.mk' H
  have hp : IsPGroup p (G ⧸ H) := by
    intro x
    obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective H x
    refine ⟨1,?_⟩
    rw [pow_one,← map_pow,QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff]
    exact ⟨y,rfl⟩
  let f := q.comp r
  have hf : IsLocallyConstant f := lc.comp q
  have hk : U.β.ker ≤ f.ker := by
    intro x hx
    exact U.ker.kills hp (f:=f.comp U.β.ker.subtype)
      (hf.comp_continuous continuous_subtype_val) ⟨x,hx⟩
  intro x
  obtain ⟨g,hg,rfl⟩ := onto x
  obtain ⟨a,ha⟩ := Tame.exponent U.onto hf hk (U.generated g hg)
  change q (r b.tau) ^ a = q (r g) at ha
  rw [← map_pow] at ha
  obtain ⟨y,hy⟩ := QuotientGroup.eq.mp ha
  exact ⟨a,y,by rw [show y^p = (r b.tau ^ a)⁻¹ * r g from hy,mul_inv_cancel_left]⟩

/-- Data already fixed by the global choice of markings. -/
structure MarkedSet (p : ℕ) (J : Type u) where
  K : Type u
  [field : Field K]
  z : J → Frobenius K
  b : ∀ k, Primes.Pair (z k)
  tame : ∀ k, Nonempty (TameBranch p (b k))

attribute [instance] MarkedSet.field

end BUFM.Control.Panel

end
end


-- Positive.EigenLattice
section



/-! # An integral lattice for inverse translates of a single eigenfunction -/
noncomputable section
namespace BUFM.Control
open Module LinearMap IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

variable {O I M N J J' : Type u} [CommRing O] [AddCommGroup M] [Module O M]
    [AddCommGroup N] [Module O N] [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J']
    {b : Basis J O M} {b' : Basis J' O N} {c : Module.End O M} {c' : Module.End O N}

namespace Adeles
variable {X K : Type u} [Fintype X] [Field K] [Algebra O K] {a : K} {x : X → K}

set_option synthInstance.maxHeartbeats 230000

theorem inverse_span (ha : IsIntegral O a⁻¹) (x : X → K) :
    ∃ L : Submodule O K, Module.Finite O L ∧ ∀ (n : ℕ) (i : X), a⁻¹ ^ n * x i ∈ L := by
  let B := Algebra.adjoin O {a⁻¹}
  let L := Submodule.span B (Set.range x)
  haveI : Module.Finite O B := Algebra.finite_adjoin_simple_of_isIntegral ha
  haveI : Module.Finite B L := Module.Finite.span_of_finite B (Set.finite_range x)
  haveI : IsScalarTower O B L := ⟨fun r y z ↦ Subtype.ext (smul_assoc r y z.val)⟩
  refine ⟨L.restrictScalars O,Module.Finite.trans B L,?_⟩
  intro n i
  let u : B := ⟨a⁻¹,Algebra.subset_adjoin (Set.mem_singleton _)⟩
  exact L.smul_mem (u^n) (Submodule.subset_span (Set.mem_range_self i))

omit [Fintype X] in
theorem detects_value [IsDomain O] [IsPrincipalIdealRing O]
    (hf : Function.Injective (algebraMap O K))
    {L : Submodule O K} [Module.Finite O L] (v : X → L) (hv : ∀ i, (v i).val = x i)
    (hx : x ≠ 0) : ∃ f : L →ₗ[O] O, (fun i ↦ f (v i)) ≠ 0 := by
  haveI : NoZeroSMulDivisors O K := NoZeroSMulDivisors.iff_algebraMap_injective.mpr hf
  let b := Module.Free.chooseBasis O L
  by_contra! h
  apply hx
  funext i
  have hi : v i = 0 := by
    apply b.ext_elem
    intro j
    rw [map_zero]
    exact congrFun (h (b.coord j)) i
  rw [← hv,hi]
  rfl

end Adeles

end BUFM.Control

end
end


-- Positive.ReadEigenfunctions
section



/-! # Reading double coset eigenfunctions by an integral linear functional -/
noncomputable section
namespace BUFM.Control
open Module LinearMap IsLocalRing
universe u v w
set_option maxHeartbeats 1200000

variable {O I M N J J' : Type u} [CommRing O] [AddCommGroup M] [Module O M]
    [AddCommGroup N] [Module O N] [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J']
    {b : Basis J O M} {b' : Basis J' O N} {c : Module.End O M} {c' : Module.End O N}

namespace Adeles
variable {X K : Type u} [Fintype X] [Field K] [Algebra O K] {a : K} {x : X → K}

variable {G : Type u} {T : Translates G} {P : Level G X}
    {D : Module.End O (X → O)} {L : Submodule O K}

def Eigen (P : Level G X) (T : Translates G) (x : X → K) (a : K) :=
  ∀ g, (∑ i, x (P.π (T.move i g))) = a * x (P.π g)

omit [Fintype X]
theorem Formula.read (h : Formula T P D) (f : L →ₗ[O] O) (v : X → L) (g : G) :
    D (fun i ↦ f (v i)) (P.π g) = f (∑ i, v (P.π (T.move i g))) := by
  rw [h,map_sum]

theorem Formula.scaled_read (h : Formula T P D) (f : L →ₗ[O] O)
    (v : X → L) (hv : ∀ i, (v i).val = x i) (he : Eigen P T x a)
    {t r : O} (ha : algebraMap O K t * a = algebraMap O K r) :
    t • D (fun i ↦ f (v i)) = r • (fun i ↦ f (v i)) := by
  funext i
  obtain ⟨g,rfl⟩ := P.onto i
  rw [Pi.smul_apply,Pi.smul_apply,h.read,← map_smul,← map_smul]
  apply congrArg f
  apply Subtype.ext
  rw [Submodule.coe_smul_of_tower,Submodule.coe_smul_of_tower,Submodule.coe_sum]
  simp only [hv,he g,Algebra.smul_def,← mul_assoc,ha]

theorem Formula.read_preimages (h : Formula T P D) (f : L →ₗ[O] O)
    (v : ℕ → X → L) (hv : ∀ n i, (v n i).val = a⁻¹ ^ n * x i)
    (ha : a ≠ 0) (he : Eigen P T x a) (n : ℕ) :
    (D^n) (fun i ↦ f (v n i)) = fun i ↦ f (v 0 i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ,Module.End.mul_apply]
    suffices D (fun i ↦ f (v (n+1) i)) = fun i ↦ f (v n i) by rwa [this]
    funext i
    obtain ⟨g,rfl⟩ := P.onto i
    rw [h.read]
    apply congrArg f
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simp only [hv,← Finset.mul_sum,he g,pow_succ,mul_assoc,inv_mul_cancel_left₀ ha]

end Adeles

end BUFM.Control

end
end


-- Positive.AutomorphicAction
section




/-! # Passing from finite level functions to a smooth summand -/
noncomputable section
namespace BUFM.Control.Adeles
open Module Jacquet
universe u v w
set_option maxHeartbeats 1200000

variable {G M Y F V W Δ J : Type u} [Group G] [Field F]
    [AddCommGroup W] [Module F W] [AddCommGroup V] [Module F V]
    {P : Level M Y} [CommGroup Δ] [MulAction Δ Y]
    {R : G →* Module.End F W} {r : G →* Module.End F V}
    {τ : G → M → M} {y : Y → F} {v : W} {T : Translates M} {a : F}

/-- Right translations on a subspace of the full automorphic representation.
The action on points is written contravariantly. -/
structure ActionModel (τ : G → M → M) (R : G →* Module.End F W) where
  f : W →ₗ[F] (M → F)
  faithful : Function.Injective f
  translate : ∀ g w m, f (R g w) m = f w (τ g m)

namespace ActionModel
variable (A : ActionModel τ R)

def Over (P : Level M Y) (v : W) (y : Y → F) : Prop :=
  ∀ m, A.f v m = y (P.π m)

variable {A}

theorem Over.nonzero (h : A.Over P v y) (hy : y ≠ 0) : v ≠ 0 := by
  rintro rfl
  apply hy
  funext b
  obtain ⟨m,rfl⟩ := P.onto b
  rw [← h,map_zero]
  rfl

theorem Over.scalar (h : A.Over P v y) (g : G)
    (hs : ∀ m, y (P.π (τ g m)) = a * y (P.π m)) : R g v = a • v := by
  apply A.faithful
  funext m
  rw [A.translate,h,hs,map_smul,Pi.smul_apply,h,smul_eq_mul]

theorem Over.fixed (h : A.Over P v y) (g : G)
    (hs : ∀ m, P.π (τ g m) = P.π m) : R g v = v := by
  apply A.faithful
  funext m
  rw [A.translate,h,hs,h]

theorem Over.diamond (h : A.Over P v y) {z : Δ →* F} (g : G) (d : Δ)
    (hd : ∀ m, P.π (τ g m) = d • P.π m)
    (hs : ∀ e, shift e y = z e • y) : R g v = z d • v := by
  apply h.scalar
  intro m
  rw [hd]
  exact congrFun (hs d) (P.π m)

theorem Over.sum (h : A.Over P v y) (g : T.I → G)
    (ht : ∀ i m, P.π (τ (g i) m) = P.π (T.move i m))
    (he : Eigen P T y a) : (∑ i, R (g i)) v = a • v := by
  apply A.faithful
  funext m
  rw [LinearMap.sum_apply,map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,h,smul_eq_mul,← he]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [A.translate,h,ht]

end ActionModel

end BUFM.Control.Adeles

end
end


-- Positive.FiniteSpectrum
section



/-! # A spectral decomposition before projection to the ordinary subspace -/
noncomputable section
namespace BUFM.Control.Adeles
open Module Jacquet
universe u v w
set_option maxHeartbeats 1200000


variable {O F M Y E I J Δ : Type u} [CommRing O] [Field F] [Algebra O F]
    [Fintype E] [DecidableEq E] {T : E → Type u}
    {P : Level M Y} {R : Representatives M I} {U : J → Translates M}
    [CommGroup Δ] [MulAction Δ Y] {z : E → Δ →* F} {α : I → E → ℕ → F}
    {d : Module.End F (Y → F)} {i : E} {x : Y → F}

structure FiniteSpectrum (Y E : Type u) (T : E → Type u) (F : Type u) [Field F] where
  decompose : (Y → F) ≃ₗ[F] (∀ i, T i → F)

namespace FiniteSpectrum
variable (D : FiniteSpectrum Y E T F)

def inc (i : E) : (T i → F) →ₗ[F] (Y → F) :=
  D.decompose.symm.toLinearMap.comp (LinearMap.single F (fun j ↦ T j → F) i)

def proj (i : E) : (Y → F) →ₗ[F] (T i → F) :=
  (LinearMap.proj i).comp D.decompose.toLinearMap

omit [Fintype E] [DecidableEq E] in
theorem detects (h : ∀ i, D.proj i x = 0) : x = 0 := by
  apply D.decompose.injective
  rw [map_zero]
  exact funext h

omit [Fintype E] in
theorem left (i : E) (v : T i → F) : D.proj i (D.inc i v) = v := by
  change D.decompose (D.decompose.symm (Pi.single i v)) i = v
  rw [D.decompose.apply_symm_apply,Pi.single_eq_same]

omit [Fintype E] in
theorem injective (i : E) : Function.Injective (D.inc i) :=
  (show Function.LeftInverse (D.proj i) (D.inc i) from D.left i).injective

omit [Fintype E] in
theorem disjoint {k : E} (h : i ≠ k) (v : T k → F) : D.proj i (D.inc k v) = 0 := by
  change D.decompose (D.decompose.symm (Pi.single k v)) i = 0
  rw [D.decompose.apply_symm_apply,Pi.single_eq_of_ne h]

theorem total (x : Y → F) : ∑ i, D.inc i (D.proj i x) = x := by
  change ∑ i, D.decompose.symm (Pi.single i (D.decompose x i)) = x
  rw [← map_sum,Finset.univ_sum_single,D.decompose.symm_apply_apply]

def Stable (d : Module.End F (Y → F)) : Prop :=
  ∀ i v, ∃ w, d (D.inc i v) = D.inc i w

def restrict (d : Module.End F (Y → F)) (i : E) : Module.End F (T i → F) :=
  (D.proj i).comp (d.comp (D.inc i))

variable {D}

omit [Fintype E] in
theorem Stable.on_inc (h : D.Stable d) (i : E) (v : T i → F) :
    d (D.inc i v) = D.inc i (D.restrict d i v) := by
  obtain ⟨w,hw⟩ := h i v
  change _ = D.inc i (D.proj i (d (D.inc i v)))
  rw [hw,D.left]

theorem Stable.on_proj (h : D.Stable d) (i : E) (x : Y → F) :
    D.restrict d i (D.proj i x) = D.proj i (d x) := by
  conv => rhs; rw [← D.total x,map_sum,map_sum]
  rw [Finset.sum_eq_single i]
  · rw [h.on_inc,D.left]
  · intro j _ hn
    rw [h.on_inc,D.disjoint (Ne.symm hn)]
  · simp

end FiniteSpectrum

end BUFM.Control.Adeles

end
end


-- Positive.SpacesToSpectrum
section



/-! # Coordinates on the individual summands of an internal direct sum -/
noncomputable section
namespace BUFM.Control.Adeles
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open DirectSum
variable {Y I F : Type u} [Field F] [DecidableEq I] [Fintype I]
    {V : I → Submodule F (Y → F)}
namespace Decomposition
variable (h : DirectSum.IsInternal V)

abbrev index (V : I → Submodule F (Y → F)) (i : I) :=
  ULift.{u} (Fin (Module.finrank F (V i)))

def add (h : DirectSum.IsInternal V) : (∀ i, V i) ≃ₗ[F] (Y → F) :=
  (linearEquivFunOnFintype F I (fun i ↦ V i)).symm.trans
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap V) h)

theorem add_single (i : I) (x : V i) :
    add h (Pi.single i x) = x.val := by
  rw [add,LinearEquiv.trans_apply,linearEquivFunOnFintype_symm_single]
  exact coeLinearMap_of V i x

variable [Finite Y]

def coord (V : I → Submodule F (Y → F)) (i : I) : V i ≃ₗ[F] (index V i → F) :=
  ((Module.finBasis F (V i)).reindex Equiv.ulift.symm).equivFun

def spectrum (h : DirectSum.IsInternal V) : FiniteSpectrum Y I (index V) F where
  decompose := (add h).symm.trans (LinearEquiv.piCongrRight (coord V))

theorem inc (i : I) (x : index V i → F) :
    (spectrum h).inc i x = ((coord V i).symm x).val := by
  change add h ((LinearEquiv.piCongrRight (coord V)).symm (Pi.single i x)) = _
  rw [← add_single h]
  congr 1
  ext1 k
  by_cases hk : k = i
  · subst k
    rw [LinearEquiv.piCongrRight_symm,LinearEquiv.piCongrRight_apply,
      Pi.single_eq_same,Pi.single_eq_same]
  rw [LinearEquiv.piCongrRight_symm,LinearEquiv.piCongrRight_apply,Pi.single_eq_of_ne hk,
    Pi.single_eq_of_ne hk,map_zero]

theorem image (i : I) :
    Set.range ((spectrum h).inc i) = (V i : Set (Y → F)) := by
  ext x
  constructor
  · rintro ⟨u,rfl⟩
    rw [inc]
    exact Subtype.prop _
  intro hx
  refine ⟨coord V i ⟨x,hx⟩,?_⟩
  rw [inc,LinearEquiv.symm_apply_apply]

end Decomposition
end BUFM.Control.Adeles

end
end


-- Positive.FiniteDecomposition
section


/-! # Finitely many automorphic subspaces at any compact open level -/
noncomputable section
namespace BUFM.Control.Adeles
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

namespace Decomposition
open DirectSum
variable {Y F : Type u} [Field F] [Finite Y] {I : Type v}
    {V : I → Submodule F (Y → F)}

omit [Finite Y] in
theorem nonzero (hs : iSup V = ⊤) :
    (⨆ i : { i // V i ≠ ⊥ }, V i.val) = ⊤ := by
  refine top_unique (hs.ge.trans (iSup_le fun i ↦ ?_))
  by_cases h : V i = ⊥
  · rw [h]
    exact bot_le
  exact le_iSup (fun i : { i // V i ≠ ⊥ } ↦ V i.val) ⟨i,h⟩

theorem finite_sum (hi : iSupIndep V) (hs : iSup V = ⊤) :
    ∃ (J : Type u) (_ : Fintype J) (_ : DecidableEq J) (e : J → I),
      Function.Injective e ∧ (∀ i, V (e i) ≠ ⊥) ∧ IsInternal (V ∘ e) := by
  classical
  let T := {i // V i ≠ ⊥}
  let M : T → Submodule F (Y → F) := fun i ↦ V i.val
  have hc := (Submodule.fg_iff_compact (⊤ : Submodule F (Y → F))).mp Module.Finite.fg_top
  have hh : iSup M = ⊤ := nonzero hs
  obtain ⟨s,h⟩ := hc.exists_finset_of_le_iSup _ _ hh.ge
  let J := ULift.{u} (Fin (Fintype.card s))
  let e : J ≃ s := Equiv.ulift.trans (Fintype.equivFin s).symm
  let j : J → I := fun i ↦ (e i).val.val
  have hj : Function.Injective j := fun _ _ he ↦ e.injective (Subtype.ext (Subtype.ext he))
  refine ⟨J,inferInstance,inferInstance,j,hj,fun i ↦ (e i).val.prop,
    isInternal_submodule_of_iSupIndep_of_iSup_eq_top (hi.comp hj) (top_unique (h.trans ?_))⟩
  exact iSup_le fun i ↦ iSup_le fun h ↦
    le_trans (le_of_eq (by simp [j,M] : M i = (V ∘ j) (e.symm ⟨i,h⟩))) (le_iSup _ _)

end Decomposition
end BUFM.Control.Adeles

end
end


-- Positive.SummandProjections
section


/-! # Projections on an arbitrary algebraic direct sum of subspaces -/
noncomputable section
namespace BUFM.Control.Adeles
open Module Finset LinearMap
universe u v w
set_option maxHeartbeats 1200000

namespace Pieces
variable {F M N I : Type u} [Field F] [AddCommGroup M] [Module F M]
    [AddCommGroup N] [Module F N] {V : I → Submodule F M}
    {i j : I} {x : M}

/-- Each map agrees with the canonical projection on the sum.
Its values outside that sum are immaterial. -/
structure Family (V : I → Submodule F M) where
  proj : I → Module.End F M
  range : ∀ i x, proj i x ∈ V i
  here : ∀ i x, x ∈ V i → proj i x = x
  other : ∀ i j, j ≠ i → ∀ x ∈ V j, proj i x = 0

theorem projection (h : iSupIndep V) (i : I) :
    ∃ P : Module.End F M, (∀ x, P x ∈ V i) ∧ (∀ x ∈ V i, P x = x) ∧
      ∀ j, j ≠ i → ∀ x ∈ V j, P x = 0 := by
  let W := ⨆ j, ⨆ (_ : j ≠ i), V j
  let f := W.mkQ.comp (V i).subtype
  have hk : ker f = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro v hv
    exact Subtype.ext (Submodule.disjoint_def.mp (h i) v.val v.prop
      ((Submodule.Quotient.mk_eq_zero W).mp hv))
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective hk
  refine ⟨(V i).subtype.comp (g.comp W.mkQ),fun x ↦ (g (W.mkQ x)).prop,?_,?_⟩
  · intro x hx
    exact congrArg Subtype.val (LinearMap.congr_fun hg ⟨x,hx⟩)
  · intro j hn x hx
    have hw : x ∈ W := (le_iSup₂ (f := fun j (_ : j ≠ i) ↦ V j) j hn) hx
    have hz : W.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hw
    rw [comp_apply,comp_apply,hz,map_zero,map_zero]

def family (h : iSupIndep V) : Family V where
  proj i := (projection h i).choose
  range i := (projection h i).choose_spec.1
  here i := (projection h i).choose_spec.2.1
  other i := (projection h i).choose_spec.2.2

end Pieces
end BUFM.Control.Adeles

end
end


-- Positive.CommutingSummands
section


/-! # Commutation on the sum and restriction along the pullback of a level -/
noncomputable section
namespace BUFM.Control.Adeles
open Module Finset LinearMap
universe u v w
set_option maxHeartbeats 1200000

namespace Pieces
variable {F M N I : Type u} [Field F] [AddCommGroup M] [Module F M]
    [AddCommGroup N] [Module F N] {V : I → Submodule F M}
    {i j : I} {x : M}

namespace Family
variable (A : Family V) {p : N →ₗ[F] M}

theorem commutes (f : Module.End F M) (hs : ∀ j y, y ∈ V j → f y ∈ V j)
    (i : I) (hx : x ∈ iSup V) : A.proj i (f x) = f (A.proj i x) := by
  refine Submodule.iSup_induction V (motive := fun z ↦ A.proj i (f z) = f (A.proj i z)) hx ?_ ?_ ?_
  · intro j x hx
    by_cases h : j = i
    · subst j
      rw [A.here _ _ (hs _ _ hx),A.here _ _ hx]
    rw [A.other _ j h _ (hs _ _ hx),A.other _ j h _ hx,map_zero]
  · simp
  · intro x y hx hy
    rw [map_add,map_add,hx,hy,map_add,map_add]

theorem generated (hx : x ∈ iSup V) (B : Submodule F M) (hh : ∀ i, A.proj i x ∈ B) :
    x ∈ B := by
  obtain ⟨f,hf,rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hx
  change ∑ i ∈ f.support, f i ∈ B
  refine B.sum_mem (fun i hi ↦ ?_)
  have he := hh i
  change A.proj i (∑ j ∈ f.support, f j) ∈ B at he
  rwa [map_sum,sum_eq_single_of_mem i hi (fun j _ hj ↦ A.other i j hj _ (hf _)),A.here _ _ (hf i)]
    at he

include A in
theorem independent (hp : Function.Injective p) :
    iSupIndep fun i ↦ (V i).comap p := by
  intro i
  apply Submodule.disjoint_def.mpr
  intro y hy hy'
  have hz : (⨆ j, ⨆ (_ : j ≠ i), (V j).comap p) ≤ ker ((A.proj i).comp p) := by
    refine iSup₂_le fun j hj x hx ↦ ?_
    exact A.other i j hj _ hx
  apply hp
  rw [map_zero,← A.here i _ hy]
  exact hz hy'

theorem exhaustive (ht : ∀ y, p y ∈ iSup V)
    (hs : ∀ i y, A.proj i (p y) ∈ LinearMap.range p) (hp : Function.Injective p) :
    (⨆ i, (V i).comap p) = ⊤ := by
  apply top_unique
  intro y _
  rw [← Submodule.comap_map_eq_of_injective hp (⨆ i, (V i).comap p),Submodule.mem_comap]
  refine A.generated (ht y) _ ?_
  intro i
  obtain ⟨x,he⟩ := hs i y
  exact ⟨x, (le_iSup (fun i ↦ (V i).comap p) i)
    (show p x ∈ V i by rw [he];exact A.range _ _),he⟩

end Family

end Pieces
end BUFM.Control.Adeles

end
end


-- Positive.SpectrumProjection
section


/-! # Integral projections and the scalars of simultaneous translations -/
noncomputable section
namespace BUFM.Control.Adeles
open Module Jacquet
universe u v w
set_option maxHeartbeats 1200000


variable {O F M Y E I J Δ : Type u} [CommRing O] [Field F] [Algebra O F]
    [Fintype E] [DecidableEq E] {T : E → Type u}
    {P : Level M Y} {R : Representatives M I} {U : J → Translates M}
    [CommGroup Δ] [MulAction Δ Y] {z : E → Δ →* F} {α : I → E → ℕ → F}
    {d : Module.End F (Y → F)} {i : E} {x : Y → F}

namespace FiniteSpectrum
variable {D : FiniteSpectrum Y E T F} {a : E → F} {t : Translates M}

theorem scalar (h : ∀ i v, d (D.inc i v) = a i • D.inc i v)
    (i : E) (x : Y → F) : D.proj i (d x) = a i • D.proj i x := by
  have hs : D.Stable d := fun j v ↦ ⟨a j • v,(h j v).trans (map_smul (D.inc j) (a j) v).symm⟩
  rw [← hs.on_proj]
  change D.proj i (d (D.inc i _)) = _
  rw [h,map_smul,D.left]

def up (O F : Type u) [CommRing O] [Field F] [Algebra O F] (Y : Type u) :
    (Y → O) →ₗ[O] (Y → F) :=
  (Algebra.linearMap O F).compLeft Y

variable (D) (O)

def component (i : E) : (Y → O) →ₗ[O] (T i → F) :=
  ((D.proj i).restrictScalars O).comp (up O F Y)

variable {O}

omit [Fintype E] [DecidableEq E] in
theorem injective_components (hf : Function.Injective (algebraMap O F))
    (x : Y → O) (h : ∀ i, D.component O i x = 0) : x = 0 := by
  have he : up O F Y x = 0 := D.detects h
  funext y
  apply hf
  rw [Pi.zero_apply,map_zero]
  exact congrFun he y

omit [Fintype E] [DecidableEq E] in
theorem up_op (t : Translates M) (P : Level M Y) (x : Y → O) :
    up O F Y (t.op P x) = t.op P (up O F Y x) := by
  funext y
  change algebraMap O F (t.op P x y) = _
  rw [Translates.op,Translates.op,LinearMap.sum_apply,LinearMap.sum_apply,Finset.sum_apply,
    Finset.sum_apply,map_sum]
  rfl

variable {D}

theorem commute (hs : D.Stable (t.op P)) (i : E) (x : Y → O) :
    D.restrict (t.op P) i (D.component O i x) = D.component O i (t.op P x) := by
  change D.restrict _ i (D.proj i (up O F Y x)) = D.proj i (up O F Y _)
  rw [hs.on_proj,up_op]

theorem good (h : ∀ i v, Eigen P t (D.inc i v) (a i)) (i : E) (x : Y → O) :
    D.component O i (t.op P x) = a i • D.component O i x := by
  change D.proj i (up O F Y _) = a i • D.proj i _
  rw [up_op]
  apply scalar
  intro k v
  funext y
  have he := h k v (P.sectionAt y)
  rw [P.at_point] at he
  rw [Translates.op,LinearMap.sum_apply,Finset.sum_apply]
  exact he

theorem weight (h : ∀ i d v, shift d (D.inc i v) = z i d • D.inc i v)
    (i : E) (d : Δ) (x : Y → O) :
    D.component O i (shift d x) = z i d • D.component O i x :=
  scalar (a := fun i ↦ z i d) (fun j ↦ h j d) i (up O F Y x)

end FiniteSpectrum

end BUFM.Control.Adeles

end
end


-- Positive.SpectrumFromSpace
section


/-! # Simultaneous positive eigenvalues recovered from the action on a summand -/
noncomputable section
namespace BUFM.Control.Adeles
open Module Jacquet
universe u v w
set_option maxHeartbeats 1200000


variable {O F M Y E I J Δ : Type u} [CommRing O] [Field F] [Algebra O F]
    [Fintype E] [DecidableEq E] {T : E → Type u}
    {P : Level M Y} {R : Representatives M I} {U : J → Translates M}
    [CommGroup Δ] [MulAction Δ Y] {z : E → Δ →* F} {α : I → E → ℕ → F}
    {d : Module.End F (Y → F)} {i : E} {x : Y → F}

namespace FiniteSpectrum
variable {D : FiniteSpectrum Y E T F} {a : E → F} {t : Translates M}

variable (D) (P) (U)
def endAt (i : E) (j : J) : Module.End F (T i → F) :=
  D.restrict ((U j).op P) i

def Preserves (P : Level M Y) (U : J → Translates M) : Prop :=
  ∀ j, D.Stable ((U j).op P)

variable {D P U}

omit [Fintype E] in
theorem Preserves.eigen (h : D.Preserves P U) (hm : ∀ j, Matched (U j) P P)
    {v : T i → F} {u : J → F} (hu : ∀ j, D.endAt P U i j v = u j • v) :
    ∀ j, Eigen P (U j) (D.inc i v) (u j) := by
  intro j m
  have he := (h j).on_inc i v
  change (U j).op P (D.inc i v) = D.inc i (D.endAt P U i j v) at he
  rw [hu,map_smul] at he
  rw [← (hm j).formula,he,Pi.smul_apply,smul_eq_mul]

theorem Preserves.intertwine (h : D.Preserves P U) (i : E) (j : J) (x : Y → O) :
    D.endAt P U i j (D.component O i x) = D.component O i ((U j).op P x) :=
  commute (h j) i x

def Good (D : FiniteSpectrum Y E T F) (P : Level M Y)
    (R : Representatives M I) (α : I → E → ℕ → F) : Prop :=
  ∀ k i j v, Eigen P (R.good k j) (D.inc i v) (α k i j)

theorem Good.project (h : D.Good P R α) (k : I) (i : E) (j : ℕ) (x : Y → O) :
    D.component O i ((R.good k j).op P x) = α k i j • D.component O i x :=
  good (a := fun i ↦ α k i j) (fun i ↦ h k i j) i x

end FiniteSpectrum

end BUFM.Control.Adeles

end
end


-- Positive.ReadSpectrum
section


/-! # Specializing a condition on spaces at an eigenvector -/
noncomputable section
namespace BUFM.Control.Adeles
open Module Jacquet
universe u v w
set_option maxHeartbeats 1200000


variable {O F M Y E I J Δ : Type u} [CommRing O] [Field F] [Algebra O F]
    [Fintype E] [DecidableEq E] {T : E → Type u}
    {P : Level M Y} {R : Representatives M I} {U : J → Translates M}
    [CommGroup Δ] [MulAction Δ Y] {z : E → Δ →* F} {α : I → E → ℕ → F}
    {d : Module.End F (Y → F)} {i : E} {x : Y → F}

abbrev OnSpaces (Δ M J F H : Type u) [CommGroup Δ] [Field F] :=
  ∀ {Y : Type u} [MulAction Δ Y], Level M Y → (J → Translates M) →
    Set (Y → F) → H → Prop

variable {H : Type u} {c : OnSpaces Δ M J F H}
    {h : (Δ →* F) → H → (J → F) → Prop} {D : FiniteSpectrum Y E T F}
    {v : T i → F} {r : H} {u : J → F} {ψ : Δ →* F}

def Reads (c : OnSpaces Δ M J F H) (h : (Δ →* F) → H → (J → F) → Prop) :=
  ∀ {Y : Type u} [MulAction Δ Y] {P : Level M Y} {U : J → Translates M}
    {s : Set (Y → F)} {r : H} {x : Y → F} {ψ : Δ →* F} {u : J → F},
    c P U s r → x ∈ s → x ≠ 0 → (∀ d, shift d x = ψ d • x) →
    (∀ j, Eigen P (U j) x (u j)) → h ψ r u

omit [Fintype E] in
theorem Reads.summand (hc : Reads c h)
    (hp : D.Preserves P U) (hm : ∀ j, Matched (U j) P P)
    (hs : c P U (Set.range (D.inc i)) r)
    (hw : ∀ d v, shift d (D.inc i v) = ψ d • D.inc i v)
    (hn : v ≠ 0) (he : ∀ j, D.endAt P U i j v = u j • v) : h ψ r u := by
  refine hc hs (Set.mem_range_self v) ?_ (fun d ↦ hw d v) (hp.eigen hm he)
  exact fun hz ↦ hn (D.injective i (hz.trans (map_zero _).symm))

end BUFM.Control.Adeles

end
end


-- Positive.SummandFactor
section


/-! # Restriction to one local irreducible factor without selecting the vector -/
noncomputable section
namespace BUFM.Control.Adeles
open Module Jacquet
universe u v w
set_option maxHeartbeats 1200000

variable {G M Y F V W Δ J : Type u} [Group G] [Field F]
    [AddCommGroup W] [Module F W] [AddCommGroup V] [Module F V]
    {P : Level M Y} [CommGroup Δ] [MulAction Δ Y]
    {R : G →* Module.End F W} {r : G →* Module.End F V}
    {τ : G → M → M} {y : Y → F} {v : W} {T : Translates M} {a : F}

/-- A subrepresentation admitting a separating family of maps to the
same irreducible local representation. This allows multiplicities. -/
structure SummandFactor (τ : G → M → M) (r : G →* Module.End F V) where
  H : Type u
  [add : AddCommGroup H]
  [mod : Module F H]
  action : G →* Module.End F H
  model : ActionModel τ action
  I : Type u
  b : I → H →ₗ[F] V
  equiv : ∀ i g v, b i (action g v) = r g (b i v)
  separates : ∀ v, (∀ i, b i v = 0) → v = 0

attribute [instance] SummandFactor.add SummandFactor.mod

/-- The single representative list on a positive column. -/
def ColumnList (P : Level M Y) (τ : G → M → M) (N : Subgroup G) (s : G)
    (T : Translates M) :=
  ∃ R : OrdinaryReps N s T.I, ∀ i m, P.π (τ (R.line i) m) = P.π (T.move i m)

namespace SummandFactor
variable {A : SummandFactor τ r} {w : A.H} {i : A.I} {N : Subgroup G} {s : G}

theorem some_nonzero (h : A.model.Over P w y) (hy : y ≠ 0) : ∃ i, A.b i w ≠ 0 :=
  not_forall.mp (mt (A.separates w) (h.nonzero hy))

theorem fixed (i : A.I) (h : A.model.Over P w y) {g : G}
    (hg : ∀ m, P.π (τ g m) = P.π m) : r g (A.b i w) = A.b i w := by
  rw [← A.equiv,h.fixed g hg]

theorem diamond (i : A.I) (h : A.model.Over P w y) {z : Δ →* F} {g : G} (d : Δ)
    (hd : ∀ m, P.π (τ g m) = d • P.π m)
    (hs : ∀ e, shift e y = z e • y) : r g (A.b i w) = z d • A.b i w := by
  rw [← A.equiv,h.diamond g d hd hs,map_smul]

theorem positive (i : A.I) (h : A.model.Over P w y) (ht : ColumnList P τ N s T)
    (he : Eigen P T y a) :
    ∃ (I : Type u) (_ : Fintype I) (R : OrdinaryReps N s I),
      positiveSum r R (A.b i w) = a • A.b i w := by
  obtain ⟨D,hd⟩ := ht
  refine ⟨T.I,inferInstance,D,?_⟩
  have e := congrArg (A.b i) (h.sum D.line hd he)
  rw [LinearMap.sum_apply,map_sum,map_smul] at e
  rw [positiveSum,LinearMap.sum_apply,← e]
  exact Finset.sum_congr rfl fun j _ ↦ (A.equiv i _ _).symm

end SummandFactor

end BUFM.Control.Adeles

end
end


-- Positive.DiamondFourier
section




/-! # Character averages on an arbitrary module over a field of characteristic zero -/
noncomputable section
namespace BUFM.Control.Adeles
open Module Finset LinearMap
universe u v w
set_option maxHeartbeats 1200000

namespace Pieces

namespace Diamond
variable {Δ K V : Type u} [CommGroup Δ] [Fintype Δ] [Field K]
    [AddCommGroup V] [Module K V] {ρ : Δ →* Module.End K V}
    {a b : Δ →* Kˣ} {x : V}

def value (a : Δ →* Kˣ) : Δ →* K := (Units.coeHom K).comp a

def weight (ρ : Δ →* Module.End K V) (a : Δ →* Kˣ) : Submodule K V where
  carrier := {x | ∀ g, ρ g x = value a g • x}
  zero_mem' g := by rw [map_zero,smul_zero]
  add_mem' {x y} hx hy g := by rw [map_add,hx g,hy g,smul_add]
  smul_mem' c x hx g := by rw [map_smul,hx g,smul_comm]

def average (ρ : Δ →* Module.End K V) (a : Δ →* Kˣ) : Module.End K V :=
  ∑ g : Δ, value a (g⁻¹) • ρ g

theorem apply_average (ρ : Δ →* Module.End K V) (a : Δ →* Kˣ) (x : V) :
    average ρ a x = ∑ g, value a g⁻¹ • ρ g x := by
  simp only [average,LinearMap.sum_apply,LinearMap.smul_apply]

theorem image (ρ : Δ →* Module.End K V) (a : Δ →* Kˣ) (x : V) :
    average ρ a x ∈ weight ρ a := by
  intro g
  rw [apply_average,map_sum,Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun d ↦ ?_)
  simp only [Equiv.coe_mulLeft,map_smul,smul_smul,← map_mul,mul_inv_rev]
  rw [mul_left_comm,mul_inv_cancel,mul_one,map_mul ρ,Module.End.mul_apply]

theorem diagonal (hx : x ∈ weight ρ a) :
    average ρ a x = (Fintype.card Δ : K) • x := by
  rw [apply_average]
  simp_rw [hx _,smul_smul,← map_mul,inv_mul_cancel,map_one,one_smul]
  rw [sum_const,card_univ,Nat.cast_smul_eq_nsmul]

theorem off (h : b ≠ a) (hx : x ∈ weight ρ b) : average ρ a x = 0 := by
  have hn : value (a⁻¹*b) ≠ 1 := by
    intro he
    apply h
    have h' : a⁻¹*b = 1 := MonoidHom.ext fun g ↦ Units.ext (DFunLike.congr_fun he g)
    exact (inv_mul_eq_one.mp h').symm
  rw [apply_average]
  simp_rw [hx _,smul_smul]
  have eq (g : Δ) : value a g⁻¹ * value b g = value (a⁻¹*b) g := by
    change (↑(a g⁻¹) : K) * ↑(b g) = ↑((a⁻¹*b) g)
    rw [map_inv,MonoidHom.mul_apply,MonoidHom.inv_apply,Units.val_mul]
  simp_rw [eq]
  rw [← Finset.sum_smul,sum_hom_units_eq_zero _ hn,zero_smul]

end Diamond

end Pieces
end BUFM.Control.Adeles

end
end
