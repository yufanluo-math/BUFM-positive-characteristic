import CoreBatch00551
import CoreBatch00544
import CoreBatch00425
import BUFM.SingleKernel
import CoreBatch00331
import CoreBatch00513
import CoreBatch00338
import Mathlib.Algebra.Module.ZMod


-- Extended755.E055
section




/-! # The product of the block characters on a normalized induction -/
noncomputable section
namespace BUFM.Jacquet.Parabolic
open Matrix Module Control
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 420000
variable {I ι : Type u} [LinearOrder I] [Fintype I] [LinearOrder ι] [Fintype ι]
    {P : Panel.Place.{u}}

variable {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]

namespace Blocks
open scoped Multiplicative
open scoped TensorProduct
variable {F : Type u} [Field F] (d : Blocks ι D) [∀ i, Nonempty (D i)] (μ : Multiplicative ℤ →* Fˣ)
    {C T : ∀ i, CompactModule F (P.hyp (D i))}

theorem tensor_by_character (χ : P.Fˣ →* Fˣ)
    (r : ∀ i, GL (D i) P.F →* Module.End F (C i).space)
    (s : ∀ i, GL (D i) P.F →* Module.End F (T i).space)
    (e : ∀ i, (C i).space ≃ₗ[F] (T i).space)
    (h : ∀ i g x, s i g (e i x) = (χ (GeneralLinearGroup.det g)).val • e i (r i g x))
    (δ : d.group P →* Multiplicative ℤ)
    (g : d.group P) (x : ⨂[F] i, (C i).space) :
    d.tensor T s δ μ g (PiTensorProduct.congr e x) =
      (χ (GeneralLinearGroup.det g.val)).val •
        PiTensorProduct.congr e (d.tensor C r δ μ g x) := by
  let R := fun i ↦ r i (d.project P i g)
  let S := fun i ↦ s i (d.project P i g)
  let a := fun i ↦ (χ (GeneralLinearGroup.det (d.project P i g))).val
  have he : (χ (GeneralLinearGroup.det g.val)).val = ∏ i, a i := by
    rw [d.det_formula,map_prod]
    exact map_prod (Units.coeHom _) _ _
  change (μ (δ g)).val • PiTensorProduct.map S (PiTensorProduct.congr e x) =
    (χ (GeneralLinearGroup.det g.val)).val •
      PiTensorProduct.congr e ((μ (δ g)).val • PiTensorProduct.map R x)
  rw [he,map_smul,smul_comm (∏ i, a i)]
  congr 1
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c v =>
    rw [map_smul,map_smul,map_smul,map_smul,smul_comm (∏ i, a i) c]
    congr 1
    rw [PiTensorProduct.congr_tprod,PiTensorProduct.map_tprod,
      PiTensorProduct.map_tprod,PiTensorProduct.congr_tprod]
    simp only [S,h]
    exact MultilinearMap.map_smul_univ _ _ _
  | add _ _ hx hy =>
    rw [map_add,map_add,map_add,map_add,hx,hy,smul_add]
end Blocks
end BUFM.Jacquet.Parabolic
end

noncomputable section
namespace BUFM.Jacquet.Parabolic
open Matrix Module Control
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 420000
variable {I ι : Type u} [LinearOrder I] [Fintype I] [LinearOrder ι] [Fintype ι]
    {P : Panel.Place.{u}}

variable {D : I → Type u} [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]

namespace Blocks
open scoped Multiplicative
open scoped TensorProduct
variable {F : Type u} [Field F] (d : Blocks ι D) [∀ i, Nonempty (D i)] (μ : Multiplicative ℤ →* Fˣ)
    {C T : ∀ i, CompactModule F (P.hyp (D i))}

variable [TopologicalSpace P.F] [IsTopologicalRing P.F]

theorem induction_by_character (χ : P.Fˣ →* Fˣ)
    (hχ : IsOpen ((χ.comp (GeneralLinearGroup.det (n:=ι))).ker : Set (GL ι P.F)))
    (r : ∀ i, GL (D i) P.F →* Module.End F (C i).space)
    (s : ∀ i, GL (D i) P.F →* Module.End F (T i).space)
    (e : ∀ i, (C i).space ≃ₗ[F] (T i).space)
    (h : ∀ i g x, s i g (e i x) = (χ (GeneralLinearGroup.det g)).val • e i (r i g x))
    (δ : d.group P →* Multiplicative ℤ) :
    ∃ f : smoothVectors (d.tensor C r δ μ) ≃ₗ[F] smoothVectors (d.tensor T s δ μ),
      ∀ g x, translate (d.tensor T s δ μ) g (f x) =
        (χ (GeneralLinearGroup.det g)).val • f (translate (d.tensor C r δ μ) g x) := by
  exact twistIsomorphism (ρ:=d.tensor C r δ μ) (τ:=d.tensor T s δ μ)
    (χ.comp GeneralLinearGroup.det) hχ (PiTensorProduct.congr e)
    (d.tensor_by_character (C:=C) (T:=T) μ χ r s e h δ)
end Blocks
end BUFM.Jacquet.Parabolic
end
end


-- Extended755.E161
section


/-! # A projective algebra with a separability element is formally étale. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.Diagonal
open TensorProduct
universe u v w
variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
variable {B : Type v} [CommRing B] [Algebra R B]
variable {C : Type w} [CommRing C] [Algebra R C]
set_option maxHeartbeats 2000000


theorem has_lift [Module.Projective R A] (d : Separator R A) (q : B →ₐ[R] C)
    (hs : Function.Surjective q) (hz : ∀ a b, q a = 0 → q b = 0 → a * b = 0) :
    Function.Surjective (q.comp : (A →ₐ[R] B) → A →ₐ[R] C) := by
  intro f
  obtain ⟨t,et⟩ := Module.projective_lifting_property q.toLinearMap f.toLinearMap hs
  have ht : ∀ x, q (t x) = f x := fun x ↦ DFunLike.congr_fun et x
  refine ⟨AlgHom.ofLinearMap (adjust d t) (adjust_one d hz ht) (adjust_mul d hz ht), ?_⟩
  exact AlgHom.ext (reduce_adjust d ht)

theorem compare_lifts (d : Separator R A) (u v : A →ₐ[R] B) (x : A) :
    u x * pair u.toLinearMap v.toLinearMap d.elem =
      v x * pair u.toLinearMap v.toLinearMap d.elem := by
  let k := Algebra.TensorProduct.lift u v (fun _ _ => mul_comm _ _)
  have e (z : A ⊗[R] A) : k z = pair u.toLinearMap v.toLinearMap z := by
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | add a b ha hb => rw [map_add, ha, hb, map_add]
    | tmul a b => rw [pair_tmul]; rfl
  have h := congrArg k (d.slide x)
  rw [map_mul k, map_mul k, e d.elem] at h
  change (u x * v 1) * _ = (u 1 * v x) * _ at h
  rw [map_one, map_one, mul_one, one_mul] at h
  exact h

theorem unique_lift (d : Separator R A) (q : B →ₐ[R] C)
    (hz : ∀ a b, q a = 0 → q b = 0 → a * b = 0) :
    Function.Injective (q.comp : (A →ₐ[R] B) → A →ₐ[R] C) := by
  intro u v h
  have hu (x) : q (u.toLinearMap x) = q.comp u x := rfl
  have hv (x) : q (v.toLinearMap x) = q.comp u x := DFunLike.congr_fun h.symm x
  apply AlgHom.ext
  intro x
  have w : q (1 - pair u.toLinearMap v.toLinearMap d.elem) = 0 := by
    rw [map_sub, map_one, reduce_pair hu hv, d.counit, map_one, sub_self]
  have e : q (u x - v x) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact DFunLike.congr_fun h x
  have p := hz _ _ e w
  linear_combination p + compare_lifts d u v x

end BUFM.PositiveBG.LinePaths.Diagonal

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.Diagonal
open TensorProduct
universe u v w
variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
variable {B : Type v} [CommRing B] [Algebra R B]
variable {C : Type w} [CommRing C] [Algebra R C]
set_option maxHeartbeats 2000000


theorem formal_etale [Module.Projective R A] (d : Separator R A) :
    Algebra.FormallyEtale R A := by
  constructor
  intro D _ _ I hI
  let q := Ideal.Quotient.mkₐ R I
  have hz (a b : D) (ha : q a = 0) (hb : q b = 0) : a * b = 0 := by
    have pa : a ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp ha
    have pb : b ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hb
    have h := Ideal.mul_mem_mul pa pb
    rw [← pow_two, hI] at h
    exact h
  exact ⟨unique_lift d q hz, has_lift d q (Ideal.Quotient.mkₐ_surjective R I) hz⟩

theorem etale [Module.Projective R A] [Algebra.FinitePresentation R A]
    (d : Separator R A) : Algebra.Etale R A :=
  ⟨formal_etale d, inferInstance⟩

end BUFM.PositiveBG.LinePaths.Diagonal

end
end


-- Extended755.E162
section


/-! # The fixed algebra is finite and projective by normalized averaging. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.Diagonal
open TensorProduct
universe u v w
variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
variable {G : Type u} [Group G]
set_option maxHeartbeats 2000000


/-- The algebra maps attached to a finite group acting on an affine cover. -/
structure RightMaps (R A G : Type u) [CommRing R] [CommRing A] [Algebra R A]
    [Group G] where
  act : G → (A →ₐ[R] A)
  unit : act 1 = AlgHom.id R A
  comp : ∀ x y, act (x*y) = (act y).comp (act x)

namespace RightMaps
variable (d : RightMaps R A G)

def fixed : Subalgebra R A where
  carrier := {a | ∀ g, d.act g a = a}
  algebraMap_mem' a g := (d.act g).commutes a
  mul_mem' ha hb g := by rw [map_mul, ha, hb]
  add_mem' ha hb g := by rw [map_add, ha, hb]

theorem acts (a : d.fixed) (g : G) : d.act g a = a := a.property g

variable [Fintype G]

theorem sum_fixed (a : A) (g : G) :
    d.act g (∑ h, d.act h a) = ∑ h, d.act h a := by
  rw [map_sum]
  exact Fintype.sum_equiv (Equiv.mulRight g) _ _ (fun h => by
    rw [Equiv.coe_mulRight, d.comp, AlgHom.comp_apply])

def average (r : R) : A →ₗ[R] d.fixed :=
  LinearMap.codRestrict d.fixed.toSubmodule
    (r • (∑ h, (d.act h).toLinearMap)) (by
      intro a g
      change d.act g ((r • (∑ h, (d.act h).toLinearMap)) a) = _
      simp only [LinearMap.smul_apply, LinearMap.sum_apply, AlgHom.toLinearMap_apply,
        map_smul, d.sum_fixed])

theorem average_val (r : R) (a : A) :
    d.fixed.val (d.average r a) = r • ∑ g, d.act g a := by
  change (r • (∑ g, (d.act g).toLinearMap)) a = _
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, AlgHom.toLinearMap_apply]

end RightMaps

end BUFM.PositiveBG.LinePaths.Diagonal

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.Diagonal
open TensorProduct
universe u v w
variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
variable {G : Type u} [Group G]
set_option maxHeartbeats 2000000


namespace RightMaps
variable (d : RightMaps R A G) [Fintype G] {r : R}

omit [Group G] in
theorem scalar_sum {M : Type u} [AddCommMonoid M] [Module R M]
    (hr : r * (Fintype.card G : R) = 1) (a : M) :
    r • ∑ _ : G, a = a := by
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul R, smul_smul, hr, one_smul]

theorem retract (hr : r * (Fintype.card G : R) = 1) (a : d.fixed) :
    d.average r (d.fixed.val a) = a := by
  apply Subtype.ext
  change d.fixed.val (d.average r (d.fixed.val a)) = a.val
  rw [d.average_val]
  change r • ∑ g, d.act g a.val = a.val
  simp only [d.acts]
  exact scalar_sum hr _

theorem projective [Module.Projective R A] (hr : r * (Fintype.card G : R) = 1) :
    Module.Projective R d.fixed :=
  Module.Projective.of_split d.fixed.val.toLinearMap (d.average r)
    (LinearMap.ext (d.retract hr))

theorem finite [Module.Finite R A] (hr : r * (Fintype.card G : R) = 1) :
    Module.Finite R d.fixed :=
  Module.Finite.of_surjective (d.average r) (fun a ↦ ⟨_,d.retract hr a⟩)

theorem presentation [IsNoetherianRing R] [Module.Finite R A]
    (hr : r * (Fintype.card G : R) = 1) :
    Algebra.FinitePresentation R d.fixed := by
  letI : Module.Finite R d.fixed := d.finite hr
  exact Algebra.FinitePresentation.of_finiteType.mp inferInstance

end RightMaps
end BUFM.PositiveBG.LinePaths.Diagonal

end
end


-- Extended755.E163
section


/-! # Averaging in each of two coordinates. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.Diagonal
open TensorProduct
universe u v w
variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
variable {G : Type u} [Group G]
set_option maxHeartbeats 2000000


namespace RightMaps
variable (d : RightMaps R A G) [Fintype G] {r : R}

def projectTensor (r : R) : A ⊗[R] A →ₗ[R] d.fixed ⊗[R] d.fixed :=
  TensorProduct.map (d.average r) (d.average r)

def includeTensor : d.fixed ⊗[R] d.fixed →ₐ[R] A ⊗[R] A :=
  Algebra.TensorProduct.map d.fixed.val d.fixed.val

theorem tensor_retract (hr : r * (Fintype.card G : R) = 1)
    (z : d.fixed ⊗[R] d.fixed) :
    d.projectTensor r (d.includeTensor z) = z := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | tmul a b => simp only [includeTensor, projectTensor, Algebra.TensorProduct.map_tmul,
      TensorProduct.map_tmul, d.retract hr]

theorem tensor_injective (hr : r * (Fintype.card G : R) = 1) :
    Function.Injective d.includeTensor :=
  Function.LeftInverse.injective (d.tensor_retract hr)

variable {E : Type u} [Field E] [Algebra R E]

def readPair (x y : A →ₐ[R] E) : A ⊗[R] A →ₐ[R] E :=
  Algebra.TensorProduct.lift x y (fun _ _ ↦ mul_comm _ _)

theorem readPair_tmul (x y : A →ₐ[R] E) (a b : A) :
    readPair x y (a ⊗ₜ[R] b) = x a * y b := rfl

omit [Fintype G] in
theorem readPair_image (x y : A →ₐ[R] E) (z : d.fixed ⊗[R] d.fixed) :
    readPair x y (d.includeTensor z) =
      readPair (x.comp d.fixed.val) (y.comp d.fixed.val) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
  | tmul a b => rfl

end RightMaps
end BUFM.PositiveBG.LinePaths.Diagonal

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.Diagonal
open TensorProduct
universe u v w
variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
variable {G : Type u} [Group G]
set_option maxHeartbeats 2000000


namespace RightMaps
variable (d : RightMaps R A G) [Fintype G] {r : R}

variable {E : Type u} [Field E] [Algebra R E]

theorem read_projection (r : R) (x y : A →ₐ[R] E) (z : A ⊗[R] A) :
    readPair x y (d.includeTensor (d.projectTensor r z)) =
      r • ∑ h, r • ∑ g, readPair (x.comp (d.act g)) (y.comp (d.act h)) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, Finset.sum_const_zero, smul_zero]
  | add a b ha hb => simp only [map_add, ha, hb, Finset.sum_add_distrib, smul_add]
  | tmul a b =>
    simp only [includeTensor, projectTensor, TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
      readPair_tmul, d.average_val, map_smul, map_sum, AlgHom.comp_apply,
      smul_mul_assoc, Finset.sum_mul, mul_smul_comm, Finset.mul_sum]

theorem unchanged (hr : r * (Fintype.card G : R) = 1)
    (x y : A →ₐ[R] E) (z : A ⊗[R] A)
    (h : ∀ g k, readPair (x.comp (d.act g)) (y.comp (d.act k)) z = readPair x y z) :
    readPair x y (d.includeTensor (d.projectTensor r z)) = readPair x y z := by
  rw [d.read_projection]
  simp only [h, scalar_sum hr]

end RightMaps
end BUFM.PositiveBG.LinePaths.Diagonal

end
end


-- Extended755.E164
section


/-! # An orbit indicator guarantees that restriction separates orbits. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.Diagonal
open TensorProduct
universe u v w
variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
variable {G : Type u} [Group G]
set_option maxHeartbeats 2000000


namespace RightMaps
variable (d : RightMaps R A G) 

variable {E : Type u} [Field E] [Algebra R E]

/-- Two geometric points of the original cover are in one orbit. -/
def together (x y : A →ₐ[R] E) : Prop :=
  ∃ g, x.comp (d.act g) = y

theorem reflexive (x : A →ₐ[R] E) : d.together x x := by
  exact ⟨1, by rw [d.unit, AlgHom.comp_id]⟩

theorem grow {x y : A →ₐ[R] E} (h : d.together x y) (g k : G) :
    d.together (x.comp (d.act g)) (y.comp (d.act k)) := by
  obtain ⟨a,rfl⟩ := h
  refine ⟨(k*a)*g⁻¹, ?_⟩
  rw [AlgHom.comp_assoc, ← d.comp, inv_mul_cancel_right, d.comp, AlgHom.comp_assoc]

theorem cancel (x y : A →ₐ[R] E) (g k : G) :
    d.together (x.comp (d.act g)) (y.comp (d.act k)) ↔ d.together x y := by
  refine ⟨fun h ↦ ?_,fun h ↦ d.grow h g k⟩
  have e := d.grow h g⁻¹ k⁻¹
  simpa only [AlgHom.comp_assoc, ← d.comp, inv_mul_cancel, d.unit, AlgHom.comp_id] using e

theorem same_restriction {x y : A →ₐ[R] E} (h : d.together x y) :
    x.comp d.fixed.val = y.comp d.fixed.val := by
  obtain ⟨g,rfl⟩ := h
  exact AlgHom.ext (fun a ↦ (congrArg x (d.acts a g)).symm)

end RightMaps
end BUFM.PositiveBG.LinePaths.Diagonal

end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.Diagonal
open TensorProduct
universe u v w
variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
variable {G : Type u} [Group G]
set_option maxHeartbeats 2000000


namespace RightMaps
variable (d : RightMaps R A G) [Fintype G] {r : R}

variable {E : Type u} [Field E] [Algebra R E]

/-- A tensor whose evaluations recognize the orbit equivalence relation. -/
def records (E : Type u) [Field E] [Algebra R E] (z : A ⊗[R] A) : Prop :=
  ∀ x y : A →ₐ[R] E, (d.together x y → readPair x y z = 1) ∧
    (¬ d.together x y → readPair x y z = 0)

theorem projected {z : A ⊗[R] A} (hz : d.records E z) (hr : r * (Fintype.card G : R) = 1)
    (x y : A →ₐ[R] E) :
    readPair (x.comp d.fixed.val) (y.comp d.fixed.val) (d.projectTensor r z) =
      readPair x y z := by
  rw [← d.readPair_image]
  apply d.unchanged hr
  intro g k
  by_cases h : d.together x y
  · rw [(hz _ _).1 (d.grow h g k), (hz _ _).1 h]
  · rw [(hz _ _).2 (mt (d.cancel x y g k).mp h), (hz _ _).2 h]

theorem restriction_iff {z : A ⊗[R] A} (hz : d.records E z)
    (hr : r * (Fintype.card G : R) = 1) (x y : A →ₐ[R] E) :
    x.comp d.fixed.val = y.comp d.fixed.val ↔ d.together x y := by
  refine ⟨fun h ↦ ?_, d.same_restriction⟩
  by_contra hn
  have e := d.projected hz hr x y
  rw [h, d.projected hz hr, (hz y y).1 (d.reflexive y), (hz x y).2 hn] at e
  exact one_ne_zero e

theorem diagonal_value (x : A →ₐ[R] E) (z : A ⊗[R] A) :
    x (LinearMap.mul' R A z) = readPair x x z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a b => rw [LinearMap.mul'_apply, map_mul, readPair_tmul]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]

end RightMaps
end BUFM.PositiveBG.LinePaths.Diagonal

end
end


-- Extended755.E165
section


/-! # A separability element for the algebra of invariants from an orbit indicator. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.Diagonal
open TensorProduct
universe u v w
variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
variable {G : Type u} [Group G]
set_option maxHeartbeats 2000000


namespace RightMaps
variable (d : RightMaps R A G) [Fintype G] {r : R}

variable {E : Type u} [Field E] [Algebra R E]

/-- The two separation tests are on the original algebra. -/
structure Tests (R A E : Type u) [CommRing R] [CommRing A] [Field E]
    [Algebra R A] [Algebra R E] : Prop where
  points : ∀ {a b : A}, (∀ x : A →ₐ[R] E, x a = x b) → a = b
  pairs : ∀ {a b : A ⊗[R] A}, (∀ x y : A →ₐ[R] E,
    readPair x y a = readPair x y b) → a = b

theorem projected_counit {z : A ⊗[R] A} (ht : Tests R A E) (hz : d.records E z)
    (hr : r * (Fintype.card G : R) = 1) :
    LinearMap.mul' R d.fixed (d.projectTensor r z) = 1 := by
  apply Subtype.ext
  apply ht.points
  intro x
  change x.comp d.fixed.val (LinearMap.mul' R d.fixed (d.projectTensor r z)) =
    x.comp d.fixed.val 1
  rw [diagonal_value, d.projected hz hr, (hz x x).1 (d.reflexive x), map_one]

theorem projected_slide {z : A ⊗[R] A} (ht : Tests R A E) (hz : d.records E z)
    (hr : r * (Fintype.card G : R) = 1) (a : d.fixed) :
    (a ⊗ₜ[R] 1) * d.projectTensor r z = (1 ⊗ₜ[R] a) * d.projectTensor r z := by
  apply d.tensor_injective hr
  apply ht.pairs
  intro x y
  rw [d.readPair_image, d.readPair_image, map_mul, map_mul (readPair _ _),
    readPair_tmul, readPair_tmul, map_one, map_one, mul_one, one_mul,
    d.projected hz hr]
  by_cases h : d.together x y
  · rw [d.same_restriction h]
  · rw [(hz _ _).2 h, mul_zero, mul_zero]

def separator {z : A ⊗[R] A} (ht : Tests R A E) (hz : d.records E z)
    (hr : r * (Fintype.card G : R) = 1) : Separator R d.fixed :=
  ⟨d.projectTensor r z, d.projected_counit ht hz hr, d.projected_slide ht hz hr⟩

theorem fixed_etale [IsNoetherianRing R] [Module.Finite R A] [Module.Projective R A]
    {z : A ⊗[R] A} (ht : Tests R A E) (hz : d.records E z)
    (hr : r * (Fintype.card G : R) = 1) : Algebra.Etale R d.fixed := by
  letI := d.projective hr
  letI := d.presentation hr
  exact etale (d.separator ht hz hr)

end RightMaps
end BUFM.PositiveBG.LinePaths.Diagonal

end
end


-- Extended755.E066
section


/-! # The kernel bound characterizes a nilpotent operator with one Jordan block -/
noncomputable section
namespace BUFM.SingleBlock
open Module LinearMap
universe u v
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {f : Module.End k V}
set_option maxHeartbeats 850000

theorem kernel_power_bound (hf : finrank k (ker f) ≤ 1) (i : ℕ) :
    finrank k (ker (f^i)) ≤ i := by
  induction i with
  | zero =>
    rw [pow_zero,show (1 : Module.End k V) = LinearMap.id from rfl,ker_id,finrank_bot]
  | succ i ih =>
    let X := ker (f^(i+1))
    let q := f.comp X.subtype
    have hr : range q ≤ ker (f^i) := by
      rintro _ ⟨v,rfl⟩
      have h := mem_ker.mp v.prop
      rw [pow_succ,Module.End.mul_apply] at h
      exact mem_ker.mpr h
    have hk : (ker q).map X.subtype ≤ ker f := by
      rintro _ ⟨x,hx,rfl⟩
      exact mem_ker.mpr (mem_ker.mp hx)
    have hn := Submodule.finrank_mono hk
    rw [Submodule.finrank_map_subtype_eq] at hn
    change finrank k X ≤ _
    rw [← q.finrank_range_add_finrank_ker]
    exact Nat.add_le_add ((Submodule.finrank_mono hr).trans ih) (hn.trans hf)
end BUFM.SingleBlock
end

noncomputable section
namespace BUFM.SingleBlock
open Module LinearMap
universe u v
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {f : Module.End k V}
set_option maxHeartbeats 850000

theorem long_of_invariants (h : IsNilpotent f) (hf : finrank k (ker f) ≤ 1) :
    Long f := by
  constructor
  · obtain ⟨i,hi⟩ := h
    apply ker_eq_top.mp
    apply top_unique
    exact (show (⊤ : Submodule k V) ≤ ker (f ^ i) by rw [hi,ker_zero]).trans
      (Module.End.ker_pow_le_ker_pow_finrank _ _)
  · intro i hi he
    have ht := kernel_power_bound hf i
    rw [he,ker_zero,finrank_top] at ht
    exact Nat.not_le.mpr hi ht
end BUFM.SingleBlock
end
end


-- Extended755.E134
section



/-! # The rational character identifies all prime-power torsion in the discrete target. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Primes.Catalogue
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes PositiveBG NormSymbol
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 230000
namespace CompactSecond.FiniteRing
open CompactFirst
variable {p b : ℕ} [Fact p.Prime]

theorem integer_fraction (n : ℕ) [NeZero n] (z : ℤ) :
    fraction n (z : ZMod n) = z • ((1/(n : ℚ) : ℚ) : CompactSupport.Circle) := by
  have e : ((ZMod.lift n).symm (fraction n)).val =
      zmultiplesHom CompactSupport.Circle ((1/(n : ℚ) : ℚ) : CompactSupport.Circle) := by
    unfold fraction
    rw [Equiv.symm_apply_apply]
  exact DFunLike.congr_fun e z

theorem fraction_injective (n : ℕ) [NeZero n] : Function.Injective (fraction n) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  haveI : Fact (0 < (1:ℚ)) := ⟨one_pos⟩
  have he : ((x.val:ℤ) : ZMod n) = x := by
    rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  rw [← he,integer_fraction,← addOrderOf_dvd_iff_zsmul_eq_zero,
      AddCircle.addOrderOf_period_div (p := (1:ℚ)) (NeZero.pos n)] at hx
  exact he.symm.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hx)

def residue (p b : ℕ) [Fact p.Prime] : ZMod (p^b) ≃+ Target p b :=
  AddEquiv.ofBijective ((fraction (p^b)).codRestrict (Target p b) fun x ↦ by
    change p^b • fraction (p^b) x = 0
    rw [← map_nsmul,nsmul_eq_mul,ZMod.natCast_self,zero_mul,map_zero])
  (by
    constructor
    · exact fun _ _ h ↦ fraction_injective _ (congrArg Subtype.val h)
    intro y
    obtain ⟨z,hz⟩ := AddSubgroup.mem_zmultiples_iff.mp
      (cyclic_range (NeZero.pos (p^b)) y.property)
    exact ⟨(z : ZMod (p^b)),Subtype.ext ((integer_fraction _ z).trans hz)⟩)

end CompactSecond.FiniteRing
end BUFM.Primes.Catalogue
end

set_option autoImplicit false
noncomputable section
namespace BUFM.Primes.Catalogue
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes PositiveBG NormSymbol
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 230000
namespace CompactSecond.FiniteRing
open CompactFirst
variable {p b : ℕ} [Fact p.Prime]

def character (p b : ℕ) [Fact p.Prime] : ZMod (p^b) →+ primary p :=
  (fraction (p^b)).codRestrict (primary p) fun x ↦
    exists_addOrderOf_eq_prime_pow_iff.mpr ⟨b,(residue p b x).property⟩

theorem character_value (x : ZMod (p^b)) :
    (character p b x).val = ((x.val / (p^b : ℕ) : ℚ) : CompactSupport.Circle) :=
  fraction_apply x

variable {M : Type u} [AddCommGroup M]

def changeTarget (h : ∀ x : M, p^b • x = 0) :
    (M →+ ZMod (p^b)) ≃+ (M →+ primary p) :=
  AddEquiv.ofBijective (AddMonoidHom.mk' (fun f : M →+ ZMod (p^b) ↦ (character p b).comp f)
    fun f g ↦ AddMonoidHom.ext fun x ↦ map_add (character p b) (f x) (g x))
    (by
      constructor
      · intro f g e
        exact AddMonoidHom.ext fun x ↦ fraction_injective (p^b)
          (congrArg (fun y : primary p ↦ y.val) (DFunLike.congr_fun e x))
      intro f
      refine ⟨(residue p b).symm.toAddMonoidHom.comp (boundedCharacters h f),?_⟩
      apply AddMonoidHom.ext
      intro x
      exact Subtype.ext (congrArg (fun y : Target p b ↦ y.val)
        ((residue p b).apply_symm_apply (boundedCharacters h f x))))

theorem changeTarget_apply (h : ∀ x : M, p^b • x = 0) (f : M →+ ZMod (p^b)) (x : M) :
    changeTarget h f x = character p b (f x) := rfl

end CompactSecond.FiniteRing
end BUFM.Primes.Catalogue
end
end


-- Extended755.E135
section




/-! # Self-injectivity and finite biduality over a prime power residue ring. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Primes.Catalogue
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes PositiveBG NormSymbol
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 230000
namespace CompactSecond.FiniteRing
open CompactFirst
variable {p b : ℕ} [Fact p.Prime]
variable {M : Type u} [AddCommGroup M] [Module (ZMod (p^b)) M]

theorem annihilated (p b : ℕ) {X : Type u} [AddCommGroup X] [Module (ZMod (p^b)) X] (x : X) :
    p^b • x = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod (p^b)),ZMod.natCast_self,zero_smul]

def toCircle (p b : ℕ) [Fact p.Prime] (M : Type u) [AddCommGroup M] [Module (ZMod (p^b)) M] :
    Module.Dual (ZMod (p^b)) M ≃+ (M →+ CompactSupport.Circle) :=
  AddEquiv.ofBijective
    (AddMonoidHom.mk' (fun f : Module.Dual (ZMod (p^b)) M ↦
      (fraction (p^b)).comp f.toAddMonoidHom) fun f g ↦
        AddMonoidHom.ext fun x ↦ map_add (fraction (p^b)) (f x) (g x))
    (by
      constructor
      · intro f g h
        exact LinearMap.ext fun x ↦ fraction_injective _ (DFunLike.congr_fun h x)
      intro f
      let g := f.codRestrict (Target p b) (fun x ↦ by
        change p^b • f x = 0
        rw [← map_nsmul,annihilated p b,map_zero])
      refine ⟨((residue p b).symm.toAddMonoidHom.comp g).toZModLinearMap _,?_⟩
      exact AddMonoidHom.ext fun x ↦ congrArg (fun z : Target p b ↦ z.val)
        ((residue p b).apply_symm_apply (g x)))

theorem toCircle_apply (f : Module.Dual (ZMod (p^b)) M) (x : M) :
    toCircle p b M f x = fraction (p^b) (f x) := rfl

end CompactSecond.FiniteRing
end BUFM.Primes.Catalogue
end

set_option autoImplicit false
noncomputable section
namespace BUFM.Primes.Catalogue
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes PositiveBG NormSymbol
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 230000
namespace CompactSecond.FiniteRing
open CompactFirst
variable {p b : ℕ} [Fact p.Prime]
variable {M : Type u} [AddCommGroup M] [Module (ZMod (p^b)) M]

/-- Extension of a character across an ideal proves self-injectivity, including
when the ring has nilpotents. -/
theorem selfInjective (p b : ℕ) [Fact p.Prime] : Module.Injective (ZMod (p^b)) (ZMod (p^b)) := by
  apply Module.Baer.injective
  intro I f
  obtain ⟨h,hh⟩ :=
    (Module.Baer.of_divisible CompactSupport.Circle).extension_property_addMonoidHom
      I.subtype.toAddMonoidHom (fun _ _ e ↦ Subtype.ext e) (toCircle p b I f)
  obtain ⟨g,rfl⟩ := (toCircle p b (ZMod (p^b))).surjective h
  exact ⟨g,fun x hx ↦ fraction_injective _ (DFunLike.congr_fun hh (⟨x,hx⟩ : I))⟩

theorem dual_size (p b : ℕ) [Fact p.Prime] (X : Type u) [AddCommGroup X]
    [Module (ZMod (p^b)) X] [Finite X] :
    Nat.card (Module.Dual (ZMod (p^b)) X) = Nat.card X :=
  (Nat.card_congr (toCircle p b X).toEquiv).trans (dual_order X)

theorem dual_finite (p b : ℕ) [Fact p.Prime] (X : Type u) [AddCommGroup X]
    [Module (ZMod (p^b)) X] [Finite X] : Finite (Module.Dual (ZMod (p^b)) X) :=
  Finite.of_injective (fun f : Module.Dual (ZMod (p^b)) X ↦ ⇑f) DFunLike.coe_injective

/-- Evaluation is the actual biduality morphism. -/
theorem evaluation (p b : ℕ) [Fact p.Prime] (X : Type u) [AddCommGroup X]
    [Module (ZMod (p^b)) X] [Finite X] :
    Function.Bijective (Module.Dual.eval (ZMod (p^b)) X) := by
  haveI := dual_finite p b X
  haveI := dual_finite p b (Module.Dual (ZMod (p^b)) X)
  refine (Nat.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩
  · intro x y e
    apply detects
    apply AddMonoidHom.ext
    intro h
    obtain ⟨f,rfl⟩ := (toCircle p b X).surjective h
    exact congrArg (fraction (p^b)) (DFunLike.congr_fun e f)
  rw [dual_size p b,dual_size p b]

end CompactSecond.FiniteRing
end BUFM.Primes.Catalogue
end
end


-- Extended755.E136
section


/-! # The compact-first formula and the interchange of the factors. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Primes.Catalogue
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes PositiveBG NormSymbol
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 230000
namespace CompactSecond.FiniteRing
open CompactFirst
variable {p b : ℕ}
variable {G M U K : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [Field K] {A : Action G M} {D : Action G (Mu K p b)}
    {Ω : Places G U} {ha : IsLocallyConstant A} {hd : IsLocallyConstant D}

/-- On the shifted cone the local component of a compact-first cup
is the local cup without an extra sign. -/
def first (ha : IsLocallyConstant A) (hd : IsLocallyConstant D)
    (x : Lim.changed (compactCycles A Ω)) (y : cocycles (dual A D)) :
    Lim.changed (thirdCycles D Ω) :=
  Lim.reverse _ ⟨cup A D Ω (Lim.forward _ x).val y.val,
    compact_product ha hd (Lim.forward _ x).property y.property⟩

theorem first_formula (ha : IsLocallyConstant A) (hd : IsLocallyConstant D)
    (x : Lim.changed (compactCycles A Ω)) (y : cocycles (dual A D)) :
    (first ha hd x y).val =
      (fun g h k ↦ dual A D (g*h) (y.val k) (x.val.1 g h),
       fun v g h ↦ dual A D (Ω.i v g) (y.val (Ω.i v h)) (x.val.2 v g)) := by
  refine Prod.ext rfl ?_
  funext v g h
  change -(dual A D (Ω.i v g) (y.val (Ω.i v h)) (-x.val.2 v g)) = _
  rw [map_neg,neg_neg]

end CompactSecond.FiniteRing
end BUFM.Primes.Catalogue
end

set_option autoImplicit false
noncomputable section
namespace BUFM.Primes.Catalogue
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes PositiveBG NormSymbol
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 230000
namespace CompactSecond.FiniteRing
open CompactFirst
variable {p b : ℕ}
variable {G M U K : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [Field K] {A : Action G M} {D : Action G (Mu K p b)}
    {Ω : Places G U} {ha : IsLocallyConstant A} {hd : IsLocallyConstant D}

/-- Moving the compact degree two class across degree one preserves
the resulting class in degree three. -/
theorem first_class (ha : IsLocallyConstant A) (hd : IsLocallyConstant D)
    (x : Lim.changed (compactCycles A Ω)) (y : cocycles (dual A D)) :
    Lim.clsThree D Ω (first ha hd x y) = Lim.clsThree D Ω (Lim.cupOne ha hd x y) := by
  have h := Lim.compare_one ha hd (Lim.forward _ x) y
  have e : Lim.reverse _ (Lim.forward _ x) = x := Subtype.ext (Lim.sign_sign x.val)
  rw [e] at h
  apply (Lim.identify (thirdBounds D Ω) (thirdCycles D Ω)).injective
  rw [h]
  unfold first Lim.clsThree
  rw [Lim.identify_apply,Lim.forward_reverse]

omit [IsTopologicalGroup G] in
theorem first_zero (x : Lim.changed (thirdCycles A Ω)) (y : invariants (dual A D)) :
    (Lim.cupZero x y).val =
      (fun g h k ↦ dual A D (g*h*k) y.val (x.val.1 g h k),
       fun v g h ↦ dual A D (Ω.i v g * Ω.i v h) y.val (x.val.2 v g h)) := by
  rw [Lim.cup_zero_formula]
  refine Prod.ext ?_ ?_
  · funext g h k
    exact DFunLike.congr_fun ((mem_invariants _).mp y.property (g*h*k)).symm _
  funext v g h
  exact DFunLike.congr_fun ((mem_invariants _).mp y.property (Ω.i v g * Ω.i v h)).symm _

end CompactSecond.FiniteRing
end BUFM.Primes.Catalogue
end
end


-- Extended755.E137
section



/-! # The two adjoints for a finite coefficient ring give the middle arrow. -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Primes.Catalogue
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes PositiveBG NormSymbol
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 230000
namespace CompactSecond.FiniteRing
open CompactFirst
variable {p b : ℕ} [Fact p.Prime]
variable {G M U K : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [Field K] {A : Action G M} {D : Action G (Mu K p b)}
    {Ω : Places G U} {ha : IsLocallyConstant A} {hd : IsLocallyConstant D}

/-- Compact support in the first argument of the finite-ring duality
morphism. Its target is the coefficient ring in degree zero. -/
structure Adjoints (Ω : Places G U) (ha : IsLocallyConstant A) (hd : IsLocallyConstant D)
    (w : Lim.three D Ω →+ ZMod (p^b)) where
  two : Lim.two A Ω ≃+ (Segment.HOne (dual A D) →+ ZMod (p^b))
  three : Lim.three A Ω ≃+ (invariants (dual A D) →+ ZMod (p^b))
  degreeTwo : ∀ x (y : cocycles (dual A D)),
    two (Lim.clsTwo A Ω x) (qOne (dual A D) y) =
      w (Lim.clsThree D Ω (first ha hd x y))
  degreeThree : ∀ x (y : invariants (dual A D)),
    three (Lim.clsThree A Ω x) y =
      w (Lim.clsThree D Ω (Lim.cupZero x y))

omit [IsTopologicalGroup G] [Fact p.Prime] in
theorem killed_one (x : Segment.HOne (dual A D)) : p^b • x = 0 := by
  obtain ⟨y,rfl⟩ := onto _ _ x
  rw [← map_nsmul]
  refine (congrArg (qOne _) ?_).trans (map_zero _)
  apply Subtype.ext
  funext g
  exact dual_killed (y.val g)

omit [IsTopologicalGroup G] [Fact p.Prime] [TopologicalSpace G] in
theorem killed_zero (x : invariants (dual A D)) : p^b • x = 0 :=
  Subtype.ext (dual_killed x.val)

end CompactSecond.FiniteRing
end BUFM.Primes.Catalogue
end

set_option autoImplicit false
noncomputable section
namespace BUFM.Primes.Catalogue
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes PositiveBG NormSymbol
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 230000
namespace CompactSecond.FiniteRing
open CompactFirst
variable {p b : ℕ} [Fact p.Prime]
variable {G M U K : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [Field K] {A : Action G M} {D : Action G (Mu K p b)}
    {Ω : Places G U} {ha : IsLocallyConstant A} {hd : IsLocallyConstant D}

variable {w : Lim.three D Ω →+ ZMod (p^b)}

def Adjoints.middle (h : Adjoints Ω ha hd w) : Middle Ω ha hd where
  trace := (character p b).comp w
  atTwo := h.two.trans (changeTarget killed_one)
  atThree := h.three.trans (changeTarget killed_zero)
  one x y := by
    change character p b (h.two (Lim.clsTwo A Ω x) (qOne _ y)) =
      character p b (w (Lim.clsThree D Ω (Lim.cupOne ha hd x y)))
    rw [h.degreeTwo,first_class]
  zero x y := congrArg (character p b) (h.degreeThree x y)

theorem Adjoints.finite_three [Finite M] [Finite (Mu K p b)] (h : Adjoints Ω ha hd w) :
    Finite (Lim.three A Ω) := by
  haveI : Finite (M →+ Mu K p b) :=
    Finite.of_injective (fun f : M →+ Mu K p b ↦ ⇑f) DFunLike.coe_injective
  haveI : Finite (invariants (dual A D)) := Subtype.finite
  exact Finite.of_injective (fun x ↦ ⇑(h.three x))
    (DFunLike.coe_injective.comp h.three.injective)

end CompactSecond.FiniteRing
end BUFM.Primes.Catalogue
end

set_option autoImplicit false
noncomputable section
namespace BUFM.Primes.Catalogue
open Primes Polar CompactSupport CompactSupport.AtReal PadicInt Induction
open CompactSupport.Segment Reduction.Classes PositiveBG NormSymbol
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 230000
namespace CompactSecond.FiniteRing
open CompactFirst
variable {p b : ℕ} [Fact p.Prime]
variable {G M U K : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [Field K] {A : Action G M} {D : Action G (Mu K p b)}
    {Ω : Places G U} {ha : IsLocallyConstant A} {hd : IsLocallyConstant D}

/-- The additive dual in the two adjoints is the linear dual over the
finite coefficient ring. No choice of a generator of the Tate module
enters the equivalence. -/
def linearCharacters {X : Type u} [AddCommGroup X] (n : ℕ) [Module (ZMod n) X] :
    Module.Dual (ZMod n) X ≃+ (X →+ ZMod n) :=
  (AddMonoidHom.toZModLinearMapEquiv n).symm

theorem linearCharacters_apply {X : Type u} [AddCommGroup X] (n : ℕ) [Module (ZMod n) X]
    (f : Module.Dual (ZMod n) X) (x : X) :
    linearCharacters n f x = f x := rfl

omit [Fact p.Prime] [TopologicalSpace G] [IsTopologicalGroup G] in
theorem action_linear [Module (ZMod (p^b)) M]
    (A : Action G M) (g : G) (c : ZMod (p^b)) (x : M) :
    A g (c • x) = c • A g x := ZMod.map_smul (A g) _ _

end CompactSecond.FiniteRing
end BUFM.Primes.Catalogue
end
end
