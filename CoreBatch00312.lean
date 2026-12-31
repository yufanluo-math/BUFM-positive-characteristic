import CoreBatch00288
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Ring.Action.Basic
import CoreBatch00113
import CoreBatch00256
import CoreBatch00280
import CoreBatch00236


-- Positive.FrobeniusStableKernels
section


/-! # Descent of the spectral kernels under absolute Frobenius -/
noncomputable section
namespace BUFM.Periods.Weil.Splitting
open Matrix Module Finset Jacquet Polynomial
universe u v w
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000
open scoped TensorProduct
variable {K V F I : Type u} [Field K] [Field F] [Algebra K F] [AddCommGroup V] [Module K V]
    [Fintype I] {n q k : ℕ} {τ : I → F ≃+* F} {U : Submodule F (Fin n → F)}
    {ν : Slope F q} {Φ : Matrix (Fin n) (Fin n) F} {t : V →ₗ[K] V}
    {x : F} {E : Type v} [Field E] {A : Finset (Fin n)}
attribute [local instance] RingHomInvPair.of_ringEquiv
namespace Spectral


variable [Algebra E K] {g : V → V}

theorem commuting_polynomial
    (hadd : ∀ a b, g (a+b) = g a + g b)
    (hscale : ∀ (a : E) z, g (algebraMap E K a • z) = algebraMap E K a • g z)
    (ht : Function.Commute g t) (p : E[X]) (z : V) :
    g ((aeval t (p.map (algebraMap E K))) z) =
      (aeval t (p.map (algebraMap E K))) (g z) := by
  induction p using Polynomial.induction_on' with
  | add p p' h h' =>
    rw [Polynomial.map_add,map_add,LinearMap.add_apply,hadd,h,h',LinearMap.add_apply]
  | monomial m a =>
    rw [← C_mul_X_pow_eq_monomial,Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,
      map_mul,aeval_C,map_pow,aeval_X,Algebra.algebraMap_eq_smul_one,Module.End.mul_apply,
      LinearMap.smul_apply,Module.End.one_apply,hscale,Module.End.mul_apply,LinearMap.smul_apply,
      Module.End.one_apply,Module.End.pow_apply,Module.End.pow_apply,ht.iterate_right m]

theorem stable_absolute
    (hadd : ∀ a b, g (a+b) = g a + g b)
    (hscale : ∀ (a : E) z, g (algebraMap E K a • z) = algebraMap E K a • g z)
    (ht : Function.Commute g t) (p : E[X]) :
    ∀ z ∈ part t p, g z ∈ part t p := by
  intro z h
  rw [part,LinearMap.mem_ker] at h ⊢
  have hz : g 0 = 0 := by
    have e := hadd 0 0
    rw [add_zero] at e
    exact (add_left_cancel (e.symm.trans (add_zero (g 0)).symm))
  rw [← commuting_polynomial hadd hscale ht,h,hz]

end Spectral
end BUFM.Periods.Weil.Splitting

end
end


-- Positive.TensorPeriodCoordinates
section




/-! # Coordinates after extending the coefficients of a period algebra -/
noncomputable section
namespace BUFM.PositiveBG.Crystalline
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 350000

variable {k : Type v} [Field k] {G E F R : Type u} [Group G] [Field E] [Field F]
    [CommRing R] [Algebra k E] [Algebra k F] [Algebra k R]

namespace ScalarExtension

variable {A : Type u} [CommRing A] [Algebra k A]

def extend (E : Type u) [Field E] [Algebra k E] (f : A →ₐ[k] R) :
    E ⊗[k] A →ₐ[E] E ⊗[k] R :=
  Algebra.TensorProduct.map (AlgHom.id E E) f

theorem coordinate {ι : Type u} [DecidableEq ι] (b : Basis ι k E)
    (f : A →ₐ[k] R) (x : E ⊗[k] A) (i : ι) :
    TensorProduct.equivFinsuppOfBasisLeft b (extend E f x) i =
      f (TensorProduct.equivFinsuppOfBasisLeft b x i) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero,Finsupp.zero_apply]
  | tmul e a =>
    rw [extend,Algebra.TensorProduct.map_tmul,AlgHom.id_apply,
      TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply,
      TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply,map_smul]
  | add x y hx hy =>
    simp only [map_add,Finsupp.add_apply,hx,hy]

theorem injective (f : A →ₐ[k] R) (h : Function.Injective f) :
    Function.Injective (extend E f) := by
  let b := Module.Free.chooseBasis k E
  intro x y he
  apply (TensorProduct.equivFinsuppOfBasisLeft b).injective
  ext i
  apply h
  rw [← coordinate,← coordinate,he]

end ScalarExtension

end BUFM.PositiveBG.Crystalline

end
end


-- Positive.TensorPeriodInvariants
section


/-! # Extension of scalars over a field commutes with simultaneous invariants -/
noncomputable section
namespace BUFM.PositiveBG.Crystalline
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 350000

variable {k : Type v} [Field k] {G E F R : Type u} [Group G] [Field E] [Field F]
    [CommRing R] [Algebra k E] [Algebra k F] [Algebra k R]

namespace ScalarExtension

variable {A : Type u} [CommRing A] [Algebra k A]

theorem range_of_coordinates (j : A →ₐ[k] R) (hj : Function.Injective j)
    {ι : Type u} [DecidableEq ι] (b : Basis ι k E) (x : E ⊗[k] R)
    (h : ∀ i, ∃ a, j a = TensorProduct.equivFinsuppOfBasisLeft b x i) :
    ∃ y, extend E j y = x := by
  let c := TensorProduct.equivFinsuppOfBasisLeft b x
  have hz : Function.invFun j 0 = 0 := by
    simpa only [map_zero] using Function.leftInverse_invFun hj 0
  let d := Finsupp.mapRange (Function.invFun j) hz c
  refine ⟨(TensorProduct.equivFinsuppOfBasisLeft b).symm d,?_⟩
  apply (TensorProduct.equivFinsuppOfBasisLeft b).injective
  ext i
  rw [coordinate,LinearEquiv.apply_symm_apply]
  exact Function.invFun_eq (h i)

omit [Group G] in
theorem invariant (σ : G → R →ₐ[k] R) (j : A →ₐ[k] R) (hj : Function.Injective j)
    (h : ∀ z, (∀ g, σ g z = z) ↔ ∃ a, j a = z) (x : E ⊗[k] R) :
    (∀ g, extend E (σ g) x = x) ↔ ∃ y, extend E j y = x := by
  let b := Module.Free.chooseBasis k E
  constructor
  · intro hx
    apply range_of_coordinates j hj b x
    intro i
    apply (h _).mp
    intro g
    rw [← coordinate,hx g]
  rintro ⟨y,rfl⟩ g
  apply (TensorProduct.equivFinsuppOfBasisLeft b).injective
  ext i
  rw [coordinate]
  apply (h _).mpr
  rw [coordinate]
  exact ⟨_,rfl⟩

end ScalarExtension

end BUFM.PositiveBG.Crystalline

end
end


-- Positive.TensorPeriodAction
section




/-! # The induced action with trivial action on the coefficient field -/
noncomputable section
namespace BUFM.PositiveBG.Crystalline
open scoped TensorProduct Classical
universe u v
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 350000

variable {k : Type v} [Field k] {G E F R : Type u} [Group G] [Field E] [Field F]
    [CommRing R] [Algebra k E] [Algebra k F] [Algebra k R]

namespace ScalarExtension

variable (E) (σ : G →* (R ≃ₐ[k] R))

theorem extended_one : extend E (σ 1).toAlgHom = AlgHom.id E (E ⊗[k] R) := by
  rw [map_one]
  exact Algebra.TensorProduct.map_id

theorem extended_mul (g h : G) : extend E (σ (g * h)).toAlgHom =
    (extend E (σ g).toAlgHom).comp (extend E (σ h).toAlgHom) := by
  rw [map_mul]
  exact Algebra.TensorProduct.map_comp (AlgHom.id E E) (AlgHom.id E E)
    (σ g).toAlgHom (σ h).toAlgHom

def action : MulSemiringAction G (E ⊗[k] R) where
  smul g x := extend E (σ g).toAlgHom x
  one_smul x := DFunLike.congr_fun (extended_one E σ) x
  mul_smul g h x := DFunLike.congr_fun (extended_mul E σ g h) x
  smul_zero g := map_zero (extend E (σ g).toAlgHom)
  smul_add g x y := map_add (extend E (σ g).toAlgHom) x y
  smul_one g := map_one (extend E (σ g).toAlgHom)
  smul_mul g x y := map_mul (extend E (σ g).toAlgHom) x y

theorem fixed (g : G) (e : E) :
    letI := action E σ
    g • algebraMap E (E ⊗[k] R) e = algebraMap E (E ⊗[k] R) e :=
  (extend E (σ g).toAlgHom).commutes e

end ScalarExtension

end BUFM.PositiveBG.Crystalline

end
end


-- Positive.FixedTensorCoordinate
section



/-! # Fixed coordinates of a tensor with trivial action on the other factors -/
noncomputable section
namespace BUFM.Jacquet.Parabolic
open Module LinearMap
open scoped TensorProduct
universe u v
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 380000
variable {G F V W U : Type u} [Group G] [Field F]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    [AddCommGroup U] [Module F U] {s : G →* Module.End F W}
    {r : G →* Module.End F V}

theorem tensor_entry {I : Type v} [DecidableEq I] (b : Basis I F U)
    (t : V →ₗ[F] V) (x : V ⊗[F] U) (i : I) :
    TensorProduct.equivFinsuppOfBasisRight b (TensorProduct.map t LinearMap.id x) i =
      t (TensorProduct.equivFinsuppOfBasisRight b x i) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero,Finsupp.zero_apply]
  | tmul a c =>
    rw [TensorProduct.map_tmul,LinearMap.id_apply,
      TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply,
      TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply,map_smul]
  | add x y hx hy => simp only [map_add,Finsupp.add_apply,hx,hy]

theorem fixed_coordinate (x : V ⊗[F] U) (hx : x ≠ 0)
    (h : ∀ g, TensorProduct.map (r g) LinearMap.id x = x) : HasFixed r := by
  classical
  let b := Module.Free.chooseBasis F U
  let e := TensorProduct.equivFinsuppOfBasisRight (M:=V) b
  have hne : ∃ i, e x i ≠ 0 := by
    by_contra! he
    apply hx
    apply e.injective
    ext i
    rw [he,map_zero,Finsupp.zero_apply]
  obtain ⟨i,hi⟩ := hne
  refine ⟨e x i,hi,fun g ↦ ?_⟩
  rw [← tensor_entry b,h g]

end BUFM.Jacquet.Parabolic

end
end


-- Positive.InducingCompactBlock
section



/-! # One inducing block of a smooth parabolic subquotient -/
noncomputable section
namespace BUFM.Jacquet.Parabolic
open Module LinearMap
open scoped TensorProduct
universe u v
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 380000
variable {G F V W U : Type u} [Group G] [Field F]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    [AddCommGroup U] [Module F U] {s : G →* Module.End F W}
    {r : G →* Module.End F V}

structure CompactModule (F G : Type u) [Field F] [Group G] where
  space : Type u
  [add : AddCommGroup space]
  [module : Module F space]
  act : G →* Module.End F space

attribute [instance] CompactModule.add CompactModule.module

variable {Δ : Type u} [Group Δ] {B K : Subgroup G}
    {T : CompactModule F K} {A : CompactModule F Δ}

/-- Restrict an inducing representation to the maximal compact subgroup.
The indicated Levi block acts on the first tensor factor. Other factors
and the remaining members of the strings constitute the second factor.
All normalizing powers of the modulus are trivial on this compact block. -/
structure InductionData (B K : Subgroup G) (T : CompactModule F K) (A : CompactModule F Δ) where
  U : Type u
  [add : AddCommGroup U]
  [module : Module F U]
  sub : CompactModule F K
  smooth : Smooth sub.act
  project : sub.space →ₗ[F] T.space
  onto : Function.Surjective project
  equivariant : ∀ k x, project (sub.act k x) = T.act k (project x)
  realize : sub.space →ₗ[F] (G → A.space ⊗[F] U)
  faithful : Function.Injective realize
  right : ∀ k x g, realize (sub.act k x) g = realize x (g*k.val)
  left : ∀ b : B, ∃ l : Module.End F (A.space ⊗[F] U),
    ∀ x, realize x b.val = l (realize x 1)
  block : Δ →* K
  action : ∀ k x, realize x (block k).val =
    TensorProduct.map (A.act k) LinearMap.id (realize x 1)

attribute [instance] InductionData.add InductionData.module

theorem InductionData.eval_ne (D : InductionData B K T A) (h : Series.FactorsThrough B K)
    (x : D.sub.space) (hx : x ≠ 0) (hf : ∀ k, D.sub.act k x = x) :
    D.realize x 1 ≠ 0 := by
  intro he
  apply hx
  apply D.faithful
  rw [map_zero]
  funext g
  obtain ⟨b,k,rfl⟩ := h g
  obtain ⟨l,hl⟩ := D.left b
  rw [← D.right,hf,hl,he,map_zero]
  rfl

theorem InductionData.invariants [CharZero F] (D : InductionData B K T A)
    (h : Series.FactorsThrough B K) (ht : HasFixed T.act) : HasFixed A.act := by
  obtain ⟨x,hx,hf⟩ := fixed_preimage D.smooth D.project D.onto D.equivariant ht
  refine fixed_coordinate _ (D.eval_ne h x hx hf) (fun k ↦ ?_)
  rw [← D.action]
  simpa only [hf,one_mul] using (D.right (D.block k) x 1).symm

end BUFM.Jacquet.Parabolic

end
end


-- Positive.IntegralExponentsOnCompactGroups
section


/-! # Determinant and modulus exponents on compact groups -/
noncomputable section
namespace BUFM.Jacquet.Parabolic
open Module LinearMap
open scoped TensorProduct Multiplicative
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 420000
variable {G F V W Δ : Type u} [Group G] [Field F] [Group Δ]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {K B P : Subgroup G} {A : CompactModule F Δ} {T : CompactModule F K}

theorem zero_degree [TopologicalSpace Δ] [CompactSpace Δ] [ContinuousMul Δ]
    (d : Δ →* Multiplicative ℤ) (hd : IsOpen (d.ker : Set Δ)) (k : Δ) : d k = 1 := by
  haveI := d.ker.quotient_finite_of_isOpen hd
  haveI : Finite d.range :=
    Finite.of_surjective _ (QuotientGroup.quotientKerEquivRange d).surjective
  have ht := d.range.subtype.isOfFinOrder (isOfFinOrder_of_finite (d.rangeRestrict k))
  obtain ⟨n,hn,h⟩ := isOfFinOrder_iff_pow_eq_one.mp ht
  change d k ^ n = 1 at h
  have he := congrArg Multiplicative.toAdd h
  rw [toAdd_pow,nsmul_eq_mul] at he
  apply Multiplicative.toAdd.injective
  exact (mul_eq_zero.mp he).resolve_left (by exact_mod_cast hn.ne')

theorem open_intersection [TopologicalSpace G] [IsTopologicalGroup G]
    (hc : IsCompact (K : Set G)) {U : Subgroup G} (ho : IsOpen (U : Set G)) :
    (U.subgroupOf K).FiniteIndex := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hc
  haveI := (U.subgroupOf K).quotient_finite_of_isOpen (ho.preimage continuous_subtype_val)
  exact Subgroup.finiteIndex_of_finite_quotient

end BUFM.Jacquet.Parabolic

end
end


-- Positive.InductionFromAParabolicModule
section



/-! # Smooth induction from a vector valued representation of a parabolic subgroup -/
noncomputable section
namespace BUFM.Jacquet.Parabolic
open Module LinearMap
open scoped TensorProduct Multiplicative
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 420000
variable {G F V W Δ : Type u} [Group G] [Field F] [Group Δ]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {K B P : Subgroup G} {A : CompactModule F Δ} {T : CompactModule F K}

open Topology Filter
variable [TopologicalSpace G] [IsTopologicalGroup G] {ρ : P →* Module.End F V}

def smoothVectors (ρ : P →* Module.End F V) : Submodule F (G → V) where
  carrier := {x | (∀ p : P, ∀ g, x (p.val*g) = ρ p (x g)) ∧
    ∀ᶠ a in 𝓝 (1 : G), ∀ g, x (g*a) = x g}
  zero_mem' := ⟨fun p _ ↦ (map_zero (ρ p)).symm,Eventually.of_forall fun _ _ ↦ rfl⟩
  add_mem' := by
    rintro x y ⟨hx,tx⟩ ⟨hy,ty⟩
    constructor
    · intro b g
      simp only [Pi.add_apply,hx b,hy b,map_add]
    · filter_upwards [tx,ty] with a h k using fun g ↦ congrArg₂ (· + ·) (h g) (k g)
  smul_mem' := by
    rintro a x ⟨hx,tx⟩
    constructor
    · intro b g
      simp only [Pi.smul_apply,hx b,map_smul]
    · filter_upwards [tx] with t h using fun g ↦ congrArg (a • ·) (h g)

omit [IsTopologicalGroup G] in
theorem eval_rule (x : smoothVectors ρ) (p : P) : x.val p = ρ p (x.val 1) := by
  simpa using x.prop.1 p 1

def translate (ρ : P →* Module.End F V) : G →* Module.End F (smoothVectors ρ) where
  toFun g := {
    toFun x := ⟨fun t ↦ x.val (t*g),fun p y ↦ by
      dsimp only
      rw [mul_assoc]
      exact x.prop.1 p _,by
      have ht : Tendsto (fun a ↦ g⁻¹*a*g) (𝓝 (1:G)) (𝓝 1) := by
        simpa using ((continuous_const (y:=g⁻¹) |>.mul continuous_id).mul
          (continuous_const (y:=g))).tendsto 1
      filter_upwards [ht.eventually x.prop.2] with a ha
      exact fun t ↦ by simpa only [mul_assoc,mul_inv_cancel_left] using ha (t*g)⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  map_one' := LinearMap.ext fun x ↦ Subtype.ext (funext fun a ↦ congrArg x.val (mul_one a))
  map_mul' g h := LinearMap.ext fun x ↦
    Subtype.ext (funext fun a ↦ congrArg x.val (mul_assoc a g h).symm)

end BUFM.Jacquet.Parabolic

end
end


-- Positive.CompactRestrictionOfInduction
section


/-! # Open stabilizers in a subrepresentation of smooth induction -/
noncomputable section
namespace BUFM.Jacquet.Parabolic
open Module LinearMap
open scoped TensorProduct Multiplicative
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 420000
variable {G F V W Δ : Type u} [Group G] [Field F] [Group Δ]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {K B P : Subgroup G} {A : CompactModule F Δ} {T : CompactModule F K}

open Topology Filter
variable [TopologicalSpace G] [IsTopologicalGroup G] {ρ : P →* Module.End F V}

def fixing (x : smoothVectors ρ) : Subgroup G where
  carrier := {g | translate ρ g x = x}
  one_mem' := by change translate ρ 1 x = x; rw [map_one,Module.End.one_apply]
  mul_mem' {g h} hg hh := by
    change translate ρ (g*h) x = x
    rw [map_mul,Module.End.mul_apply,hh,hg]
  inv_mem' {g} hg := by
    change translate ρ g x = x at hg
    change translate ρ g⁻¹ x = x
    calc
      _ = translate ρ g⁻¹ (translate ρ g x) := congrArg (translate ρ g⁻¹) hg.symm
      _ = x := by rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply]

theorem fixing_open (x : smoothVectors ρ) : IsOpen (fixing x : Set G) := by
  apply Subgroup.isOpen_of_mem_nhds
  filter_upwards [x.prop.2] with a ha
  exact Subtype.ext (funext ha)

variable {X : Submodule F (smoothVectors ρ)}

theorem smooth_restriction (hc : IsCompact (K : Set G)) (h : Preserved (translate ρ) X) :
    Smooth (F:=F) (W:=↥X) (h.subaction.comp K.subtype) := by
  intro x
  refine ⟨(fixing x.val).subgroupOf K,open_intersection hc (fixing_open _),fun _ hk ↦ ?_⟩
  exact Subtype.ext hk

end BUFM.Jacquet.Parabolic

end
end


-- Positive.ParabolicSubquotientAtOnePlace
section


/-! # One smooth parabolic subquotient for the whole representation at a finite place -/
noncomputable section
namespace BUFM.Jacquet.Parabolic
open Module LinearMap
open scoped TensorProduct Multiplicative
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 420000
variable {G F V W Δ : Type u} [Group G] [Field F] [Group Δ]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {K B P : Subgroup G} {A : CompactModule F Δ} {T : CompactModule F K}

open Topology Filter
variable [TopologicalSpace G] [IsTopologicalGroup G] {ρ : P →* Module.End F V}

/-- The inducing action includes the normalizing modulus and the twists.
The target is the restriction of an actual quotient representation of G. -/
structure Presentation (B K : Subgroup G) (T : CompactModule F K) where
  par : Subgroup G
  upper : B ≤ par
  space : Type u
  [add : AddCommGroup space]
  [module : Module F space]
  inducing : par →* Module.End F space
  X : Submodule F (smoothVectors inducing)
  stable : Preserved (translate inducing) X
  target : G →* Module.End F T.space
  restrict : ∀ k : K, target k.val = T.act k
  project : X →ₗ[F] T.space
  onto : Function.Surjective project
  intertwines : ∀ g x, project (stable.subaction g x) = target g (project x)

attribute [instance] Presentation.add Presentation.module

namespace Presentation
variable (S : Presentation B K T) [TopologicalSpace Δ]

/-- The tensor factor of one compact Levi block, with all other factors
grouped together. A power of the square root of the residue cardinality
accounts for both normalization and the shift within the string. -/
structure FactorAt (A : CompactModule F Δ) where
  V : Type u
  [add : AddCommGroup V]
  [module : Module F V]
  decompose : S.space ≃ₗ[F] A.space ⊗[F] V
  enter : Δ →* S.par
  inside : ∀ k, (enter k).val ∈ K
  degree : Δ →* Multiplicative ℤ
  op : IsOpen (degree.ker : Set Δ)
  scale : Multiplicative ℤ →* Fˣ
  tensor : ∀ k x, decompose (S.inducing (enter k) x) =
    (scale (degree k)).val • TensorProduct.map (A.act k) LinearMap.id (decompose x)

attribute [instance] FactorAt.add FactorAt.module

end Presentation
end BUFM.Jacquet.Parabolic

end
end


-- Positive.InducingBlockFromSmoothSubquotient
section


/-! # Restricting the parabolic induction to the compact group and one Levi block -/
noncomputable section
namespace BUFM.Jacquet.Parabolic
open Module LinearMap
open scoped TensorProduct Multiplicative
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 420000
variable {G F V W Δ : Type u} [Group G] [Field F] [Group Δ]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {K B P : Subgroup G} {A : CompactModule F Δ} {T : CompactModule F K}

open Topology Filter
variable [TopologicalSpace G] [IsTopologicalGroup G] {ρ : P →* Module.End F V}

namespace Presentation.FactorAt
variable {S : Presentation B K T} [TopologicalSpace Δ] (D : S.FactorAt A)

def embed : S.X →ₗ[F] (G → A.space ⊗[F] D.V) :=
  (D.decompose.toLinearMap.compLeft G).comp
    ((smoothVectors S.inducing).subtype.comp S.X.subtype)

theorem faithful : Function.Injective D.embed := by
  intro x y h
  exact Subtype.ext (Subtype.ext (funext fun g ↦ D.decompose.injective (congrFun h g)))

theorem on_parabolic (p : S.par) (x : S.X) : D.embed x p =
    D.decompose.conj (S.inducing p) (D.embed x 1) := by
  change D.decompose (x.val.val p) =
    D.decompose (S.inducing p (D.decompose.symm (D.decompose (x.val.val 1))))
  rw [D.decompose.symm_apply_apply,eval_rule x.val]

variable [CompactSpace Δ] [ContinuousMul Δ]

theorem at_block (k : Δ) (x : S.X) : D.embed x (D.enter k).val =
    TensorProduct.map (A.act k) LinearMap.id (D.embed x 1) := by
  change D.decompose (x.val.val (D.enter k).val) =
    TensorProduct.map (A.act k) LinearMap.id (D.decompose (x.val.val 1))
  rw [eval_rule x.val,D.tensor,zero_degree D.degree D.op k,map_one,Units.val_one,one_smul]

def block (hc : IsCompact (K : Set G)) : InductionData B K T A where
  U := D.V
  sub := {space := S.X, act := S.stable.subaction.comp K.subtype}
  smooth := smooth_restriction hc S.stable
  project := S.project
  onto := S.onto
  equivariant k x := (S.intertwines k.val x).trans (by rw [S.restrict])
  realize := D.embed
  faithful := D.faithful
  right _ _ _ := rfl
  left b := ⟨_,D.on_parabolic (Subgroup.inclusion S.upper b)⟩
  block := (S.par.subtype.comp D.enter).codRestrict K D.inside
  action := D.at_block

end Presentation.FactorAt
end BUFM.Jacquet.Parabolic

end
end


-- Positive.ScalarPrincipalFunctionsInsideTensorInduction
section




/-! # The embedding of scalar induced functions along an eigenline -/
noncomputable section
namespace BUFM.Jacquet.Parabolic
open Matrix Module Control
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 2840000
set_option synthInstance.maxHeartbeats 260000
variable {ι : Type u} [LinearOrder ι] [Fintype ι] {P : Panel.Place.{u}}
    {F : Type u} [Field F] {n : ℕ} {w : F}
namespace DiagonalLevi

variable {G V W : Type u} [Group G] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] {B : Subgroup G} {η : B →* F} {r : B →* End F V}
    {z : V}

theorem subquotient_of_injection {a : G →* End F V} {b : G →* End F W}
    (f : V →ₗ[F] W) (hf : Function.Injective f) (he : ∀ g x, f (a g x) = b g (f x)) :
    ∃ (U : Submodule F W) (h : Preserved b U) (p : U →ₗ[F] V),
      Function.Surjective p ∧ ∀ g x, p (h.subaction g x) = a g (p x) := by
  have h : Preserved b (LinearMap.range f) := by
    rintro g _ ⟨v,rfl⟩
    exact ⟨_,he g v⟩
  let e := LinearEquiv.ofInjective f hf
  refine ⟨_,h,e.symm.toLinearMap,e.symm.surjective,?_⟩
  intro g x
  obtain ⟨y,rfl⟩ := e.surjective x
  change e.symm _ = a g (e.symm (e y))
  rw [e.symm_apply_apply]
  exact e.symm_apply_eq.mpr (Subtype.ext (he g y).symm)

variable [TopologicalSpace G] [IsTopologicalGroup G]

def includeLine (h : ∀ b, r b z = η b • z) :
    Series.induced η →ₗ[F] smoothVectors r where
  toFun f := ⟨fun g ↦ f.val g • z,by
    constructor
    · intro b g
      simp only [f.property.1 b g,map_smul,h b,smul_smul,mul_comm]
    · exact Filter.Eventually.mono f.property.2 fun a ha g ↦ congrArg (· • z) (ha g)⟩
  map_add' x y := Subtype.ext (funext fun g ↦ add_smul (x.val g) (y.val g) z)
  map_smul' c x := Subtype.ext (funext fun g ↦ smul_smul c (x.val g) z |>.symm)

omit [IsTopologicalGroup G] in
theorem includeLine_injective (h : ∀ b, r b z = η b • z) (hz : z ≠ 0) :
    Function.Injective (includeLine h) := by
  intro f g he
  apply Subtype.ext
  funext x
  have ht : f.val x • z = g.val x • z :=
    congrArg (fun y : smoothVectors r ↦ y.val x) he
  rw [← sub_eq_zero,← sub_smul,smul_eq_zero] at ht
  exact sub_eq_zero.mp (ht.resolve_right hz)

theorem includeLine_equivariant (h : ∀ b, r b z = η b • z) (g : G) (x : Series.induced η) :
    includeLine h (Series.action η g x) = translate r g (includeLine h x) := rfl

end DiagonalLevi
end BUFM.Jacquet.Parabolic

end
end


-- Positive.AnInducedFunctionForTheFullGroupIsDeterminedAtOne
section


/-! # Evaluation at the identity for a full parabolic -/
noncomputable section
namespace BUFM.Jacquet.Parabolic
open Module LinearMap
open scoped TensorProduct Multiplicative
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 420000
variable {G F V W Δ : Type u} [Group G] [Field F] [Group Δ]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {K B P : Subgroup G} {A : CompactModule F Δ} {T : CompactModule F K}

open Topology Filter
variable [TopologicalSpace G] [IsTopologicalGroup G] {ρ : P →* Module.End F V}


namespace SingleBlock

def evaluate (X : Submodule F (smoothVectors ρ)) : X →ₗ[F] V where
  toFun x := x.val.val 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [IsTopologicalGroup G] in
theorem injective (h : ∀ g, g ∈ P) (X : Submodule F (smoothVectors ρ)) :
    Function.Injective (evaluate X) := by
  intro x y e
  apply Subtype.ext
  apply Subtype.ext
  funext g
  exact (eval_rule x.val ⟨g,h g⟩).trans
    ((congrArg (ρ ⟨g,h g⟩) e).trans (eval_rule y.val ⟨g,h g⟩).symm)

theorem act {X : Submodule F (smoothVectors ρ)} (u : Preserved (translate ρ) X)
    (g : G) (h : g ∈ P) (x : X) :
    evaluate X (u.subaction g x) = ρ ⟨g,h⟩ (evaluate X x) := by
  change x.val.val (1*g) = ρ ⟨g,h⟩ (x.val.val 1)
  rw [one_mul]
  exact eval_rule x.val ⟨g,h⟩

end SingleBlock
end BUFM.Jacquet.Parabolic

end
end


-- Positive.InducingAnEquivalenceOfTheRepresentationsOfAParabolic
section


/-! # Inducing intertwining operators by pointwise composition -/
noncomputable section
namespace BUFM.Jacquet.Parabolic
open Module LinearMap
open scoped TensorProduct
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 420000
variable {G F V W Δ : Type u} [Group G] [Field F] [Group Δ]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {K B P : Subgroup G} {A : CompactModule F Δ} {T : CompactModule F K}

open Topology Filter
variable [TopologicalSpace G] [IsTopologicalGroup G] {ρ : P →* Module.End F V}


variable {τ : P →* Module.End F W} (e : V ≃ₗ[F] W)
    (h : ∀ g x, e (ρ g x) = τ g (e x))

def onSections (h : ∀ g x, e (ρ g x) = τ g (e x)) :
    smoothVectors ρ →ₗ[F] smoothVectors τ where
  toFun x := ⟨fun g ↦ e (x.val g),fun p g ↦
    (congrArg e (x.prop.1 p g)).trans (h _ _),by
      filter_upwards [x.prop.2] with a ha using fun g ↦ congrArg e (ha g)⟩
  map_add' x y := Subtype.ext (funext fun g ↦ map_add e (x.val g) (y.val g))
  map_smul' a x := Subtype.ext (funext fun g ↦ e.map_smul a (x.val g))

include h
omit [IsTopologicalGroup G] in
theorem sections_onto : Function.Surjective (onSections e h) := by
  have hs : ∀ g y, e.symm (τ g y) = ρ g (e.symm y) := by
    intro g y
    apply e.injective
    rw [e.apply_symm_apply,h,e.apply_symm_apply]
  exact fun y ↦ ⟨onSections e.symm hs y,
    Subtype.ext (funext fun g ↦ e.apply_symm_apply (y.val g))⟩

theorem sections_intertwine (g : G) (x : smoothVectors ρ) :
    onSections e h (translate ρ g x) = translate τ g (onSections e h x) := rfl

end BUFM.Jacquet.Parabolic

end
end


-- Positive.AnInducedSubquotientAfterChangingTheInducingSpace
section


/-! # Induced subquotients after an isomorphism of the inducing representation -/
noncomputable section
namespace BUFM.Jacquet.Parabolic
open Module LinearMap
open scoped TensorProduct
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 420000
variable {G F V W Δ : Type u} [Group G] [Field F] [Group Δ]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {K B P : Subgroup G} {A : CompactModule F Δ} {T : CompactModule F K}

open Topology Filter
variable [TopologicalSpace G] [IsTopologicalGroup G] {ρ : P →* Module.End F V}


variable {τ : P →* Module.End F W} {Z : Type u} [AddCommGroup Z] [Module F Z]
    {r : G →* Module.End F Z}

theorem move_subquotient (e : V ≃ₗ[F] W) (h : ∀ g x, e (ρ g x) = τ g (e x))
    (X : Submodule F (smoothVectors ρ)) (hx : Preserved (translate ρ) X)
    (f : X →ₗ[F] Z) (hf : Function.Surjective f)
    (he : ∀ g x, f (hx.subaction g x) = r g (f x)) :
    ∃ (Y : Submodule F (smoothVectors τ)) (hy : Preserved (translate τ) Y)
      (q : Y →ₗ[F] Z), Function.Surjective q ∧ ∀ g y, q (hy.subaction g y) = r g (q y) := by
  have hs : ∀ g y, e.symm (τ g y) = ρ g (e.symm y) := by
    intro g y
    apply e.injective
    rw [e.apply_symm_apply,h,e.apply_symm_apply]
  let t := onSections e.symm hs
  let Y := X.comap t
  have hy : Preserved (translate τ) Y := by
    intro g y hY
    exact hx g (t y) hY
  have ht : Function.Surjective (t.submoduleComap X) := by
    intro x
    obtain ⟨y,hY⟩ := sections_onto e.symm hs x.val
    exact ⟨⟨y,show t y ∈ X from hY.symm ▸ x.prop⟩,Subtype.ext hY⟩
  exact ⟨Y,hy,f.comp (t.submoduleComap X),hf.comp ht,fun g y ↦ he g (t.submoduleComap X y)⟩

end BUFM.Jacquet.Parabolic

end
end


-- Positive.FromANonzeroSubquotientOfASimpleRepresentationToAnEquivalence
section


/-! # A nonzero subquotient of an irreducible module and the actual intertwiner -/
noncomputable section
namespace BUFM.Jacquet.Parabolic
open Module LinearMap
open scoped TensorProduct Multiplicative
universe u
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 420000

namespace SingleBlock
variable {F G H V W U : Type u} [Field F] [Group G] [Group H] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [AddCommGroup U] [Module F U]
    {r : H →* Module.End F V} {s : G →* Module.End F W} {t : G →* Module.End F U}

theorem compare [Nontrivial W] (e : G ≃* H) (t : G →* Module.End F U)
    (simple : ∀ X : Submodule F V, (∀ g, ∀ v ∈ X, r g v ∈ X) → X = ⊥ ∨ X = ⊤)
    (i : U →ₗ[F] V) (hi : Function.Injective i) (a : ∀ g x, i (t g x) = r (e g) (i x))
    (p : U →ₗ[F] W) (hp : Function.Surjective p) (b : ∀ g x, p (t g x) = s g (p x)) :
    ∃ f : W ≃ₗ[F] V, ∀ g x, f (s g x) = r (e g) (f x) := by
  obtain ⟨w,hw⟩ := exists_ne (0 : W)
  obtain ⟨u,rfl⟩ := hp w
  have hn : i u ≠ 0 := fun h ↦ hw (by rw [hi (h.trans (map_zero i).symm),map_zero])
  have hs : Function.Surjective i := by
    apply LinearMap.range_eq_top.mp
    refine (simple (range i) ?_).resolve_left (fun h ↦ hn ?_)
    · rintro g _ ⟨x,rfl⟩
      obtain ⟨g,rfl⟩ := e.surjective g
      exact ⟨_,a g x⟩
    · have hu : i u ∈ range i := ⟨u,rfl⟩
      rw [h] at hu
      exact (Submodule.mem_bot F).mp hu
  have hi' : Function.Injective p := by
    have hk : (ker p).map i = ⊥ := by
      refine (simple _ ?_).resolve_right (fun h ↦ ?_)
      · rintro g _ ⟨x,hx,rfl⟩
        obtain ⟨g,rfl⟩ := e.surjective g
        refine ⟨t g x,?_,a g x⟩
        change p x = 0 at hx
        change p (t g x) = 0
        rw [b,hx,map_zero]
      · obtain ⟨x,hx,he⟩ := (show i u ∈ (ker p).map i by rw [h]; exact Submodule.mem_top)
        exact hw (by rw [← hi he]; exact mem_ker.mp hx)
    apply LinearMap.ker_eq_bot.mp
    refine eq_bot_iff.mpr (fun x hx ↦ (Submodule.mem_bot F).mpr (hi ?_))
    have hy : i x ∈ (ker p).map i := ⟨_,hx,rfl⟩
    rw [hk] at hy
    exact ((Submodule.mem_bot F).mp hy).trans (map_zero i).symm
  let P := LinearEquiv.ofBijective p ⟨hi',hp⟩
  let L := LinearEquiv.ofBijective i ⟨hi,hs⟩
  refine ⟨P.symm.trans L,fun g x ↦ ?_⟩
  obtain ⟨y,rfl⟩ := hp x
  rw [← b]
  change i (P.symm (P (t g y))) = r (e g) (i (P.symm (P y)))
  rw [P.symm_apply_apply,P.symm_apply_apply,a]

end SingleBlock
end BUFM.Jacquet.Parabolic

end
end
