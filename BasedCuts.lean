import Lean
import Verify
import CoreBatch10930






/-! # Based analytic meridians with the prescribed path to the zero section -/

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
open scoped TensorProduct Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open IntegralLine Filter Topology Analytic
universe u v
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 390000
namespace ComplexPoints
variable {K : Type u} [Field K] [NumberField K] {m : ℕ} [NeZero m]
    {U : Base K m} {B D : CoverOn U}
    {E : Type u} [Field E] [Algebra K E] [FiniteDimensional K E]

namespace Compass
open Analytic.Radial Real
open scoped ComplexConjugate

def angle (m : ℕ) : ℝ := 2 * π / m
def unit (m : ℕ) : ℂ := Complex.exp (angle m * Complex.I)
def ray (m : ℕ) (i : RootIndex.{u} m) := unit m ^ i.down.val

theorem primitive (m : ℕ) [NeZero m] : IsPrimitiveRoot (unit m) m := by
  unfold unit angle
  rw [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat,
    Complex.ofReal_natCast,div_mul_eq_mul_div]
  exact Complex.isPrimitiveRoot_exp _ (NeZero.ne m)

theorem norm_unit (m : ℕ) : ‖unit m‖ = 1 := by
  simp [unit,Complex.norm_exp]

theorem separated (m : ℕ) [NeZero m] : Points (ray.{u} m) := by
  refine ⟨fun a b h ↦ ULift.ext a b ?_,fun i ↦ ?_⟩
  · have e := (primitive m).pow_inj a.down.val_lt b.down.val_lt h
    simpa only [ZMod.natCast_zmod_val] using congrArg (Nat.cast : ℕ → ZMod m) e
  · rw [ray,norm_pow,norm_unit,one_pow]

theorem roots (m : ℕ) [NeZero m] (i : RootIndex.{u} m) : ray m i ^ m = 1 := by
  rw [ray,← pow_mul,mul_comm,pow_mul,(primitive m).pow_eq_one,one_pow]

theorem compose (i j : ZMod m) :
    ray.{u} m ⟨i+j⟩ = ray.{u} m ⟨i⟩ * ray.{u} m ⟨j⟩ := by
  simp only [ray,ZMod.val_add,← pow_add]
  conv => rhs; rw [← Nat.mod_add_div (i.val + j.val) m,pow_add,pow_mul,
    (primitive m).pow_eq_one,one_pow,mul_one]

theorem next (m : ℕ) [NeZero m] (i : ZMod m) :
    ray.{u} m ⟨i+1⟩ / ray.{u} m ⟨i⟩ = unit m := by
  rw [compose,mul_div_cancel_left₀ _ ((separated m).nz _)]
  change unit m ^ (1 : ZMod m).val = unit m
  rw [ZMod.val_one_eq_one_mod]
  conv => rhs; rw [← pow_one (unit m),← Nat.mod_add_div 1 m,pow_add,pow_mul,
    (primitive m).pow_eq_one,one_pow,mul_one]

theorem angle_pos (m : ℕ) [NeZero m] : 0 < angle m :=
  div_pos (mul_pos two_pos pi_pos) (Nat.cast_pos.mpr (NeZero.pos m))

theorem angle_lt (h : 2 < m) : angle m < π := by
  rw [angle,div_lt_iff₀ (Nat.cast_pos.mpr (NeZero.pos m)),mul_comm π]
  exact mul_lt_mul_of_pos_right (by exact_mod_cast h) pi_pos

theorem up (h : 2 < m) : 0 < (unit m).im := by
  simpa [unit,Complex.exp_im] using sin_pos_of_pos_of_lt_pi (angle_pos m) (angle_lt h)

omit [NeZero m] in
theorem real_power (n : ℕ) : (unit m ^ n).re = cos (n * angle m) := by
  rw [unit,← Complex.exp_nat_mul,← mul_assoc,← Complex.ofReal_natCast,
    ← Complex.ofReal_mul,Complex.exp_re]
  simp

theorem cosine {θ : ℝ} (h : angle m ≤ θ) (k : angle m ≤ 2*π - θ) :
    cos θ ≤ cos (angle m) := by
  rcases le_total θ π with h'|h'
  · exact cos_le_cos_of_nonneg_of_le_pi (angle_pos m).le h' h
  rw [← cos_two_pi_sub θ]
  exact cos_le_cos_of_nonneg_of_le_pi (angle_pos m).le (by linarith) k

theorem nearest (i j : RootIndex.{u} m) (h : i ≠ j) :
    (ray m i / ray m j).re ≤ (unit m).re := by
  let d := i.down - j.down
  have hd : d ≠ 0 := sub_ne_zero.mpr fun t ↦ h (ULift.ext i j t)
  have he : ray m i / ray m j = ray.{u} m ⟨d⟩ := by
    rw [div_eq_iff ((separated m).nz _),← compose,sub_add_cancel]
  rw [he,ray,real_power]
  change cos (d.val * angle m) ≤ _
  have h₀ : (unit m).re = cos (angle m) := by simp [unit,Complex.exp_re]
  rw [h₀]
  apply cosine
  · have h' : 1 ≤ d.val := Nat.one_le_iff_ne_zero.mpr (fun hx ↦ hd ((ZMod.val_eq_zero d).mp hx))
    exact le_mul_of_one_le_left (angle_pos m).le (by exact_mod_cast h')
  · have h' : (d.val : ℝ) + 1 ≤ m := by exact_mod_cast d.val_lt
    have hu : (m : ℝ) * angle m = 2 * π := by
      rw [angle,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne m))]
    have t := mul_le_mul_of_nonneg_right h' (angle_pos m).le
    rw [hu,add_mul,one_mul] at t
    exact le_sub_iff_add_le.mpr ((add_comm _ _).trans_le t)

theorem gap (h : 2 < m) : 0 < 1 + (unit m).re := by
  have t := cos_lt_cos_of_nonneg_of_le_pi (angle_pos m).le le_rfl (angle_lt h)
  rw [cos_pi] at t
  have e : (unit m).re = cos (angle m) := by simp [unit,Complex.exp_re]
  rw [e]
  linarith

/-- A point far out on a prescribed ray can be chosen transcendental
over any fixed countable algebraically closed field. -/
theorem choose_scale {F : Type u} [Field F] [IsAlgClosed F] [Countable F]
    (b : F →+* ℂ) {c : ℂ} (hc : c ≠ 0) {r : ℝ} (hr : 0 < r) :
    ∃ T : ℝ, 0 < T ∧ 1 < T*r ∧ Function.Injective (Polynomial.eval₂RingHom b (T • c)) := by
  let f (x : ℝ) := (Real.exp x + 1/r) • c
  have hf : Function.Injective f := by
    intro x y h
    simp only [f,Complex.real_smul] at h
    exact exp_injective (add_right_cancel (Complex.ofReal_injective (mul_right_cancel₀ hc h)))
  obtain ⟨x,hx⟩ : ∃ x, f x ∉ Set.range b := by
    by_contra! h
    exact Set.not_countable_univ (((Set.countable_range b).preimage hf).mono (fun x _ ↦ h x))
  refine ⟨Real.exp x + 1/r,add_pos (exp_pos x) (div_pos one_pos hr),
    (div_lt_iff₀ hr).mp (lt_add_of_pos_left _ (exp_pos _)),?_⟩
  letI := b.toAlgebra
  suffices h : Transcendental F (f x) from transcendental_iff_injective.mp h
  intro h
  let C := integralClosure F ℂ
  haveI : Algebra.IsIntegral F C := ⟨fun a ↦ integralClosure.isIntegral a⟩
  obtain ⟨a,ha⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral
    (k:=F) (K:=C)).2 ⟨f x,h.isIntegral⟩
  exact hx ⟨a,congrArg Subtype.val ha⟩

end Compass
end ComplexPoints
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
end

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
open scoped TensorProduct Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open IntegralLine Filter Topology Analytic
universe u v
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 390000
namespace ComplexPoints
variable {K : Type u} [Field K] [NumberField K] {m : ℕ} [NeZero m]
    {U : Base K m} {B D : CoverOn U}
    {E : Type u} [Field E] [Algebra K E] [FiniteDimensional K E]

namespace Compass
open Analytic.Radial Real
open scoped ComplexConjugate

theorem prolong {R : Type u} [CommRing R] {F : Type u} [Field F]
    (p : R →+* F) (hp : Function.Injective p)
    (ha : letI := p.toAlgebra; Algebra.IsAlgebraic R F)
    (q : R →+* ℂ) (hq : Function.Injective q) : ∃ j : F →+* ℂ, ∀ a, j (p a) = q a := by
  letI := p.toAlgebra
  letI := q.toAlgebra
  haveI : FaithfulSMul R F := by rw [faithfulSMul_iff_algebraMap_injective]; exact hp
  haveI : FaithfulSMul R ℂ := by rw [faithfulSMul_iff_algebraMap_injective]; exact hq
  haveI := NoZeroSMulDivisors.trans_faithfulSMul R F F
  haveI := NoZeroSMulDivisors.trans_faithfulSMul R ℂ ℂ
  haveI : Algebra.IsAlgebraic R F := ha
  let t : F →ₐ[R] ℂ := IsAlgClosed.lift
  exact ⟨t.toRingHom,t.commutes⟩

open Polynomial
theorem extend_point (U : Base K m) (b : AlgebraicClosure K →+* ℂ) {z : ℂ}
    (hz : Function.Injective (eval₂RingHom b z)) :
    ∃ j : U.Ω →+* ℂ, (∀ a, j (U.embed a) = b a) ∧ location (U:=U) j = z := by
  let p := eval₂RingHom U.embed (IntegralLine.coord U)
  let q := mapRingHom (algebraMap K (AlgebraicClosure K))
  have he : polynomial U = p.comp q := by
    apply Polynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply]
      simp only [q,p,coe_mapRingHom,map_C,coe_eval₂RingHom,eval₂_C]
      exact (agrees_base U a).symm
    · rw [RingHom.comp_apply]
      simp only [q,p,coe_mapRingHom,map_X,coe_eval₂RingHom,eval₂_X]
      rfl
  have ha : letI := p.toAlgebra; Algebra.IsAlgebraic (AlgebraicClosure K)[X] U.Ω := by
    letI := p.toAlgebra
    letI := q.toAlgebra
    letI := (polynomial U).toAlgebra
    haveI : IsScalarTower K[X] (AlgebraicClosure K)[X] U.Ω := IsScalarTower.of_algebraMap_eq' he
    haveI : Algebra.IsAlgebraic K[X] U.Ω := algebraic_poly U
    exact Algebra.IsAlgebraic.extendScalars (R:=K[X])
      (Polynomial.map_injective _ (algebraMap K (AlgebraicClosure K)).injective)
  obtain ⟨j,hj⟩ := prolong p (closed_injective U) ha _ hz
  refine ⟨j,fun a ↦ ?_,?_⟩
  · simpa only [p,coe_eval₂RingHom,eval₂_C] using hj (C a)
  · simpa only [p,coe_eval₂RingHom,eval₂_X] using hj X

def axis (m : ℕ) := ray.{0} m ⟨0-1⟩ + ray.{0} m ⟨0⟩

theorem axis_ratio (m : ℕ) [NeZero m] :
    axis m / ray.{u} m ⟨0-1⟩ = 1 + unit m := by
  have h := next.{u} m (0-1)
  rw [sub_add_cancel] at h
  change (ray.{u} m ⟨0-1⟩ + ray.{u} m ⟨0⟩) / _ = _
  rw [add_div,div_self ((separated m).nz _),h]

theorem axis_ne (h : 2 < m) : axis m ≠ 0 := by
  intro he
  have e := axis_ratio.{0} m
  rw [he,zero_div] at e
  have hs := congrArg Complex.im e
  rw [Complex.zero_im,Complex.add_im,Complex.one_im,zero_add] at hs
  exact (up h).ne hs

theorem avoids (h : 2 < m) {T : ℝ} (ht : 0 < T) (hf : 1 < T * (1 + (unit m).re)) :
    T • axis m ∈ Radial.slit (ray.{u} m) := by
  let i : RootIndex.{u} m := ⟨0-1⟩
  have e : T • axis m / ray m i = T • (1 + unit m) := by
    rw [smul_div_assoc,axis_ratio]
  have t : (T • axis m / ray m i).re = T * (1 + (unit m).re) := by
    rw [e,Complex.smul_re,smul_eq_mul,Complex.add_re,Complex.one_re]
  refine Front.slit (i:=i) (separated m) ⟨t.symm ▸ hf,?_⟩ ?_
  · intro j
    by_cases hx : i = j
    · rw [hx]
    have h₁ : (ray.{u} m ⟨0⟩ / ray m j).re ≤ 1 := by
      apply (Complex.re_le_norm _).trans
      rw [norm_div,(separated m).2,(separated m).2,div_one]
    rw [t]
    change (T • (ray m i + ray m ⟨0⟩) / _).re ≤ _
    rw [smul_div_assoc,add_div,Complex.smul_re,smul_eq_mul,Complex.add_re,add_comm]
    exact mul_le_mul_of_nonneg_left (add_le_add h₁ (nearest i j hx)) ht.le
  · rw [e,Complex.smul_im,smul_eq_mul,Complex.add_im,Complex.one_im,zero_add]
    exact (mul_pos ht (up h)).ne'

open Polynomial
structure Position (b : AlgebraicClosure K →+* ℂ) (m : ℕ) [NeZero m] where
  j : (chosen K m).Ω →+* ℂ
  over : ∀ x, j ((chosen K m).embed x) = b x
  T : ℝ
  positive : 0 < T
  large : 1 < T * (1 + (unit m).re)
  place : location (U:=chosen K m) j = T • axis m

theorem exists_position (b : AlgebraicClosure K →+* ℂ) (h : 2 < m) :
    Nonempty (Position b m) := by
  haveI : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) := Algebra.IsAlgebraic.trans ℚ K _
  haveI : Countable (AlgebraicClosure K) := by
    rw [← Set.countable_univ_iff]
    haveI : Countable ℚ[X] := Function.Injective.countable
      ((Finsupp.graph_injective ℕ ℚ).comp Polynomial.toFinsupp_injective)
    apply (Set.countable_iUnion (fun p : ℚ[X] ↦
      (p.aroots (AlgebraicClosure K)).toFinset.countable_toSet)).mono
    intro x _
    refine Set.mem_iUnion.mpr ⟨minpoly ℚ x,?_⟩
    have hx := (Algebra.IsAlgebraic.isAlgebraic (R:=ℚ) x).isIntegral
    exact Multiset.mem_toFinset.mpr (mem_aroots.mpr ⟨minpoly.ne_zero hx,minpoly.aeval _ _⟩)
  obtain ⟨T,ht,hf,hx⟩ := choose_scale b (axis_ne h) (gap h)
  obtain ⟨j,hb,hj⟩ := extend_point (chosen K m) b hx
  exact ⟨⟨j,hb,T,ht,hf,hj⟩⟩

variable {b : AlgebraicClosure K →+* ℂ}

abbrev baseMap (b : AlgebraicClosure K →+* ℂ) := b.comp (algebraMap K (AlgebraicClosure K))

structure AnalyticAt (b : AlgebraicClosure K →+* ℂ) (m : ℕ) [NeZero m] : Prop where
  covers : ∀ B : CoverOn (chosen K m),
    IsCoveringMap (Point.project (B:=B) (b:=baseMap b) (roots m))
  clopen : ∀ B : CoverOn (chosen K m), Algebraizes (baseMap b) B

namespace Position
variable (q : Position b m) (s : AnalyticAt b m) (h : 2 < m)

omit [NumberField K] in
theorem ground_eq : ground (U:=chosen K m) q.j = baseMap b := by
  apply RingHom.ext
  intro a
  exact (ComplexPoints.restrict (U:=chosen K m) q.j
    (AlgHom.id K (AlgebraicClosure K)) a).symm.trans (q.over _)

def view : Comparison K m where
  ζ := ray m
  separated := separated m
  roots := roots m
  j := q.j
  slit := by rw [q.place]; exact avoids h q.positive q.large
  covers B := by rw [q.ground_eq]; exact s.covers B
  clopen B := by rw [q.ground_eq]; exact s.clopen B

def ordered : (q.view s h).Oriented where
  ξ := unit m
  pos := up h
  next := next.{u} m
  nearest := nearest
  T := q.T
  scale := q.positive
  far := q.large
  at_zero := q.place.symm
end Position

end Compass
end ComplexPoints
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
end

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
open scoped TensorProduct Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open IntegralLine Filter Topology Analytic
universe u v
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 390000
namespace ComplexPoints
variable {K : Type u} [Field K] [NumberField K] {m : ℕ} [NeZero m]
    {U : Base K m} {B D : CoverOn U}
    {E : Type u} [Field E] [Algebra K E] [FiniteDimensional K E]

namespace Comparison
variable (H : Comparison K m) {B D : CoverOn (chosen K m)}

variable (P : PointedLine K m)

def marked (x : (fibre (chosen K m)).obj B) :
    Cuts.Fibre (Point.project (B:=B) (b:=H.b) H.roots) 0 := by
  let a := (B.coordinate (initial K m) (P.paths.zero.atPoint B x))
  let z : Point H.b B := {
    value := (H.j.comp (chosen K m).embed).comp a.val.toRingHom
    over c := by
      change H.j ((chosen K m).embed (a.val (algebraMap K B.A c))) = _
      rw [a.val.commutes]
      exact ComplexPoints.restrict H.j (AlgHom.id K (AlgebraicClosure K)) c }
  refine ⟨z,?_⟩
  change H.j ((chosen K m).embed (a.val
    (algebraMap (chosen K m).R B.A (parameter (chosen K m))))) = 0
  rw [parameter,a.prop,map_zero,map_zero,map_zero]

theorem marked_val (x : (fibre (chosen K m)).obj B) (a : B.A) :
    (H.marked P x).val.value a =
      H.j ((chosen K m).embed (P.paths.zero.atPoint B x a)) := rfl

def shift (B : CoverOn (chosen K m)) : Equiv.Perm ((fibre (chosen K m)).obj B) :=
  Equiv.ofBijective (fun x ↦ (H.origin B).symm (H.marked P x))
    (Finite.injective_iff_bijective.mp (by
      intro x y e
      have h := (H.origin B).symm.injective e
      apply (P.paths.zero.atPoint B).injective
      letI := ((chosen K m).evaluate (initial K m)).toRingHom.toAlgebra
      apply AlgHom.ext
      intro a
      exact (chosen K m).embed.injective (H.j.injective (congrArg (fun t ↦ t.val.value a) h))))

theorem moved_origin (x : (fibre (chosen K m)).obj B) :
    H.origin B (H.shift P B x) = H.marked P x := (H.origin B).apply_symm_apply _

theorem shift_natural (f : B ⟶ D) (x : (fibre (chosen K m)).obj B) :
    H.shift P D ((fibre (chosen K m)).map f x) =
      (fibre (chosen K m)).map f (H.shift P B x) := by
  apply (H.origin D).injective
  apply Subtype.ext
  rw [H.moved_origin,← H.send_origin,H.moved_origin]
  apply Point.ext
  intro a
  rw [H.marked_val,P.paths.zero.natural]
  rfl

def changeOfPath : Aut (fibre (chosen K m)) :=
  NatIso.ofComponents (fun B ↦ FintypeCat.equivEquivIso (H.shift P B))
    (by intro B D f; exact funext (H.shift_natural P f))

theorem lift_change :
    ∃ σ : (chosen K m).Ω ≃ₐ[(chosen K m).R] (chosen K m).Ω,
      ∀ (B : CoverOn (chosen K m)) (x : (fibre (chosen K m)).obj B) a,
        σ (x.down a) = (H.shift P B x).down a := by
  let g := P.identify.symm (H.changeOfPath P)
  let E := P.equivalence GenericSets.affine_sites
  obtain ⟨σ,hσ⟩ := E.realize g
  refine ⟨σ,fun B x a ↦ ?_⟩
  let z := (P.paths.fromZero B).symm x
  have h := E.agrees_all hσ B z a
  change σ (Equiv.ulift (P.paths.fromZero B z) a) =
    Equiv.ulift (P.paths.fromZero B
      (pullback (fibre (chosen K m)) P.identify (P.paths.fromZero B) g z)) a at h
  rw [transform,show P.paths.fromZero B z = x from (P.paths.fromZero B).apply_symm_apply x,
    show P.identify g = H.changeOfPath P from P.identify.apply_symm_apply _] at h
  exact h

theorem steady {X : Type v} [TopologicalSpace X] [PreconnectedSpace X]
    {f : X → ℂ} (hf : Continuous f) (h : (Set.range f).Finite) (x y : X) : f x = f y := by
  haveI := h.fintype
  haveI : DiscreteTopology (Set.range f) := inferInstance
  let g : X → Set.range f := fun x ↦ ⟨f x,Set.mem_range_self x⟩
  have hg : Continuous g := hf.subtype_mk _
  have e : g x = g y := (isPreconnected_range hg).subsingleton
    (Set.mem_range_self x) (Set.mem_range_self y)
  exact congrArg Subtype.val e

theorem constant_section (x : (fibre (chosen K m)).obj (constant (chosen K m) E)) (a : E) :
    (H.origin _ x).val.value (1 ⊗ₜ[K] a) = H.j (x.down (1 ⊗ₜ[K] a)) := by
  letI := H.b.toAlgebra
  let B := constant (chosen K m) E
  let r : E →ₐ[K] ((chosen K m).R ⊗[K] E) := Algebra.TensorProduct.includeRight
  let i : E →ₐ[K] B.A := ⟨r.toRingHom,by
    intro t
    exact (r.commutes t).trans (IsScalarTower.algebraMap_apply K (chosen K m).R
      ((chosen K m).R ⊗[K] E) t)⟩
  let f (t : ↥(Radial.slit H.ζ)) := ((H.sections B x).f t).value (1 ⊗ₜ[K] a)
  have hf : Continuous f := (Point.at_element _).comp (H.sections B x).f.continuous
  have h : (Set.range f).Finite := by
    apply (Set.finite_range (fun u : E →ₐ[K] ℂ ↦ u a)).subset
    rintro _ ⟨t,rfl⟩
    exact ⟨((H.sections B x).f t).asHom.comp i,rfl⟩
  haveI : SimplyConnectedSpace (Radial.slit H.ζ) := H.separated.cuts.main.simply
  have e := steady hf h ⟨_,H.separated.cuts.base⟩ ⟨_,H.slit⟩
  dsimp only [f] at e
  rw [H.section_generic] at e
  exact e

open IntermediateField
open scoped IntermediateField
attribute [local instance] generatorFinite

theorem shift_constants
    {σ : (chosen K m).Ω ≃ₐ[(chosen K m).R] (chosen K m).Ω}
    (hσ : ∀ (B : CoverOn (chosen K m)) (x : (fibre (chosen K m)).obj B) a,
      σ (x.down a) = (H.shift P B x).down a) (a : AlgebraicClosure K) :
    σ ((chosen K m).embed a) = (chosen K m).embed a := by
  let T := K⟮a⟯
  let t : T := ⟨a,mem_adjoin_simple_self K a⟩
  let B := constant (chosen K m) T
  let x := chart (chosen K m) T T.val
  have e : x.down (1 ⊗ₜ[K] t) = (chosen K m).embed a :=
    common_apply (U:=chosen K m) T.val t
  apply H.j.injective
  rw [← e,hσ,← H.constant_section,H.moved_origin,H.marked_val,e]
  exact congrArg (fun y ↦ H.j ((chosen K m).embed y))
    (P.paths.compatible (selfView K) 0 (initial K m) T T.val t)

end Comparison
end ComplexPoints
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
end

noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
open scoped TensorProduct Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open IntegralLine Filter Topology Analytic
universe u v
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 390000
namespace ComplexPoints
variable {K : Type u} [Field K] [NumberField K] {m : ℕ} [NeZero m]
    {U : Base K m} {B D : CoverOn U}
    {E : Type u} [Field E] [Algebra K E] [FiniteDimensional K E]

namespace Compass
open Analytic.Radial Real
open scoped ComplexConjugate

variable {b : AlgebraicClosure K →+* ℂ} {B : CoverOn (chosen K m)}
    (P : PointedLine K m) (s : AnalyticAt b m) (h : 2 < m)

omit [NumberField K] in
theorem same_sheet {c d : K →+* ℂ} (e : c = d)
    (hc : IsCoveringMap (Point.project (B:=B) (b:=c) (roots m)))
    {f : Sheet (Point.project (B:=B) (b:=c) (roots m)) (Radial.slit (ray m))}
    {g : Sheet (Point.project (B:=B) (b:=d) (roots m)) (Radial.slit (ray m))}
    {z w : ↥(Radial.slit (ray.{u} m))}
    (hf : ∀ a, (f.f z).value a = (g.f w).value a) (t : ↥(Radial.slit (ray.{u} m))) (a : B.A) :
    (f.f t).value a = (g.f t).value a := by
  subst d
  have e := Sheet.unique hc (separated m).cuts.main f g (Point.ext hf)
  rw [e]

def BasedAt (q : Position b m) : Prop :=
  ∀ (B : CoverOn (chosen K m)) (x : (fibre (chosen K m)).obj B) (a : B.A),
    ((q.view s h).origin B x).val.value a = b (P.paths.zero.atPoint B x a)

theorem same_origin (q r : Position b m) (x y : (fibre (chosen K m)).obj B)
    (e : ∀ a, q.j (x.down a) = r.j (y.down a)) (a : B.A) :
    ((q.view s h).origin B x).val.value a = ((r.view s h).origin B y).val.value a := by
  let H := q.view s h
  let H' := r.view s h
  have he : H.b = H'.b := q.ground_eq.trans r.ground_eq.symm
  refine same_sheet (B:=B) he (H.covers B) (f:=H.sections B x) (g:=H'.sections B y)
    (z:=⟨_,H.slit⟩) (w:=⟨_,H'.slit⟩) ?_ ⟨0,(separated m).cuts.base⟩ a
  intro c
  refine (congrArg (fun t ↦ t.value c) (H.section_generic x)).trans ?_
  exact (e c).trans (congrArg (fun t ↦ t.value c) (H'.section_generic y)).symm

theorem realizes_zero : ∃ q : Position b m, BasedAt P s h q := by
  obtain ⟨r⟩ := exists_position b h
  let H := r.view s h
  obtain ⟨σ,hσ⟩ := H.lift_change P
  let q : Position b m := {
    r with
    j := r.j.comp σ.toRingEquiv.toRingHom
    over := fun x ↦ (congrArg r.j (H.shift_constants P hσ x)).trans (r.over x)
    place := (congrArg r.j (σ.commutes (parameter (chosen K m)))).trans r.place }
  refine ⟨q,fun B x a ↦ ?_⟩
  have he := same_origin s h q r x (H.shift P B x) (fun u ↦ congrArg r.j (hσ B x u)) a
  change _ = (H.origin B (H.shift P B x)).val.value a at he
  rw [H.moved_origin,H.marked_val] at he
  exact he.trans (r.over _)

def position : Position b m := (realizes_zero P s h).choose
theorem positioned : BasedAt P s h (position P s h) := (realizes_zero P s h).choose_spec
def standard : Comparison K m := (position P s h).view s h
def oriented : (standard P s h).Oriented := (position P s h).ordered s h

end Compass
end ComplexPoints
end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.Meridians
end

noncomputable section
namespace BUFM.PositiveBG.RealCohomology
open Matrix Module IsLocalRing Reduction Primes SinglePlace Dwork.DualPair.Integral
open Dwork.DualPair.Integral.Diagonal Dwork.Correction Coefficient Middle Mirror
open AtCoefficient Control.Adeles.Pieces Sheaf
open scoped Classical
universe u
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 470000
variable {K ι Γ : Type u} [Field K] [Fintype ι] [LinearOrder ι]
    [Group Γ] [TopologicalSpace Γ] {π : Γ →* GK K}
    {p m : ℕ} [Fact p.Prime] [NeZero m] {V : Curves.Valuation.{u} p}
namespace IntegralPencil
open Completions Specialization SingleBlock OrderedFlag CutAt Reduction.Avoidance
    Dwork.Binary AuxiliaryPrime Isometries GoodPencil RelativeFrobenius
open Crystalline PlaceRing OrdinaryGrading
variable {C : Betti m K} {ω : AlgebraicClosure K}
    {G : Loops C π}
open CharacterPair

variable {B : RationalTheory.{u}} {A : ReciprocitySystem.{u}}

open Descent SinglePlace.BaseChange.Satake.Cuspidal.LocalWD

open CharacterPair.CyclicCover

open BUFM.PositiveBG.Based
variable {U : Circles C π} {Z : LinePaths π m}

open LinePaths.GeometricLine.Base.GeometricPoint

open PlaceRing.DirectArtin

open Descent.ProjectiveBetti

open Meridians

inductive EvenOriented (P : ReciprocitySystem.{u}) (s₀ : AllPoints.{u}) (M : Rational.Models)
    (m : ℕ) [NeZero m] (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m)
    (he : Even (Fintype.card ι)) : Prop
  | sheaves
    (Y : Reversal m K) (j : AlgebraicClosure K →+* ℂ)
    (s₁ : ComplexPoints.Compass.AnalyticAt j m) (b : ZMod m → GL Y.betti.W ℤ)
    {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
    (hd : Circles.BettiTurns (Y.ranked hω) (alongCuts (s₀.line K m) (ComplexPoints.Compass.standard (s₀.line K m) s₁
        (lt_of_le_of_lt (Nat.le_add_left _ _) dim)).realize Y.betti b))
    (s : Circles.full_prime_images hω (Y.ranked hω) (Fintype.card ι) (alongCuts (s₀.line K m) (ComplexPoints.Compass.standard (s₀.line K m) s₁
        (lt_of_le_of_lt (Nat.le_add_left _ _) dim)).realize Y.betti b))
    (atPrime : ∀ (p : ℕ) [Fact p.Prime], 2 < p → ¬ p ∣ m →
      ∃ Z : EvenValues Y.betti,
        EvenObservedFibre (s₀.line K m) (alongCuts (s₀.line K m) (ComplexPoints.Compass.standard (s₀.line K m) s₁
        (lt_of_le_of_lt (Nat.le_add_left _ _) dim)).realize Y.betti b) p (Y.entire hω) Z ∧
        EvenObservedMoving (s₀.line K m) (alongCuts (s₀.line K m) (ComplexPoints.Compass.standard (s₀.line K m) s₁
        (lt_of_le_of_lt (Nat.le_add_left _ _) dim)).realize Y.betti b) p (Y.entire hω) Z hω ∧
        EvenPointPeriods (s₀.line K m) (alongCuts (s₀.line K m) (ComplexPoints.Compass.standard (s₀.line K m) s₁
        (lt_of_le_of_lt (Nat.le_add_left _ _) dim)).realize Y.betti b) p (Y.entire hω) Z P M hω (Fintype.card ι))

theorem EvenOriented.complex (P : ReciprocitySystem.{u}) (s₀ : AllPoints.{u})
    (M : Rational.Models)
    (m : ℕ) [NeZero m] (K ι : Type u) [Field K] [NumberField K] [Fintype ι] [LinearOrder ι]
    (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m)
    (he : Even (Fintype.card ι)) :
    EvenOriented P s₀ M m K ι ht dim ho he → EvenComplex P s₀ M m K ι ht dim ho he := by
  rintro ⟨Y,j,s₁,b,hω,hd,h,H'⟩
  exact .sheaves Y (ComplexPoints.Compass.standard (s₀.line K m) s₁
        (lt_of_le_of_lt (Nat.le_add_left _ _) dim)) b hω hd h H'

def EvenFromOriented (s₀ : AllPoints.{u}) (M : Rational.Models) : Prop :=
  ∀ {m : ℕ} [Fact m.Prime]
    {K ι : Type u} [Field K] [NumberField K] [Fintype ι] [LinearOrder ι],
    2 < m → 0 < Fintype.card ι → ∀ he : Even (Fintype.card ι), RealBase K →
    ∀ (ht : RootTrace m K) (dim : Fintype.card ι + 2 < m) (ho : Odd m),
      WithSeparateMaps fun Q ↦ EvenOriented Q.family.inertiaSystem s₀ M m K ι ht dim ho he

theorem EvenFromOriented.complex {s₀ : AllPoints.{u}} {M : Rational.Models}
    (e : EvenFromOriented s₀ M) : EvenFromComplex s₀ M := by
  intro m hp K ι _ _ _ _ hm hn he hr ht dim ho
  obtain ⟨Q,hQ⟩ := e (ι:=ι) hm hn he hr ht dim ho
  exact ⟨Q,hQ.1,EvenOriented.complex _ _ _ _ _ _ _ _ _ _ hQ.2⟩

end IntegralPencil
end BUFM.PositiveBG.RealCohomology
end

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

inductive OddOriented (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (s₀ : AllPoints.{u}) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) : Prop
  | sheaves (b : AlgebraicClosure L →+* ℂ)
    (s : ComplexPoints.Compass.AnalyticAt b D.m) (Y : OnProjective e N) (hb : (Y.ops hz).boundaryInvariants)
    (hp : (Y.ops hz).LocalVariation)
    (atTwo : ∃ Z : OddValues L (Y.ops hz),
        OddObservedFibre (s₀.line L D.m) (alongCuts (s₀.line L D.m) (ComplexPoints.Compass.standard (s₀.line L D.m) s (Hypersurface.slot_dimension D)).realize) (Y.ops hz) Q 2 Z ∧
        OddObservedZero (s₀.line L D.m) (alongCuts (s₀.line L D.m) (ComplexPoints.Compass.standard (s₀.line L D.m) s (Hypersurface.slot_dimension D)).realize) (Y.ops hz) Q 2 Z ∧
        OddObservedMoving (s₀.line L D.m) (alongCuts (s₀.line L D.m) (ComplexPoints.Compass.standard (s₀.line L D.m) s (Hypersurface.slot_dimension D)).realize) (Y.ops hz) Q 2 Z hn d)
    (atSplit : ∃ (C : Graded (Integral.Diagonal.Ground.Line N D.m)
      (symmetry (labels D e) N)) (hC : FermatRank.ScalarChange.complexFibres (Y.ops hz).j C) (b : ℕ),
      let D₀ := FermatRank.family hz C (hC.formula hz (Y.ops hz).j C)
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], b < ℓ → 2 * (D.n+1) < ℓ → D.m ∣ ℓ-1 →
      ∃ Z : OddValues L (Y.ops hz),
        OddObservedFibre (s₀.line L D.m) (alongCuts (s₀.line L D.m) (ComplexPoints.Compass.standard (s₀.line L D.m) s (Hypersurface.slot_dimension D)).realize) (Y.ops hz) Q ℓ Z ∧
        OddObservedZero (s₀.line L D.m) (alongCuts (s₀.line L D.m) (ComplexPoints.Compass.standard (s₀.line L D.m) s (Hypersurface.slot_dimension D)).realize) (Y.ops hz) Q ℓ Z ∧
        OddObservedMoving (s₀.line L D.m) (alongCuts (s₀.line L D.m) (ComplexPoints.Compass.standard (s₀.line L D.m) s (Hypersurface.slot_dimension D)).realize) (Y.ops hz) Q ℓ Z hn d ∧
        OddPointPeriods (s₀.line L D.m) (alongCuts (s₀.line L D.m) (ComplexPoints.Compass.standard (s₀.line L D.m) s (Hypersurface.slot_dimension D)).realize) (Y.ops hz) Q ℓ Z R₀ H₀ h₀ P₀ hn d D₀)

theorem OddOriented.boundary (R₀ : Kummer.CrystallineRings) (H₀ : R₀.BaseLaws) (h₀ : Valid R₀.cris)
    (P₀ : ComparisonFields.{u} R₀ H₀ h₀) (s₀ : AllPoints.{u}) (Q : FieldView L N)
    (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2) (hz : IsPrimitiveRoot ζ D.m)
    (e : ι ≃ Index D.r) :
    OddOriented R₀ H₀ h₀ P₀ s₀ Q hr hn d hz e →
    OddBoundary R₀ H₀ h₀ P₀ s₀ Q hr hn d hz e := by
  rintro ⟨b,s,Y,hb,hp,h₂,h⟩
  exact .sheaves (ComplexPoints.Compass.standard (s₀.line L D.m) s (Hypersurface.slot_dimension D)) Y hb hp
    (ComplexPoints.Compass.oriented (s₀.line L D.m) s (Hypersurface.slot_dimension D)) h₂ h

open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime

def OddFromOriented (T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u})
    (H : SemistableComparisons T) : Prop :=
  let F := T.family
  ∀ (H₀ : F.base.rings.BaseLaws) (h₀ : Valid F.base.rings.cris) (m : Shared.Matches F)
    (hs : senRational) (i : Shared.injections F), let c : T.crystals m H₀ h₀ := Ground.Rings.atCompletions.crystals (@H.places H₀ h₀ m)

  ∀ d₀ : T.filteredExact,
  ∀ s₀ : AllPoints.{u},
  ∀ {L N : Type u} [Field L] [NumberField L] [Field N] [NumberField N] [Algebra L N]
    (Q : FieldView L N) (hr : RealBase L) (hn : Nonreal N) (d : finrank L N = 2)
    (D : Numbers) (ζ : N) (hz : IsPrimitiveRoot ζ D.m),
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι ≃ Index D.r),
      OddOriented F.base.rings H₀ h₀ (@Shared.Criteria.fields F m H₀ h₀ (@Shared.criteria F m H₀ h₀ i (c.withScalar d₀).full) hs) s₀ Q hr hn d hz e

theorem OddFromOriented.boundary {T : Crystalline.Rational.Logarithm.Change.Ground.Rings.{u}}
    {H : SemistableComparisons T} (X : OddFromOriented T H) : OddFromBoundary T H := by
  intro H₀ h₀ m hs i c d₀ s₀ L N _ _ _ _ _ Q hr hn d D ζ hz ι _ _ e
  exact OddOriented.boundary _ _ _ _ _ _ _ _ _ _ _ (X H₀ h₀ m hs i d₀ s₀ Q hr hn d D ζ hz e)

end CharacterPair
end BUFM.PositiveBG
end

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime

set_option synthInstance.maxHeartbeats 800000

open BaseChange.Satake.Cuspidal Crystalline
open Published
open Rational.Logarithm.Change.Ground.Radicals
open Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.FullComponents.LocalFactors.LocalSupport
variable (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent.EveryField.{u})
    (Λ : LocalDictionaries d.theorems.fields.allFields.family.weilSystem) (Z : Published.CuspidalModel.GlobalForms.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Published.CuspidalModel.Whittaker Z.realizations Z.single.models)
    (iC : Published.CuspidalModel.RestrictionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U)) (m₁ : Published.CuspidalModel.HeckeIndependence (Z.model U))
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
    (P : Tilt.Package.{u})
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)
    (hx : Tilt.Envelope.AtAll P)

variable (hΦ : (∀ (p : ℕ) [Fact p.Prime], Tilt.fractions (P.F.crystal p)) ∧ Tilt.Division.filteredSurjective P)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.CanonicalPeriods (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.density)))
    (hL : Marking.Ambient.Projection.DefiniteCatalogue.Intrinsic.Spherical.LocalAndTransfer (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (hr : LocalWD.Polar.FinitePairs.FunctionalAttachment (Tilt.base P.F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))

variable (A : Potential.CMAtGoodPrimes (Tilt.base P.F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromOriented (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx.density)) hP.localData.solutions)
    (c' : Published.CuspidalModel.InductionOnSpaces (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.LiftingOrdinaryClass (Published.withFiniteData d.theorems.fields Λ.flags Z.realizations).core (Z.model U))
    (e : RealCohomology.IntegralPencil.EvenFromOriented.{u}
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all
          LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites) (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_based_cuts : Boston.Inertial.{u,u} :=
  torsion_from_exterior_word d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,CharacterPair.OddFromOriented.boundary g.2⟩ c' a₀ r e.complex M

theorem away_from_based_cuts : Boston.FiniteImage.{u,u} :=
  away_from_exterior_word d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,CharacterPair.OddFromOriented.boundary g.2⟩ c' a₀ r e.complex M

theorem statements_from_based_cuts : Boston.FullResults.{u} :=
  statements_from_exterior_word d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,CharacterPair.OddFromOriented.boundary g.2⟩ c' a₀ r e.complex M

theorem witt_from_based_cuts : Deformation.FullWittCorollary.{u} :=
  witt_from_exterior_word d Λ Z E₁ L T U iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ ⟨g.1,CharacterPair.OddFromOriented.boundary g.2⟩ c' a₀ r e.complex M
end BUFM.PositiveBG

end


