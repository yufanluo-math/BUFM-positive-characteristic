import CoreBatch00712
import CoreBatch00345
import CoreBatch00474
import CoreBatch00571
import Mathlib.RingTheory.DiscreteValuationRing.TFAE


-- RedGResidueSummand
section


/-! # The residue field splits off after a minimal parameter is killed -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.Syzygy
open Module IsLocalRing
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000

variable {R : Type u} [CommRing R] {n : ℕ}
    {M N P : Type u} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module R M] [Module R N] [Module R P]

variable [IsLocalRing R]

theorem functional (x : maximalIdeal R) (hx : x.val ∉ maximalIdeal R ^ 2) :
    ∃ g : maximalIdeal R →ₗ[R] ResidueField R, g x = 1 := by
  let m := maximalIdeal R
  let K := ResidueField R
  let t : K ⊗[R] m := reduce m m x
  have hn : t ≠ 0 := by
    intro h
    apply hx
    rw [pow_two]
    exact (Submodule.mem_smul_top_iff m m x).mp ((reduce_zero m x).mp h)
  let f : K →ₗ[K] K ⊗[R] m := LinearMap.toSpanSingleton K _ t
  have hi : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    change a • t = 0 at ha
    exact (smul_eq_zero.mp ha).resolve_right hn
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨(g.restrictScalars R).comp (reduce m m),?_⟩
  have hh : g ((1 : K) • t : K ⊗[R] m) = 1 := DFunLike.congr_fun hg 1
  rw [one_smul] at hh
  exact hh

theorem cut_summand (x : maximalIdeal R) (hx : x.val ∉ maximalIdeal R ^ 2)
    [IsLocalRing (R ⧸ Ideal.span {x.val})] [IsNoetherianRing R]
    (h : Bound (R ⧸ Ideal.span {x.val}) n
        ((R ⧸ Ideal.span {x.val}) ⊗[R] maximalIdeal R)) :
    Bound (R ⧸ Ideal.span {x.val}) n (ResidueField (R ⧸ Ideal.span {x.val})) := by
  let I := Ideal.span {x.val}
  let B := R ⧸ I
  let q := algebraMap R B
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  haveI := IsLocalHom.of_surjective q hq
  let m := maximalIdeal R
  let T := B ⊗[R] m
  let z : T := reduce I m x
  let v := LinearMap.toSpanSingleton B T z
  have hv : maximalIdeal B ≤ LinearMap.ker v := by
    intro b hb
    obtain ⟨a,rfl⟩ := hq b
    have ha : a ∈ maximalIdeal R := fun ht ↦ hb (ht.map q)
    change q a • z = 0
    rw [show q = algebraMap R B from rfl,algebraMap_smul]
    change a • reduce I m x = 0
    rw [← map_smul]
    exact (reduce_regular x.val _).mpr ⟨⟨a,ha⟩,Subtype.ext (mul_comm _ _)⟩
  let i : ResidueField B →ₗ[B] T := (maximalIdeal B).liftQ v hv
  obtain ⟨g,hg⟩ := functional x hx
  letI : Algebra R (ResidueField B) := ((residue B).comp q).toAlgebra
  haveI : IsScalarTower R B (ResidueField B) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let w : ResidueField R →ₗ[R] ResidueField B :=
    { toFun := ResidueField.map q
      map_add' := map_add _
      map_smul' := fun r y ↦ by
        change ResidueField.map q (residue R r * y) =
          residue B (q r) * ResidueField.map q y
        rw [map_mul,ResidueField.map_residue] }
  let r := LinearMap.liftBaseChange B (w.comp g)
  apply h.retract i r
  intro y
  obtain ⟨a,rfl⟩ := residue_surjective y
  change r (a • z) = residue B a
  rw [map_smul]
  have hr : r z = 1 := by
    change LinearMap.liftBaseChange B (w.comp g) (1 ⊗ₜ[R] x) = 1
    rw [LinearMap.liftBaseChange_tmul,one_smul,LinearMap.comp_apply,hg]
    exact map_one (ResidueField.map q)
  rw [hr,Algebra.smul_def,mul_one]
  rfl

end BUFM.Geometry.Syzygy
end

end


-- RedGRegularCriterion
section


/-! # The finite projective dimension criterion for regularity -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.Syzygy
open Module IsLocalRing
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000

variable {R : Type u} [CommRing R] {n : ℕ}
    {M N P : Type u} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module R M] [Module R N] [Module R P]

open FlatCut Parameters
variable [IsLocalRing R] [IsNoetherianRing R]

theorem regular_at_field (hm : maximalIdeal R = ⊥) :
    RegularLocal R := by
  let y : Fin 0 → R := Fin.elim0
  have he : maximalIdeal R = equations y := by rw [hm,empty_equations]
  obtain ⟨d,hd⟩ := HeightBound.finite_dimension (R:=R)
  exact ⟨inferInstance,inferInstance,0,le_antisymm (generated he)
    (by rw [hd,Nat.cast_le];omega),y,he⟩

theorem regular_across {x : R} (hx : RegularMod ⊥ x)
    (h : RegularLocal (R ⧸ Ideal.span {x})) : RegularLocal R := by
  obtain ⟨_,hl,d,hd,v,hv⟩ := h
  haveI := hl
  let I := Ideal.span {x}
  let q := Ideal.Quotient.mk I
  let B := R ⧸ I
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  choose a ha using fun i ↦ hq (v i)
  have he : Ideal.map q (equations a) = equations v := by
    unfold equations
    rw [Ideal.map_span,← Set.range_comp]
    exact congrArg (fun w : Fin d → B ↦ Ideal.span (Set.range w)) (show q ∘ a = v from funext ha)
  have hm := eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective q hq (K:=maximalIdeal B))
  have hg : maximalIdeal R = equations (Fin.cons x a) := by
    rw [← hm,hv,← he,Ideal.comap_map_of_surjective _ hq,
      show Ideal.comap q ⊥ = I from Ideal.mk_ker,equations_cons,sup_comm]
  refine ⟨inferInstance,inferInstance,d+1,le_antisymm (generated hg) ?_,_,hg⟩
  have hn : x ∈ nonZeroDivisors R := by
    rw [mem_nonZeroDivisors_iff]
    intro t ht
    exact Ideal.mem_bot.mp (hx (mem_colon.mpr (Ideal.mem_bot.mpr ht)))
  rw [Nat.cast_add,← hd,Nat.cast_one]
  exact ringKrullDim_succ_le_of_surjective q hq hn
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)))

theorem Bound.maximal (h : Bound R (n+1) (ResidueField R)) :
    Bound R n (maximalIdeal R) := by
  have hk := h.down (maximalIdeal R).mkQ (Submodule.mkQ_surjective _)
  exact hk.congr (LinearEquiv.ofEq _ _ (Submodule.ker_mkQ _))

theorem Bound.residue (h : Bound R n (maximalIdeal R)) :
    Bound R (n+1) (ResidueField R) := by
  apply Bound.up (maximalIdeal R).mkQ (Submodule.mkQ_surjective _)
  exact h.congr (LinearEquiv.ofEq _ _ (Submodule.ker_mkQ _).symm)

theorem criterion (h : Bound R n (ResidueField R)) :
    RegularLocal R := by
  induction n generalizing R with
  | zero =>
    apply regular_at_field
    rw [eq_bot_iff]
    intro a ha
    by_contra hn
    apply not_nontrivial_iff_subsingleton.mpr _ (inferInstance : Nontrivial (ResidueField R))
    exact zero_of_projective (fun he ↦ hn (Ideal.mem_bot.mpr he)) (bound_zero.mp h) fun y ↦ by
      rw [Algebra.smul_def,ResidueField.algebraMap_eq,(residue_eq_zero_iff a).mpr ha,zero_mul]
  | succ n ih =>
    by_cases hm : maximalIdeal R = ⊥
    · exact regular_at_field hm
    obtain ⟨x,hx,hx',hr⟩ := regular_choice hm h.maximal
    have hn : Ideal.span {x} ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top
      ((Ideal.span_singleton_le_iff_mem _).mpr hx)
    haveI := Ideal.Quotient.nontrivial hn
    haveI := IsLocalRing.of_surjective' (Ideal.Quotient.mk (Ideal.span {x}))
      Ideal.Quotient.mk_surjective
    have hc := cancel_of_regular hr
    have hk : Cancels x (maximalIdeal R) :=
      fun y hy ↦ Subtype.ext (hc y.val (congrArg Subtype.val hy))
    exact regular_across hr (ih (cut_summand ⟨x,hx⟩ hx' (h.maximal.reduceAt hc hk)))

end BUFM.Geometry.Syzygy
end

end


-- RedGLocalization
section


/-! # Localization of a regular local ring

Resolve the prime ideal over the initial ring. Flat extension of scalars
identifies its localization with the new maximal ideal. The finite
resolution criterion then applies over the localized ring.
-/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.Syzygy
open Module IsLocalRing
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000

variable {R : Type u} [CommRing R] {n : ℕ}
    {M N P : Type u} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module R M] [Module R N] [Module R P]


def idealBase (B : Type u) [CommRing B] [Algebra R B] [Module.Flat R B] (I : Ideal R) :
    B ⊗[R] I ≃ₗ[B] Ideal.map (algebraMap R B) I := by
  let g := (TensorProduct.AlgebraTensorModule.rid R B B).toLinearMap.comp
    (I.subtype.baseChange B)
  have hi : Function.Injective g :=
    (TensorProduct.AlgebraTensorModule.rid R B B).injective.comp
      (Module.Flat.lTensor_preserves_injective_linearMap I.subtype I.injective_subtype)
  have hg : LinearMap.range g = Ideal.map (algebraMap R B) I := by
    apply le_antisymm
    · rintro _ ⟨z,rfl⟩
      induction z using TensorProduct.induction_on with
      | zero => rw [map_zero];exact Ideal.zero_mem _
      | tmul b x =>
        change (TensorProduct.AlgebraTensorModule.rid R B B)
          (I.subtype.baseChange B (b ⊗ₜ[R] x)) ∈ _
        rw [LinearMap.baseChange_tmul,TensorProduct.AlgebraTensorModule.rid_tmul,Algebra.smul_def]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ x.property)
      | add x y hx hy => rw [map_add];exact Ideal.add_mem _ hx hy
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx
      refine ⟨1 ⊗ₜ[R] (⟨x,hx⟩ : I),?_⟩
      change (TensorProduct.AlgebraTensorModule.rid R B B)
        (I.subtype.baseChange B (1 ⊗ₜ[R] (⟨x,hx⟩ : I))) = _
      rw [LinearMap.baseChange_tmul,TensorProduct.AlgebraTensorModule.rid_tmul,
        Algebra.smul_def,mul_one]
      rfl
  exact (LinearEquiv.ofInjective g hi).trans (LinearEquiv.ofEq _ _ hg)

theorem localization : FlatCut.LocalizationRegular.{u} := by
  intro A _ hr P _
  obtain ⟨h₀,h₁,n,hd,v,hv⟩ := hr
  haveI := h₀
  haveI := h₁
  let B := Localization.AtPrime P
  haveI : IsNoetherianRing B := IsLocalization.isNoetherianRing P.primeCompl _ inferInstance
  haveI : Module.Flat A B := IsLocalization.flat _ P.primeCompl
  have hp : Bound A n P := resolve hd v hv
  have e : B ⊗[A] P ≃ₗ[B] maximalIdeal B :=
    (idealBase B P).trans (LinearEquiv.ofEq _ _ Localization.AtPrime.map_eq_maximalIdeal)
  exact criterion (R:=B) (n:=n+1) ((hp.flat B).congr e).residue

end BUFM.Geometry.Syzygy
end
#print axioms BUFM.Geometry.Syzygy.localization


end


-- RedGNormalDichotomy
section






/-! # Normal noetherian local domains have depth two or principal maximal ideal -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.RegularAscent
open Module IsLocalRing FlatCut
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000

variable {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
    {f : A →+* B} {I : Ideal A} {x : A} {n : ℕ}

variable [IsLocalRing A] [IsNoetherianRing A] [IsDomain A]

theorem socle_principal [IsIntegrallyClosed A] (hx : x ≠ 0) (hm : x ∈ maximalIdeal A)
    (h : maximalIdeal A ∈ associated (Ideal.span {x})) :
    (maximalIdeal A).IsPrincipal := by
  obtain ⟨_,t,ht,he⟩ := h
  have div (y : A) (hy : y ∈ maximalIdeal A) : ∃ a, y*t = x*a :=
    Ideal.mem_span_singleton.mp (mem_colon.mp (by rwa [he]))
  let K := FractionRing A
  let j := algebraMap A K
  have jinj : Function.Injective j := IsFractionRing.injective _ _
  have jx : j x ≠ 0 := (map_ne_zero_iff _ jinj).mpr hx
  let z := j t / j x
  have eqn {y a : A} (ha : y*t = x*a) : z * j y = j a := by
    change j t / j x * j y = _
    rw [div_mul_eq_mul_div,div_eq_iff jx,← map_mul,← map_mul,mul_comm t y,ha,mul_comm]
  have hg : ∃ y ∈ maximalIdeal A, ∃ a, y*t = x*a ∧ IsUnit a := by
    by_contra! hbad
    let N := Submodule.map (Algebra.linearMap A K) (maximalIdeal A)
    have hne : N ≠ ⊥ := by
      have hu : j x ∈ N := ⟨x,hm,rfl⟩
      intro e
      rw [e] at hu
      exact jx hu
    have hfg : N.FG := (IsNoetherian.noetherian _).map _
    have hi : IsIntegral A z := by
      apply isIntegral_of_smul_mem_submodule N hne hfg
      rintro _ ⟨y,hy,rfl⟩
      obtain ⟨a,ha⟩ := div y hy
      exact ⟨a,hbad y hy a ha,(eqn ha).symm⟩
    obtain ⟨a,ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
    apply ht
    rw [Ideal.mem_span_singleton]
    refine ⟨a,jinj ?_⟩
    change j a = j t / j x at ha
    rw [map_mul,mul_comm, (eq_div_iff jx).mp ha]
  obtain ⟨y,hy,a,ha,hu⟩ := hg
  refine ⟨y,le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr hy)⟩
  intro b hb
  obtain ⟨c,hc⟩ := div b hb
  change b ∈ Ideal.span {y}
  rw [Ideal.mem_span_singleton]
  have ht0 : t ≠ 0 := fun h ↦ ht (h.symm ▸ Ideal.zero_mem _)
  have hh : b * a = y * c := by
    apply mul_left_cancel₀ hx
    rw [mul_left_comm,← ha,mul_left_comm x,← hc]
    ring
  exact (hu.dvd_mul_right).mp ⟨c,hh⟩

theorem normal_dichotomy [IsIntegrallyClosed A] :
    (maximalIdeal A).IsPrincipal ∨ Deep A 2 := by
  by_cases hn : maximalIdeal A = ⊥
  · left;rw [hn];infer_instance
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  by_cases ha : maximalIdeal A ∈ associated (Ideal.span {x})
  · exact Or.inl (socle_principal hne hx ha)
  have hv : Avoidable (associated (Ideal.span {x})) := by
    refine ⟨associated_finite _,fun P hP ↦ ⟨hP.1,?_⟩⟩
    exact fun he ↦ ha (he ▸ hP)
  obtain ⟨y,hy,hy'⟩ := hv.pick
  have hr : RegularMod (⊥ : Ideal A) x := fun _ ht ↦
    Ideal.mem_bot.mpr ((mul_eq_zero.mp (Ideal.mem_bot.mp (mem_colon.mp ht))).resolve_right hne)
  right
  apply length_iff_depth.mp
  refine ⟨x,hr,y,?_,proper_aug (proper_aug bot_ne_top hx) hy⟩
  rw [aug,bot_sup_eq]
  exact regular_of_avoids hy'

end BUFM.Geometry.RegularAscent
end

end


-- RedGRegularNormal
section


/-! # The normality test at low-dimensional regular points -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.RegularAscent
open Module IsLocalRing FlatCut
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000

variable {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
    {f : A →+* B} {I : Ideal A} {x : A} {n : ℕ}

open Parameters
variable [IsLocalRing A] [IsNoetherianRing A] {v : Fin n → A}

theorem principal_normal [IsDomain A] (hm : (maximalIdeal A).IsPrincipal) : NormalLocal A := by
  by_cases hf : maximalIdeal A = ⊥
  · letI := (isField_iff_maximalIdeal_eq.mpr hf).toField
    exact ⟨inferInstance,inferInstance,inferInstance⟩
  haveI : IsDiscreteValuationRing A :=
    ((IsDiscreteValuationRing.TFAE A (isField_iff_maximalIdeal_eq.not.mpr hf)).out 0 4).mpr hm
  exact ⟨inferInstance,inferInstance,inferInstance⟩

theorem depth (hd : ringKrullDim A = n) (hv : maximalIdeal A = equations v) :
    Deep A n := by
  induction n generalizing A with
  | zero => exact length_iff_depth.mp bot_ne_top
  | succ n ih =>
    have hr := Syzygy.domain hd hv
    cases v using Fin.consCases with
    | h a v =>
      rw [equations_cons,sup_comm] at hv
      obtain ⟨x,hx,hm,hq,hl,w,hw⟩ := Syzygy.choose hd (a:=a) (v:=v) hv
      haveI := hl
      refine length_iff_depth.mp ⟨x,initial_regular hm hr,?_⟩
      rw [aug,bot_sup_eq]
      exact lift_depth (ih hq hw)

omit [IsLocalRing A] [IsNoetherianRing A] in
theorem regular_test (h : RegularLocal A) : NormalLocal A ∨ Deep A 2 := by
  obtain ⟨h₀,h₁,d,hd,v,hv⟩ := h
  haveI := h₀
  haveI := h₁
  haveI := Syzygy.domain hd hv
  by_cases ht : 2 ≤ d
  · obtain ⟨n,hn,w,hw⟩ := depth hd hv
    exact Or.inr ⟨n,ht.trans hn,w,hw⟩
  left
  apply principal_normal
  rcases show d = 0 ∨ d = 1 from by omega with rfl|rfl
  · rw [hv,empty_equations];infer_instance
  have he : Set.range v = {v 0} := by
    ext x
    exact ⟨fun ⟨i,e⟩ ↦ e ▸ congrArg v (Subsingleton.elim i 0),fun t ↦ ⟨0,(Set.mem_singleton_iff.mp t).symm⟩⟩
  rw [hv,equations,he]
  exact ⟨v 0,rfl⟩

omit [IsLocalRing A] [IsNoetherianRing A] in
theorem normal (h : RegularLocal A) : NormalLocal A := by
  haveI := h.1
  obtain ⟨hl,_⟩ := h.2
  haveI := hl
  apply NormalOrTwo.normal
  intro P hp
  exact regular_test (Syzygy.localization h P)

end BUFM.Geometry.RegularAscent
end

end


-- RedGFlatNormal
section


/-! # The Serre alternatives after flat local base change -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.RegularAscent
open Module IsLocalRing FlatCut
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000

variable {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
    {f : A →+* B} {I : Ideal A} {x : A} {n : ℕ}

variable [IsNoetherianRing A]

theorem extend_regular (hf : Flat f) (h : RegularMod I x) :
    RegularMod (I.map f) (f x) := by
  intro t ht
  exact Ideal.map_mono h (FlatCut.extend hf (mem_colon.mp ht))

variable [IsLocalRing A] [IsLocalRing B] [IsLocalHom f]

theorem extend_length (hf : Flat f) (h : RegularLength I n) : RegularLength (I.map f) n := by
  induction n generalizing I with
  | zero =>
    exact ne_top_of_le_ne_top (maximalIdeal.isMaximal B).ne_top
      ((Ideal.map_mono (le_maximalIdeal h.proper)).trans
        (((local_hom_TFAE f).out 0 2).mp (inferInstance : IsLocalHom f)))
  | succ n ih =>
    obtain ⟨a,ha,h⟩ := h
    have ht := ih h
    rw [aug,Ideal.map_sup,Ideal.map_span,Set.image_singleton] at ht
    exact ⟨f a,extend_regular hf ha,ht⟩

variable [IsNoetherianRing B]

theorem normal_test (hf : Flat f) (ha : NormalLocal A)
    (hr : RegularLocal (B ⧸ Ideal.map f (maximalIdeal A))) :
    NormalLocal B ∨ Deep B 2 := by
  haveI := ha.2.1
  haveI := ha.2.2
  rcases normal_dichotomy (A:=A) with hm|hd
  · left
    apply normal
    by_cases hz : maximalIdeal A = ⊥
    · rw [hz,Ideal.map_bot] at hr
      exact Series.Variables.transfer (RingEquiv.quotientBot B) hr
    obtain ⟨a,he⟩ := hm.principal
    change maximalIdeal A = Ideal.span {a} at he
    have hn : a ≠ 0 := fun h ↦ hz (he.trans (Ideal.span_singleton_eq_bot.mpr h))
    have ht : RegularMod (⊥ : Ideal A) a := fun _ h ↦
      Ideal.mem_bot.mpr ((mul_eq_zero.mp (Ideal.mem_bot.mp (mem_colon.mp h))).resolve_right hn)
    have hb := extend_regular hf ht
    rw [Ideal.map_bot] at hb
    rw [he,Ideal.map_span,Set.image_singleton] at hr
    exact Syzygy.regular_across hb hr
  · have hl := extend_length hf (length_iff_depth.mpr hd)
    rw [Ideal.map_bot] at hl
    exact Or.inr (length_iff_depth.mp hl)

end BUFM.Geometry.RegularAscent
end

end


-- RedGNormalAscent
section


/-! # Normality ascends along flat maps with geometrically regular fibres -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.RegularAscent
open Module IsLocalRing FlatCut
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000

variable {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
    {f : A →+* B} {I : Ideal A} {x : A} {n : ℕ}

variable [IsNoetherianRing A] [IsNoetherianRing B]

omit [IsNoetherianRing A] [IsNoetherianRing B] in
theorem at_local_maps (hf : Flat f) (Q : Ideal B) [Q.IsPrime] :
    let g := Localization.localRingHom (Q.comap f) Q f rfl
    Flat g ∧ IsLocalHom g ∧
      Ideal.map g (maximalIdeal _) =
        Ideal.map ((localMap Q).comp f) (closed ((localMap Q).comp f)) := by
  let P := Q.comap f
  let g := Localization.localRingHom P Q f rfl
  refine ⟨?_,Localization.isLocalHom_localRingHom P Q f rfl,?_⟩
  · letI := f.toAlgebra
    haveI : Module.Flat A B := hf
    have h : Module.Flat (Localization.AtPrime (Q.under A)) (Localization.AtPrime Q) :=
      inferInstance
    exact h
  · have he : g.comp (localMap P) = (localMap Q).comp f :=
      RingHom.ext (Localization.localRingHom_to_map P Q f rfl)
    change Ideal.map g (maximalIdeal (Localization.AtPrime P)) = _
    rw [← Localization.AtPrime.map_eq_maximalIdeal,Ideal.map_map,he,
      closed,← Ideal.comap_comap,localMap,Localization.AtPrime.comap_maximalIdeal]

theorem normal_maps : Fibres.Change.NormalMaps.{u} := by
  intro A B _ _ _ _ _ f ha hf hg
  apply NormalOrTwo.normal
  intro Q hQ
  let P := Q.comap f
  haveI := ha.2.1
  haveI := ha.2.2
  haveI : IsNoetherianRing (Localization.AtPrime P) :=
    IsLocalization.isNoetherianRing P.primeCompl _ inferInstance
  haveI : IsNoetherianRing (Localization.AtPrime Q) :=
    IsLocalization.isNoetherianRing Q.primeCompl _ inferInstance
  have hA : NormalLocal (Localization.AtPrime P) :=
    ⟨inferInstance,inferInstance,isIntegrallyClosed_of_isLocalization _ _ P.primeCompl_le_nonZeroDivisors⟩
  obtain ⟨h,hlocal,he⟩ := at_local_maps hf Q
  haveI := hlocal
  apply normal_test h hA
  rw [he]
  exact (Fibres.ambient hf hg Q).residue

theorem tensor_maps (f : A →+* B) [IsLocalRing B] (ha : NormalLocal A) (hf : Flat f)
    (h : Fibres.Change.TensorFibres f) : NormalLocal B :=
  normal_maps f ha hf ((Fibres.Change.tensor_iff f).mpr h)

end BUFM.Geometry.RegularAscent
end
#print axioms BUFM.Geometry.RegularAscent.tensor_maps

end


-- RedGRegularAscent
section


/-! # Regularity along a flat local map with regular closed fibre -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.RegularAscent
open Module IsLocalRing FlatCut
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000

variable {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
    {f : A →+* B} {I : Ideal A} {x : A} {n : ℕ}


theorem sequence [IsLocalRing A] [IsNoetherianRing A] (hd : ringKrullDim A = n)
    {v : Fin n → A} (hv : maximalIdeal A = equations v) : Sequence v := by
  apply sequence_of_local_depth (by rw [← hv];exact (maximalIdeal.isMaximal A).ne_top)
  intro Q _ hQ
  have hc : Q.primeCompl ≤ IsUnit.submonoid A :=
    fun _ h ↦ not_not.mp (fun e ↦ h (hQ (hv ▸ e)))
  exact deep_transfer
    (IsLocalization.atUnits A Q.primeCompl (S := Localization.AtPrime Q) hc).toRingEquiv
    (depth hd hv)

theorem extend_sequence [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A] [IsLocalHom f]
    (hf : Flat f) {v : Fin n → A} (hv : Sequence v) : Sequence (f ∘ v) := by
  rw [criterion]
  constructor
  · rw [← equations_map]
    exact ne_top_of_le_ne_top (maximalIdeal.isMaximal B).ne_top
      ((Ideal.map_mono (le_maximalIdeal hv.1)).trans
        (((local_hom_TFAE f).out 0 2).mp (inferInstance : IsLocalHom f)))
  intro i
  rw [map_preceding,Function.comp_apply]
  exact extend_regular hf (((criterion _).mp hv).2 i)

theorem lift_regular [IsLocalRing B] [IsNoetherianRing B]
    {v : Fin n → B} (hv : Sequence v) (hr : RegularLocal (B ⧸ equations v)) :
    RegularLocal B := by
  obtain ⟨_,hl,d,hd,w,hw⟩ := hr
  haveI := hl
  let q := Ideal.Quotient.mk (equations v)
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  choose a ha using fun i ↦ hq (w i)
  have he : Ideal.map q (equations a) = equations w := by
    rw [equations_map,show q ∘ a = w from funext ha]
  have hm := eq_maximalIdeal
    (Ideal.comap_isMaximal_of_surjective q hq (K:=maximalIdeal (B ⧸ equations v)))
  have hg : maximalIdeal B = equations (Fin.append a v) := by
    rw [← hm,hw,← he,Ideal.comap_map_of_surjective _ hq,
      show Ideal.comap q ⊥ = equations v from Ideal.mk_ker,Parameters.appended]
  exact ⟨inferInstance,inferInstance,d+n,le_antisymm (Syzygy.generated hg)
    (by rw [Nat.cast_add,← hd];exact lower hv),_,hg⟩

theorem flat_local [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing B] [IsLocalHom f]
    (hf : Flat f) (ha : RegularLocal A)
    (hr : RegularLocal (B ⧸ Ideal.map f (maximalIdeal A))) : RegularLocal B := by
  obtain ⟨h,hl,d,hd,v,hv⟩ := ha
  haveI := h
  rw [hv,equations_map] at hr
  exact lift_regular (extend_sequence hf (sequence hd hv)) hr

def Everywhere (A : Type u) [CommRing A] :=
  ∀ (P : Ideal A) [P.IsPrime], RegularLocal (Localization.AtPrime P)

theorem along [IsNoetherianRing B] (hf : Flat f) (ha : Everywhere A) (Q : Ideal B) [Q.IsPrime]
    (hr : RegularLocal (Localization.AtPrime Q ⧸
      Ideal.map ((localMap Q).comp f) (closed ((localMap Q).comp f)))) :
    RegularLocal (Localization.AtPrime Q) := by
  haveI : IsNoetherianRing (Localization.AtPrime Q) :=
    IsLocalization.isNoetherianRing Q.primeCompl _ inferInstance
  obtain ⟨h,hlocal,he⟩ := at_local_maps hf Q
  haveI := hlocal
  apply flat_local h (ha _)
  rwa [he]

end BUFM.Geometry.RegularAscent
end

end


-- RedGPushout
section


/-! # Base change, flatness and horizontal composition for ring pushouts -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.RegularAscent
open Module IsLocalRing FlatCut
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000

open Conormal Fibres Fibres.Change TameGeometry.TensorCompletion
variable {A B D U T V : Type u} [CommRing A] [CommRing B] [CommRing D]
    [CommRing U] [CommRing T] [CommRing V] {E : Type u} [CommRing E]
    {f : A →+* B} {g : B →+* D} {k : A →+* E}
    {j : B →+* U} {i : E →+* U} {a : D →+* T} {b : E →+* T}
    {p : U →+* T}

theorem swap (h : Pushout f k j i) : Pushout k f i j := by
  refine ⟨fun x ↦ (h.comm x).symm,?_⟩
  intro W _ u v hv
  obtain ⟨w,hw,he⟩ := h.univ v u (fun x ↦ (hv x).symm)
  exact ⟨w,hw.symm,fun x hx ↦ he x hx.symm⟩

theorem paste (h : Pushout f k j i) (t : Pushout g j a p) :
    Pushout (g.comp f) k a (p.comp i) := by
  refine ⟨fun x ↦ (t.comm (f x)).trans (congrArg p (h.comm x)),?_⟩
  intro W _ u v hv
  obtain ⟨r,hr,hr'⟩ := h.univ (u.comp g) v hv
  obtain ⟨w,hw,hw'⟩ := t.univ u r (fun x ↦ (hr.1 x).symm)
  refine ⟨w,⟨hw.1,fun y ↦ (hw.2 (i y)).trans (hr.2 y)⟩,?_⟩
  rintro z ⟨hz,hz'⟩
  have he : z.comp p = r := hr' _ ⟨fun x ↦ (congrArg z (t.comm x)).symm.trans (hz (g x)),hz'⟩
  exact hw' z ⟨hz,fun y ↦ DFunLike.congr_fun he y⟩

theorem cancel (h : Pushout f k j i) (t : Pushout (g.comp f) k a b) :
    ∃ p : U →+* T, Pushout g j a p := by
  obtain ⟨p,hp,hp'⟩ := h.univ (a.comp g) b t.comm
  refine ⟨p,fun x ↦ (hp.1 x).symm,?_⟩
  intro W _ u v hv
  obtain ⟨w,hw,hw'⟩ := t.univ u (v.comp i)
    (fun x ↦ (hv (f x)).trans (congrArg v (h.comm x)))
  have he : w.comp p = v := by
    apply (h.univ (u.comp g) (v.comp i)
      (fun x ↦ (hv (f x)).trans (congrArg v (h.comm x)))).unique
    · exact ⟨fun x ↦ (congrArg w (hp.1 x)).trans (hw.1 _),
        fun y ↦ (congrArg w (hp.2 y)).trans (hw.2 _)⟩
    exact ⟨fun x ↦ (hv x).symm,fun _ ↦ rfl⟩
  exact ⟨w,⟨hw.1,fun y ↦ DFunLike.congr_fun he y⟩,
    fun z hz ↦ hw' z ⟨hz.1,fun y ↦ (congrArg z (hp.2 y)).symm.trans (hz.2 _)⟩⟩

theorem equiv (h : Pushout f k j i) {j' : B →+* T} {i' : E →+* T}
    (h' : Pushout f k j' i') :
    ∃ e : U ≃+* T, (∀ x, e (j x) = j' x) ∧ (∀ y, e (i y) = i' y) := by
  obtain ⟨r,hr,_⟩ := h.univ j' i' h'.comm
  obtain ⟨s,hs,_⟩ := h'.univ j i h.comm
  exact ⟨RingEquiv.ofRingHom r s (inverses h' hs hr) (inverses h hr hs),hr⟩

theorem base_flat (h : Pushout f k j i) (hf : Flat f) : Flat i := by
  letI := f.toAlgebra
  letI := k.toAlgebra
  letI := i.toAlgebra
  haveI : Module.Flat A B := hf
  obtain ⟨e,he,_⟩ := equiv (swap h) (ordinary (Λ:=A) (R:=E) (K:=B))
  let e' : U ≃ₐ[E] (E ⊗[A] B) := AlgEquiv.ofRingEquiv (f:=e) he
  exact Module.Flat.of_linearEquiv e'.toLinearEquiv

theorem induction (h : Pushout f k j i) {C : U → Prop}
    (zero : C 0) (product : ∀ x y, C (j x * i y))
    (add : ∀ x y, C x → C y → C (x+y)) : ∀ x, C x := by
  letI := f.toAlgebra
  letI := k.toAlgebra
  obtain ⟨e,he,he'⟩ := equiv (ordinary (Λ:=A) (R:=B) (K:=E)) h
  intro t
  obtain ⟨z,rfl⟩ := e.surjective t
  induction z using TensorProduct.induction_on with
  | zero => rwa [map_zero]
  | tmul x y =>
    have ht : x ⊗ₜ[A] y = firstMap A B E x * secondMap A B E y := by
      change x ⊗ₜ[A] y = (x ⊗ₜ[A] (1 : E)) * ((1 : B) ⊗ₜ[A] y)
      rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
    rw [ht,map_mul,he,he']
    exact product _ _
  | add x y hx hy => rw [map_add];exact add _ _ hx hy

end BUFM.Geometry.RegularAscent
end

end


-- RedGDenominators
section


/-! # Noetherianity of pushouts along finite extensions of residue fields -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.RegularAscent
open Module IsLocalRing FlatCut
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000

open Conormal Fibres Fibres.Change TameGeometry.TensorCompletion
variable {A B D U T V : Type u} [CommRing A] [CommRing B] [CommRing D]
    [CommRing U] [CommRing T] [CommRing V] {E : Type u} [Field E]
    {f : A →+* B} {g : B →+* D} {k : A →+* E}
    {j : B →+* U} {i : E →+* U} {a : D →+* T} {b : E →+* T}
    {p : U →+* T}


def Denominators (j : B →+* U) : Prop :=
  letI := j.toAlgebra
  ∃ W : Submodule B U, W.FG ∧ ∀ x : U, ∃ b : B, IsUnit (j b) ∧ b • x ∈ W

theorem denominators (h : Pushout f k j i) (hk : FiniteResidue k) : Denominators j := by
  letI := j.toAlgebra
  obtain ⟨n,v,hv⟩ := hk
  let W := Submodule.span B (Set.range (i ∘ v))
  refine ⟨W,Submodule.fg_span (Set.finite_range _),?_⟩
  refine induction h (C:=fun x ↦ ∃ b, IsUnit (j b) ∧ b • x ∈ W) ?_ ?_ ?_
  · exact ⟨1,by simp,by simp⟩
  · intro x y
    obtain ⟨a,c,ha,hy⟩ := hv y
    have h' : f a • i y ∈ W := by
      change j (f a) * i y ∈ W
      rw [h.comm,← map_mul,hy,map_sum]
      apply W.sum_mem
      intro l _
      rw [map_mul,← h.comm]
      exact W.smul_mem (f (c l)) (Submodule.subset_span (Set.mem_range_self l))
    refine ⟨f a,by rw [h.comm];exact (isUnit_iff_ne_zero.mpr ha).map i,?_⟩
    change j (f a) * (j x * i y) ∈ W
    rw [mul_left_comm]
    exact W.smul_mem x h'
  · rintro x y ⟨r,hr,hx⟩ ⟨s,hs,hy⟩
    refine ⟨r*s,by rw [map_mul];exact hr.mul hs,?_⟩
    rw [smul_add,mul_comm r s,mul_smul,mul_comm s r,mul_smul]
    exact W.add_mem (W.smul_mem _ hx) (W.smul_mem _ hy)

theorem Denominators.noetherian (h : Denominators j) [IsNoetherianRing B] :
    IsNoetherianRing U := by
  letI := j.toAlgebra
  obtain ⟨W,hw,h⟩ := h
  have hn := isNoetherian_submodule.mp (isNoetherian_of_fg_of_noetherian W hw)
  rw [isNoetherianRing_iff_ideal_fg]
  intro I
  obtain ⟨S,hS,he⟩ := Submodule.fg_def.mp (hn (W ⊓ I.restrictScalars B) inf_le_left)
  refine Submodule.fg_def.mpr ⟨S,hS,le_antisymm (Submodule.span_le.mpr ?_) ?_⟩
  · intro x hx
    have h' := (show Submodule.span B S ≤ I.restrictScalars B by rw [he];exact inf_le_right)
    exact h' (Submodule.subset_span hx)
  · intro x hx
    obtain ⟨b,hb,hx'⟩ := h x
    have hh : b • x ∈ Submodule.span B S := by
      rw [he]
      exact ⟨hx',I.mul_mem_left (j b) hx⟩
    exact ((Ideal.span S).unit_mul_mem_iff_mem hb).mp (Submodule.span_le_restrictScalars B U S hh)

end BUFM.Geometry.RegularAscent
end

end


-- RedGFiniteFibre
section


/-! # Residue fields after finite extension of the ground residue field -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.RegularAscent
open Module IsLocalRing FlatCut
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000

open Conormal Fibres Fibres.Change TameGeometry.TensorCompletion
variable {A B D U T V : Type u} [CommRing A] [CommRing B] [CommRing D]
    [CommRing U] [CommRing T] [CommRing V] {E : Type u} [Field E]
    {f : A →+* B} {g : B →+* D} {k : A →+* E}
    {j : B →+* U} {i : E →+* U} {a : D →+* T} {b : E →+* T}
    {p : U →+* T}


theorem fractions {L K : Type u} [Field L] [Field K] [Algebra L K]
    (u : U →+* K) (h : ∀ x : K, ∃ a b, u b ≠ 0 ∧ x * u b = u a)
    (S : Set U) (hs : S.Finite)
    (hv : ∀ x : U, u x ∈ Submodule.span L (u '' S)) :
    Module.Finite L K := by
  let V := Submodule.span L (u '' S)
  have hg : V.FG := Submodule.fg_span (hs.image _)
  haveI : Module.Finite L V := Module.finite_def.mpr ((Submodule.fg_top _).mpr hg)
  have he : V = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨a,b,hb,hx⟩ := h x
    have hmul : ∀ y ∈ V, (LinearMap.mulRight L (u b)) y ∈ V := by
      intro y hy
      refine Submodule.span_induction (p:=fun z _ ↦ (LinearMap.mulRight L (u b)) z ∈ V)
        ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨z,_,rfl⟩
        change u z * u b ∈ V
        rw [← map_mul]
        exact hv _
      · simpa only [map_zero] using V.zero_mem
      · intro t w _ _ ht hw
        rw [map_add];exact V.add_mem ht hw
      · intro r z _ hz
        rw [map_smul];exact V.smul_mem r hz
    let t : V →ₗ[L] V := (LinearMap.mulRight L (u b)).restrict hmul
    have hi : Function.Injective t := fun y z e ↦
      Subtype.ext (mul_right_cancel₀ hb (show y.val * u b = z.val * u b from congrArg Subtype.val e))
    obtain ⟨z,hz⟩ := LinearMap.injective_iff_surjective.mp hi ⟨u a,hv _⟩
    have eq : x = z.val := mul_right_cancel₀ hb (hx.trans (congrArg Subtype.val hz).symm)
    exact eq.symm ▸ z.property
  exact Module.finite_def.mpr (he ▸ hg)

theorem Denominators.finite (h : Denominators j) (Q : Ideal U) [Q.IsPrime] :
    FiniteResidue ((point Q).comp j) := by
  letI := j.toAlgebra
  obtain ⟨W,hw,h⟩ := h
  obtain ⟨S,hs,rfl⟩ := Submodule.fg_def.mp hw
  let K := ResidueField (Localization.AtPrime Q)
  let u := point Q
  let a := u.comp j
  letI : (RingHom.ker a).IsPrime := RingHom.ker_isPrime a
  let L := FractionRing (B ⧸ RingHom.ker a)
  letI := (liftAtKernel a).toAlgebra
  let t := (algebraMap (B ⧸ RingHom.ker a) L).comp (Ideal.Quotient.mk (RingHom.ker a))
  have he (y : B) : algebraMap L K (t y) = u (j y) :=
    (IsFractionRing.lift_algebraMap (K:=L) (RingHom.kerLift_injective a) _).trans
      (RingHom.kerLift_mk a y)
  have hd (x : K) : ∃ r b, u b ≠ 0 ∧ x * u b = u r := by
    obtain ⟨y,rfl⟩ := residue_surjective x
    obtain ⟨⟨r,b⟩,hy⟩ := IsLocalization.surj Q.primeCompl y
    exact ⟨r,b,mt (vanishes _).mp b.property,by
      change residue _ y * residue _ (localMap Q b) = _
      rw [← map_mul];exact congrArg (residue _) hy⟩
  apply (finite_iff a).mpr
  refine fractions (L:=L) u hd S hs ?_
  let V := Submodule.span L (u '' S)
  intro x
  obtain ⟨b,hb,hx⟩ := h x
  have hn : t b ≠ 0 := fun hzero ↦ (hb.map u).ne_zero (by rw [← he,hzero,map_zero])
  apply (V.smul_mem_iff hn).mp
  rw [Algebra.smul_def,he,← map_mul]
  change u (b • x) ∈ V
  refine Submodule.span_induction (p:=fun z _ ↦ u z ∈ V) ?_ ?_ ?_ ?_ hx
  · exact fun y hy ↦ Submodule.subset_span ⟨y,hy,rfl⟩
  · simpa only [map_zero] using V.zero_mem
  · intro y z _ _ hy hz
    rw [map_add];exact V.add_mem hy hz
  · intro r y _ hy
    change u (j r * y) ∈ V
    rw [map_mul,← he,← Algebra.smul_def]
    exact V.smul_mem _ hy

end BUFM.Geometry.RegularAscent
end

end


-- RedGComposition
section


/-! # Composition of flat maps with geometrically regular fibres -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.RegularAscent
open Module IsLocalRing FlatCut
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000

open Conormal Fibres Fibres.Change TameGeometry.TensorCompletion
variable {A B D U T V : Type u} [CommRing A] [CommRing B] [CommRing D]
    [CommRing U] [CommRing T] [CommRing V] {E : Type u} [Field E]
    {f : A →+* B} {g : B →+* D} {k : A →+* E}
    {j : B →+* U} {i : E →+* U} {a : D →+* T} {b : E →+* T}
    {p : U →+* T}


theorem along_fibres [IsNoetherianRing B] (hf : Flat f) (ha : Everywhere A)
    (hr : ∀ (P : Ideal A) [P.IsPrime] (L : Type u) [CommRing L]
        (r : B →+* L) (s : ResidueField (Localization.AtPrime P) →+* L),
        Pushout f (point P) r s → Everywhere L) : Everywhere B := by
  intro Q hQ
  apply along hf ha Q
  have he : closed ((localMap Q).comp f) = base f Q := by
    rw [closed,← Ideal.comap_comap,localMap,Localization.AtPrime.comap_maximalIdeal]
  rw [he,← Ideal.map_map]
  obtain ⟨L,_,r,s,h⟩ := exists_pushout f (point (base f Q))
  obtain ⟨N,_,⟨e⟩⟩ := localization h
  exact Series.Variables.transfer e (hr _ _ _ _ h N)

theorem geometric_compose [IsNoetherianRing D] (he : Geometric f)
    (hg : Flat g) (hg' : Geometric g) : Geometric (g.comp f) := by
  intro E T _ _ k a b hk h
  obtain ⟨U,_,j,i,h'⟩ := exists_pushout f k
  obtain ⟨p,t⟩ := cancel h' h
  haveI := (denominators h hk).noetherian
  apply along_fibres (base_flat t hg) (he _ _ _ hk h')
  intro P _ L _ r s ht
  exact hg' _ _ _ ((denominators h' hk).finite P) (swap (paste (swap t) (swap ht)))

theorem tensor_compose [IsNoetherianRing D] (f : A →+* B) (g : B →+* D)
    (he : TensorFibres f) (hg : Flat g) (hg' : TensorFibres g) : TensorFibres (g.comp f) :=
  (tensor_iff _).mp (geometric_compose ((tensor_iff _).mpr he) hg ((tensor_iff _).mpr hg'))

end BUFM.Geometry.RegularAscent
end
#print axioms BUFM.Geometry.RegularAscent.tensor_compose

end


-- RedGParameterExchange
section


/-! # A nonzero cotangent vector belongs to a regular set of parameters -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.RegularAscent
open Module IsLocalRing FlatCut
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000

variable {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
    {f : A →+* B} {I : Ideal A} {x : A} {n : ℕ}

variable [IsLocalRing A]

theorem exchange_parameter {v : Fin (n+1) → A} (hv : maximalIdeal A = equations v)
    (hx : x ∈ maximalIdeal A) (hx' : x ∉ maximalIdeal A ^ 2) :
    ∃ w : Fin n → A, maximalIdeal A = aug (equations w) x := by
  have hm (i : Fin (n+1)) := equations_le.mp hv.ge i
  obtain ⟨c,hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp (hv.le hx)
  have hu : ∃ i, IsUnit (c i) := by
    by_contra! h
    apply hx'
    rw [← hc,pow_two]
    exact Ideal.sum_mem _ (fun i _ ↦ Ideal.mul_mem_mul (h i) (hm i))
  obtain ⟨i,hi⟩ := hu
  let w := v ∘ i.succAbove
  let J := aug (equations w) x
  have hw (j : Fin n) : w j ∈ J :=
    (show equations w ≤ J from le_sup_left) (equations_le.mp le_rfl j)
  have ht : v i ∈ J := by
    rw [← J.unit_mul_mem_iff_mem hi]
    rw [Fin.sum_univ_succAbove _ i] at hc
    have hs : ∑ j, c (i.succAbove j) * v (i.succAbove j) ∈ J :=
      Ideal.sum_mem _ (fun j _ ↦ J.mul_mem_left _ (hw j))
    exact (J.add_mem_iff_left hs).mp (hc.symm ▸ (show x ∈ J from in_aug))
  refine ⟨w,le_antisymm (hv.le.trans (equations_le.mpr ?_)) (sup_le
    (equations_le.mpr (fun j ↦ hm _)) ((Ideal.span_singleton_le_iff_mem _).mpr hx))⟩
  intro j
  by_cases he : j = i
  · exact he.symm ▸ ht
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq he
  exact hw k

variable [IsNoetherianRing A]

theorem step {v : Fin (n+1) → A} (hd : ringKrullDim A = ↑(n+1))
    (hv : maximalIdeal A = equations v)
    (hx : x ∈ maximalIdeal A) (hx' : x ∉ maximalIdeal A ^ 2) :
    ringKrullDim (A ⧸ Ideal.span {x}) = n ∧
      ∃ _ : IsLocalRing (A ⧸ Ideal.span {x}), ∃ w : Fin n → A ⧸ Ideal.span {x},
        maximalIdeal _ = equations w := by
  obtain ⟨w,hw⟩ := exchange_parameter hv hx hx'
  have hn : Ideal.span {x} ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top
    ((Ideal.span_singleton_le_iff_mem _).mpr hx)
  let q := Ideal.Quotient.mk (Ideal.span {x})
  have hs : Function.Surjective q := Ideal.Quotient.mk_surjective
  haveI := Ideal.Quotient.nontrivial hn
  haveI := IsLocalRing.of_surjective' q hs
  have hz : q x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hg := generators_quotient hs hz hw
  exact ⟨Syzygy.dimension_one hd hx (Syzygy.generated hg),inferInstance,_,hg⟩

end BUFM.Geometry.RegularAscent
end

end


-- RedGSmoothKernel
section


/-! # Infinitesimal lifting controls a defining ideal

For a quotient onto a formally smooth algebra, lifting through the
square-zero ideal I/mI forces I intersect m² to lie in mI.
-/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.RegularAscent
open Module IsLocalRing FlatCut
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000

open Algebra
variable {K A B : Type u} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] {f : A →ₐ[K] B}

variable [IsLocalRing A] [Nontrivial B]

theorem small_kernel : RingHom.ker f.toRingHom ≤ maximalIdeal A := by
  apply le_maximalIdeal
  exact RingHom.ker_ne_top _

theorem detect_kernel [FormallySmooth K B] (hf : Function.Surjective f) :
    RingHom.ker f.toRingHom ⊓ maximalIdeal A ^ 2 ≤ maximalIdeal A * RingHom.ker f.toRingHom := by
  let I := RingHom.ker f.toRingHom
  let J := maximalIdeal A * I
  let q := Ideal.Quotient.mk J
  let g := Ideal.Quotient.liftₐ J f (fun _ h ↦ show _ from (Ideal.mul_le_left (I:=maximalIdeal A) (J:=I)) h)
  have hg (x : A) : g (q x) = f x := rfl
  have hu : Function.Surjective g := fun y ↦ by
    obtain ⟨x,hx⟩ := hf y
    exact ⟨q x,hx⟩
  have hnil : IsNilpotent (RingHom.ker g.toRingHom) := by
    refine ⟨2,?_⟩
    change (RingHom.ker g.toRingHom) ^ 2 = ⊥
    rw [eq_bot_iff,pow_two,Ideal.mul_le]
    intro x hx y hy
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul]
    exact Ideal.mem_bot.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mul_mem_mul (small_kernel (f:=f) (show a ∈ I from hx)) hy))
  let s := FormallySmooth.liftOfSurjective (AlgHom.id K B) g hu hnil
  let e := s.comp f
  have he (x : A) : g (e x) = f x :=
    FormallySmooth.liftOfSurjective_apply (AlgHom.id K B) g hu hnil _
  have adj (x : A) : ∃ z ∈ I, e x = q (x + z) := by
    obtain ⟨y,hy⟩ := (show Function.Surjective q from Ideal.Quotient.mk_surjective) (e x)
    refine ⟨y-x,?_,by rw [add_sub_cancel,hy]⟩
    change f (y - x) = 0
    rw [map_sub,← hg,hy,he,sub_self]
  intro x hx
  have hprod (x : A) (hx : x ∈ maximalIdeal A) (y : A) (hy : y ∈ maximalIdeal A) :
      e (x*y) = q (x*y) := by
    obtain ⟨a,ha,ha'⟩ := adj x
    obtain ⟨b,hb,hb'⟩ := adj y
    rw [map_mul,ha',hb',← map_mul]
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    have haa : a ∈ maximalIdeal A := small_kernel (f:=f) ha
    rw [show (x+a)*(y+b)-x*y = (x+a)*b+y*a by ring]
    exact J.add_mem (Ideal.mul_mem_mul ((maximalIdeal A).add_mem hx haa) hb)
      (Ideal.mul_mem_mul hy ha)
  have hx' : e x = q x := by
    have h : x ∈ maximalIdeal A * maximalIdeal A := by rw [← pow_two];exact hx.2
    exact Submodule.smul_induction_on (p:=fun a ↦ e a = q a) h hprod
      (fun a b ha hb ↦ (map_add e a b).trans ((congrArg₂ (· + ·) ha hb).trans (map_add q a b).symm))
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q x = 0
  rw [← hx']
  change s (f x) = 0
  rw [show f x = 0 from hx.1,map_zero]

theorem minimal_parameter [FormallySmooth K B] [IsNoetherianRing A]
    (hf : Function.Surjective f) (hn : RingHom.ker f.toRingHom ≠ ⊥) :
    ∃ x ∈ maximalIdeal A, x ∉ maximalIdeal A ^ 2 ∧ f x = 0 := by
  by_contra! h
  apply hn
  apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal A) _ (IsNoetherian.noetherian _)
  · intro x hx
    exact detect_kernel hf ⟨hx,by_contra (fun h' ↦ h x (small_kernel (f:=f) hx) h' hx)⟩
  · rw [jacobson_eq_maximalIdeal _ bot_ne_top]

end BUFM.Geometry.RegularAscent
end

end


-- RedGSmoothQuotient
section


/-! # A formally smooth quotient of a regular local ring is regular -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.RegularAscent
open Module IsLocalRing FlatCut
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000

open Algebra
variable {K A B : Type u} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] {f : A →ₐ[K] B}

variable [Nontrivial B]

omit [Nontrivial B] in
theorem regular_of_injective (hf : Function.Surjective f) (h : RingHom.ker f.toRingHom = ⊥)
    (ha : RegularLocal A) : RegularLocal B := by
  have hi : Function.Injective f := (RingHom.injective_iff_ker_eq_bot f.toRingHom).mpr h
  exact Series.Variables.transfer (RingEquiv.ofBijective f ⟨hi,hf⟩) ha

theorem quotient [FormallySmooth K B] (hf : Function.Surjective f) (ha : RegularLocal A) :
    RegularLocal B := by
  obtain ⟨h,hl,n,hd,v,hv⟩ := ha
  induction n generalizing A with
  | zero =>
    apply regular_of_injective hf _ ⟨h,hl,0,hd,v,hv⟩
    rw [empty_equations] at hv
    exact bot_unique ((small_kernel (f:=f)).trans hv.le)
  | succ n ih =>
    by_cases hi : RingHom.ker f.toRingHom = ⊥
    · exact regular_of_injective hf hi ⟨h,hl,n+1,hd,v,hv⟩
    obtain ⟨x,hx,hx',hx₀⟩ := minimal_parameter hf hi
    obtain ⟨hd',hl',w,hw⟩ := RegularAscent.step hd hv hx hx'
    let I := Ideal.span {x}
    have he : I ≤ RingHom.ker f.toRingHom := (Ideal.span_singleton_le_iff_mem _).mpr hx₀
    let g := Ideal.Quotient.liftₐ I f (fun _ ht ↦ he ht)
    have hg : Function.Surjective g := fun y ↦ by
      obtain ⟨z,hz⟩ := hf y
      exact ⟨Ideal.Quotient.mk I z,hz⟩
    exact ih hg inferInstance hl' hd' w hw

end BUFM.Geometry.RegularAscent
end

end


-- RedGPolynomial
section


/-! # Regularity of localizations of polynomial rings over a field -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Geometry.RegularAscent
open Module IsLocalRing FlatCut
open scoped Classical TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 285000

variable {A B D : Type u} [CommRing A] [CommRing B] [CommRing D]
    {f : A →+* B} {I : Ideal A} {x : A} {n : ℕ}

open Conormal Fibres Fibres.Change Polynomial

theorem Everywhere.transport (e : A ≃+* B) (h : Everywhere A) : Everywhere B :=
  fun P _ ↦ transfer_fibre e P (h _)

theorem principal [IsDomain A] [IsPrincipalIdealRing A] : Everywhere A := by
  intro Q hQ
  let R := Localization.AtPrime Q
  haveI : IsNoetherianRing R := IsLocalization.isNoetherianRing Q.primeCompl _ inferInstance
  obtain ⟨x,hx⟩ := Submodule.IsPrincipal.principal Q
  change Q = Ideal.span {x} at hx
  let y := localMap Q x
  have hm : maximalIdeal R = Ideal.span {y} := by
    have he : Q.map (localMap Q) = Ideal.span {y} := by
      conv => lhs; arg 2;rw [hx]
      rw [Ideal.map_span,Set.image_singleton]
    exact (Localization.AtPrime.map_eq_maximalIdeal).symm.trans he
  by_cases hy : y = 0
  · exact Syzygy.regular_at_field (hm.trans (Ideal.span_singleton_eq_bot.mpr hy))
  have hr : RegularMod (⊥ : Ideal R) y := fun _ h ↦
    Ideal.mem_bot.mpr ((mul_eq_zero.mp (Ideal.mem_bot.mp (mem_colon.mp h))).resolve_right hy)
  apply Syzygy.regular_across hr
  rw [← hm]
  letI : Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field _
  exact Syzygy.regular_at_field (isField_iff_maximalIdeal_eq.mp (Field.toIsField _))

theorem polynomial_pushout (f : A →+* B) :
    Pushout (C : A →+* A[X]) f (mapRingHom f) C := by
  refine ⟨fun _ ↦ map_C f,?_⟩
  intro T _ u v huv
  let w := eval₂RingHom v (u X)
  have h₁ (a) : w (C a) = v a := eval₂_C _ _
  have h₂ : w X = u X := eval₂_X _ _
  have hw : w.comp (mapRingHom f) = u := by
    apply Polynomial.ringHom_ext
    · intro a
      change w (Polynomial.map f (C a)) = _
      rw [map_C,h₁,huv]
    · change w (Polynomial.map f X) = _
      rw [map_X,h₂]
  refine ⟨w,⟨fun x ↦ DFunLike.congr_fun hw x,h₁⟩,?_⟩
  rintro z ⟨hz,hz'⟩
  apply Polynomial.ringHom_ext (fun a ↦ (hz' a).trans (h₁ a).symm)
  have hu := hz X
  change z (Polynomial.map f X) = u X at hu
  rwa [map_X,← h₂] at hu

theorem polynomial [IsNoetherianRing A] (ha : Everywhere A) : Everywhere A[X] := by
  have hf : Flat (C : A →+* A[X]) := by
    rw [← Polynomial.algebraMap_eq]
    have he : (algebraMap A A[X]).toAlgebra = (inferInstance : Algebra A A[X]) :=
      Algebra.algebra_ext _ _ fun _ ↦ rfl
    unfold Flat
    rw [he]
    exact Module.Flat.of_linearEquiv (MvPolynomial.pUnitAlgEquiv.{u,u} A).symm.toLinearEquiv
  apply along_fibres hf ha
  intro P _ L _ r s h
  obtain ⟨e⟩ := pushout_equiv (polynomial_pushout (point P)) h
  exact Everywhere.transport e principal

theorem affine (K : Type u) [Field K] (n : ℕ) : Everywhere (MvPolynomial (Fin n) K) := by
  induction n with
  | zero => exact Everywhere.transport (MvPolynomial.isEmptyRingEquiv K (Fin 0)).symm principal
  | succ n ih =>
    exact Everywhere.transport (MvPolynomial.finSuccEquiv K n).symm.toRingEquiv (polynomial ih)

end BUFM.Geometry.RegularAscent
end

end
