import BUFM.SignedSplit
import BUFM.PolarMap
import CoreBatch00191
import BUFM.LatticeOpen
import BUFM.RetainedMinor
import Mathlib.RingTheory.Henselian
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.Choose
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Tactic.Push
import CoreBatch00366
import CoreBatch00248
import CoreBatch00278


-- Extended755.E278
section




/-! # Existence and uniqueness in the full polarized group with an independent component sign -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.PolarExtension
open BUFM Polar Reduction PairedModel Matrix Dwork.Correction
universe u
open scoped Classical
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 490000
variable {ι R G B : Type u} [Fintype ι] [DecidableEq ι] [CommRing R]
    [Group G] [Group B]

/-- Both components carry the same invertible matrix coordinate. The
component itself is recorded over the integers, including in residue
characteristic two. -/
def shape (ι R : Type u) [CommRing R] :
    Symmetry (fun _ _ : ι ↦ True) (Rˣ × ℤˣ) where
  order := ⟨fun _ ↦ trivial,fun _ _ ↦ trivial⟩
  δ := (Units.coeHom ℤ).comp (MonoidHom.snd Rˣ ℤˣ)
  π := 1
  pos _ _ _ _ := Iff.rfl
  neg _ _ _ _ := Iff.rfl

abbrev Target (ι R : Type u) [Fintype ι] [DecidableEq ι] [CommRing R] :=
  Point (shape ι R) (MonoidHom.fst Rˣ ℤˣ)

def reflection (q : GL ι R) : Target ι R := ⟨(1,-1),q,fun _ _ _ ↦ trivial⟩

variable [IsNoetherianRing R]

def inclusion (r : G →* GL ι R) (θ : G →* Rˣ) : G →* Target ι R :=
  MonoidHom.mk' (fun g ↦ ⟨(θ g,1),r g,fun _ _ _ ↦ trivial⟩) (by
    intro g h
    apply Point.ext
    · change (θ (g*h), (1 : ℤˣ)) = (θ g*θ h, 1 * 1)
      rw [map_mul,one_mul]
    rw [Point.positive _ _ rfl]
    exact map_mul r g h)

def multiplier : Target ι R →* Rˣ :=
  MonoidHom.mk' (fun t ↦ t.tag.1 * Units.map (Int.castRingHom R).toMonoidHom t.tag.2) (by
    intro g h
    dsimp only
    rw [Point.tag_mul,Prod.fst_mul,Prod.snd_mul,map_mul,mul_mul_mul_comm])

theorem reflection_squared (q : GL ι R) (hq : q.valᵀ = q.val) :
    reflection q * reflection q = 1 := by
  apply Point.ext (signTag_square Rˣ)
  rw [Point.negative _ _ rfl,Point.mat_one]
  apply Units.ext
  change q.val * ((1 : R) • q.invᵀ) = 1
  rw [one_smul,← hq,← transpose_mul,q.inv_val,transpose_one]

end BUFM.PositiveBG.PolarExtension
end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.PolarExtension
open BUFM Polar Reduction PairedModel Matrix Dwork.Correction
universe u
open scoped Classical
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 490000
variable {ι R G B : Type u} [Fintype ι] [DecidableEq ι] [CommRing R]
    [Group G] [Group B]

variable [IsNoetherianRing R] {q : GL ι R} {j : G →* B} {x : B} {δ : B →* ℤˣ}
    {τ : G ≃* G} {r : G →* GL ι R} {χ : B →* Rˣ}

theorem reflection_action (S : SplitOver j τ (MonoidHom.id B) δ x)
    (he : Equation τ r q (χ.comp j)) (g : G) :
    reflection q * inclusion r (χ.comp j) g = inclusion r (χ.comp j) (τ g) * reflection q := by
  have h : χ (j (τ g)) = χ (j g) := by
    rw [S.conj,map_mul,map_mul,map_inv,mul_comm (χ _),mul_assoc,mul_inv_cancel,mul_one]
  apply Point.ext
  · change ((1 : Rˣ)*χ (j g), (-1 : ℤˣ)*1) = (χ (j (τ g))*1,1*(-1))
    rw [h,one_mul,mul_one,one_mul,mul_one]
  rw [Point.negative _ _ rfl,Point.positive _ _ rfl]
  apply Units.ext
  change q.val * ((χ.comp j g).val • (r g).invᵀ) = (r (τ g)).val * q.val
  rw [Matrix.mul_smul,← Matrix.smul_mul,← he g,mul_assoc _ (r g).valᵀ,
    ← transpose_mul,(r g).inv_val,transpose_one,mul_one]

theorem split_ext {D : Type*} [Group D]
    (S : SplitOver j τ (MonoidHom.id B) δ x)
    {f h : B →* D} (hp : ∀ g, f (j g) = h (j g)) (hx : f x = h x) :
    f = h := by
  ext y : 1
  rcases Int.units_eq_one_or (δ y) with hy|hy
  · have hu : j (S.part y) = y := S.pos hy
    rw [← hu,hp]
  have hu : j (S.part y) = y*x := S.neg hy
  have ht := hp (S.part y)
  rw [hu,map_mul,map_mul,hx] at ht
  exact mul_right_cancel ht

end BUFM.PositiveBG.PolarExtension
end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.PolarExtension
open BUFM Polar Reduction PairedModel Matrix Dwork.Correction
universe u
open scoped Classical
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 490000
variable {ι R G B : Type u} [Fintype ι] [DecidableEq ι] [CommRing R]
    [Group G] [Group B]

variable [IsNoetherianRing R] {q : GL ι R} {j : G →* B} {x : B} {δ : B →* ℤˣ}
    {τ : G ≃* G} {r : G →* GL ι R} {χ : B →* Rˣ}

def component : Target ι R →* ℤˣ :=
  (MonoidHom.snd Rˣ ℤˣ).comp Point.tags

theorem extend_over_real (S : SplitOver j τ (MonoidHom.id B) δ x)
    (hk : δ.ker = j.range) (hx : χ x = -1)
    (hs : q.valᵀ = q.val) (he : Equation τ r q (χ.comp j)) :
    ∃! t : B →* Target ι R,
      t.comp j = inclusion r (χ.comp j) ∧ t x = reflection q ∧
      component.comp t = δ ∧ multiplier.comp t = χ := by
  let t := S.source.extend (inclusion r (χ.comp j)) (reflection q)
    (reflection_squared q hs) (reflection_action S he)
  have hd (g : G) : δ (j g) = 1 := by
    rw [← MonoidHom.mem_ker,hk]
    exact ⟨g,rfl⟩
  have hp (g : G) : t (j g) = inclusion r (χ.comp j) g := by
    have hu : S.source.part (j g) = g := S.faithful (S.pos (hd g))
    dsimp only [t]
    rw [S.source.on_positive (show S.source.sign (j g) = 1 from hd g),hu]
  have ht : t x = reflection q := by
    have hu : S.source.part x = 1 := S.real
    dsimp only [t]
    rw [S.source.on_negative (show S.source.sign x = -1 from S.negative),hu,map_one,one_mul]
  refine ⟨t,⟨MonoidHom.ext hp,ht,?_,?_⟩,?_⟩
  · apply split_ext S
    · intro g
      rw [MonoidHom.comp_apply,hp,hd]
      rfl
    rw [MonoidHom.comp_apply,ht,S.negative]
    rfl
  · apply split_ext S
    · intro g
      rw [MonoidHom.comp_apply,hp]
      change χ (j g) * Units.map (Int.castRingHom R).toMonoidHom 1 = χ (j g)
      rw [map_one,mul_one]
    rw [MonoidHom.comp_apply,ht,hx]
    apply Units.ext
    change (1 : R) * Int.castRingHom R (-1) = -1
    rw [map_neg,map_one,one_mul]
  · rintro t' ⟨h,h',_⟩
    apply split_ext S _ (h'.trans ht.symm)
    intro g
    rw [hp]
    exact DFunLike.congr_fun h g

end BUFM.PositiveBG.PolarExtension
end
end


-- Extended755.E279
section




/-! # Continuity at every level and change of coefficients on both components -/
set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.PolarExtension
open BUFM Polar Reduction PairedModel Matrix Dwork.Correction
universe u
open scoped Classical
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 490000
variable {ι R G B : Type u} [Fintype ι] [DecidableEq ι] [CommRing R]
    [Group G] [Group B]

variable [IsNoetherianRing R] {q : GL ι R} {j : G →* B} {x : B} {δ : B →* ℤˣ}
    {τ : G ≃* G} {r : G →* GL ι R} {χ : B →* Rˣ}

open Filter Topology IsLocalRing Avoidance Transversal

theorem constant_on_open [TopologicalSpace G] [TopologicalSpace B] [IsTopologicalGroup B]
    {D : Type*} [Group D] (hj : IsOpenMap j)
    (w : B →* D) (hw : IsLocallyConstant (w.comp j)) : IsLocallyConstant w := by
  apply Marked.lc_of_open
  apply w.ker.isOpen_of_mem_nhds (g := 1)
  have h := hj _ (hw.isOpen_fiber 1)
  apply Filter.mem_of_superset (h.mem_nhds (show (1 : B) ∈ _ from
    ⟨1,map_one (w.comp j),map_one j⟩))
  rintro g ⟨y,hy,rfl⟩
  exact hy

theorem adic_extension [TopologicalSpace G] [TopologicalSpace B] [IsTopologicalGroup B]
    [IsLocalRing R] (hj : IsOpenMap j) (hc : Continuous j)
    (hχ : IsLocallyConstant χ)
    (hr : ∀ k : ℕ, IsLocallyConstant (fun y ↦ (truncate R k).mapMatrix (r y).val))
    {t : B →* Target ι R} (ht : t.comp j = inclusion r (χ.comp j)) :
    AdicPoints t := by
  intro k
  apply constant_on_open hj
  rw [IsLocallyConstant.iff_eventually_eq]
  intro y
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp
    (hχ.comp_continuous hc) y, (IsLocallyConstant.iff_eventually_eq _).mp (hr k) y]
    with z hz he
  apply Point.ext
  · change (t.comp j z).tag = (t.comp j y).tag
    rw [ht]
    exact congrArg (fun x ↦ (x,(1 : ℤˣ))) hz
  apply Units.ext
  change (truncate R k).mapMatrix (t.comp j z).mat.val =
    (truncate R k).mapMatrix (t.comp j y).mat.val
  rw [ht]
  exact he

end BUFM.PositiveBG.PolarExtension
end

set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.PolarExtension
open BUFM Polar Reduction PairedModel Matrix Dwork.Correction
universe u
open scoped Classical
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 490000
variable {ι R G B : Type u} [Fintype ι] [DecidableEq ι] [CommRing R]
    [Group G] [Group B]

variable [IsNoetherianRing R] {q : GL ι R} {j : G →* B} {x : B} {δ : B →* ℤˣ}
    {τ : G ≃* G} {r : G →* GL ι R} {χ : B →* Rˣ}

variable {k : Type u} [CommRing k] [IsNoetherianRing k]

def coefficients (f : R →+* k) : Target ι R →* Target ι k where
  toFun X := ⟨(Units.map f.toMonoidHom X.tag.1,X.tag.2),GeneralLinearGroup.map f X.mat,
    fun _ _ _ ↦ trivial⟩
  map_one' := by
    apply Point.ext
    · change (Units.map f.toMonoidHom 1,(1 : ℤˣ)) = (1,1)
      rw [map_one]
    exact map_one (GeneralLinearGroup.map f)
  map_mul' X Y := by
    apply Point.ext
    · change (Units.map f.toMonoidHom (X.tag.1*Y.tag.1),X.tag.2*Y.tag.2) =
        (Units.map f.toMonoidHom X.tag.1*Units.map f.toMonoidHom Y.tag.1, X.tag.2*Y.tag.2)
      rw [map_mul]
    apply Units.ext
    change f.mapMatrix (X.mat.val * (act (shape ι R).δ (MonoidHom.fst Rˣ ℤˣ)
      X.tag Y.tag Y.mat).val) =
      f.mapMatrix X.mat.val * (act (shape ι k).δ (MonoidHom.fst kˣ ℤˣ)
        (Units.map f.toMonoidHom X.tag.1,X.tag.2)
        (Units.map f.toMonoidHom Y.tag.1,Y.tag.2) (GeneralLinearGroup.map f Y.mat)).val
    rw [map_mul]
    congr 1
    rw [act,act]
    change f.mapMatrix (if X.tag.2.val = 1 then Y.mat else Polar.twist Y.tag.1 Y.mat).val =
      (if X.tag.2.val = 1 then GeneralLinearGroup.map f Y.mat else
        Polar.twist (Units.map f.toMonoidHom Y.tag.1) (GeneralLinearGroup.map f Y.mat)).val
    split
    · rfl
    ext i j
    exact map_mul f Y.tag.1.val (Y.mat.inv j i)

theorem component_coefficients (f : R →+* k) (v : Target ι R) :
    component (coefficients f v) = component v := rfl

theorem multiplier_coefficients (f : R →+* k) (v : Target ι R) :
    multiplier (coefficients f v) = Units.map f.toMonoidHom (multiplier v) := by
  apply Units.ext
  change f v.tag.1.val * Int.castRingHom k v.tag.2.val =
    f (v.tag.1.val * Int.castRingHom R v.tag.2.val)
  rw [map_mul]
  change _ * (v.tag.2.val : k) = _ * f (v.tag.2.val : R)
  rw [map_intCast]

end BUFM.PositiveBG.PolarExtension
end
end


-- Extended755.E352
section







/-! # Lifting algebraic elements across a henselian residue map -/
noncomputable section
namespace BUFM.PositiveBG.AlgebraicSection
open Polynomial IsLocalRing
universe u v w z
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 220000
variable {k : Type u} [Field k] {O : Type v} [CommRing O] [Algebra k O]
    {C : Type w} [Field C] [Algebra k C] {E : Type z} [Field E] [Algebra k E]

variable (θ : O →ₐ[k] C)

theorem equal_of_integral [IsDomain O] {x y : O}
    (hx : IsIntegral k x) (hy : IsIntegral k y) (h : θ x = θ y) : x = y := by
  apply sub_eq_zero.mp
  apply (minpoly.coeff_zero_eq_zero (hx.sub hy)).mp
  have e := aeval_algHom_apply θ (x-y) (minpoly k (x-y))
  rw [map_sub,h,sub_self,minpoly.aeval,map_zero,aeval_def,eval₂_at_zero] at e
  exact (algebraMap k C).injective (e.trans (map_zero _).symm)

theorem unit_mod_ker (hs : Function.Surjective θ) {x : O} (hx : θ x ≠ 0) :
    IsUnit (Ideal.Quotient.mk (RingHom.ker θ) x) := by
  let e := RingHom.quotientKerEquivOfSurjective (f:=θ.toRingHom) hs
  apply (isUnit_map_iff e _).mp
  exact isUnit_iff_ne_zero.mpr hx
end BUFM.PositiveBG.AlgebraicSection
end

noncomputable section
namespace BUFM.PositiveBG.AlgebraicSection
open Polynomial IsLocalRing
universe u v w z
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 220000
variable {k : Type u} [Field k] {O : Type v} [CommRing O] [Algebra k O]
    {C : Type w} [Field C] [Algebra k C] {E : Type z} [Field E] [Algebra k E]

variable (θ : O →ₐ[k] C) (i : E →ₐ[k] C)

theorem lift_element (hs : Function.Surjective θ)
    [HenselianRing O (RingHom.ker θ)] {a : E} (ha : IsSeparable k a) :
    ∃ y : O, IsIntegral k y ∧ θ y = i a := by
  let f := minpoly k a
  have hm : f.Monic := minpoly.monic ha.isIntegral
  have h0 : aeval (i a) f = 0 := by rw [aeval_algHom_apply,minpoly.aeval,map_zero]
  have hd : aeval (i a) (derivative f) ≠ 0 := ha.aeval_derivative_ne_zero h0
  obtain ⟨x,hx⟩ := hs (i a)
  let F := f.map (algebraMap k O)
  have e : F.eval x ∈ RingHom.ker θ := by
    unfold F
    rw [RingHom.mem_ker,eval_map_algebraMap,← aeval_algHom_apply,hx,h0]
  have d : θ (F.derivative.eval x) ≠ 0 := by
    unfold F
    rw [derivative_map,eval_map_algebraMap,← aeval_algHom_apply,hx]
    exact hd
  obtain ⟨y,hy,he⟩ := HenselianRing.is_henselian F (hm.map _) x e (unit_mod_ker θ hs d)
  refine ⟨y,⟨f,hm,?_⟩,?_⟩
  · change aeval y f = 0
    rw [← eval_map_algebraMap]
    exact hy
  · rw [RingHom.mem_ker,map_sub,hx,sub_eq_zero] at he
    exact he
end BUFM.PositiveBG.AlgebraicSection
end
end


-- Extended755.E353
section


/-! # The unique lift of a separable field embedding and its equivariance -/
noncomputable section
namespace BUFM.PositiveBG.AlgebraicSection
open Polynomial IsLocalRing
universe u v w z
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 220000
variable {k : Type u} [Field k] {O : Type v} [CommRing O] [Algebra k O]
    {C : Type w} [Field C] [Algebra k C] {E : Type z} [Field E] [Algebra k E]

variable (θ : O →ₐ[k] C) (i : E →ₐ[k] C) [IsDomain O] [Algebra.IsSeparable k E]

theorem unique_lift {u v : E →ₐ[k] O}
    (h : ∀ a, θ (u a) = θ (v a)) : u = v := by
  apply AlgHom.ext
  intro a
  have ha := (Algebra.IsSeparable.isSeparable k a).isIntegral
  exact equal_of_integral θ (ha.map u) (ha.map v) (h a)

theorem exists_unique_lift (hs : Function.Surjective θ)
    [HenselianRing O (RingHom.ker θ)] :
    ∃! u : E →ₐ[k] O, ∀ a, θ (u a) = i a := by
  choose f hf he using fun a : E ↦ lift_element θ i hs (Algebra.IsSeparable.isSeparable k a)
  have comm (a : k) : f (algebraMap k E a) = algebraMap k O a := by
    apply equal_of_integral θ (hf _) isIntegral_algebraMap
    rw [he,AlgHom.commutes,AlgHom.commutes]
  let u : E →ₐ[k] O :=
    { toFun := f
      map_zero' := by simpa using comm 0
      map_one' := by simpa using comm 1
      map_add' := fun x y ↦ equal_of_integral θ (hf _) ((hf x).add (hf y)) (by
        simp only [map_add,he])
      map_mul' := fun x y ↦ equal_of_integral θ (hf _) ((hf x).mul (hf y)) (by
        simp only [map_mul,he])
      commutes' := comm }
  exact ⟨u,he,fun v hv ↦ unique_lift θ fun a ↦ (hv a).trans (he a).symm⟩
end BUFM.PositiveBG.AlgebraicSection
end

noncomputable section
namespace BUFM.PositiveBG.AlgebraicSection
open Polynomial IsLocalRing
universe u v w z
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 220000
variable {k : Type u} [Field k] {O : Type v} [CommRing O] [Algebra k O]
    {C : Type w} [Field C] [Algebra k C] {E : Type z} [Field E] [Algebra k E]

variable {Y : Type*} [Field Y] [Algebra k Y]
    (R : Subalgebra k Y) (θ : R →ₐ[k] C) (i : E →ₐ[k] C)

theorem equivariant [Algebra.IsSeparable k E] (u : E →ₐ[k] R)
    (h : ∀ a, θ (u a) = i a) (σ : Y →ₐ[k] Y) (τ : E →ₐ[k] E) (γ : C → C)
    (hσ : ∀ x : R, ∃ y : R, y.val = σ x.val ∧ γ (θ x) = θ y)
    (hτ : ∀ a, γ (i a) = i (τ a)) (a : E) :
    σ (u a).val = (u (τ a)).val := by
  have mem (x : R) : σ x.val ∈ R := by
    obtain ⟨y,hy,-⟩ := hσ x
    exact hy ▸ y.property
  let s : R →ₐ[k] R := (σ.comp R.val).codRestrict R mem
  have hcomp : s.comp u = u.comp τ := by
    apply unique_lift θ
    intro b
    obtain ⟨y,hy,he⟩ := hσ (u b)
    have ey : y = s (u b) := Subtype.ext hy
    rw [ey,h] at he
    rw [AlgHom.comp_apply,AlgHom.comp_apply,← he,h,hτ]
  exact congrArg (fun v : E →ₐ[k] R ↦ (v a).val) hcomp
end BUFM.PositiveBG.AlgebraicSection
end
end


-- Extended755.E354
section


/-! # Orders and algebraic constants in a complete discrete valuation field -/
noncomputable section
namespace BUFM.PositiveBG.AlgebraicSection
open Polynomial IsLocalRing
universe u v w z
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 220000
variable {k : Type u} [Field k] {O : Type v} [CommRing O] [Algebra k O]
    {C : Type w} [Field C] [Algebra k C] {E : Type z} [Field E] [Algebra k E]

variable {Y : Type*} [Field Y] [Algebra k Y]
    (R : Subalgebra k Y) (θ : R →ₐ[k] C)

theorem kernel [IsLocalRing R] (hs : Function.Surjective θ) :
    RingHom.ker θ = maximalIdeal R :=
  eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective θ hs)

theorem lift_complete [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    (hs : Function.Surjective θ) (i : E →ₐ[k] C) [Algebra.IsSeparable k E] :
    ∃! u : E →ₐ[k] R, ∀ a, θ (u a) = i a := by
  haveI : HenselianRing R (RingHom.ker θ) := by rw [kernel R θ hs]; infer_instance
  exact exists_unique_lift θ i hs

theorem uniformizer [IsDiscreteValuationRing R] (hs : Function.Surjective θ)
    {t : R} (h : RingHom.ker θ = Ideal.span {t}) : Irreducible t := by
  apply (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr
  exact (kernel R θ hs).symm.trans h
end BUFM.PositiveBG.AlgebraicSection
end

noncomputable section
namespace BUFM.PositiveBG.AlgebraicSection
open Polynomial IsLocalRing
universe u v w z
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 220000
variable {k : Type u} [Field k] {O : Type v} [CommRing O] [Algebra k O]
    {C : Type w} [Field C] [Algebra k C] {E : Type z} [Field E] [Algebra k E]

variable {Y : Type*} [Field Y] [Algebra k Y]
    (R : Subalgebra k Y) (θ : R →ₐ[k] C)

theorem order [IsDiscreteValuationRing R] [IsFractionRing R Y] (hs : Function.Surjective θ)
    {t : R} (h : RingHom.ker θ = Ideal.span {t}) (x : Y) (hx : x ≠ 0) :
    ∃ (j : ℤ) (y : R), θ y ≠ 0 ∧ t.val ^ j * y.val = x := by
  have hi := uniformizer R θ hs h
  let f := algebraMap R Y
  have ht : f t ≠ 0 := fun e ↦ hi.ne_zero (Subtype.ext e)
  obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective (A:=R) x
  have ha : a ≠ 0 := fun ez ↦ hx (by rw [← he,ez,map_zero,zero_div])
  obtain ⟨m,u,rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hi
  obtain ⟨n,v,rfl⟩ :=
    IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (nonZeroDivisors.ne_zero hb) hi
  refine ⟨(m:ℤ)-n,(u/v).val,((u/v).isUnit.map θ).ne_zero,?_⟩
  have hu : f (u/v).val = f u.val / f v.val :=
    (congrArg (fun z : Yˣ ↦ z.val) (_root_.map_div (Units.map f.toMonoidHom) u v)).trans
      (Units.val_div_eq_div_val _ _)
  rw [← he]
  change f t ^ ((m:ℤ)-n) * f (u/v).val = f _ / f _
  rw [zpow_sub₀ ht,zpow_natCast,zpow_natCast,hu,map_mul,map_mul,map_pow,map_pow,
    mul_div_mul_comm,mul_comm]
end BUFM.PositiveBG.AlgebraicSection
end
end


-- Extended755.E359
section


/-! # Lifting residues to any power of the uniformizer -/
noncomputable section
namespace BUFM.PositiveBG.ScalarApproximation
universe u v w y
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 330000
variable {k : Type u} [Field k] {R : Type v} [CommRing R]
    {Y : Type w} [Field Y] [Algebra k Y] {C : Type y} [Field C] [Algebra k C]
    (j : R →+* Y) (O : Subalgebra k Y) (θ : O →ₐ[k] C) (t : Rˣ)

def representsResidues : Prop :=
  ∀ c : C, ∃ (a : R) (ha : j a ∈ O), θ ⟨j a,ha⟩ = c

theorem digit (ht : j t.val ∈ O)
    (hker : RingHom.ker θ = Ideal.span {⟨j t.val,ht⟩})
    (hs : representsResidues j O θ) (x : O) :
    ∃ (a : R) (d : O), x.val - j a = j t.val * d.val := by
  obtain ⟨a,ha,e⟩ := hs (θ x)
  have h : x - (⟨j a,ha⟩ : O) ∈ RingHom.ker θ := by
    rw [RingHom.mem_ker,map_sub,e,sub_self]
  rw [hker,Ideal.mem_span_singleton] at h
  obtain ⟨d,hd⟩ := h
  exact ⟨a,d,congrArg Subtype.val hd⟩

theorem through_power (ht : j t.val ∈ O)
    (hker : RingHom.ker θ = Ideal.span {⟨j t.val,ht⟩})
    (hs : representsResidues j O θ) (n : ℕ) (x : O) :
    ∃ (a : R) (d : O), x.val - j a = j t.val ^ n * d.val := by
  induction n generalizing x with
  | zero => exact ⟨0,x,by rw [map_zero,sub_zero,pow_zero,one_mul]⟩
  | succ n ih =>
    obtain ⟨b,y,hb⟩ := digit j O θ t ht hker hs x
    obtain ⟨a,d,ha⟩ := ih y
    refine ⟨b+t.val*a,d,?_⟩
    rw [map_add,map_mul,← sub_sub,hb,← mul_sub,ha,pow_succ',mul_assoc]
end BUFM.PositiveBG.ScalarApproximation
end
end


-- Extended755.E360
section


/-! # Correcting a principal part by surjectivity in filtration degree zero -/
noncomputable section
namespace BUFM.PositiveBG.ScalarApproximation
universe u v w y
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 330000
variable {k : Type u} [Field k] {R : Type v} [CommRing R]
    {Y : Type w} [Field Y] [Algebra k Y] {C : Type y} [Field C] [Algebra k C]
    (j : R →+* Y) (O : Subalgebra k Y) (θ : O →ₐ[k] C) (t : Rˣ)

theorem clear_pole (ht : j t.val ∈ O)
    (hker : RingHom.ker θ = Ideal.span {⟨j t.val,ht⟩})
    (hs : representsResidues j O θ) (n : ℕ) (x : O) :
    ∃ a : R, (j t.val ^ n)⁻¹ * x.val - j a ∈ O := by
  obtain ⟨a,d,h⟩ := through_power j O θ t ht hker hs n x
  refine ⟨((t ^ n)⁻¹).val * a,?_⟩
  have hne : j t.val ^ n ≠ 0 := pow_ne_zero _ (t.isUnit.map j).ne_zero
  have e : j ((t ^ n)⁻¹).val = (j t.val ^ n)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← map_pow,← Units.val_pow_eq_pow_val,← map_mul,Units.inv_mul,map_one]
  rw [map_mul,e,← mul_sub,h,inv_mul_cancel_left₀ hne]
  exact d.property

theorem principal_part (ht : j t.val ∈ O)
    (hker : RingHom.ker θ = Ideal.span {⟨j t.val,ht⟩})
    (hs : representsResidues j O θ)
    (ho : ∀ x : Y, x ≠ 0 → ∃ (n : ℤ) (y : O), θ y ≠ 0 ∧ j t.val ^ n * y.val = x)
    (x : Y) : ∃ a : R, x - j a ∈ O := by
  by_cases hz : x = 0
  · exact ⟨0,by rw [hz,map_zero,sub_zero]; exact O.zero_mem⟩
  obtain ⟨n,y,-,rfl⟩ := ho x hz
  cases n with
  | ofNat n =>
    refine ⟨0,?_⟩
    rw [map_zero,sub_zero,Int.ofNat_eq_natCast,zpow_natCast]
    exact O.mul_mem (O.pow_mem ht _) y.property
  | negSucc n =>
    rw [zpow_negSucc]
    exact clear_pole j O θ t ht hker hs _ y
end BUFM.PositiveBG.ScalarApproximation
end

noncomputable section
namespace BUFM.PositiveBG.ScalarApproximation
universe u v w y
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 330000
variable {k : Type u} [Field k] {R : Type v} [CommRing R]
    {Y : Type w} [Field Y] [Algebra k Y] {C : Type y} [Field C] [Algebra k C]
    (j : R →+* Y) (O : Subalgebra k Y) (θ : O →ₐ[k] C) (t : Rˣ)

/-- The surjectivity in degree zero of the filtered fundamental
sequence corrects a representative of a principal part. -/
theorem frobenius_fixed (ht : j t.val ∈ O)
    (hker : RingHom.ker θ = Ideal.span {⟨j t.val,ht⟩})
    (hs : representsResidues j O θ)
    (ho : ∀ x : Y, x ≠ 0 → ∃ (n : ℤ) (y : O), θ y ≠ 0 ∧ j t.val ^ n * y.val = x)
    (φ : R →+* R) (hf : ∀ a : R, ∃ b, j b ∈ O ∧ φ b - b = a)
    (x : Y) : ∃ z : R, φ z = z ∧ x - j z ∈ O := by
  obtain ⟨a,ha⟩ := principal_part j O θ t ht hker hs ho x
  obtain ⟨b,hb,h⟩ := hf (φ a - a)
  refine ⟨a-b,?_,?_⟩
  · rw [map_sub]
    rw [sub_eq_sub_iff_add_eq_add] at h ⊢
    exact h.symm.trans (add_comm _ _)
  · rw [map_sub,sub_sub_eq_add_sub,add_sub_right_comm]
    exact O.add_mem ha hb
end BUFM.PositiveBG.ScalarApproximation
end
end


-- Positive.OneBasisDeterminantChosenBeforeAllTheRestrictions
section


/-! # The exact valuation of a basis determinant chosen before the field extensions -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction.Avoidance
open Matrix Pattern Polar Dual IsLocalRing IsDiscreteValuationRing
universe u
variable {G X ι R : Type u} [Fintype ι] [DecidableEq ι] [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] {P : ι → ι → Prop} [Fintype (Cells P)]
    {n : ℕ} {r : G → Mat ι R} {s : X → Mat ι R}
set_option maxHeartbeats 1000000
theorem Matched.same_order (h : Matched r n s) (b : Cells P → G)
    (h₀ : basisDet P (r ∘ b) ≠ 0) (hd : Deep (basisDet P (r ∘ b)) n) :
    ∃ c : Cells P → X, basisDet P (s ∘ c) ≠ 0 ∧
      Deep (basisDet P (s ∘ c)) n ∧
      addVal R (basisDet P (s ∘ c)) = addVal R (basisDet P (r ∘ b)) := by
  obtain ⟨c,hc⟩ := h.minors b
  obtain ⟨hu,hm⟩ := hd.transport hc h₀
  obtain ⟨u,he⟩ := units_nearby hd hc
  refine ⟨c,hu,hm,?_⟩
  rw [he,addVal_mul,addVal_eq_zero_of_unit,add_zero]
end BUFM.Reduction.Avoidance
end

set_option autoImplicit false
noncomputable section
namespace BUFM.Reduction.Avoidance
open Matrix Pattern Polar Dual IsLocalRing IsDiscreteValuationRing
universe u
variable {G X ι R : Type u} [Fintype ι] [DecidableEq ι] [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] {P : ι → ι → Prop} [Fintype (Cells P)]
    {n : ℕ} {r : G → Mat ι R} {s : X → Mat ι R}
set_option maxHeartbeats 1000000
def Preserves (P : ι → ι → Prop) [Fintype (Cells P)] (r : G → Mat ι R) (n : ℕ)
    (s : X → Mat ι R) : Prop :=
  ∃ (b : Cells P → G) (c : Cells P → X),
    basisDet P (r ∘ b) ≠ 0 ∧ Deep (basisDet P (r ∘ b)) n ∧
    basisDet P (s ∘ c) ≠ 0 ∧ Deep (basisDet P (s ∘ c)) n ∧
    addVal R (basisDet P (s ∘ c)) = addVal R (basisDet P (r ∘ b))

theorem Retained.in_advance (h : Retained P r n) :
    ∃ b : Cells P → G, basisDet P (r ∘ b) ≠ 0 ∧ Deep (basisDet P (r ∘ b)) n ∧
      ∀ {Y : Type u} (t : Y → Mat ι R), Matched r n t →
        ∃ c : Cells P → Y, basisDet P (t ∘ c) ≠ 0 ∧ Deep (basisDet P (t ∘ c)) n ∧
          addVal R (basisDet P (t ∘ c)) = addVal R (basisDet P (r ∘ b)) := by
  obtain ⟨b,hb,hd⟩ := h r (fun x ↦ ⟨x,rfl⟩)
  exact ⟨b,hb,hd,fun {_} _ hm ↦ hm.same_order b hb hd⟩

theorem Retained.preserves (h : Retained P r n) (m : Matched r n s) :
    Preserves P r n s := by
  obtain ⟨b,hb,hd,hc⟩ := h.in_advance
  obtain ⟨c,hc⟩ := hc s m
  exact ⟨b,c,hb,hd,hc⟩
end BUFM.Reduction.Avoidance

end
end


-- Extended755.E336
section





/-! # Equality of geometric points up to Galois action -/
noncomputable section
namespace BUFM.PositiveBG.FibrePolynomial
open scoped Classical
universe u v w
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 480000
variable {k : Type u} {L : Type v} [Field k] [Field L] [Algebra k L]
    {A : Type w} [CommRing A] [Algebra k A]

/-- A homomorphism constant on the fibres of a surjection descends. -/
theorem factor {B : Type*} [CommRing B] [Algebra k B]
    (u : A →ₐ[k] B) (v : A →ₐ[k] L) (hu : Function.Surjective u)
    (hv : ∀ a b, u a = u b → v a = v b) :
    ∃ w : B →ₐ[k] L, ∀ a, w (u a) = v a := by
  choose t ht using hu
  have h (x : A) : v (t (u x)) = v x := hv _ _ (ht _)
  let w : B →ₐ[k] L := {
    toFun := fun b ↦ v (t b)
    map_one' := by
      change v (t 1) = 1
      simpa only [map_one] using h 1
    map_mul' := by
      intro x y
      exact (hv (t (x*y)) (t x*t y) (by rw [ht,map_mul,ht,ht])).trans (map_mul v _ _)
    map_zero' := by
      change v (t 0) = 0
      simpa only [map_zero] using h 0
    map_add' := by
      intro x y
      exact (hv (t (x+y)) (t x+t y) (by rw [ht,map_add,ht,ht])).trans (map_add v _ _)
    commutes' := by
      intro a
      exact (hv (t (algebraMap k B a)) (algebraMap k A a)
        (by rw [ht,AlgHom.commutes])).trans (v.commutes a) }
  exact ⟨w,h⟩
end BUFM.PositiveBG.FibrePolynomial

end

noncomputable section
namespace BUFM.PositiveBG.FibrePolynomial
open scoped Classical
universe u v w
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 480000
variable {k : Type u} {L : Type v} [Field k] [Field L] [Algebra k L]
    {A : Type w} [CommRing A] [Algebra k A]

/-- If one evaluation vanishes whenever another does, they differ
by an automorphism of the ambient normal algebraic extension. -/
theorem same_point [Normal k L] (u v : A →ₐ[k] L)
    (h : ∀ a, u a = 0 → v a = 0) :
    ∃ σ : L ≃ₐ[k] L, ∀ a, σ (u a) = v a := by
  let E : IntermediateField k L := subalgebraEquivIntermediateField u.range
  let r : A →ₐ[k] E := u.rangeRestrict
  have hr : ∀ x y, r x = r y → v x = v y := by
    intro x y e
    have he : u x = u y := congrArg (fun a : E ↦ a.val) e
    exact sub_eq_zero.mp ((map_sub v x y).symm.trans (h _ (by rw [map_sub,he,sub_self])))
  obtain ⟨f,hf⟩ := factor r v u.rangeRestrict_surjective hr
  let g : L →ₐ[k] L := f.liftNormal L
  refine ⟨AlgEquiv.ofBijective g (AlgHom.normal_bijective k L L _),fun a ↦ ?_⟩
  exact (f.liftNormal_commutes L (r a)).trans (hf a)

/-- The values obtained by evaluating the algebra are exactly the
elements fixed by the stabilizer of this evaluation. -/
theorem value_in_image [IsGalois k L] (u : A →ₐ[k] L) (z : L)
    (h : ∀ σ : L ≃ₐ[k] L, (∀ a, σ (u a) = u a) → σ z = z) :
    ∃ a, u a = z := by
  let E : IntermediateField k L := subalgebraEquivIntermediateField u.range
  suffices z ∈ E from u.mem_range.mp this
  rw [← InfiniteGalois.fixedField_fixingSubgroup E,IntermediateField.mem_fixedField_iff]
  intro σ hσ
  exact h σ fun a ↦ (E.mem_fixingSubgroup_iff σ).mp hσ (u a) (u.mem_range.mpr ⟨a,rfl⟩)
end BUFM.PositiveBG.FibrePolynomial

end
end


-- Extended755.E337
section


/-! # Polynomial interpolation from transports on a finite set -/
noncomputable section
namespace BUFM.PositiveBG.FibrePolynomial
open scoped Classical
universe u v w
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 480000
variable {k : Type u} {L : Type v} [Field k] [Field L] [Algebra k L]
    {A : Type w} [CommRing A] [Algebra k A]

/-- Interpolation on a finite collection of geometric points. There
is no requirement that the collection be closed under conjugation. -/
theorem interpolate [IsGalois k L] {X : Type*} (u : X → A →ₐ[k] L) (f : X → L)
    (h : ∀ x y, ∀ σ : L ≃ₐ[k] L, (∀ a, σ (u x a) = u y a) → σ (f x) = f y)
    (s : Finset X) :
    ∃ a : A, ∀ x ∈ s, u x a = f x := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert x s _ ih =>
    obtain ⟨a,ha⟩ := ih
    by_cases he : u x a = f x
    · exact ⟨a,(Finset.forall_mem_insert _ _ _).mpr ⟨he,ha⟩⟩
    have sep (y) (hy : y ∈ s) : ∃ b : A, u y b = 0 ∧ u x b ≠ 0 := by
      by_contra hh
      push_neg at hh
      obtain ⟨σ,hσ⟩ := same_point (u y) (u x) hh
      exact he ((hσ a).symm.trans ((congrArg σ (ha y hy)).trans (h y x σ hσ)))
    choose b hb hx using sep
    let B : A := ∏ y ∈ s.attach, b y y.prop
    have hn : u x B ≠ 0 := by
      unfold B
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun y _ ↦ hx y y.prop
    have hz (y) (hy : y ∈ s) : u y B = 0 := by
      unfold B
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_attach s ⟨y,hy⟩) (hb y hy)
    obtain ⟨c,hc⟩ := value_in_image (u x) ((f x-u x a)/u x B) (by
      intro σ hσ
      rw [map_div₀,map_sub,h x x σ hσ,hσ,hσ])
    refine ⟨a+c*B,(Finset.forall_mem_insert _ _ _).mpr ⟨?_,?_⟩⟩
    · rw [map_add,map_mul,hc,div_mul_cancel₀ _ hn,add_sub_cancel]
    · intro y hy
      rw [map_add,map_mul,hz y hy,mul_zero,add_zero,ha y hy]
end BUFM.PositiveBG.FibrePolynomial

end

noncomputable section
namespace BUFM.PositiveBG.FibrePolynomial
open scoped Classical
universe u v w
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 480000
variable {k : Type u} {L : Type v} [Field k] [Field L] [Algebra k L]
    {A : Type w} [CommRing A] [Algebra k A]

variable {X : Type w} {S : Set (X → L)} {f : X → L}

theorem transport {x y : X} {σ : L ≃ₐ[k] L}
    (h : ∀ b ∈ S, σ (b x) = b y) (hf : f ∈ Algebra.adjoin k S) :
    σ (f x) = f y :=
  (AlgHom.eqOn_adjoin_iff (φ:=σ.toAlgHom.comp (Pi.evalAlgHom k (fun _ : X ↦ L) x))
    (ψ:=Pi.evalAlgHom k (fun _ : X ↦ L) y) (s:=S)).mpr (fun _ hb ↦ h _ hb) hf

/-- On a finite set in a Galois extension, a function is polynomial
in the chosen coordinates over the base field exactly when every
transport of the coordinates transports its values. -/
theorem adjoin_iff [Finite X] [IsGalois k L] :
    f ∈ Algebra.adjoin k S ↔
      ∀ x y, ∀ σ : L ≃ₐ[k] L, (∀ b ∈ S, σ (b x) = b y) → σ (f x) = f y := by
  constructor
  · exact fun hf _ _ _ h ↦ transport h hf
  · intro h
    letI := Fintype.ofFinite X
    let R := Algebra.adjoin k S
    let u (x : X) : R →ₐ[k] L := (Pi.evalAlgHom k (fun _ : X ↦ L) x).comp R.val
    obtain ⟨a,ha⟩ := interpolate u f (fun x y σ hσ ↦
      h x y σ (fun b hb ↦ hσ ⟨b,Algebra.subset_adjoin hb⟩)) Finset.univ
    have he : a.val = f := funext fun x ↦ ha x (Finset.mem_univ _)
    exact he ▸ a.prop
end BUFM.PositiveBG.FibrePolynomial

end
end


-- Extended755.E377
section



/-! # Translation of a smooth flag function between conjugate subgroups -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Jacquet
open Module Matrix Series Control Rect Filter
open scoped Classical Topology
universe u
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace Rect
variable {G F : Type u} [Group G] [Field F] [TopologicalSpace G]
    {C D : Subgroup G} {w : G}

def changeBorel (F : Type u) [Field F] (h : ∀ g ∈ D, w*g*w⁻¹ ∈ C) :
    flags C F →ₗ[F] flags D F where
  toFun f := ⟨fun g ↦ f.val (w*g),by
    constructor
    · intro b x
      have M := f.prop.1 ⟨w*b.val*w⁻¹,h _ b.prop⟩ (w*x)
      simp only [MonoidHom.one_apply,one_mul,mul_assoc,inv_mul_cancel_left] at M
      simpa only [MonoidHom.one_apply,one_mul] using M
    · filter_upwards [f.prop.2] with v hv
      intro a
      simpa only [mul_assoc] using hv (w*a)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Rect
end BUFM.Jacquet
end

set_option autoImplicit false
noncomputable section
namespace BUFM.Jacquet
open Module Matrix Series Control Rect Filter
open scoped Classical Topology
universe u
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace Rect
variable {G F : Type u} [Group G] [Field F] [TopologicalSpace G]
    {C D : Subgroup G} {w : G}

theorem changeBorel_onto (F : Type u) [Field F] (h : ∀ g ∈ D, w*g*w⁻¹ ∈ C)
    (k : ∀ g ∈ C, w⁻¹*g*(w⁻¹)⁻¹ ∈ D) :
    Function.Surjective (changeBorel F h) := by
  intro x
  refine ⟨changeBorel F k x,Subtype.ext (funext fun a ↦ ?_)⟩
  change x.val (w⁻¹*(w*a)) = x.val a
  rw [inv_mul_cancel_left]

theorem changeBorel_acts [IsTopologicalGroup G] (h : ∀ g ∈ D, w*g*w⁻¹ ∈ C)
    (g : G) (x : flags C F) :
    changeBorel F h (action (1 : C →* F) g x) =
      action (1 : D →* F) g (changeBorel F h x) := by
  apply Subtype.ext
  funext a
  change x.val (w*a*g) = x.val (w*(a*g))
  rw [mul_assoc]

end Rect
end BUFM.Jacquet
end

end


-- Extended755.E378
section





/-! # The reversing element for an arbitrary linear order -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Control.Panel
open Matrix Module Jacquet Jacquet.Series Jacquet.Rect Control.Steinberg Iwahori Iwahori.Alcove
universe u
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 480000
namespace OppositeFlags
variable {P : Place.{u}} {ι : Type u} [Fintype ι] [LinearOrder ι]

theorem reflection (P : Place.{u}) (σ : Equiv.Perm ι)
    (g : GL ι P.F) (i j : ι) :
    ((P.mono (constant σ))*g*(P.mono (constant σ))⁻¹).val (σ i) (σ j) = g.val i j := by
  rw [← map_inv,← map_inv,Units.val_mul,Matrix.mul_apply,Finset.sum_eq_single j]
  · rw [P.constant_val,Equiv.Perm.inv_apply_self,if_pos rfl,mul_one,Units.val_mul,
      Matrix.mul_apply,Finset.sum_eq_single i]
    · rw [P.constant_val,if_pos rfl,one_mul]
    · intro k _ hk
      rw [P.constant_val,if_neg (σ.injective.ne hk),zero_mul]
    · exact fun h ↦ False.elim (h (Finset.mem_univ _))
  · intro k _ hk
    rw [P.constant_val,Equiv.Perm.inv_apply_self,if_neg (Ne.symm hk),mul_zero]
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

end OppositeFlags
end BUFM.Control.Panel
end

set_option autoImplicit false
noncomputable section
namespace BUFM.Control.Panel
open Matrix Module Jacquet Jacquet.Series Jacquet.Rect Control.Steinberg Iwahori Iwahori.Alcove
universe u
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 480000
namespace OppositeFlags
variable {P : Place.{u}} {ι : Type u} [Fintype ι] [LinearOrder ι]

theorem reversal (ι : Type u) [Fintype ι] [LinearOrder ι] :
    ∃ σ : Equiv.Perm ι, StrictAnti σ ∧ σ⁻¹ = σ := by
  let e := Fintype.orderIsoFinOfCardEq (α:=ι) rfl
  let σ : Equiv.Perm ι := e.symm.toEquiv.trans (Fin.revPerm.trans e.toEquiv)
  refine ⟨σ,?_,?_⟩
  · intro i j hij
    change e (e.symm j).rev < e (e.symm i).rev
    exact e.strictMono (Fin.rev_lt_rev.mpr (e.symm.strictMono hij))
  ext i
  apply σ.injective
  rw [Equiv.Perm.apply_inv_self]
  change i = e (e.symm (e (e.symm i).rev)).rev
  rw [e.symm_apply_apply,Fin.rev_rev,e.apply_symm_apply]

theorem opposite (P : Place.{u}) (ι : Type u) [Fintype ι] [LinearOrder ι] :
    ∃ w : GL ι P.F, (∀ g ∈ lower ι P.F, w*g*w⁻¹ ∈ P.standardB ι) ∧
      ∀ g ∈ P.standardB ι, w⁻¹*g*(w⁻¹)⁻¹ ∈ lower ι P.F := by
  obtain ⟨σ,h,hi⟩ := reversal ι
  refine ⟨P.mono (constant σ),?_,?_⟩
  · intro g hg i j hj
    obtain ⟨i,rfl⟩ := σ.surjective i
    obtain ⟨j,rfl⟩ := σ.surjective j
    rw [reflection]
    exact lower_iff.mp hg i j (h.lt_iff_lt.mp hj)
  intro g hg
  rw [← map_inv,← map_inv,hi]
  apply lower_iff.mpr
  intro i j hij
  obtain ⟨i,rfl⟩ := σ.surjective i
  obtain ⟨j,rfl⟩ := σ.surjective j
  rw [reflection]
  exact hg (h.lt_iff_lt.mp hij)

end OppositeFlags
end BUFM.Control.Panel
end

end
