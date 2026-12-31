import PencilJStalk


-- PencilJInfinity
section


set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
open Finset
namespace Jacobi
namespace General
variable {p : ℕ} [Fact p.Prime]

open Matrix Module BUFM.PositiveBG
open LinePaths.GeometricLine.Base.GeometricPoint
open Meridians Meridians.Analytic Meridians.ComplexPoints
open scoped ComplexConjugate
open Compass Analytic.Radial
namespace Reflect

variable {Y : Type u} [TopologicalSpace Y] {S A B : Set ℂ} {π : Y → S}
    {L A' B' L' : Set ℂ} {I : Type v} {X : Type w}

def Matches (A A' : Set ℂ) : Prop := ∀ z : ℂ, conj z ∈ A' ↔ z ∈ A

def preimage (e : Matches A A') (a : A') : A :=
  ⟨conj a.val, (e _).mp (by rw [starRingEnd_self_apply]; exact a.prop)⟩

variable (f : Y → Y) (hf : Continuous f) (hp : ∀ y, (π (f y)).val = conj (π y).val)
def move (e : Matches A A') (s : Sheet π A) : Sheet π A' where
  f := ⟨f ∘ s.f ∘ preimage e,
    hf.comp (s.f.continuous.comp (continuous_subtype_val.star.subtype_mk _))⟩
  over a := by
    change (π (f (s.f (preimage e a)))).val = a.val
    rw [hp,s.over,preimage,starRingEnd_self_apply]

theorem moved (e : Matches A A') (s : Sheet π A) {a : A} {b : A'}
    (he : conj a.val = b.val) :
    (move f hf hp e s).f b = f (s.f a) := by
  have t : preimage e b = a := Subtype.ext (by
    change conj b.val = a.val
    rw [←he,starRingEnd_self_apply])
  change f (s.f (preimage e b)) = _
  rw [t]

theorem move_meet (e : Matches A A') (e' : Matches B B') (el : Matches L L')
    {s : Sheet π A} {t : Sheet π B} (hm : Meet s t L) :
    Meet (move f hf hp e s) (move f hf hp e' t) L' := by
  obtain ⟨a,b,ha,hb⟩ := hm
  refine ⟨⟨_,(e _).mpr a.prop⟩,⟨_,(e' _).mpr b.prop⟩,(el _).mpr ha,?_⟩
  rw [moved f hf hp e s (a:=a) rfl,moved f hf hp e' t (a:=b) rfl,hb]

include hf hp in
theorem at_cut (D : Cuts S I) (hc : IsCoveringMap π) (b : X ≃ Cuts.Fibre π 0)
    (i j : I) (h₁ : Matches D.central D.central)
    (h₂ : Matches (D.outer i) (D.outer j))
    (h₃ : Matches (D.lower i) (D.upper j))
    (h₄ : Matches (D.upper i) (D.lower j))
    (a : X → X) (ha : ∀ x, f (b x).val = (b (a x)).val)
    (x : X) : D.meridian hc b j (a (D.meridian hc b i x)) = a x := by
  have hm (y : X) : D.mark hc b (a y) = move f hf hp h₁ (D.mark hc b y) := by
    apply Sheet.unique hc D.main (a:=⟨0,D.base⟩) (b:=⟨0,D.base⟩)
    rw [moved f hf hp h₁ _ (a:=⟨0,D.base⟩) (map_zero _)]
    rw [Cuts.at_origin,Cuts.at_origin,ha]
  obtain ⟨t,hl,hr⟩ := (D.meridian_iff hc b i x _).mp rfl
  rw [D.meridian_iff,hm,hm]
  exact ⟨move f hf hp h₂ t,move_meet f hf hp h₁ h₂ h₄ hr,
    move_meet f hf hp h₁ h₂ h₃ hl⟩

end Reflect

end General
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
open Finset
namespace Jacobi
namespace General
variable {p : ℕ} [Fact p.Prime]

open Matrix Module BUFM.PositiveBG
open LinePaths.GeometricLine.Base.GeometricPoint
open Meridians Meridians.Analytic Meridians.ComplexPoints
open scoped ComplexConjugate
open Compass Analytic.Radial
namespace Reflect

variable {m : ℕ} [NeZero m]

def reverseRay (i : RootIndex.{u} m) : RootIndex.{u} m := ⟨-i.down⟩

theorem reverse_twice (i : RootIndex.{u} m) : reverseRay (reverseRay i) = i :=
  ULift.ext _ _ (neg_neg _)

theorem mirror_ray (i : RootIndex.{u} m) : ray m (reverseRay i) = conj (ray m i) := by
  rw [←Complex.inv_eq_conj (z:=ray m i) (by rw [ray,norm_pow,norm_unit,one_pow])]
  apply eq_inv_of_mul_eq_one_left
  change ray.{u} m ⟨-i.down⟩ * ray.{u} m ⟨i.down⟩ = 1
  rw [←Compass.compose,neg_add_cancel,ray,ZMod.val_zero,pow_zero]

theorem normalized (i : RootIndex.{u} m) (z : ℂ) :
    conj z / ray m (reverseRay i) = conj (z / ray m i) := by
  rw [map_div₀,mirror_ray]

theorem mirror_slit : Matches (slit (ray.{u} m)) (slit (ray.{u} m)) := by
  intro z
  constructor
  · intro h i
    simpa only [normalized,Complex.conj_re,Complex.conj_im,neg_ne_zero] using h (reverseRay i)
  · intro h j
    rw [←reverse_twice j]
    simpa only [normalized,Complex.conj_re,Complex.conj_im,neg_ne_zero] using h (reverseRay j)

theorem mirror_cone (i : RootIndex.{u} m) :
    Matches (cone (ray m) i) (cone (ray m) (reverseRay i)) := by
  intro z
  constructor
  · rintro ⟨h,e⟩
    refine ⟨by rwa [normalized,Complex.conj_re] at h,fun j ↦ ?_⟩
    have t := e ⟨reverseRay j.val,fun he ↦ j.prop
      ((show LeftInverse reverseRay (reverseRay (m:=m)) from reverse_twice).injective he)⟩
    simpa only [normalized,Complex.conj_re] using t
  · rintro ⟨h,e⟩
    refine ⟨by rwa [normalized,Complex.conj_re],?_⟩
    rintro ⟨j,hj⟩
    have t := e ⟨reverseRay j,fun he => hj ((congrArg reverseRay he).trans (reverse_twice j))⟩
    change (conj z / ray m j).re < _
    rw [←reverse_twice j]
    simpa only [normalized,Complex.conj_re] using t

theorem intertwine {Y : Type u} [TopologicalSpace Y] {X : Type u}
    {π : Y → Plane.{u} m} (hπ : IsCoveringMap π) (b : X ≃ Cuts.Fibre π 0)
    (f : Y → Y) (hf : Continuous f)
    (over : ∀ y, (π (f y)).val = conj (π y).val)
    (a : X → X) (ha : ∀ x, f (b x).val = (b (a x)).val) (i : RootIndex.{u} m) (x : X) :
    (separated m).cuts.meridian hπ b (reverseRay i)
      (a ((separated m).cuts.meridian hπ b i x)) = a x := by
  refine at_cut f hf over _ hπ b i _ mirror_slit (mirror_cone i) ?_ ?_ a ha x
  · intro z
    exact and_congr (mirror_cone i z) (by
      change 0 < (_ / ray m (reverseRay i)).im ↔ _
      rw [normalized,Complex.conj_im,neg_pos]; rfl)
  · intro z
    exact and_congr (mirror_cone i z) (by
      change (_ / ray m (reverseRay i)).im < 0 ↔ _
      rw [normalized,Complex.conj_im,neg_neg_iff_pos]; rfl)

end Reflect

end General
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
open Finset
namespace Jacobi
namespace General
variable {p : ℕ} [Fact p.Prime]

open NumberField IsDedekindDomain Dwork.Hecke
open scoped NumberField nonZeroDivisors
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
  {m : ℕ} [NeZero m] {J : Type u} [Fintype J] {s : J → ZMod m}

open BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.Control.Adeles.Pieces BUFM.PositiveBG.RealCohomology.Descent
open BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open BUFM.PositiveBG.SinglePlace.Middle
open BUFM.PoleProof.Fermat
variable {B Ω M : Type u} [Field B] [Field Ω] [CharZero Ω] [Field M] 
    (v : PrimeOf K) (f : kappa v →+* B)
    (j : M →+* Ω) (ρ : rootsOfUnity m M ≃* rootsOfUnity m B)
    (τ : K →ₐ[ℚ] Ω)

open ProjectiveBetti Primes Reduction PositiveBG.SinglePlace
variable {ζ : 𝓞 K} (hz : IsPrimitiveRoot ζ m) {ξ : M} (hx : IsPrimitiveRoot ξ m)
   (Y : Lattice M J m) (hj : Fintype.card J = m)
   (θ : K →ₐ[ℚ] Cplx.{u})
   (he : (std.symm.toRingHom.comp Y.j) ξ = θ ζ)
   {n : ℕ} [NeZero n] (hG : IsUnit (Fintype.card (J → rootsOfUnity m M):ZMod n))

open Matrix Module BUFM.PositiveBG BUFM.Dwork
open PositiveBG.Completions PositiveBG.CharacterPair
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open IntegralLine IntegralLine.SeparateLevels Meridians.ComplexPoints
open BUFM.Singular BUFM.Singular.Integral BUFM.Singular.Integral.WithValues
open BUFM.Singular.Central BUFM.Singular.Fermat
open scoped ComplexConjugate
variable {I : Type u} [Fintype I] (O : Central.Orientation m I)
  {e : I ≃ J} (A : Central.Marking M m e)

open BaseChange.Conjugation Induction
local notation "transport" => BaseChange.Conjugation.moved
variable {c : K ≃ₐ[ℚ] K} (hc : ActsAsConjugation c) 

variable [Algebra L K] (Q : FieldView L K) (β : AlgebraicClosure L →+* ℂ)
   (hr : RealBase L) (hn : Nonreal K) (hD : finrank L K = 2)
   (ha : (std.symm.toRingHom.comp A.j) ξ = θ ζ)

variable {z : Frobenius L} {w : Frobenius K} (hw : w.w = Q.transfer z.w)

open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global.NormClasses.Fundamental
open BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global PlaceRing.DirectArtin

open LinePaths.GeometricLine.Base.GeometricPoint.Meridians Meridians.Analytic
open LinePaths.GeometricLine LinePaths.GeometricLine.Base
open Compass.PencilCharts PurityModel Realization
open Specialization.RadicalCover.Generic.Splitting
open BUFM.PoleProof.Purity
attribute [local instance] Compass.PencilCharts.localPaths
variable (P : PointedLine L m) (hm : 2 < m) {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]
    (A₀ : CoverOn (chosen L m)) (j₁ : X ≃ A₀.atZero)
    (σ : RootIndex.{u} m → Equiv.Perm X) (r : GK L →* Equiv.Perm X)

open Singular.LocalSystem
variable {W : Type u} [Fintype W] [DecidableEq W]
    {Y₀ : Type u} (u₀ : (W → ZMod n) ≃ Y₀)
    (R : GK L →* Matrix W W (ZMod n))

variable (o : Odd (m-3+1)) {a : ℕ}
   (D : PencilCheck.Level β A.U p a) (T : GK L →* Matrix A.W A.W (ZMod (p^a)))

variable {E : Type u} [Field E] [Algebra L E] {u₀ : FieldView L E}
   {t : E} {ht : t^m ≠ 1} (η : Between u₀ t ht)
open PadicInt

variable (B₀ : ZMod m → GL W ℤ)

open Based Based.ResidueColumns SinglePlace.BaseChange.LocalComparison.WD

variable (B₁ : ZMod m → GL A.W ℤ) (hB : A.U.integral.Acts (fun i => (B₁ i).val))

open Compass
namespace Reflect
variable (t₁ : GK L) (ht₁ : realOn β t₁)

def complexPoint (h : realOn β t₁) (x : Point (baseMap β) A₀) : Point (baseMap β) A₀ where
  value := (starRingEnd ℂ).comp x.value
  over u := by
    rw [RingHom.comp_apply,x.over]
    change star (β (algebraMap L (AlgebraicClosure L) u)) = β _
    rw [←h,(actOn t₁).commutes]

theorem complexPoint_cont (h : realOn β t₁) :
    Continuous (complexPoint β A₀ t₁ h) := by
  apply continuous_induced_rng.mpr
  exact continuous_pi fun y => (Point.at_element (B:=A₀) (b:=baseMap β) y).star

theorem complexPoint_zero (h : realOn β t₁) (x : A₀.atZero) :
    complexPoint β A₀ t₁ h (PencilCheck.complexZero β x).val =
       (PencilCheck.complexZero β (onZero P A₀ (P.sections.zero t₁) x)).val := by
  apply Point.ext
  intro a
  change star (β ((A₀.coordinate (initial L m) x).val a)) = β _
  rw [←h]
  exact congrArg β ((P.paths.tower P.identify A₀).zero t₁ x a)

theorem onZero_ext {x y : P.Γ}
    (h : ∀ A₁ : CoverOn (chosen L m), ∀ z : A₁.atZero, onZero P A₁ x z = onZero P A₁ y z) :
    x = y := by
  apply P.identify.injective
  apply CategoryTheory.Aut.ext
  apply CategoryTheory.NatTrans.ext
  funext A₁
  ext z
  obtain ⟨a,rfl⟩ := (P.paths.fromZero A₁).surjective z
  exact (P.paths.fromZero A₁).symm.injective (h A₁ a)

include ht₁ in
theorem reflects (i : RootIndex.{u} m) :
    inner P t₁ (gen P β hm i) = (gen P β hm (reverseRay i))⁻¹ := by
  apply Subtype.ext
  rw [inner_formula,Subgroup.coe_inv,mul_inv_eq_iff_eq_mul,eq_inv_mul_iff_mul_eq]
  apply onZero_ext
  intro A₁ z
  simp only [map_mul,Equiv.Perm.mul_apply]
  let b := Equiv.ofBijective _ (Realization.bijection P β hm A₁)
  have hb := intertwine ((Compass.analytic_on (baseMap β) A₁).1)
    (Equiv.refl _) (complexPoint β A₁ t₁ ht₁) (complexPoint_cont β A₁ t₁ ht₁)
    (fun _ => rfl) (b.permCongr (onZero P A₁ (P.sections.zero t₁))) (by
      intro x
      obtain ⟨a,rfl⟩ := b.surjective x
      rw [Equiv.permCongr_apply,Equiv.symm_apply_apply]
      exact complexPoint_zero β P A₁ t₁ ht₁ a) i (PencilCheck.complexZero β z)
  apply (Realization.bijection P β hm A₁).injective
  have e (v : A₁.atZero) : b.permCongr (onZero P A₁ (P.sections.zero t₁))
      (PencilCheck.complexZero β v) =
      PencilCheck.complexZero β (onZero P A₁ (P.sections.zero t₁) v) :=
    congrArg b (congrArg (onZero P A₁ (P.sections.zero t₁)) (b.symm_apply_apply v))
  rw [gen_action P β hm A₁,e,e,gen_action P β hm A₁] at hb
  exact hb

end Reflect

end General
end Jacobi
end BUFM.PoleProof
end


end


-- PencilJReflectBetti
section


set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
open Finset
namespace Jacobi
namespace General
variable {p : ℕ} [Fact p.Prime]

open Matrix Module BUFM.PositiveBG
open LinePaths.GeometricLine.Base.GeometricPoint
open Meridians Meridians.Analytic Meridians.ComplexPoints
open scoped ComplexConjugate
open Compass Analytic.Radial
namespace Reflect

variable {m : ℕ} [NeZero m]

open BUFM.Singular BUFM.Singular.Fermat BUFM.Singular.Pencil BUFM.Singular.LocalSystem
open BUFM.Singular.Integral BUFM.Singular.Integral.WithValues
open Compass.PencilCharts
attribute [local instance] Compass.PencilCharts.localPaths
variable {J : Type u} [Fintype J] {W : Type u} [Fintype W] [DecidableEq W]

theorem mirror_mem (x : Plane.{u} m) : conj x.val ∈ baseSet.{u} m := by
  rintro ⟨i,hi⟩
  exact x.prop ⟨reverseRay i,by rw [mirror_ray,hi,starRingEnd_self_apply]⟩

def mirror (m : ℕ) [NeZero m] : C(Plane.{u} m,Plane.{u} m) :=
  ⟨fun x => ⟨_,mirror_mem x⟩,continuous_subtype_val.star.subtype_mk _⟩

def rawConj (x : Raw (t.{u} m) m J) : Raw (t.{u} m) m J := by
  refine ⟨(mirror m x.val.1,fun i => conj (x.val.2 i)),?_,?_⟩
  · intro h
    apply x.prop.1
    funext i
    apply (starRingEnd ℂ).injective
    rw [Pi.zero_apply,map_zero]
    exact congrFun h i
  · have e := congrArg (starRingEnd ℂ) x.prop.2
    simp only [map_sum,map_mul,map_pow,map_prod,map_natCast] at e
    exact e

theorem rawConj_respects (x y : Raw (t.{u} m) m J) (h : similar x y) :
    Pencil.point (rawConj x) = Pencil.point (rawConj y) := by
  obtain ⟨e,a,ha,h⟩ := h
  apply Quotient.sound
  refine ⟨congrArg (mirror m) e,conj a,(map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr ha,
    fun i ↦ ?_⟩
  change conj (y.val.2 i) = conj a * conj (x.val.2 i)
  rw [h,map_mul]

theorem rawConj_continuous : Continuous (rawConj (m:=m) (J:=J)) := by
  apply Continuous.subtype_mk
  refine ((mirror m).continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk ?_
  exact continuous_pi fun i ↦ ((continuous_apply i).comp
    (continuous_snd.comp continuous_subtype_val)).star

def realLift (m : ℕ) [NeZero m] (J : Type u) [Fintype J] : Lift (mapTo m J) where
  base := mirror m
  total := ⟨Quotient.lift (fun x ↦ Pencil.point (rawConj x)) rawConj_respects,
    (Pencil.quotient (t.{u} m) m J).continuous_iff.mpr
      ((Pencil.quotient (t.{u} m) m J).continuous.comp rawConj_continuous)⟩
  over x := Quotient.inductionOn x (fun _ ↦ rfl)

theorem atZero (x : Fibre m J) :
    (realLift m J).total (centralFibre (zero.{u} m) x).val =
      (centralFibre (zero.{u} m) (conjugation m J x)).val := by
  refine Quot.inductionOn x (fun y ↦ ?_)
  have h : mirror m (start.{u} m) = start.{u} m := Subtype.ext (map_zero (starRingEnd ℂ))
  change (realLift m J).total (centralFibre (zero.{u} m) (Fermat.line y)).val =
    (centralFibre (zero.{u} m) (Fermat.line (conjugateCone y))).val
  rw [centre_line,centre_line]
  change Pencil.point (rawConj (central (zero.{u} m) y)) =
    Pencil.point (central (zero.{u} m) (conjugateCone y))
  exact congrArg Pencil.point (Subtype.ext (Prod.ext h rfl))

end Reflect

end General
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
open Finset
namespace Jacobi
namespace General
variable {p : ℕ} [Fact p.Prime]

open Matrix Module BUFM.PositiveBG
open LinePaths.GeometricLine.Base.GeometricPoint
open Meridians Meridians.Analytic Meridians.ComplexPoints
open scoped ComplexConjugate
open Compass Analytic.Radial
namespace Reflect

variable {m : ℕ} [NeZero m]

open BUFM.Singular BUFM.Singular.Fermat BUFM.Singular.Pencil BUFM.Singular.LocalSystem
open BUFM.Singular.Integral BUFM.Singular.Integral.WithValues
open Compass.PencilCharts
attribute [local instance] Compass.PencilCharts.localPaths
variable {J : Type u} [Fintype J] {W : Type u} [Fintype W] [DecidableEq W]

theorem involution_on_integers {X : Type u} [AddCommGroup X] (j : X →+ ℤ)
    (hj : Injective j) (f : X →+ X) (hf : Involutive f) (x : X) :
    f x = x ∨ f x = -x := by
  have h : j (f x) • x = j x • f x := by
    apply hj
    simp only [map_zsmul,zsmul_eq_mul,Int.cast_id,mul_comm]
  have he := congrArg j (congrArg f h)
  simp only [map_zsmul,hf x,zsmul_eq_mul,Int.cast_id,←sq] at he
  exact (eq_or_eq_neg_of_sq_eq_sq _ _ he).imp (fun h => hj h) (fun h => hj (h.trans (map_neg _ _).symm))

theorem push_twice (m : ℕ) [NeZero m] (J : Type u) [Fintype J] (n : ℕ) :
    Involutive (push n (conjugation m J)) := by
  have e : (conjugation m J).comp (conjugation m J) = ContinuousMap.id _ := by
    apply ContinuousMap.ext
    intro x
    induction x using Quot.inductionOn with
    | _ x =>
      change conjugation m J (conjugation m J (Singular.Fermat.line x)) = Singular.Fermat.line x
      rw [BUFM.PoleProof.Fermat.conj_line,BUFM.PoleProof.Fermat.conj_line]
      apply congrArg Singular.Fermat.line
      exact Subtype.ext (funext fun i => star_star _)
  intro x
  rw [←push_comp,e,push_id]

theorem acts_on_top (hm : 2 < m) (hc : Fintype.card J = m)
    (O : Central.Orientation m J) :
    let z := O.P.fundamental
    push (top (m-3)) (conjugation m J) z = z ∨
      push (top (m-3)) (conjugation m J) z = -z := by
  obtain ⟨e⟩ := Central.Join.Project.cyclic (n:=top (m-3)) (J:=J)
    ⟨m-2,by unfold top; omega⟩ (by unfold top; omega)
  exact involution_on_integers (e.toAddMonoidHom.comp (push _ (Ambient.includePoint m J)))
    (e.injective.comp O.embedding) _ (push_twice m J _) _

theorem sign (hm : 2 < m) (hc : Fintype.card J = m) (O : Central.Orientation m J)
    (b : (W → ℤ) ≃+ H (Fibre m J) (m-3)) :
    let T := cohomologyMatrix b O.P (conjugation m J)
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      ∀ v, push (m-3) (conjugation m J) (b v) = b (s • (T *ᵥ v)) := by
  obtain ⟨s,hs,hz⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
        push _ (conjugation m J) O.P.fundamental = s • O.P.fundamental := by
    rcases acts_on_top hm hc O with h|h
    · exact ⟨1,.inl rfl,by simpa using h⟩
    · exact ⟨-1,.inr rfl,by simpa using h⟩
  refine ⟨s,hs,fun v => ?_⟩
  have h := cap_push (Integral.degree (m-3)) (conjugation m J) (integralFrame b O.P v) O.P.fundamental
  rw [hz,map_zsmul,AddMonoidHom.smul_apply,matrix_on_basis] at h
  have d (x : W → ℤ) :
      Integral.cap (Integral.degree (m-3)) O.P.fundamental (integralFrame b O.P x) = b x :=
    O.P.dual.apply_symm_apply _
  rw [d,d] at h
  have e := congrArg (push _ (conjugation m J)) h
  rw [map_zsmul,push_twice] at e
  rw [map_zsmul,←e,smul_smul]
  rcases hs with rfl|rfl <;> simp

end Reflect

end General
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
open Finset
namespace Jacobi
namespace General
variable {p : ℕ} [Fact p.Prime]

open NumberField IsDedekindDomain Dwork.Hecke
open scoped NumberField nonZeroDivisors
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
  {m : ℕ} [NeZero m] {J : Type u} [Fintype J] {s : J → ZMod m}

open BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.Control.Adeles.Pieces BUFM.PositiveBG.RealCohomology.Descent
open BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open BUFM.PositiveBG.SinglePlace.Middle
open BUFM.PoleProof.Fermat
variable {B Ω M : Type u} [Field B] [Field Ω] [CharZero Ω] [Field M] 
    (v : PrimeOf K) (f : kappa v →+* B)
    (j : M →+* Ω) (ρ : rootsOfUnity m M ≃* rootsOfUnity m B)
    (τ : K →ₐ[ℚ] Ω)

open ProjectiveBetti Primes Reduction PositiveBG.SinglePlace
variable {ζ : 𝓞 K} (hz : IsPrimitiveRoot ζ m) {ξ : M} (hx : IsPrimitiveRoot ξ m)
   (Y : Lattice M J m) (hj : Fintype.card J = m)
   (θ : K →ₐ[ℚ] Cplx.{u})
   (he : (std.symm.toRingHom.comp Y.j) ξ = θ ζ)
   {n : ℕ} [NeZero n] (hG : IsUnit (Fintype.card (J → rootsOfUnity m M):ZMod n))

open Matrix Module BUFM.PositiveBG BUFM.Dwork
open PositiveBG.Completions PositiveBG.CharacterPair
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open IntegralLine IntegralLine.SeparateLevels Meridians.ComplexPoints
open BUFM.Singular BUFM.Singular.Integral BUFM.Singular.Integral.WithValues
open BUFM.Singular.Central BUFM.Singular.Fermat
open scoped ComplexConjugate
variable {I : Type u} [Fintype I] (O : Central.Orientation m I)
  {e : I ≃ J} (A : Central.Marking M m e)

open BaseChange.Conjugation Induction
local notation "transport" => BaseChange.Conjugation.moved
variable {c : K ≃ₐ[ℚ] K} (hc : ActsAsConjugation c) 

variable [Algebra L K] (Q : FieldView L K) (β : AlgebraicClosure L →+* ℂ)
   (hr : RealBase L) (hn : Nonreal K) (hD : finrank L K = 2)
   (ha : (std.symm.toRingHom.comp A.j) ξ = θ ζ)

variable {z : Frobenius L} {w : Frobenius K} (hw : w.w = Q.transfer z.w)

open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global.NormClasses.Fundamental
open BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global PlaceRing.DirectArtin

open LinePaths.GeometricLine.Base.GeometricPoint.Meridians Meridians.Analytic
open LinePaths.GeometricLine LinePaths.GeometricLine.Base
open Compass.PencilCharts PurityModel Realization
open Specialization.RadicalCover.Generic.Splitting
open BUFM.PoleProof.Purity
attribute [local instance] Compass.PencilCharts.localPaths
variable (P : PointedLine L m) (hm : 2 < m) {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]
    (A₀ : CoverOn (chosen L m)) (j₁ : X ≃ A₀.atZero)
    (σ : RootIndex.{u} m → Equiv.Perm X) (r : GK L →* Equiv.Perm X)

open Singular.LocalSystem
variable {W : Type u} [Fintype W] [DecidableEq W]
    {Y₀ : Type u} (u₀ : (W → ZMod n) ≃ Y₀)
    (R : GK L →* Matrix W W (ZMod n))

variable (o : Odd (m-3+1)) {a : ℕ}
   (D : PencilCheck.Level β A.U p a) (T : GK L →* Matrix A.W A.W (ZMod (p^a)))

variable {E : Type u} [Field E] [Algebra L E] {u₀ : FieldView L E}
   {t : E} {ht : t^m ≠ 1} (η : Between u₀ t ht)
open PadicInt

variable (B₀ : ZMod m → GL W ℤ)

open Based Based.ResidueColumns SinglePlace.BaseChange.LocalComparison.WD

variable (B₁ : ZMod m → GL A.W ℤ) (hB : A.U.integral.Acts (fun i => (B₁ i).val))

open Compass
namespace Reflect
variable (t₁ : GK L) (ht₁ : realOn β t₁)

open Singular.Pencil
theorem atOriginMatrices (T₀ : (A.W → ℤ) → (A.W → ℤ))
    (he : ∀ v, push (m-3) (conjugation m I) (A.U.basis v) = A.U.basis (T₀ v))
    (i : RootIndex.{u} m) (x : A.W → ℤ) :
    A.U.integral.turn (-i.down) (T₀ (A.U.integral.turn i.down x)) = T₀ x := by
  let r := realLift m I
  let D := A.U.lattice
  let a := D.centered (zero.{u} m)
  let f := a.action (m-3) r
  have e : r.base (start.{u} m) = start.{u} m := Subtype.ext (map_zero (starRingEnd ℂ))
  have eq (v : A.W → ℤ) :
      f (A.U.integral.base v).val = (A.U.integral.base (T₀ v)).val :=
    a.lift_marked r (centralFibre (zero.{u} m)) (conjugation m I)
      (D.atlas.normalized _) e atZero D.basis.toEquiv T₀ he v
  exact intertwine A.U.integral.cover A.U.integral.base f (a.action_continuous _ r)
    (fun _ => rfl) T₀ eq i x

include hB hm in
theorem cohomological (hc : Fintype.card I = m) (i : RootIndex.{u} m) :
    (B₁ (-i.down)).val * conjBetti O A * (B₁ i.down).val = conjBetti O A := by
  obtain ⟨s,hs,hc'⟩ := sign hm hc O A.U.basis
  apply Matrix.ext_of_mulVec_single
  intro j
  have he := atOriginMatrices A (fun v => s • (conjBetti O A *ᵥ v)) hc' i (Pi.single j 1)
  rw [hB,hB,Matrix.mulVec_smul,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec] at he
  rcases hs with rfl|rfl <;> simpa only [conjBetti,one_smul,neg_smul,neg_inj] using he

end Reflect

end General
end Jacobi
end BUFM.PoleProof
end


end


-- PencilJTransportReal
section


set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
open Finset
namespace Jacobi
namespace General
variable {p : ℕ} [Fact p.Prime]

open NumberField IsDedekindDomain Dwork.Hecke
open scoped NumberField nonZeroDivisors
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
  {m : ℕ} [NeZero m] {J : Type u} [Fintype J] {s : J → ZMod m}

open BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.Control.Adeles.Pieces BUFM.PositiveBG.RealCohomology.Descent
open BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open BUFM.PositiveBG.SinglePlace.Middle
open BUFM.PoleProof.Fermat
variable {B Ω M : Type u} [Field B] [Field Ω] [CharZero Ω] [Field M] 
    (v : PrimeOf K) (f : kappa v →+* B)
    (j : M →+* Ω) (ρ : rootsOfUnity m M ≃* rootsOfUnity m B)
    (τ : K →ₐ[ℚ] Ω)

open ProjectiveBetti Primes Reduction PositiveBG.SinglePlace
variable {ζ : 𝓞 K} (hz : IsPrimitiveRoot ζ m) {ξ : M} (hx : IsPrimitiveRoot ξ m)
   (Y : Lattice M J m) (hj : Fintype.card J = m)
   (θ : K →ₐ[ℚ] Cplx.{u})
   (he : (std.symm.toRingHom.comp Y.j) ξ = θ ζ)
   {n : ℕ} [NeZero n] (hG : IsUnit (Fintype.card (J → rootsOfUnity m M):ZMod n))

open Matrix Module BUFM.PositiveBG BUFM.Dwork
open PositiveBG.Completions PositiveBG.CharacterPair
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open IntegralLine IntegralLine.SeparateLevels Meridians.ComplexPoints
open BUFM.Singular BUFM.Singular.Integral BUFM.Singular.Integral.WithValues
open BUFM.Singular.Central BUFM.Singular.Fermat
open scoped ComplexConjugate
variable {I : Type u} [Fintype I] (O : Central.Orientation m I)
  {e : I ≃ J} (A : Central.Marking M m e)

open BaseChange.Conjugation Induction
local notation "transport" => BaseChange.Conjugation.moved
variable {c : K ≃ₐ[ℚ] K} (hc : ActsAsConjugation c) 

variable [Algebra L K] (Q : FieldView L K) (β : AlgebraicClosure L →+* ℂ)
   (hr : RealBase L) (hn : Nonreal K) (hD : finrank L K = 2)
   (ha : (std.symm.toRingHom.comp A.j) ξ = θ ζ)

variable {z : Frobenius L} {w : Frobenius K} (hw : w.w = Q.transfer z.w)

open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global.NormClasses.Fundamental
open BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global PlaceRing.DirectArtin

open LinePaths.GeometricLine.Base.GeometricPoint.Meridians Meridians.Analytic
open LinePaths.GeometricLine LinePaths.GeometricLine.Base
open Compass.PencilCharts PurityModel Realization
open Specialization.RadicalCover.Generic.Splitting
open BUFM.PoleProof.Purity
attribute [local instance] Compass.PencilCharts.localPaths
variable (P : PointedLine L m) (hm : 2 < m) {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]
    (A₀ : CoverOn (chosen L m)) (j₁ : X ≃ A₀.atZero)
    (σ : RootIndex.{u} m → Equiv.Perm X) (r : GK L →* Equiv.Perm X)

open Singular.LocalSystem
variable {W : Type u} [Fintype W] [DecidableEq W]
    {Y₀ : Type u} (u₀ : (W → ZMod n) ≃ Y₀)
    (R : GK L →* Matrix W W (ZMod n))

variable (o : Odd (m-3+1)) {a : ℕ}
   (D : PencilCheck.Level β A.U p a) (T : GK L →* Matrix A.W A.W (ZMod (p^a)))

variable {E : Type u} [Field E] [Algebra L E] {u₀ : FieldView L E}
   {t : E} {ht : t^m ≠ 1} (η : Between u₀ t ht)
open PadicInt

variable (B₀ : ZMod m → GL W ℤ)

open Based Based.ResidueColumns SinglePlace.BaseChange.LocalComparison.WD

variable (B₁ : ZMod m → GL A.W ℤ) (hB : A.U.integral.Acts (fun i => (B₁ i).val))

def CompatibleAt (g : GK L) (H : Matrix W W (ZMod n)) : Prop :=
  ∀ (i : RootIndex.{u} m),
    (finiteTurns β P hm B₀ n (inner P g (gen P β hm i))).val * H =
      H * (Int.castRingHom _).mapMatrix (B₀ i.down).val

theorem CompatibleAt.all (g : GK L) (h : CompatibleAt β P hm B₀ g (R g))
    (x : P.pr.ker) :
    (finiteTurns β P hm B₀ n (inner P g x)).val * R g =
      R g * (finiteTurns β P hm B₀ n x).val := by
  let F := finiteTurns β P hm B₀ n
  let t := R.toHomUnits g
  have he : F.comp (inner P g) = (MulAut.conj t).toMonoidHom.comp F := by
    refine Realization.unique P β hm ((finiteTurns_loc β P hm B₀).comp_continuous (inner_cont P g))
      ((finiteTurns_loc β P hm B₀).comp (MulAut.conj t)) ?_
    intro i
    change F (inner P g (gen P β hm i)) = t * F (gen P β hm i) * t⁻¹
    rw [eq_mul_inv_iff_mul_eq]
    unfold F
    rw [finiteTurns_on]
    exact Units.ext (h i)
  have hh : F (inner P g x) = t * F x * t⁻¹ := DFunLike.congr_fun he x
  exact congrArg Units.val (eq_mul_inv_iff_mul_eq.mp hh)

theorem CompatibleAt.mul (g h : GK L) (hg : CompatibleAt β P hm B₀ g (R g))
    (hh : CompatibleAt β P hm B₀ h (R h)) : CompatibleAt β P hm B₀ (g*h) (R (g*h)) := by
  intro i
  have he (x : P.pr.ker) : inner P (g*h) x = inner P g (inner P h x) := by
    apply Subtype.ext
    simp only [inner_formula,map_mul,_root_.mul_inv_rev,mul_assoc]
  rw [he,map_mul,←mul_assoc,CompatibleAt.all β P hm R B₀ g hg,mul_assoc,hh,mul_assoc]

theorem CompatibleAt.closed (hR : IsLocallyConstant R) :
    IsClosed {g | CompatibleAt β P hm B₀ g (R g)} := by
  unfold CompatibleAt
  rw [Set.setOf_forall]
  apply isClosed_iInter
  intro i
  let B := (Int.castRingHom (ZMod n)).mapMatrix (B₀ i.down).val
  have hh : Continuous (fun g => inner P g (gen P β hm i)) :=
    Continuous.subtype_mk ((P.sections.cont.mul continuous_const).mul P.sections.cont.inv) _
  have h := (((finiteTurns_loc (n:=n) β P hm B₀).comp_continuous hh).comp₂ hR
    (fun x y => x.val * y = y * B)).isClosed_fiber True
  simpa only [eq_iff_iff,iff_true] using h

end General
end Jacobi
end BUFM.PoleProof
end

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 2600
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical Topology
open Function Filter Set Metric
open Finset
namespace Jacobi
namespace General
variable {p : ℕ} [Fact p.Prime]

open NumberField IsDedekindDomain Dwork.Hecke
open scoped NumberField nonZeroDivisors
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
  {m : ℕ} [NeZero m] {J : Type u} [Fintype J] {s : J → ZMod m}

open BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral.Diagonal
open BUFM.Control.Adeles.Pieces BUFM.PositiveBG.RealCohomology.Descent
open BUFM.PositiveBG.SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open BUFM.PositiveBG.SinglePlace.Middle
open BUFM.PoleProof.Fermat
variable {B Ω M : Type u} [Field B] [Field Ω] [CharZero Ω] [Field M] 
    (v : PrimeOf K) (f : kappa v →+* B)
    (j : M →+* Ω) (ρ : rootsOfUnity m M ≃* rootsOfUnity m B)
    (τ : K →ₐ[ℚ] Ω)

open ProjectiveBetti Primes Reduction PositiveBG.SinglePlace
variable {ζ : 𝓞 K} (hz : IsPrimitiveRoot ζ m) {ξ : M} (hx : IsPrimitiveRoot ξ m)
   (Y : Lattice M J m) (hj : Fintype.card J = m)
   (θ : K →ₐ[ℚ] Cplx.{u})
   (he : (std.symm.toRingHom.comp Y.j) ξ = θ ζ)
   {n : ℕ} [NeZero n] (hG : IsUnit (Fintype.card (J → rootsOfUnity m M):ZMod n))

open Matrix Module BUFM.PositiveBG BUFM.Dwork
open PositiveBG.Completions PositiveBG.CharacterPair
open BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint
open IntegralLine IntegralLine.SeparateLevels Meridians.ComplexPoints
open BUFM.Singular BUFM.Singular.Integral BUFM.Singular.Integral.WithValues
open BUFM.Singular.Central BUFM.Singular.Fermat
open scoped ComplexConjugate
variable {I : Type u} [Fintype I] (O : Central.Orientation m I)
  {e : I ≃ J} (A : Central.Marking M m e)

open BaseChange.Conjugation Induction
local notation "transport" => BaseChange.Conjugation.moved
variable {c : K ≃ₐ[ℚ] K} (hc : ActsAsConjugation c) 

variable [Algebra L K] (Q : FieldView L K) (β : AlgebraicClosure L →+* ℂ)
   (hr : RealBase L) (hn : Nonreal K) (hD : finrank L K = 2)
   (ha : (std.symm.toRingHom.comp A.j) ξ = θ ζ)

variable {z : Frobenius L} {w : Frobenius K} (hw : w.w = Q.transfer z.w)

open PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent
open BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global.NormClasses.Fundamental
open BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global PlaceRing.DirectArtin

open LinePaths.GeometricLine.Base.GeometricPoint.Meridians Meridians.Analytic
open LinePaths.GeometricLine LinePaths.GeometricLine.Base
open Compass.PencilCharts PurityModel Realization
open Specialization.RadicalCover.Generic.Splitting
open BUFM.PoleProof.Purity
attribute [local instance] Compass.PencilCharts.localPaths
variable (P : PointedLine L m) (hm : 2 < m) {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]
    (A₀ : CoverOn (chosen L m)) (j₁ : X ≃ A₀.atZero)
    (σ : RootIndex.{u} m → Equiv.Perm X) (r : GK L →* Equiv.Perm X)

open Singular.LocalSystem
variable {W : Type u} [Fintype W] [DecidableEq W]
    {Y₀ : Type u} (u₀ : (W → ZMod n) ≃ Y₀)
    (R : GK L →* Matrix W W (ZMod n))

variable (o : Odd (m-3+1)) {a : ℕ}
   (D : PencilCheck.Level β A.U p a) (T : GK L →* Matrix A.W A.W (ZMod (p^a)))

variable {E : Type u} [Field E] [Algebra L E] {u₀ : FieldView L E}
   {t : E} {ht : t^m ≠ 1} (η : Between u₀ t ht)
open PadicInt

variable (B₀ : ZMod m → GL W ℤ)

open Based Based.ResidueColumns SinglePlace.BaseChange.LocalComparison.WD

variable (B₁ : ZMod m → GL A.W ℤ) (hB : A.U.integral.Acts (fun i => (B₁ i).val))

include hB in
theorem CompatibleAt.infinity (hc : Fintype.card I = m) (t₁ : GK L) (ht₁ : realOn β t₁) :
    CompatibleAt β P hm B₁ t₁ (conjBettiMod O A n) := by
  intro i
  rw [Reflect.reflects β P hm t₁ ht₁,map_inv,finiteTurns_on]
  let c := Int.castRingHom (ZMod n)
  let G := Matrix.GeneralLinearGroup.map c (B₁ (-i.down))
  change (G⁻¹).val * _ = _
  have he : G.val * (conjBettiMod O A n * c.mapMatrix (B₁ i.down).val) = conjBettiMod O A n := by
    change c.mapMatrix (B₁ (-i.down)).val * (c.mapMatrix _ * c.mapMatrix _) = c.mapMatrix _
    rw [←mul_assoc,←map_mul,←map_mul,Reflect.cohomological O A hm B₁ hB hc]
  exact (congrArg ((G⁻¹).val * ·) he).symm.trans (by rw [←mul_assoc,Units.inv_mul,one_mul])

include hB hr in
theorem finite_compat_iff (hc : Fintype.card I = m) (hh : atMostTwo L m)
    (hT : IsLocallyConstant T)
    (hi : ∀ t : GK L, realOn β t → T t = conjBettiMod O A (p^a)) :
    finiteCompat β P hm T B₁ ↔
      ∀ z : Frobenius L, z.v ∉ atPrime L p → z.v ∉ atPrime L m →
        fixesRoots m z.φ⁻¹ → CompatibleAt β P hm B₁ z.φ⁻¹ (T z.φ⁻¹) := by
  refine ⟨fun h z _ _ _ => h _,?_⟩
  intro h g
  obtain ⟨t,ht⟩ := real_origin β _ (hr _) rfl
  refine propagate (all_chebotarev L) hh (finite_modulus (NeZero.ne m) L) ht
    (P:=fun g => CompatibleAt β P hm B₁ g (T g))
    (CompatibleAt.closed β P hm T B₁ hT) (CompatibleAt.mul β P hm T B₁) ?_ h g
  change CompatibleAt β P hm B₁ t (T t)
  rw [hi t ht]
  exact CompatibleAt.infinity O A β P hm B₁ hB hc t ht

end General
end Jacobi
end BUFM.PoleProof
end


end
