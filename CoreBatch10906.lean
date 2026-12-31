import Lean
import Verify
import IndependentCovers


-- CuspidalFunctions
section





/-! # Local factors extracted from cuspidal function spaces on the finite adeles -/

noncomputable section
namespace BUFM.PositiveBG.CuspidalTensor
open scoped TensorProduct Classical
open TensorProduct LinearMap Module
universe u
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 192000
variable {k G G' V U X Y : Type u} [Field k]
    [AddCommGroup V] [Module k V] [AddCommGroup U] [Module k U]
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    {r : G → Module.End k V} {s : G' → Module.End k U}
    {a : G → Module.End k X} {b : G' → Module.End k Y}

/-- Separating a single local factor of an algebraic restricted tensor product. -/
structure Factor (r : G → Module.End k V) (a : G → Module.End k X) where
  M : Type u
  [add : AddCommGroup M]
  [module : Module k M]
  identify : V ⊗[k] M ≃ₗ[k] X
  act : ∀ g v m, a g (identify (v ⊗ₜ[k] m)) = identify (r g v ⊗ₜ[k] m)

attribute [instance] Factor.add Factor.module

def Factor.insert (F : Factor r a) (m : F.M) : V →ₗ[k] X :=
  F.identify.toLinearMap.comp ((TensorProduct.mk k V F.M).flip m)

theorem Factor.insert_apply (F : Factor r a) (m : F.M) (v : V) :
    F.insert m v = F.identify (v ⊗ₜ[k] m) := rfl

theorem Factor.on_pure (F : Factor r a) (f : X →ₗ[k] Y) (hf : f ≠ 0) :
    ∃ m : F.M, ∃ v, f (F.insert m v) ≠ 0 := by
  by_contra! h
  have he : f.comp F.identify.toLinearMap = 0 :=
    TensorProduct.ext' fun v m ↦ h m v
  apply hf
  ext x
  obtain ⟨t,rfl⟩ := F.identify.surjective x
  exact DFunLike.congr_fun he t

theorem Factor.functional (F : Factor r a) (f : X →ₗ[k] k) (hf : f ≠ 0) :
    ∃ l : V →ₗ[k] k, l ≠ 0 ∧ ∀ g c, (∀ x, f (a g x) = c * f x) →
      ∀ v, l (r g v) = c * l v := by
  obtain ⟨m,v,hv⟩ := F.on_pure f hf
  refine ⟨f.comp (F.insert m), fun h ↦ hv (DFunLike.congr_fun h v),?_⟩
  intro g c e x
  simpa only [LinearMap.comp_apply,F.insert_apply,F.act] using e (F.identify (x ⊗ₜ[k] m))

theorem Factor.separate (F : Factor r a) {x : X} (hx : x ≠ 0) :
    ∃ P : X →ₗ[k] V, P x ≠ 0 ∧ ∀ g v, P (a g v) = r g (P v) := by
  let b := Module.Free.chooseBasis k F.M
  let e := F.identify.symm.trans (TensorProduct.equivFinsuppOfBasisRight b)
  obtain ⟨i,hi⟩ : ∃ i, e x i ≠ 0 := by
    by_contra! h
    apply hx
    apply e.injective
    rw [map_zero]
    exact Finsupp.ext h
  let P := (Finsupp.lapply (R:=k) i).comp e.toLinearMap
  have ev (v : V) (m : F.M) :
      P (F.identify (v ⊗ₜ[k] m)) = b.repr m i • v := by
    change (TensorProduct.equivFinsuppOfBasisRight b
      (F.identify.symm (F.identify (v ⊗ₜ[k] m)))) i = _
    rw [LinearEquiv.symm_apply_apply,TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply]
  refine ⟨P,hi,fun g v ↦ ?_⟩
  have eq : (P.comp (a g)).comp F.identify.toLinearMap =
      ((r g).comp P).comp F.identify.toLinearMap := by
    apply TensorProduct.ext'
    intro w m
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,F.act,ev,map_smul]
  obtain ⟨v,rfl⟩ := F.identify.surjective v
  exact DFunLike.congr_fun eq v

def Simple (r : G → Module.End k V) : Prop :=
  ∀ L : Submodule k V, (∀ g, ∀ v ∈ L, r g v ∈ L) → L = ⊥ ∨ L = ⊤

theorem Simple.surj (h : Simple s) (f : V →ₗ[k] U) {v : V} (hf : f v ≠ 0)
    (e : ∀ g x, ∃ y, f y = s g (f x)) : Function.Surjective f := by
  apply LinearMap.range_eq_top.mp
  refine (h (LinearMap.range f) ?_).resolve_left ?_
  · rintro g _ ⟨x,rfl⟩
    exact e g x
  intro he
  exact hf (DFunLike.congr_fun (LinearMap.range_eq_bot.mp he) v)

theorem Factor.laws (F : Factor r a) [Nontrivial X] (hr : Simple r) (g : G) (c : k)
    (h : ∀ x, a g x = c • x) : ∀ v, r g v = c • v := by
  obtain ⟨x,hx⟩ := exists_ne (0 : X)
  obtain ⟨P,hP,eq⟩ := F.separate hx
  intro v
  obtain ⟨y,rfl⟩ := hr.surj P hP (fun g v ↦ ⟨a g v,eq g v⟩) v
  rw [← eq,h,map_smul]

theorem Factor.compare (F : Factor r a) (H : Factor s b)
    (hr : Simple r) (hs : Simple s)
    (φ : G → G') (hφ : Function.Surjective φ) (χ : G → k) (hχ : ∀ g, χ g ≠ 0)
    (T : X →ₗ[k] Y) (hT : T ≠ 0)
    (h : ∀ g x, b (φ g) (T x) = χ g • T (a g x)) :
    ∃ f : V ≃ₗ[k] U, ∀ g v, s (φ g) (f v) = χ g • f (r g v) := by
  obtain ⟨m,v,hv⟩ := F.on_pure T hT
  obtain ⟨P,hP,e⟩ := H.separate hv
  let f := (P.comp T).comp (F.insert m)
  have hn : f v ≠ 0 := hP
  have eq (g x) : s (φ g) (f x) = χ g • f (r g x) := by
    change s (φ g) (P (T (F.identify (x ⊗ₜ[k] m)))) = _
    rw [← e,h,F.act,map_smul]
    rfl
  have hi : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    refine (hr (LinearMap.ker f) ?_).resolve_right ?_
    · intro g x hx
      have h₀ := (eq g x).symm
      rw [LinearMap.mem_ker.mp hx,map_zero] at h₀
      exact (smul_eq_zero.mp h₀).resolve_left (hχ g)
    intro htop
    exact hn (DFunLike.congr_fun (LinearMap.ker_eq_top.mp htop) v)
  have hu : Function.Surjective f := by
    apply hs.surj f hn
    intro y x
    obtain ⟨g,rfl⟩ := hφ y
    exact ⟨χ g • r g x, (map_smul _ _ _).trans (eq g x).symm⟩
  exact ⟨LinearEquiv.ofBijective f ⟨hi,hu⟩,eq⟩

theorem Factor.link (F : Factor r a) (H : Factor s b) (hr : Simple r) (hs : Simple s)
    (φ : G → G') (hφ : Function.Surjective φ) (T : X →ₗ[k] Y) (hT : T ≠ 0)
    (h : ∀ g x, T (a g x) = b (φ g) (T x)) :
    ∃ f : V ≃ₗ[k] U, ∀ g v, f (r g v) = s (φ g) (f v) := by
  obtain ⟨f,hf⟩ := F.compare H hr hs φ hφ (fun _ ↦ 1) (fun _ ↦ one_ne_zero) T hT
    (fun g x ↦ by rw [h,one_smul])
  exact ⟨f,fun g x ↦ by rw [hf,one_smul]⟩

end BUFM.PositiveBG.CuspidalTensor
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
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus

open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module

open LocalType.Logarithm

open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors

open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalWD.Infinity.LocalType.Logarithm
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ} {W : CuspidalData.{u}}

namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor

open Matrix IsDedekindDomain
abbrev Ix (n : ℕ) := ULift.{u} (Fin n)
abbrev component (v : Place K) : (panel v).F ≃+* fieldAt v :=
  IsFractionRing.ringEquivOfRingEquiv (K:=FractionRing (O v)) (L:=fieldAt v) (FiniteUnits.equiv v)

def atPlace (v : Place K) : FiniteAdeleRing (𝓞 K) K →+* (panel v).F where
  toFun x := (component v).symm (x (spectrum v))
  map_one' := map_one _
  map_zero' := map_zero _
  map_mul' x y := map_mul _ (x (spectrum v)) (y (spectrum v))
  map_add' x y := map_add _ (x (spectrum v)) (y (spectrum v))

theorem determine {x y : FiniteAdeleRing (𝓞 K) K}
    (h : ∀ v : Place K, atPlace v x = atPlace v y) : x = y :=
  FiniteAdeleRing.ext K fun i ↦ (component (FiniteUnits.place i)).symm.injective (h _)

theorem here (v : Place K) (x : (panel v).F) :
    atPlace v (oneFactor v (component v x)) = x := by
  change (component v).symm (Pi.mulSingle
      (f:=fun i : HeightOneSpectrum (𝓞 K) ↦ i.adicCompletion K)
      (spectrum v) (component v x) (spectrum v)) = _
  rw [Pi.mulSingle_eq_same,RingEquiv.symm_apply_apply]

theorem away {w v : Place K} (h : w ≠ v) (x : (panel v).F) :
    atPlace w (oneFactor v (component v x)) = 1 := by
  have he : spectrum w ≠ spectrum v := fun e ↦ h (Subtype.ext (congrArg (·.asIdeal) e))
  change (component w).symm (Pi.mulSingle
      (f:=fun i : HeightOneSpectrum (𝓞 K) ↦ i.adicCompletion K)
      (spectrum v) (component v x) (spectrum w)) = _
  rw [Pi.mulSingle_eq_of_ne he,map_one]

local instance (priority := 4000) (n : ℕ) : DecidableEq (Ix.{u} n) := LinearOrder.toDecidableEq

abbrev FiniteGL (K : Type u) [Field K] [NumberField K] (n : ℕ) :=
  GL (Ix.{u} n) (FiniteAdeleRing (𝓞 K) K)
abbrev LocalGL {K : Type u} [Field K] [NumberField K] (n : ℕ) (v : Place K) :=
  GL (Ix.{u} n) (panel v).F

theorem matrix_by_place {X Y : Matrix (Ix.{u} n) (Ix.{u} n) (FiniteAdeleRing (𝓞 K) K)}
    (h : ∀ v : Place K, (atPlace v).mapMatrix X = (atPlace v).mapMatrix Y) : X = Y := by
  apply Matrix.ext
  intro i j
  exact determine fun v ↦ congrArg (fun Z : Matrix _ _ (panel v).F ↦ Z i j) (h v)

/-- A finite adelic matrix equal to X at v and to the identity elsewhere. -/
def atOnePlace (v : Place K) (X : Matrix (Ix.{u} n) (Ix.{u} n) (panel v).F) :
    Matrix (Ix.{u} n) (Ix.{u} n) (FiniteAdeleRing (𝓞 K) K) :=
  X.map (fun x ↦ oneFactor v (component v x)) -
    (1 : Matrix (Ix.{u} n) (Ix.{u} n) (panel v).F).map (fun x ↦ oneFactor v (component v x)) + 1

theorem atOnePlace_eq (v : Place K) (X : Matrix (Ix.{u} n) (Ix.{u} n) (panel v).F) :
    (atPlace v).mapMatrix (atOnePlace v X) = X := by
  have h (Y : Matrix (Ix.{u} n) (Ix.{u} n) (panel v).F) :
      (atPlace v).mapMatrix (Y.map fun x ↦ oneFactor v (component v x)) = Y :=
    Matrix.ext fun i j ↦ here v (Y i j)
  rw [atOnePlace,map_add,map_sub,h,h,map_one,sub_add_cancel]

theorem atOnePlace_ne {v w : Place K} (h : w ≠ v) (X : Matrix (Ix.{u} n) (Ix.{u} n) (panel v).F) :
    (atPlace w).mapMatrix (atOnePlace v X) = 1 := by
  have e (Y : Matrix (Ix.{u} n) (Ix.{u} n) (panel v).F) :
      (atPlace w).mapMatrix (Y.map fun x ↦ oneFactor v (component v x)) =
        Matrix.of fun _ _ ↦ (1 : (panel w).F) :=
    Matrix.ext fun i j ↦ away h (Y i j)
  rw [atOnePlace,map_add,map_sub,e,e,map_one,sub_self,zero_add]

def placedMatrix (v : Place K) (n : ℕ) :
    Matrix (Ix.{u} n) (Ix.{u} n) (panel v).F →*
      Matrix (Ix.{u} n) (Ix.{u} n) (FiniteAdeleRing (𝓞 K) K) where
  toFun := atOnePlace v
  map_one' := by
    apply matrix_by_place
    intro w
    rcases eq_or_ne w v with rfl | h
    · rw [atOnePlace_eq,map_one]
    rw [atOnePlace_ne h,map_one]
  map_mul' X Y := by
    apply matrix_by_place
    intro w
    rw [map_mul]
    rcases eq_or_ne w v with rfl | h
    · rw [atOnePlace_eq,atOnePlace_eq,atOnePlace_eq]
    rw [atOnePlace_ne h,atOnePlace_ne h,atOnePlace_ne h,one_mul]

def onePlace (v : Place K) (n : ℕ) : LocalGL n v →* FiniteGL K n := Units.map (placedMatrix v n)

theorem determinant (v : Place K) (g : LocalGL n v) :
    GeneralLinearGroup.det (onePlace v n g) = slot v (GeneralLinearGroup.det g) := by
  apply Units.ext
  apply determine
  intro w
  change atPlace w (atOnePlace v g.val).det =
    atPlace w (oneFactor v (component v g.val.det))
  rw [RingHom.map_det]
  rcases eq_or_ne w v with rfl | h
  · rw [atOnePlace_eq,here]
  rw [atOnePlace_ne h,Matrix.det_one,away h]

theorem transpose_atOnePlace (v : Place K) (X : Matrix (Ix.{u} n) (Ix.{u} n) (panel v).F) :
    (atOnePlace v X)ᵀ = atOnePlace v Xᵀ := by
  apply matrix_by_place
  intro w
  change (atOnePlace v X)ᵀ.map (atPlace w) = _
  rw [Matrix.transpose_map]
  change ((atPlace w).mapMatrix (atOnePlace v X))ᵀ = _
  rcases eq_or_ne w v with rfl | h
  · rw [atOnePlace_eq,atOnePlace_eq]
  rw [atOnePlace_ne h,atOnePlace_ne h,transpose_one]

theorem slot_dual (v : Place K) (g : LocalGL n v) :
    Hermitian.dual (onePlace v n g) = onePlace v n (inverseTranspose v (Ix.{u} n) g) := by
  apply Units.ext
  exact transpose_atOnePlace v g.inv

theorem slot_commute (v w : Place K) (hne : v ≠ w) (g : LocalGL n v) (h : LocalGL n w) :
    Commute (onePlace v n g) (onePlace w n h) := by
  apply Units.ext
  apply matrix_by_place
  intro i
  change (atPlace i).mapMatrix (atOnePlace v g.val * atOnePlace w h.val) =
    (atPlace i).mapMatrix (atOnePlace w h.val * atOnePlace v g.val)
  rw [map_mul,map_mul]
  rcases eq_or_ne i v with rfl | hi
  · rw [atOnePlace_ne hne,mul_one,one_mul]
  rw [atOnePlace_ne hi,mul_one,one_mul]

/-- A space of functions on the infinite and finite factors. Right translations
at the finite places are the only translations needed below. -/
abbrev Functions (D : Type u) (K : Type u) [Field K] [NumberField K] (n : ℕ) :=
  D → FiniteGL K n → ULift.{u} ℂ

def translate {D : Type u} (g : FiniteGL K n) : Module.End (ULift.{u} ℂ) (Functions D K n) where
  toFun f d a := f d (a*g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

structure Space (D : Type u) (K : Type u) [Field K] [NumberField K] (n : ℕ) where
  functions : Submodule (ULift.{u} ℂ) (Functions D K n)
  [nonzero : Nontrivial functions]
  stable : ∀ g : FiniteGL K n, ∀ f ∈ functions, translate g f ∈ functions

attribute [instance] Space.nonzero

variable {D : Type u}

def Space.action (X : Space D K n) : FiniteGL K n →* Module.End (ULift.{u} ℂ) X.functions where
  toFun g := (translate g).restrict (fun _ ↦ X.stable g _)
  map_one' := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext d x
    change (f.val d (x*1)) = _
    rw [mul_one]
    rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext d x
    change f.val d (x*(g*h)) = f.val d (x*g*h)
    rw [mul_assoc]

def Space.localAt (X : Space D K n) (v : Place K) :
    LocalGL n v →* Module.End (ULift.{u} ℂ) X.functions :=
  X.action.comp (onePlace v n)

variable {L : Type u} [Field L] [NumberField L] {E : Type u}
    {X : Space D K n} {Y : Space E L n}
section
def Space.contains (X : Space D K n) (Y : Space E L n)
    (σ : E → D) (φ : FiniteGL L n ≃* FiniteGL K n)
    (a : E → FiniteGL L n → (ULift.{u} ℂ)ˣ) : Prop :=
  ∀ f ∈ X.functions, (fun d g ↦ (a d g).val * f (σ d) (φ g)) ∈ Y.functions

variable {σ : E → D} {φ : FiniteGL L n ≃* FiniteGL K n}
    {a : E → FiniteGL L n → (ULift.{u} ℂ)ˣ}

def Space.contains.map (h : X.contains Y σ φ a) :
    X.functions →ₗ[ULift.{u} ℂ] Y.functions where
  toFun f := ⟨_,h f.val f.property⟩
  map_add' _ _ := Subtype.ext (funext fun _ ↦ funext fun _ ↦ mul_add _ _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ ↦ funext fun _ ↦ mul_left_comm _ _ _)

theorem Space.contains.nonzero (h : X.contains Y σ φ a) (hs : Function.Surjective σ) :
    h.map ≠ 0 := by
  intro hz
  obtain ⟨x,hx⟩ := exists_ne (0 : X.functions)
  apply hx
  apply Subtype.ext
  funext d g
  obtain ⟨e,rfl⟩ := hs d
  obtain ⟨y,rfl⟩ := φ.surjective g
  have h₀ : (a e y).val * x.val (σ e) (φ y) = 0 :=
    congrArg (fun f : Y.functions ↦ f.val e y) (DFunLike.congr_fun hz x)
  exact (mul_eq_zero.mp h₀).resolve_left (a e y).ne_zero

theorem Space.contains.evaluate (h : X.contains Y σ φ a)
    (g : FiniteGL L n) (c : ULift.{u} ℂ)
    (hc : ∀ e y, (a e (y*g)).val = c * (a e y).val) (x : X.functions) :
    Y.action g (h.map x) = c • h.map (X.action (φ g) x) := by
  apply Subtype.ext
  funext e y
  change (a e (y*g)).val * x.val (σ e) (φ (y*g)) =
    c * ((a e y).val * x.val (σ e) (φ y * φ g))
  rw [hc,map_mul,mul_assoc]

end

section
/-- The tensor product theorem is used separately at each finite place. -/
def Realizes (X : Space D K n) {v : Place K} (U : LocalSpace (panel v) (Ix.{u} n)) :=
  Nonempty (CuspidalTensor.Factor (k:=ULift.{u} ℂ) (V:=U.space) (X:=X.functions)
    U.r (X.localAt v))

theorem isSimple {v : Place K} {U : LocalSpace (panel v) (Ix.{u} n)} (h : U.simple) :
    CuspidalTensor.Simple (k:=ULift.{u} ℂ) (V:=U.space) U.r := by
  letI := (placeTopology v).top
  letI := (placeTopology v).ring
  exact h.simple

theorem pull_local {v : Place K} {w : Place L}
    {U : LocalSpace (panel v) (Ix.{u} n)} {V : LocalSpace (panel w) (Ix.{u} n)}
    (hU : U.simple) (hV : V.simple) (hX : Realizes (v:=v) X U) (hY : Realizes (v:=w) Y V)
    {σ : E → D} {φ : FiniteGL L n ≃* FiniteGL K n}
    (hs : Function.Surjective σ) (h : X.contains Y σ φ (fun _ _ ↦ 1))
    (t : LocalGL n w ≃* LocalGL n v) (he : ∀ g, φ (onePlace w n g) = onePlace v n (t g)) :
    ∃ f : V.space ≃ₗ[ULift.{u} ℂ] U.space, ∀ g x, f (V.r g x) = U.r (t g) (f x) := by
  obtain ⟨F⟩ := hX
  obtain ⟨M⟩ := hY
  obtain ⟨f,hf⟩ := F.link M (isSimple hU) (isSimple hV) t.symm t.symm.surjective
      h.map (h.nonzero hs) (by
        intro g x
        have eq := h.evaluate (onePlace w n (t.symm g)) 1 (by intros; simp) x
        rw [he,t.apply_symm_apply,one_smul] at eq
        exact eq.symm)
  refine ⟨f.symm,fun g y ↦ ?_⟩
  obtain ⟨x,rfl⟩ := f.surjective y
  have e := hf (t g) x
  rw [t.symm_apply_apply] at e
  rw [← e,f.symm_apply_apply,f.symm_apply_apply]

end

section
def weight (A : D → (ULift.{u} ℂ)ˣ) (χ : Ideles K →* ℂˣ)
    (d : D) (x : FiniteGL K n) :=
  A d * Units.map complexLift.{u}.toMonoidHom (χ (GeneralLinearGroup.det x))

theorem local_twist {v : Place K} {Y : Space D K n}
    {U V : LocalSpace (panel v) (Ix.{u} n)}
    (hU : U.simple) (hV : V.simple) (hX : Realizes (v:=v) X U) (hY : Realizes (v:=v) Y V)
    {A : D → (ULift.{u} ℂ)ˣ} {χ : Ideles K →* ℂˣ}
    (h : X.contains Y id (MulEquiv.refl _) (weight A χ)) :
    smoothTwist (b:=v) χ U V := by
  obtain ⟨F⟩ := hX
  obtain ⟨M⟩ := hY
  let c (g : LocalGL n v) := Units.map complexLift.{u}.toMonoidHom
    (χ (slot v (GeneralLinearGroup.det g)))
  refine F.compare M (isSimple hU) (isSimple hV) id Function.surjective_id
    (fun g ↦ (c g).val) (fun g ↦ (c g).ne_zero) h.map (h.nonzero Function.surjective_id) ?_
  intro g x
  apply h.evaluate (onePlace v n g) (c g).val _ x
  intro e y
  unfold weight c
  rw [map_mul,determinant,map_mul,map_mul,← mul_assoc,mul_comm _ (Units.map _ _),Units.val_mul]

theorem dual_local {v : Place K} {Y : Space D K n}
    {U V : LocalSpace (panel v) (Ix.{u} n)}
    (hU : U.simple) (hV : V.simple) (hX : Realizes (v:=v) X U) (hY : Realizes (v:=v) Y V)
    {σ : D → D} (hs : Function.Surjective σ)
    (h : X.contains Y σ Hermitian.dual (fun _ _ ↦ 1)) :
    linkedSpaces (v:=v) (contragredientModel U) V := by
  obtain ⟨f,hf⟩ := pull_local hU hV hX hY hs h (inverseTranspose v (Ix.{u} n)) (slot_dual v)
  refine ⟨f.symm,fun g x ↦ ?_⟩
  obtain ⟨y,rfl⟩ := f.surjective x
  exact (congrArg f.symm (hf g y)).symm.trans
    ((f.symm_apply_apply _).trans (congrArg (V.r g) (f.symm_apply_apply y).symm))

end

section
def FourierCoefficient (X : Space D K n) : Prop :=
  ∃ f : X.functions →ₗ[ULift.{u} ℂ] ULift.{u} ℂ, f ≠ 0 ∧
    ∀ v : Place K, letI := (placeTopology v).top
      ∃ ψ : Multiplicative (panel v).F →* (ULift.{u} ℂ)ˣ, ψ ≠ 1 ∧
        (∀ᶠ a in 𝓝 (0 : (panel v).F), ψ (Multiplicative.ofAdd a) = 1) ∧
        ∀ (g : LocalGL n v), (∀ i j, j < i → g.val i j = 0) → (∀ i, g.val i i = 1) →
          ∀ x, f (X.localAt v g x) = (ψ (Multiplicative.ofAdd
            (∑ i, ∑ j, if j.down.val = i.down.val + 1 then g.val i j else 0))).val * f x

theorem FourierCoefficient.generic (h : FourierCoefficient X) {v : Place K}
    {U : LocalSpace (panel v) (Ix.{u} n)} (e : Realizes (v:=v) X U) :
    hasWhittaker (b:=v) U := by
  obtain ⟨f,hf,hχ⟩ := h
  obtain ⟨ψ,hne,ht,hw⟩ := hχ v
  obtain ⟨F⟩ := e
  obtain ⟨l,hl,t⟩ := F.functional f hf
  exact ⟨ψ,hne,ht,l,hl,fun g hg he ↦ t g _ (hw g hg he)⟩

def Space.Scalar (X : Space D K n) (χ : Ideles K →* ℂˣ) : Prop :=
  ∀ v : Place K, ∀ z : (panel v).Fˣ, ∀ x,
    X.localAt v (Jacquet.Parabolic.Blocks.scalarElement (Ix.{u} n) _ z) x =
      complexLift.{u} (χ (slot v z)).val • x

theorem Space.Scalar.restrict {χ : Ideles K →* ℂˣ} (h : X.Scalar χ) {v : Place K}
    {U : LocalSpace (panel v) (Ix.{u} n)} (hU : U.simple) (e : Realizes (v:=v) X U) :
    U.centralAction ((Units.coeHom ℂ).comp (χ.comp (slot v))) := by
  obtain ⟨F⟩ := e
  exact fun z ↦ F.laws (isSimple hU) _ _ (h v z)

end

section
def scalarAtFinite (n : ℕ) : Ideles K →* FiniteGL K n :=
  Units.map (Matrix.scalar (Ix.{u} n)).toMonoidHom

theorem onePlace_center (v : Place K) (z : (panel v).Fˣ) :
    onePlace v n (Jacquet.Parabolic.Blocks.scalarElement (Ix.{u} n) _ z) =
      scalarAtFinite n (slot v z) := by
  apply Units.ext
  apply matrix_by_place
  intro w
  change (atPlace w).mapMatrix (atOnePlace v (Matrix.scalar (Ix.{u} n) z.val)) =
    (atPlace w).mapMatrix (Matrix.scalar (Ix.{u} n) (oneFactor v (component v z.val)))
  have he (x : FiniteAdeleRing (𝓞 K) K) : (atPlace w).mapMatrix (Matrix.scalar (Ix.{u} n) x) =
      Matrix.scalar (Ix.{u} n) (atPlace w x) := by
    apply Matrix.ext
    intro i j
    change atPlace w ((Matrix.scalar (Ix.{u} n) x) i j) = _
    simp only [Matrix.scalar_apply,Matrix.diagonal_apply,apply_ite (atPlace w),map_zero]
  rw [he]
  rcases eq_or_ne w v with rfl | h
  · rw [atOnePlace_eq,here]
  rw [atOnePlace_ne h,away h,map_one]

def Space.central (X : Space D K n) (χ : Ideles K →* ℂˣ) : Prop :=
  ∀ z : Ideles K, ∀ x, X.action (scalarAtFinite n z) x = complexLift.{u} (χ z).val • x

theorem Space.central.at_place {χ : Ideles K →* ℂˣ} (h : X.central χ) : X.Scalar χ := by
  intro v z x
  change X.action (onePlace v n _) x = _
  rw [onePlace_center]
  exact h _ _

end

section
open PlaceRing.DirectArtin.AlgebraicUnits

theorem map_m {x : Place K} {y : Place L} (r : O x ≃+* O y) {n : ℕ} {a : O x}
    (h : a ∈ maximalIdeal (O x) ^ n) : r a ∈ maximalIdeal (O y) ^ n := by
  have hi : Ideal.map r (maximalIdeal (O x)) ≤ maximalIdeal (O y) := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro t ht
    change ¬ IsUnit (r t)
    exact fun h ↦ ht ((isUnit_map_iff r _).mp h)
  have hh := Ideal.mem_map_of_mem r h
  rw [Ideal.map_pow] at hh
  exact Ideal.pow_right_mono hi n hh

theorem complete_unique [Algebra K L] {x : Place K} {y : Place L}
    {r s : O y ≃+* O x} (h : extendsIntegers x y r) (k : extendsIntegers x y s) :
    r = s := by
  suffices r.symm = s.symm from congrArg RingEquiv.symm this
  ext a : 1
  apply sub_eq_zero.mp
  apply PlaceRing.eq (I:=y.val)
  intro n
  obtain ⟨z,hz⟩ := surj_mod x n (Ideal.Quotient.mk _ a)
  have he : incl x.val z - a ∈ maximalIdeal (O x) ^ n := Ideal.Quotient.eq.mp hz
  have hr := map_m r.symm he
  have hs := map_m s.symm he
  rw [map_sub,← h z,RingEquiv.symm_apply_apply] at hr
  rw [map_sub,← k z,RingEquiv.symm_apply_apply] at hs
  have hm := (maximalIdeal (O y) ^ n).sub_mem hs hr
  rw [sub_sub_sub_cancel_left,← eval_kernel, RingHom.mem_ker] at hm
  rw [hm,map_zero]

end

section
/-- Transport of a completion is unique on all elements, so there is no
extra choice of a coordinate for an individual smooth factor. -/
abbrev fractions {v : Place K} {w : Place L} (r : O w ≃+* O v) :
    (panel w).F ≃+* (panel v).F :=
  IsFractionRing.ringEquivOfRingEquiv (K:=FractionRing (O w)) (L:=FractionRing (O v)) r

theorem whole {v : Place K} {w : Place L} (r : O w ≃+* O v) (z : integers w) :
    component v (fractions (v:=v) (w:=w) r ((component w).symm z.val)) =
      (FiniteUnits.equiv v (r ((FiniteUnits.equiv w).symm z))).val := by
  let t := (FiniteUnits.equiv w).symm z
  have he (b : O w) : component w (algebraMap (O w) (FractionRing (O w)) b) =
      (FiniteUnits.equiv w b).val :=
    IsFractionRing.ringEquivOfRingEquiv_algebraMap (K:=FractionRing (O w)) (L:=fieldAt w) (FiniteUnits.equiv w) b
  have h : (component w).symm z.val = algebraMap (O w) (FractionRing (O w)) t := by
    apply (component w).injective
    rw [he,RingEquiv.apply_symm_apply]
    change z.val = (FiniteUnits.equiv w ((FiniteUnits.equiv w).symm z)).val
    rw [RingEquiv.apply_symm_apply]
  rw [h]
  have ha : fractions (v:=v) (w:=w) r (algebraMap (O w) (FractionRing (O w)) t) =
      algebraMap (O v) (FractionRing (O v)) (r t) :=
    IsFractionRing.ringEquivOfRingEquiv_algebraMap (K:=FractionRing (O w)) (L:=FractionRing (O v)) r t
  rw [ha]
  exact IsFractionRing.ringEquivOfRingEquiv_algebraMap (K:=FractionRing (O v)) (L:=fieldAt v) (FiniteUnits.equiv v) (r t)

abbrev Reindex (t : Place K ≃ Place L) :=
  ∀ (v : Place K) (w : Place L), t v = w → O w ≃+* O v

def pullRing (t : Place K ≃ Place L) (r : Reindex t)
    (x : FiniteAdeleRing (𝓞 L) L) : FiniteAdeleRing (𝓞 K) K :=
  ⟨fun i ↦ component (FiniteUnits.place i) (fractions (v:=FiniteUnits.place i)
      (w:=t (FiniteUnits.place i)) (r _ _ rfl) (atPlace _ x)),by
    let f := fun i : HeightOneSpectrum (𝓞 K) ↦ spectrum (t (FiniteUnits.place i))
    have hf : Function.Injective f := by
      intro i j e
      exact HeightOneSpectrum.ext (congrArg Subtype.val
        (t.injective (Subtype.ext (congrArg (·.asIdeal) e))))
    have ha := eventually_cofinite.mpr ((eventually_cofinite.mp x.property).preimage hf.injOn)
    filter_upwards [ha] with i hi
    let q := r (FiniteUnits.place i) _ rfl
    exact (whole (v:=FiniteUnits.place i) (w:=t (FiniteUnits.place i)) q ⟨_,hi⟩).symm ▸
      (FiniteUnits.equiv (FiniteUnits.place i) (q ((FiniteUnits.equiv (t (FiniteUnits.place i))).symm ⟨_,hi⟩))).prop⟩

end

section
theorem pull_value {t : Place K ≃ Place L} (r : Reindex t)
    (x : FiniteAdeleRing (𝓞 L) L) {v : Place K} {w : Place L} (e : t v = w) :
    atPlace v (pullRing t r x) = fractions (v:=v) (w:=w) (r v w e) (atPlace w x) := by
  subst w
  exact (component v).symm_apply_apply _

def Reindex.reverse {t : Place K ≃ Place L} (r : Reindex t) : Reindex t.symm :=
  fun y x e ↦ (r x y (t.symm_apply_eq.mp e).symm).symm

def pullEquiv (t : Place K ≃ Place L) (r : Reindex t) :
    FiniteAdeleRing (𝓞 L) L ≃+* FiniteAdeleRing (𝓞 K) K where
  toFun := pullRing t r
  invFun := pullRing t.symm (Reindex.reverse r)
  left_inv x := by
    apply determine
    intro w
    obtain ⟨v,rfl⟩ := t.surjective w
    rw [pull_value (Reindex.reverse r) _ (t.symm_apply_apply v),pull_value r _ (rfl : t v = t v)]
    exact (fractions (v:=v) (w:=t v) (r v _ rfl)).symm_apply_apply _
  right_inv x := by
    apply determine
    intro v
    rw [pull_value r _ (rfl : t v = t v),
      pull_value (Reindex.reverse r) _ (t.symm_apply_apply v)]
    exact (fractions (v:=v) (w:=t v) (r v _ rfl)).apply_symm_apply _
  map_mul' x y := by
    apply determine
    intro v
    rw [map_mul,pull_value r _ (rfl : t v = t v),pull_value r _ (rfl : t v = t v),
      pull_value r _ (rfl : t v = t v),map_mul,map_mul]
  map_add' x y := by
    apply determine
    intro v
    rw [map_add,pull_value r _ (rfl : t v = t v),pull_value r _ (rfl : t v = t v),
      pull_value r _ (rfl : t v = t v),map_add,map_add]

end

section
def changeGL (n : ℕ) (t : Place K ≃ Place L) (r : Reindex t) :
    FiniteGL L n ≃* FiniteGL K n where
  toFun := GeneralLinearGroup.map (pullEquiv t r).toRingHom
  invFun := GeneralLinearGroup.map (pullEquiv t r).symm.toRingHom
  left_inv g := Units.ext (Matrix.ext fun i j ↦ (pullEquiv t r).symm_apply_apply (g.val i j))
  right_inv g := Units.ext (Matrix.ext fun i j ↦ (pullEquiv t r).apply_symm_apply (g.val i j))
  map_mul' := (GeneralLinearGroup.map (pullEquiv t r).toRingHom).map_mul

theorem change_value {t : Place K ≃ Place L} (r : Reindex t) (g : FiniteGL L n)
    {v : Place K} {w : Place L} (e : t v = w) :
    (atPlace v).mapMatrix (changeGL n t r g).val =
      (fractions (v:=v) (w:=w) (r v w e)).toRingHom.mapMatrix ((atPlace w).mapMatrix g.val) :=
  Matrix.ext fun i j ↦ pull_value r (g.val i j) e

theorem change_slot {t : Place K ≃ Place L} (r : Reindex t) {v : Place K} {w : Place L}
    (e : t v = w) (g : LocalGL n w) :
    changeGL n t r (onePlace w n g) =
      onePlace v n (matrixIso (fractions (v:=v) (w:=w) (r v w e)) (Ix.{u} n) g) := by
  subst w
  apply Units.ext
  apply matrix_by_place
  intro z
  rw [change_value r _ (rfl : t z = t z)]
  change (fractions (v:=z) (w:=t z) (r z _ rfl)).toRingHom.mapMatrix
      ((atPlace (t z)).mapMatrix (atOnePlace (t v) g.val)) =
      (atPlace z).mapMatrix (atOnePlace v _)
  rcases eq_or_ne z v with rfl | hz
  · rw [atOnePlace_eq,atOnePlace_eq]
    rfl
  rw [atOnePlace_ne (t.injective.ne hz),atOnePlace_ne hz,map_one]

end

section
theorem places_bijective [Algebra K L] (f : K ≃ₐ[ℚ] L) (hf : ∀ x, f x = algebraMap K L x) :
    Function.Bijective (fun w : Place L ↦ Reduction.below K w) := by
  let t := RingOfIntegers.mapRingEquiv f.toRingEquiv
  have he (w : Place L) : w.val.comap t = (Reduction.below K w).val :=
    ideal_over_iso f hf rfl
  constructor
  · intro x y h
    dsimp only at h
    apply Subtype.ext
    rw [← Ideal.map_comap_of_surjective t t.surjective x.val,
      ← Ideal.map_comap_of_surjective t t.surjective y.val,he,he,h]
  intro v
  let J := v.val.comap t.symm
  have e : J.comap t = v.val := by
    apply Ideal.ext
    intro a
    change t.symm (t a) ∈ v.val ↔ _
    rw [RingEquiv.symm_apply_apply]
  have hJ : J ≠ ⊥ := by
    intro h
    apply v.property.2
    rw [← e,h]
    apply Ideal.ext
    intro a
    change t a = 0 ↔ a = 0
    exact map_eq_zero_iff t t.injective
  let w : Place L := ⟨J,v.property.1.comap t.symm,hJ⟩
  exact ⟨w,Subtype.ext ((he w).symm.trans e)⟩

def placeMap [Algebra K L] (f : K ≃ₐ[ℚ] L) (hf : ∀ x, f x = algebraMap K L x) :
    Place K ≃ Place L :=
  (Equiv.ofBijective _ (places_bijective f hf)).symm

theorem placeMap_spec [Algebra K L] (f : K ≃ₐ[ℚ] L) (hf : ∀ x, f x = algebraMap K L x)
    {v : Place K} {w : Place L} : placeMap f hf v = w ↔ Reduction.below K w = v :=
  (placeMap f hf).apply_eq_iff_eq_symm_apply.trans eq_comm

def components [Algebra K L] (f : K ≃ₐ[ℚ] L) (hf : ∀ x, f x = algebraMap K L x) :
    Reindex (placeMap f hf) :=
  fun _ _ e ↦ (completion_over_iso f hf ((placeMap_spec f hf).mp e)).choose

def moveGroup [Algebra K L] (f : K ≃ₐ[ℚ] L) (hf : ∀ x, f x = algebraMap K L x) (n : ℕ) :=
  changeGL n (placeMap f hf) (components f hf)

end

section
theorem change_local [Algebra K L] (f : K ≃ₐ[ℚ] L) (hf : ∀ x, f x = algebraMap K L x)
    {v : Place K} {w : Place L} (e : Reduction.below K w = v)
    (r : O w ≃+* O v) (hr : extendsIntegers v w r)
    {U : LocalSpace (panel v) (Ix.{u} n)} {V : LocalSpace (panel w) (Ix.{u} n)}
    (hU : U.simple) (hV : V.simple) (hX : Realizes (v:=v) X U) (hY : Realizes (v:=w) Y V)
    {σ : E → D} (hs : Function.Surjective σ)
    (h : X.contains Y σ (moveGroup f hf n) (fun _ _ ↦ 1)) :
    matchesAlong (x:=v) (y:=w) r U V := by
  have ew := (placeMap_spec f hf).mpr e
  have er : r = components f hf v w ew :=
    complete_unique hr (completion_over_iso f hf e).choose_spec
  subst r
  exact pull_local hU hV hX hY hs h
    (matrixIso (fractions (v:=v) (w:=w) (components f hf v w ew)) (Ix.{u} n))
    (change_slot (components f hf) ew)

end

section
/-- The variables in D are the infinite coordinates. The proof uses no
analytic structure on them. One common space is used for every finite place. -/
structure Models (R : Realizations.{u}) where
  D : ∀ (K : Type u) [Field K] [NumberField K] (_n : ℕ), Type u
  π : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ}, (R.all K n).Rep → Space (D K n) K n
  tensor : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (x : (R.all K n).Rep)
    (v : Place K), Realizes (v:=v) (π x) ((R.all K n).space x v)

structure Global (R : Realizations.{u}) (A : Models R) : Prop where
  fourier : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (x : (R.all K n).Rep),
    FourierCoefficient (A.π x)
  dual : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (x : (R.all K n).Rep),
    ∃ (y : (R.all K n).Rep) (σ : A.D K n ≃ A.D K n),
      (A.π x).contains (A.π y) σ Hermitian.dual (fun _ _ ↦ 1)
  centre : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (x : (R.all K n).Rep),
    ∃ χ : ClassChar K,
      (∀ s w, twistAt χ s w = ∏ i, ((R.all K n).arch x s i).χ w) ∧
        (A.π x).central χ.fin
  twist : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (x : (R.all K n).Rep)
    (χ : ClassChar K), ∃ (y : (R.all K n).Rep) (a : A.D K n → (ULift.{u} ℂ)ˣ),
      (∀ s w, total ((R.all K n).arch y s) w =
        twistAt χ s w * total ((R.all K n).arch x s) w) ∧
      (A.π x).contains (A.π y) id (MulEquiv.refl _) (weight a χ.fin)
  fields : ∀ {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] {n : ℕ} (x : (R.all K n).Rep) (f : K ≃ₐ[ℚ] L)
    (hf : ∀ b, f b = algebraMap K L b),
    ∃ (y : (R.all L n).Rep) (σ : A.D L n ≃ A.D K n),
      (∀ s : Emb L, ∃ a : Equiv.Perm (Fin n), ∀ i w,
        ((R.all K n).arch x (s.comp (IsScalarTower.toAlgHom ℚ K L)) (a i)).χ w =
          ((R.all L n).arch y s i).χ w) ∧
      (A.π x).contains (A.π y) σ (moveGroup f hf n) (fun _ _ ↦ 1)
  line : ∀ {K : Type u} [Field K] [NumberField K], Nonreal K → Nonempty (R.all K 1).Rep

def Occurs (R : Realizations.{u}) : Prop := ∃ A, Global R A

end

section
theorem Occurs.transport {R : Realizations.{u}} (h : Occurs R) : R.covariant := by
  obtain ⟨A,h⟩ := h
  intro F L _ _ _ _ _ m x f hf
  obtain ⟨y,σ,hi,he⟩ := h.fields x f hf
  refine ⟨y,?_,hi⟩
  intro v w e r hr
  exact change_local f hf e r hr ((R.all F m).simple x v) ((R.all L m).simple y w)
    (A.tensor x v) (A.tensor y w) σ.surjective he

theorem Occurs.characters {W : CuspidalData.{u}} (h : Occurs W.factors) :
    CharacterTensor W := by
  obtain ⟨A,h⟩ := h
  constructor
  · intro F _ _ m x
    obtain ⟨χ,hi,hχ⟩ := h.centre x
    exact ⟨χ,hi,fun v ↦ hχ.at_place.restrict ((W.factors.all F m).simple x v) (A.tensor x v)⟩
  · intro F _ _ m x χ
    obtain ⟨y,a,hi,he⟩ := h.twist x χ
    refine ⟨y,hi,fun v ↦ ?_⟩
    exact local_twist ((W.factors.all F m).simple x v) ((W.factors.all F m).simple y v)
      (A.tensor x v) (A.tensor y v) he
  exact h.line

theorem Occurs.equivariant {W : CuspidalData.{u}} (h : Occurs W.factors)
    (h₀ : degreeOneLaw W.correspondence) (hd : dualCompatibility W.correspondence) :
    W.factors.Equivariant W.correspondence := by
  refine ⟨h₀,hd,?_,?_,h.transport⟩
  · obtain ⟨A,hA⟩ := h
    intro F _ _ m x v
    exact (hA.fourier x).generic (A.tensor x v)
  obtain ⟨A,hA⟩ := h
  intro F _ _ m x
  obtain ⟨y,σ,hy⟩ := hA.dual x
  exact ⟨y,fun v ↦ dual_local ((W.factors.all F m).simple x v)
    ((W.factors.all F m).simple y v) (A.tensor x v) (A.tensor y v) σ.surjective hy⟩

end

end CuspidalModel
end Published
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
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus

open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module

open LocalType.Logarithm

open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors

open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalWD.Infinity.LocalType.Logarithm
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ} (W : CuspidalData.{u})

namespace CuspidalData
open PlaceRing.DirectArtin

def localAndDefinite (W : CuspidalData.{u}) : Prop :=
  degreeOneLaw W.correspondence ∧ dualCompatibility W.correspondence ∧
    ∃ b : UnshiftedInduction.{u},
      (∀ {N : Type u} [Field N] [NumberField N] (v : Place N),
        ∃ _O : LocalSupport.FixedParabolicClassification
          (W.correspondence.inverse.all (inductionFromParameters W b)).models v,
          ∀ χ : ClassChar N, discreteCharacter
            (W.correspondence.inverse.all (inductionFromParameters W b)).models
            W.symbols.family.weilSystem v χ.fin) ∧
      ∀ (E : Arithmetic.{u}) (H : Definite.BorelTheorem E),
        onOneSpectrum W.system H W.correspondence

theorem localAndDefinite.transfer {W : CuspidalData.{u}}
    (h : W.localAndDefinite) (hX : CuspidalModel.Occurs W.factors) :
    W.oneDefiniteSpectrum :=
  ⟨CuspidalModel.Occurs.equivariant hX h.1 h.2.1,h.2.2⟩

end CuspidalData
end Published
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
    (Λ : LocalDictionaries d.theorems.fields.allFields.family.weilSystem) (W : Published.cuspFactors.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Published.CuspidalModel.Occurs W)
    (iC : Published.PrimeCyclicPolynomials (Published.withFiniteData d.theorems.fields Λ.flags W).core.packets) (m₁ : LocalWD.SatakeChoice.Independence (Published.withFiniteData d.theorems.fields Λ.flags W).core.system)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
    (P : Tilt.Package.{u})
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)
    (hx : Tilt.Division.density P)

variable (hΦ : (∀ (p : ℕ) [Fact p.Prime], Tilt.Laws (P.F.crystal p)) ∧ Tilt.Division.filteredSurjective P)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.CanonicalPeriods (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx)))
    (hL : (Published.withFiniteData d.theorems.fields Λ.flags W).core.localAndDefinite)
    (hr : LocalWD.Polar.FinitePairs.CommonAttachment (Tilt.base P.F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags W).core.packets.spectrum)

variable (A : Potential.OverCompletions (Tilt.base P.F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags W).core.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromSamples (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx)) hP.localData.solutions)
    (c' : Published.OrbitByPlaces (Published.withFiniteData d.theorems.fields Λ.flags W).core)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryWithLocalWitness (Published.withFiniteData d.theorems.fields Λ.flags W).core.packets.spectrum)
    (e : RealCohomology.IntegralPencil.EvenFromSamples.{u}
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all
          LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites) (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_cuspidal_functions : Boston.Inertial.{u,u} :=
  torsion_from_independent_covers d Λ W E₁ L T
    (Published.CuspidalModel.Occurs.characters (W:=(Published.withFiniteData d.theorems.fields Λ.flags W).core) U) iC m₁ B P hs hf hx
    hΦ hP (hL.transfer U)
    hr
    A S T₀ g c' a₀ r e M

theorem away_from_cuspidal_functions : Boston.FiniteImage.{u,u} :=
  away_from_independent_covers d Λ W E₁ L T
    (Published.CuspidalModel.Occurs.characters (W:=(Published.withFiniteData d.theorems.fields Λ.flags W).core) U) iC m₁ B P hs hf hx
    hΦ hP (hL.transfer U)
    hr
    A S T₀ g c' a₀ r e M

theorem statements_from_cuspidal_functions : Boston.FullResults.{u} :=
  statements_from_independent_covers d Λ W E₁ L T
    (Published.CuspidalModel.Occurs.characters (W:=(Published.withFiniteData d.theorems.fields Λ.flags W).core) U) iC m₁ B P hs hf hx
    hΦ hP (hL.transfer U)
    hr
    A S T₀ g c' a₀ r e M

theorem witt_from_cuspidal_functions : Deformation.FullWittCorollary.{u} :=
  witt_from_independent_covers d Λ W E₁ L T
    (Published.CuspidalModel.Occurs.characters (W:=(Published.withFiniteData d.theorems.fields Λ.flags W).core) U) iC m₁ B P hs hf hx
    hΦ hP (hL.transfer U)
    hr
    A S T₀ g c' a₀ r e M

end BUFM.PositiveBG

end


end


-- LocalOccurrences
section





/-! # A local tensor factor from a single nonzero intertwiner -/

noncomputable section
namespace BUFM.PositiveBG.CuspidalTensor
open scoped TensorProduct Classical
open TensorProduct LinearMap Module
universe u
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 192000
variable {k G G' V U X Y : Type u} [Field k]
    [AddCommGroup V] [Module k V] [AddCommGroup U] [Module k U]
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    {r : G → Module.End k V} {s : G' → Module.End k U}
    {a : G → Module.End k X} {b : G' → Module.End k Y}

/-- Choose a direct sum of copies without imposing finiteness on the multiplicity. -/
theorem direct_selection (C : Set (Submodule k X)) (ht : sSup C = ⊤)
    (hd : ∀ S : Set (Submodule k X), S ⊆ C → ∀ M ∈ C,
      M ≤ sSup S ∨ Disjoint M (sSup S)) :
    ∃ S : Set (Submodule k X), S ⊆ C ∧ sSupIndep S ∧ sSup S = ⊤ := by
  have z := zorn_subset (S := {S : Set (Submodule k X) | S ⊆ C ∧ sSupIndep S})
    fun c hc he ↦
      ⟨⋃₀ c,⟨Set.sUnion_subset fun s hs ↦ (hc hs).1,
        iSupIndep_sUnion_of_directed he.directedOn fun s hs ↦ (hc hs).2⟩,
        fun _ ↦ Set.subset_sUnion_of_mem⟩
  simp_rw [maximal_subset_iff] at z
  obtain ⟨S,⟨hS,hi⟩,hm⟩ := z
  refine ⟨S,hS,hi,top_unique (ht ▸ ?_)⟩
  apply sSup_le
  intro M hM
  rcases hd S hS M hM with h | h
  · exact h
  have hin : sSupIndep (S ∪ {M}) := by
    intro L hL
    rw [Set.mem_union,Set.mem_singleton_iff] at hL
    obtain rfl | hlm := eq_or_ne L M
    · exact h.mono_right (sSup_le_sSup (by
        intro y hy
        exact hy.1.resolve_right hy.2))
    · have dd : (S ∪ {M}) \ {L} = S \ {L} ∪ {M} := by
        simp only [Set.union_singleton]
        rw [Set.insert_diff_of_not_mem]
        exact Ne.symm hlm
      rw [dd,sSup_union,sSup_singleton]
      have hl := hL.resolve_right hlm
      apply (hi hl).disjoint_sup_right_of_disjoint_sup_left
      rw [← sSup_insert,Set.insert_diff_singleton,Set.insert_eq_of_mem hl]
      exact h.symm
  have eq := hm (t:=S ∪ {M}) ⟨Set.union_subset hS (Set.singleton_subset_iff.mpr hM),hin⟩
    Set.subset_union_left
  exact le_sSup (show M ∈ S by rw [eq]; exact Set.mem_union_right _ rfl)

def IsMap (r : G → Module.End k V) (a : G → Module.End k X)
    (f : V →ₗ[k] X) : Prop := ∀ g v, f (r g v) = a g (f v)

def ranges (r : G → Module.End k V) (a : G → Module.End k X) :
    Set (Submodule k X) :=
  {M | ∃ f : V →ₗ[k] X, f ≠ 0 ∧ IsMap r a f ∧ LinearMap.range f = M}

theorem preserves_span {S : Set (Submodule k X)} (h : S ⊆ ranges r a)
    (g : G) (x : X) (hx : x ∈ sSup S) : a g x ∈ sSup S := by
  suffices hle : sSup S ≤ (sSup S).comap (a g) from hle hx
  apply sSup_le
  intro M hM
  obtain ⟨f,_,hf,rfl⟩ := h hM
  rintro _ ⟨v,rfl⟩
  exact le_sSup hM (show a g (f v) ∈ LinearMap.range f from ⟨r g v,hf g v⟩)

theorem commuting (T : X →ₗ[k] X) (e : ∀ g x, T (a g x) = a g (T x)) :
    ∀ x ∈ sSup (ranges r a), T x ∈ sSup (ranges r a) := by
  let L := sSup (ranges r a)
  suffices hle : L ≤ L.comap T from fun _ hx ↦ hle hx
  apply sSup_le
  rintro _ ⟨f,_,hf,rfl⟩ _ ⟨v,rfl⟩
  change T (f v) ∈ L
  by_cases h : T.comp f = 0
  · rw [← LinearMap.comp_apply,h]
    exact L.zero_mem
  have e' : IsMap r a (T.comp f) := by
    intro g u
    simp only [comp_apply,hf g u,e]
  exact (show LinearMap.range (T.comp f) ≤ L from le_sSup ⟨_,h,e',rfl⟩)
    ⟨v,rfl⟩

theorem copies (hr : Simple r) (h : sSup (ranges r a) = ⊤) :
    ∃ S : Set (Submodule k X), S ⊆ ranges r a ∧ sSupIndep S ∧ sSup S = ⊤ := by
  refine direct_selection _ h ?_
  intro S hS M hM
  obtain ⟨f,_,hf,rfl⟩ := hM
  have hp (g : G) (v) (hv : v ∈ (sSup S).comap f) : r g v ∈ (sSup S).comap f := by
    rw [Submodule.mem_comap,hf g v]
    exact preserves_span hS g (f v) hv
  rcases hr _ hp with e|e
  · right
    apply Submodule.disjoint_def.mpr
    rintro _ ⟨x,rfl⟩ hx
    have h' : x ∈ (sSup S).comap f := hx
    rw [e,Submodule.mem_bot] at h'
    rw [h',map_zero]
  left
  rintro _ ⟨x,rfl⟩
  exact show x ∈ (sSup S).comap f by rw [e]; exact Submodule.mem_top

theorem IsMap.injective {f : V →ₗ[k] X} (h : IsMap r a f) (hr : Simple r) (hf : f ≠ 0) :
    Function.Injective f := by
  apply LinearMap.ker_eq_bot.mp
  refine (hr _ ?_).resolve_right (mt LinearMap.ker_eq_top.mp hf)
  intro g x hx
  rw [mem_ker,h g x,mem_ker.mp hx,map_zero]

theorem assemble {S : Set (Submodule k X)} (hi : sSupIndep S) (ht : sSup S = ⊤)
    (f : S → V →ₗ[k] X) (hf : ∀ i, Function.Injective (f i))
    (e : ∀ i : S, LinearMap.range (f i) = i.val) :
    Function.Bijective (Finsupp.lsum k f) := by
  constructor
  · apply ker_eq_bot.mp
    refine eq_bot_iff.mpr fun x hx ↦ ?_
    rw [Submodule.mem_bot]
    replace hx := mem_ker.mp hx
    apply Finsupp.ext
    intro i
    apply hf i
    rw [Finsupp.zero_apply,map_zero]
    refine Submodule.disjoint_def.mp (hi i.property) _ ?_ ?_
    · rw [← e i]
      exact ⟨x i,rfl⟩
    have t := congrArg (Finsupp.lsum k f) (Finsupp.erase_add_single i x)
    rw [map_add,Finsupp.lsum_single,hx] at t
    rw [eq_neg_of_add_eq_zero_right t]
    apply Submodule.neg_mem
    rw [Finsupp.lsum_apply,Finsupp.sum]
    apply Submodule.sum_mem
    intro j hj
    rw [Finsupp.support_erase,Finset.mem_erase] at hj
    apply (show j.val ≤ sSup (S \ {i.val}) from
      le_sSup ⟨j.property,fun h ↦ hj.1 (Subtype.ext h)⟩)
    rw [← e j]
    exact ⟨_,rfl⟩
  apply LinearMap.range_eq_top.mp
  refine top_unique ?_
  rw [← ht]
  apply sSup_le
  intro M hM
  let i : S := ⟨M,hM⟩
  change i.val ≤ _
  rw [← e i]
  rintro _ ⟨v,rfl⟩
  exact ⟨Finsupp.single i v,Finsupp.lsum_single _ _ _ _⟩

theorem coordinate_single {ι : Type u} [DecidableEq ι] (v : V) (i : ι) (t : k) :
    TensorProduct.equivFinsuppOfBasisRight Finsupp.basisSingleOne
      (v ⊗ₜ[k] Finsupp.single i t) = Finsupp.single i (t • v) := by
  apply Finsupp.ext
  intro j
  rw [TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply,
    Finsupp.basisSingleOne_repr,LinearEquiv.refl_apply]
  by_cases h : i = j
  · subst j
    simp
  simp [Finsupp.single_apply,h]

theorem from_copies (hr : Simple r) (h : sSup (ranges r a) = ⊤) :
    Nonempty (Factor r a) := by
  obtain ⟨S,hS,hi,ht⟩ := copies hr h
  choose f hn he hrange using
    (fun i : S ↦ show ∃ f : V →ₗ[k] X, f ≠ 0 ∧ IsMap r a f ∧ LinearMap.range f = i.val
      from hS i.property)
  let e : (S →₀ V) ≃ₗ[k] X := LinearEquiv.ofBijective (Finsupp.lsum k f)
    (assemble hi ht f (fun i ↦ (he i).injective hr (hn i)) hrange)
  let idn : V ⊗[k] (S →₀ k) ≃ₗ[k] X :=
    (TensorProduct.equivFinsuppOfBasisRight Finsupp.basisSingleOne).trans e
  have single (v : V) (i : S) (t : k) :
      idn (v ⊗ₜ[k] Finsupp.single i t) = f i (t • v) := by
    dsimp only [idn,LinearEquiv.trans_apply]
    rw [coordinate_single v i t]
    exact Finsupp.lsum_single k f i (t • v)
  refine ⟨{ M := S →₀ k, identify := idn, act := ?_ }⟩
  intro g v m
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [tmul_add,tmul_add,map_add,map_add,map_add,hx,hy]
  | single i t => rw [single,single,← he i g,map_smul]

end BUFM.PositiveBG.CuspidalTensor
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
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus

open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module

open LocalType.Logarithm

open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors

open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalWD.Infinity.LocalType.Logarithm
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ} {W : CuspidalData.{u}}

namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor

open Matrix IsDedekindDomain

attribute [local instance 4000] instDecidableEqIx

variable {L : Type u} [Field L] [NumberField L] {D E : Type u}
    {X : Space D K n} {Y : Space E L n}

def projection (v : Place K) (n : ℕ) : FiniteGL K n →* LocalGL n v :=
  Units.map (atPlace v).mapMatrix.toMonoidHom

theorem projection_slot (v : Place K) (x : LocalGL n v) :
    projection v n (onePlace v n x) = x := Units.ext (atOnePlace_eq v x.val)

theorem trivial_component {v : Place K} (g : FiniteGL K n)
    (hg : projection v n g = 1) (x : LocalGL n v) :
    Commute g (onePlace v n x) := by
  apply Units.ext
  apply matrix_by_place
  intro w
  change (atPlace w).mapMatrix (g.val * atOnePlace v x.val) =
    (atPlace w).mapMatrix (atOnePlace v x.val * g.val)
  rw [map_mul,map_mul]
  rcases eq_or_ne w v with rfl | hw
  · have h : (atPlace w).mapMatrix g.val = 1 := congrArg Units.val hg
    rw [h,mul_one,one_mul]
  rw [atOnePlace_ne hw,mul_one,one_mul]

theorem split_component (v : Place K) (g : FiniteGL K n) :
    ∃ (h : FiniteGL K n) (z : LocalGL n v), g = h * onePlace v n z ∧
      ∀ x, Commute h (onePlace v n x) := by
  let z := projection v n g
  refine ⟨g * (onePlace v n z)⁻¹,z,(inv_mul_cancel_right _ _).symm,
    trivial_component _ ?_⟩
  rw [map_mul,map_inv,projection_slot,mul_inv_cancel]

/-- Stability under every endomorphism commuting with the finite action
implies stability under any commuting family of archimedean operators. -/
def Space.simpleWithCommutant (X : Space D K n) : Prop :=
  ∀ L : Submodule (ULift.{u} ℂ) X.functions,
    (∀ g, ∀ x ∈ L, X.action g x ∈ L) →
    (∀ T : Module.End (ULift.{u} ℂ) X.functions,
      (∀ g x, T (X.action g x) = X.action g (T x)) → ∀ x ∈ L, T x ∈ L) →
    L = ⊥ ∨ L = ⊤

def HasCopy (X : Space D K n) {v : Place K} (U : LocalSpace (panel v) (Ix.{u} n)) :=
  ∃ f : U.space →ₗ[ULift.{u} ℂ] X.functions, f ≠ 0 ∧
    CuspidalTensor.IsMap (k:=ULift.{u} ℂ) U.r (X.localAt v) f

theorem Space.separates {v : Place K} {U : LocalSpace (panel v) (Ix.{u} n)}
    (hX : X.simpleWithCommutant) (hU : U.simple) (h : HasCopy (v:=v) X U) :
    Realizes (v:=v) X U := by
  apply from_copies (isSimple hU)
  refine (hX _ ?_ ?_).resolve_left ?_
  · intro g x hx
    obtain ⟨a,z,rfl,ha⟩ := split_component v g
    rw [map_mul,Module.End.mul_apply]
    refine CuspidalTensor.commuting (a:=⇑(X.localAt v)) (X.action a) ?_
      _ (preserves_span (Set.Subset.refl _) z x hx)
    intro w y
    exact DFunLike.congr_fun ((ha w).map X.action).eq y
  · intro T e
    exact CuspidalTensor.commuting T (fun w ↦ e (onePlace v n w))
  intro hb
  obtain ⟨f,hf,e⟩ := h
  have le : LinearMap.range f ≤ sSup (CuspidalTensor.ranges U.r (X.localAt v)) :=
    le_sSup ⟨f,hf,e,rfl⟩
  rw [hb] at le
  exact hf (LinearMap.range_eq_bot.mp (eq_bot_iff.mpr le))

/-- Only a single nonzero copy is specified at each finite place. -/
structure SingleCopies (R : Realizations.{u}) where
  D : ∀ (K : Type u) [Field K] [NumberField K] (_n : ℕ), Type u
  π : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ}, (R.all K n).Rep → Space (D K n) K n
  simple : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (x : (R.all K n).Rep),
    (π x).simpleWithCommutant
  copies : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (x : (R.all K n).Rep)
    (v : Place K), HasCopy (v:=v) (π x) ((R.all K n).space x v)

def SingleCopies.models {R : Realizations.{u}} (A : SingleCopies R) : Models R where
  D := A.D
  π := A.π
  tensor {K} _ _ {n} x v :=
    Space.separates (A.simple x) ((R.all K n).simple x v) (A.copies x v)

def IrreducibleFunctions (R : Realizations.{u}) : Prop :=
  ∃ A : SingleCopies R, Global R A.models

theorem IrreducibleFunctions.occurs {R : Realizations.{u}} (h : IrreducibleFunctions R) :
    Occurs R := by
  obtain ⟨A,h⟩ := h
  exact ⟨A.models,h⟩

end CuspidalModel
end Published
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
    (Λ : LocalDictionaries d.theorems.fields.allFields.family.weilSystem) (W : Published.cuspFactors.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Published.CuspidalModel.IrreducibleFunctions W)
    (iC : Published.PrimeCyclicPolynomials (Published.withFiniteData d.theorems.fields Λ.flags W).core.packets) (m₁ : LocalWD.SatakeChoice.Independence (Published.withFiniteData d.theorems.fields Λ.flags W).core.system)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
    (P : Tilt.Package.{u})
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)
    (hx : Tilt.Division.density P)

variable (hΦ : (∀ (p : ℕ) [Fact p.Prime], Tilt.Laws (P.F.crystal p)) ∧ Tilt.Division.filteredSurjective P)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.CanonicalPeriods (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx)))
    (hL : (Published.withFiniteData d.theorems.fields Λ.flags W).core.localAndDefinite)
    (hr : LocalWD.Polar.FinitePairs.CommonAttachment (Tilt.base P.F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags W).core.packets.spectrum)

variable (A : Potential.OverCompletions (Tilt.base P.F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags W).core.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromSamples (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx)) hP.localData.solutions)
    (c' : Published.OrbitByPlaces (Published.withFiniteData d.theorems.fields Λ.flags W).core)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryWithLocalWitness (Published.withFiniteData d.theorems.fields Λ.flags W).core.packets.spectrum)
    (e : RealCohomology.IntegralPencil.EvenFromSamples.{u}
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all
          LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites) (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_single_local_occurrences : Boston.Inertial.{u,u} :=
  torsion_from_cuspidal_functions d Λ W E₁ L T
    U.occurs iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ g c' a₀ r e M

theorem away_from_single_local_occurrences : Boston.FiniteImage.{u,u} :=
  away_from_cuspidal_functions d Λ W E₁ L T
    U.occurs iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ g c' a₀ r e M

theorem statements_from_single_local_occurrences : Boston.FullResults.{u} :=
  statements_from_cuspidal_functions d Λ W E₁ L T
    U.occurs iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ g c' a₀ r e M

theorem witt_from_single_local_occurrences : Deformation.FullWittCorollary.{u} :=
  witt_from_cuspidal_functions d Λ W E₁ L T
    U.occurs iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ g c' a₀ r e M

end BUFM.PositiveBG

end


end


-- TraceCharacter
section





/-! # The trace character of the finite adeles in the global Whittaker expansion -/

noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime

set_option synthInstance.maxHeartbeats 800000

open BaseChange.Satake.Cuspidal Crystalline
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus

open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module

open LocalType.Logarithm

open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors

open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalWD.Infinity.LocalType.Logarithm
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ} {W : CuspidalData.{u}}

namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor

open Matrix IsDedekindDomain

attribute [local instance 4000] instDecidableEqIx

open scoped nonZeroDivisors
open Algebra

open PlaceRing.DirectArtin PlaceRing.DirectArtin.AlgebraicUnits
open SinglePlace.Induction.IdeleOrder

/-- A subring containing the integers on which all traces are integral
is contained in the lattice dual to an integral basis. -/
theorem trace_lattice (S : Subalgebra ℤ K)
    (hi : ∀ y : 𝓞 K, algebraMap (𝓞 K) K y ∈ S)
    (h : ∀ x ∈ S, Algebra.trace ℚ K x ∈ (algebraMap ℤ ℚ).range) :
    ∀ x ∈ S, IsIntegral ℤ x := by
  let b := NumberField.integralBasis K
  let B := Algebra.traceForm ℚ K
  have hn : B.Nondegenerate := traceForm_nondegenerate ℚ K
  have hl : Subalgebra.toSubmodule S ≤
      B.dualSubmodule (Submodule.span ℤ (Set.range b)) := by
    have he : Submodule.span ℤ (Set.range b) ≤ Subalgebra.toSubmodule S := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change (NumberField.integralBasis K i) ∈ S
      rw [NumberField.integralBasis_apply]
      apply hi
    intro x hx y hy
    rw [Submodule.mem_one]
    exact h (x*y) (S.mul_mem hx (he hy))
  rw [LinearMap.BilinForm.dualSubmodule_span_of_basis B hn] at hl
  letI := isNoetherian_span_of_finite ℤ (Set.finite_range (B.dualBasis hn b))
  exact fun x hx ↦ isIntegral_of_submodule_noetherian S (isNoetherian_of_le hl) x hx

def awayIntegral (v : Place K) : Subalgebra ℤ K where
  carrier := {x | ∀ w : Place K, w ≠ v → (spectrum w).valuation K x ≤ 1}
  add_mem' {x y} hx hy w h := ((spectrum w).valuation K).map_add _ _ |>.trans
    (max_le (hx w h) (hy w h))
  mul_mem' {x y} hx hy w h := by
    rw [map_mul]
    exact mul_le_one' (hx w h) (hy w h)
  zero_mem' _ _ := by rw [map_zero]; exact zero_le'
  one_mem' _ _ := by rw [map_one]
  algebraMap_mem' z w _ := by
    rw [IsScalarTower.algebraMap_apply ℤ (𝓞 K) K]
    exact (spectrum w).valuation_le_one _

theorem class_generator (v : Place K) :
    ∃ (a : 𝓞 K) (m : ℕ), a ≠ 0 ∧ m ≠ 0 ∧ v.val ^ m = Ideal.span {a} := by
  let I : (Ideal (𝓞 K))⁰ := ⟨v.val,mem_nonZeroDivisors_iff_ne_zero.mpr (spectrum v).ne_bot⟩
  let m := Fintype.card (ClassGroup (𝓞 K))
  have hm : m ≠ 0 := Fintype.card_ne_zero
  have e : ClassGroup.mk0 (I^m) = 1 := by
    rw [map_pow]
    exact pow_card_eq_one
  obtain ⟨⟨a,ha⟩⟩ := (ClassGroup.mk0_eq_one_iff (I^m).property).mp e
  refine ⟨a,m,?_,hm,ha⟩
  intro h
  apply mem_nonZeroDivisors_iff_ne_zero.mp (I^m).property
  rw [ha,h]
  exact Ideal.span_singleton_eq_bot.mpr rfl

theorem only_pole {v : Place K} {a : 𝓞 K} {m : ℕ} (e : v.val ^ m = Ideal.span {a}) :
    (algebraMap (𝓞 K) K a)⁻¹ ∈ awayIntegral v := by
    intro w hw
    have hw' : (spectrum w).valuation K (algebraMap (𝓞 K) K a) = 1 := by
      refine le_antisymm ((spectrum w).valuation_le_one a) (not_lt.mp ?_)
      intro he
      have hd := ((spectrum w).valuation_lt_one_iff_dvd (K:=K) a).mp he
      rw [← e,Ideal.dvd_iff_le] at hd
      haveI : w.val.IsPrime := (spectrum w).isPrime
      apply hw
      exact Subtype.ext ((spectrum v).isMaximal.eq_of_le
        (spectrum w).isPrime.ne_top (Ideal.IsPrime.le_of_pow_le hd)).symm
    rw [map_inv₀,hw',inv_one]
theorem trace_pole (v : Place K) :
    ∃ x ∈ awayIntegral v, Algebra.trace ℚ K x ∉ (algebraMap ℤ ℚ).range := by
  by_contra! h
  have hi : ∀ x ∈ awayIntegral v, IsIntegral ℤ x :=
    trace_lattice _ (fun a w _ ↦ (spectrum w).valuation_le_one a) h
  obtain ⟨a,m,ha,hm,e⟩ := class_generator v
  have hoff := only_pole e
  obtain ⟨b,hb⟩ := (IsIntegralClosure.isIntegral_iff (A:=𝓞 K)).mp (hi _ hoff)
  have hab : a*b = 1 := by
    apply IsFractionRing.injective (𝓞 K) K
    rw [map_mul,hb,mul_inv_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr ha),
      map_one]
  have hmem : a ∈ v.val := by
    rw [← Ideal.dvd_span_singleton,← e]
    exact dvd_pow_self _ hm
  apply (spectrum v).isPrime.ne_top
  exact (Ideal.eq_top_iff_one v.val).mpr (by rw [← hab]; exact v.val.mul_mem_right b hmem)

abbrev FiniteRing (K : Type u) [Field K] [NumberField K] :=
  FiniteAdeleRing (𝓞 K) K

def spike (v : Place K) (x : (panel v).F) : FiniteRing K :=
  oneFactor v (component v x) - oneFactor v 0

theorem spike_here (v : Place K) (x : (panel v).F) :
    atPlace v (spike v x) = x := by
  rw [spike,map_sub,here,← map_zero (component v),here,sub_zero]

theorem spike_away {w v : Place K} (ne : w ≠ v) (x : (panel v).F) :
    atPlace w (spike v x) = 0 := by
  rw [spike,map_sub,away ne,← map_zero (component v),away ne,sub_self]

def insertEntry (v : Place K) : (panel v).F →+ FiniteRing K where
  toFun := spike v
  map_zero' := by rw [spike,map_zero,sub_self]
  map_add' x y := by
    apply determine
    intro w
    rw [map_add]
    rcases eq_or_ne w v with rfl | h
    · rw [spike_here,spike_here,spike_here]
    rw [spike_away h,spike_away h,spike_away h,add_zero]

theorem fracden (v : Place K) (x : FractionRing (O v)) :
    ∃ (d : 𝓞 K) (a : O v), incl v.val d ≠ 0 ∧
      (algebraMap (𝓞 K) K d)⁻¹ ∈ awayIntegral v ∧
      x = into (O v) a / into (O v) (incl v.val d) := by
  obtain ⟨t,m,ht,hm,e⟩ := class_generator v
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible (O v)
  have hmem : t ∈ v.val := by
    rw [← Ideal.dvd_span_singleton,← e]
    exact dvd_pow_self _ hm
  have hm' : incl v.val t ∈ maximalIdeal (O v) := by
    rw [← residue_eq_zero_iff, ← (residue_at v).map_eq_zero_iff, residue_first, first_incl]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton] at hm'
  obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective (A:=O v) (show FractionRing (O v) from x)
  have hb₀ := nonZeroDivisors.ne_zero hb
  obtain ⟨k,hk⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible
    (mt (Ideal.span_singleton_eq_bot (x := b)).mp hb₀) hπ
  have hd : b ∣ incl v.val (t^k) := by
    rw [map_pow,← Ideal.mem_span_singleton,hk,Ideal.mem_span_singleton]
    exact pow_dvd_pow_of_dvd hm' k
  obtain ⟨c,hc⟩ := hd
  have hn : incl v.val (t^k) ≠ 0 :=
    (map_ne_zero_iff _ (integers_injective v)).mpr (pow_ne_zero _ ht)
  refine ⟨t^k,a*c,hn,?_,?_⟩
  · rw [map_pow,← inv_pow]
    exact (awayIntegral v).pow_mem (only_pole e) _
  · apply (eq_div_iff ((map_ne_zero_iff _ into_inj).mpr hn)).mpr
    have h' : into (O v) a = x * into (O v) b :=
      (div_eq_iff ((map_ne_zero_iff _ into_inj).mpr hb₀)).mp he
    rw [hc,map_mul,map_mul,h',mul_assoc]

theorem component_into (v : Place K) (x : O v) :
    component v (into (O v) x) = (FiniteUnits.equiv v x).val :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap (K:=FractionRing (O v)) (L:=fieldAt v)
    (FiniteUnits.equiv v) x

theorem diagonal_integral (v : Place K) (a : 𝓞 K) :
    atPlace v (adele K (algebraMap (𝓞 K) K a)) = into (O v) (incl v.val a) := by
  apply (component v).injective
  rw [component_into,equiv_incl]
  exact (component v).apply_symm_apply _

theorem approx_one (v : Place K) (z : (panel v).F) :
    ∃ x ∈ awayIntegral v, z - atPlace v (adele K x) ∈ Set.range (into (O v)) := by
  obtain ⟨d,a,hd,ha,e⟩ := fracden v z
  obtain ⟨b,c,hc⟩ := approx_ground v a _ hd
  refine ⟨algebraMap (𝓞 K) K b / algebraMap (𝓞 K) K d,?_,c,?_⟩
  · rw [div_eq_mul_inv]
    exact (awayIntegral v).mul_mem
      (show algebraMap (𝓞 K) K b ∈ awayIntegral v from
        fun w _ ↦ (spectrum w).valuation_le_one _) ha
  have f (x y : K) : atPlace v (adele K (x / y)) =
      atPlace v (adele K x) / atPlace v (adele K y) :=
    map_div₀ ((atPlace v).comp (adele K)) x y
  rw [e,f,diagonal_integral,diagonal_integral,← sub_div]
  change into (O v) c = (into (O v) a - into (O v) (incl v.val b)) / into (O v) (incl v.val d)
  rw [← map_sub,hc,map_mul,
    mul_div_cancel_left₀ _ ((map_ne_zero_iff _ into_inj).mpr hd)]

def integral (K : Type u) [Field K] [NumberField K] : AddSubgroup (FiniteRing K) where
  carrier := {x | ∀ v : Place K, atPlace v x ∈ (into (O v)).range}
  zero_mem' v := by rw [map_zero]; exact zero_mem _
  add_mem' {x y} hx hy v := by rw [map_add]; exact add_mem (hx v) (hy v)
  neg_mem' {x} hx v := by rw [map_neg]; exact neg_mem (hx v)

theorem integral_entry (x : FiniteRing K) (v : Place K) :
    atPlace v x ∈ (into (O v)).range ↔ x (spectrum v) ∈ (spectrum v).adicCompletionIntegers K := by
  have hv : component v (atPlace v x) = x (spectrum v) :=
    (component v).apply_symm_apply _
  constructor
  · rintro ⟨a,ha⟩
    rw [← hv,← ha,component_into]
    exact (FiniteUnits.equiv v a).prop
  intro hx
  let b : FiniteUnits.integers v := ⟨_,hx⟩
  refine ⟨(FiniteUnits.equiv v).symm b, (component v).injective ?_⟩
  rw [component_into,RingEquiv.apply_symm_apply,hv]

theorem diag_entry (x : K) (v : Place K) :
    atPlace v (adele K x) ∈ (into (O v)).range ↔ (spectrum v).valuation K x ≤ 1 := by
  rw [integral_entry,← global_value v x]
  rfl

theorem almost (t : FiniteRing K) :
    ∀ᶠ v : Place K in cofinite, atPlace v t ∈ (into (O v)).range := by
  simp_rw [integral_entry]
  apply eventually_cofinite.mpr
  have hi : Function.Injective (spectrum (D:=K)) :=
    fun _ _ e ↦ Subtype.ext (congrArg (·.asIdeal) e)
  exact (eventually_cofinite.mp t.property).preimage hi.injOn

/-- The algebraic version of strong approximation needed for a finite additive character. -/
theorem mod_integers (t : FiniteRing K) :
    ∃ x : K, t - adele K x ∈ integral K := by
  choose a ha he using fun v : Place K ↦ approx_one v (atPlace v t)
  let H := eventually_cofinite.mp (almost t)
  let S := H.toFinset
  refine ⟨∑ v ∈ S, a v,?_⟩
  intro w
  have hk (v : Place K) (hne : w ≠ v) :
      atPlace w (adele K (a v)) ∈ (into (O w)).range :=
    (diag_entry (a v) w).mpr (ha v w hne)
  rw [map_sub,map_sum,map_sum]
  by_cases hw : w ∈ S
  · rw [← Finset.add_sum_erase _ _ hw,← sub_sub]
    apply sub_mem (show atPlace w t - atPlace w (adele K (a w)) ∈ (into (O w)).range from he w)
    exact sum_mem fun v hv ↦ hk v (Finset.mem_erase.mp hv).1.symm
  · refine sub_mem ?_ (sum_mem fun v hv ↦ hk v (fun e ↦ hw (e ▸ hv)))
    by_contra hn
    exact hw (H.mem_toFinset.mpr hn)

theorem integral_diagonal_trace {x : K} (hx : adele K x ∈ integral K) :
    Algebra.trace ℚ K x ∈ (algebraMap ℤ ℚ).range := by
  obtain ⟨a,ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R:=𝓞 K) K x
    (fun i ↦ (diag_entry x (FiniteUnits.place i)).mp (hx _))
  have hi : IsIntegral ℤ x :=
    (IsIntegralClosure.isIntegral_iff (A:=𝓞 K)).mpr ⟨a,ha⟩
  exact IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_trace hi)

def phase (x : K) : (ULift.{u} ℂ)ˣ :=
  Units.map complexLift.{u}.toMonoidHom
    (Units.mk0 (Complex.exp ((Algebra.trace ℚ K x : ℂ) * (2 * Real.pi * Complex.I)))
      (Complex.exp_ne_zero _))

theorem phase_add (x y : K) : phase (x+y) = phase x * phase y := by
  apply Units.ext
  change complexLift.{u} (Complex.exp _) = complexLift.{u} (Complex.exp _) * complexLift.{u} (Complex.exp _)
  rw [map_add,Rat.cast_add,add_mul,Complex.exp_add,map_mul]

theorem phase_one (x : K) :
    phase x = 1 ↔ Algebra.trace ℚ K x ∈ (algebraMap ℤ ℚ).range := by
  rw [Units.ext_iff]
  change complexLift.{u} (Complex.exp ((Algebra.trace ℚ K x : ℂ) *
    (2 * Real.pi * Complex.I))) = 1 ↔ _
  rw [← map_one complexLift.{u},complexLift.{u}.injective.eq_iff,Complex.exp_eq_one_iff]
  have hn : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  constructor
  · rintro ⟨n,e⟩
    refine ⟨n,?_⟩
    have eq := mul_right_cancel₀ hn e
    change (n : ℚ) = _
    exact_mod_cast eq.symm
  rintro ⟨n,e⟩
  refine ⟨n,?_⟩
  change (n : ℚ) = _ at e
  rw [← e,Rat.cast_intCast]

theorem phase_eq {x y : K} (h : adele K (x-y) ∈ integral K) :
    phase x = phase y := by
  have he := (phase_one _).mpr (integral_diagonal_trace h)
  have t := phase_add (x-y) y
  rwa [sub_add_cancel,he,one_mul] at t

def psi (t : FiniteRing K) : (ULift.{u} ℂ)ˣ :=
  phase (mod_integers t).choose

theorem psi_eq (t : FiniteRing K) {x : K} (h : t - adele K x ∈ integral K) :
    psi t = phase x := by
  apply phase_eq
  rw [map_sub]
  have hh := (integral K).sub_mem h (mod_integers t).choose_spec
  rwa [sub_sub_sub_cancel_left] at hh

theorem psi_add (t s : FiniteRing K) : psi (t+s) = psi t * psi s := by
  obtain ⟨x,hx⟩ := mod_integers t
  obtain ⟨y,hy⟩ := mod_integers s
  rw [psi_eq t hx,psi_eq s hy,← phase_add]
  apply psi_eq
  rw [map_add,add_sub_add_comm]
  exact add_mem hx hy

theorem psi_integral {t : FiniteRing K} (h : t ∈ integral K) : psi t = 1 := by
  rw [psi_eq t (x:=0) (by rw [map_zero,sub_zero];exact h)]
  exact (phase_one _).mpr (by rw [map_zero];exact zero_mem _)

def psiAt (v : Place K) : Multiplicative (panel v).F →* (ULift.{u} ℂ)ˣ where
  toFun z := psi (insertEntry v z.toAdd)
  map_one' := by
    change psi (insertEntry v 0) = 1
    rw [map_zero]
    exact psi_integral (zero_mem _)
  map_mul' x y := by
    change psi (insertEntry v (x.toAdd + y.toAdd)) = _
    rw [map_add,psi_add]

theorem psiAt_nontrivial (v : Place K) : psiAt v ≠ 1 := by
  obtain ⟨x,hx,ht⟩ := trace_pole v
  let z := atPlace v (adele K x)
  have h : spike v z - adele K x ∈ integral K := by
    intro w
    rw [map_sub]
    rcases eq_or_ne w v with rfl | hw
    · rw [spike_here,show z = atPlace w (adele K x) from rfl,sub_self]
      exact zero_mem _
    rw [spike_away hw,zero_sub]
    exact neg_mem ((diag_entry _ _).mpr (hx w hw))
  intro e
  apply ht
  rw [← phase_one,← psi_eq _ h]
  exact DFunLike.congr_fun e (Multiplicative.ofAdd z)

theorem psiAt_open (v : Place K) :
    letI := (placeTopology v).top
    ∀ᶠ a in 𝓝 (0 : (panel v).F), psiAt v (Multiplicative.ofAdd a) = 1 := by
  letI := (placeTopology v).top
  have ho : Set.range (into (O v)) ∈ 𝓝 (0 : (panel v).F) :=
    (placeTopology v).op.mem_nhds ⟨0,map_zero _⟩
  refine Filter.mem_of_superset ho ?_
  intro a ha
  change psi (spike v a) = 1
  apply psi_integral
  intro w
  rcases eq_or_ne w v with rfl | hw
  · rw [spike_here]
    exact ha
  rw [spike_away hw]
  exact zero_mem _

end CuspidalModel
end Published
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
namespace Published
open LocalWD LocalWD.Infinity LocalWD.Infinity.Modulus

open Dwork.Hecke Dwork.Correction Completions CyclicTower
open SinglePlace.Induction GlobalArtin FiniteUnits SinglePlace.Induction.CMNorm
open Marking.Ambient.Projection LocalIndices.Roster.CMFactors
open scoped NumberField SinglePlace.Induction.QuadraticData
open Polar LocalType Module

open LocalType.Logarithm

open PlaceRing Definite Marking.Ambient.Projection
open DefiniteCatalogue.Intrinsic.Spherical
open LocalIndices.Roster.CMFactors.FullComponents
open LocalIndices.Roster.CMFactors.FullComponents.LocalFactors

open LocalIndices.Roster.CMFactors LocalSpace Induction
open LocalWD.Infinity.LocalType.Logarithm
open LocalSupport LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous
variable {K : Type u} [Field K] [NumberField K] {n : ℕ} {W : CuspidalData.{u}}

namespace CuspidalModel
open scoped Classical
open Filter Topology Jacquet.FieldChange Jacquet.UnitaryForm
open NumberField SinglePlace.BaseChange.Conjugation SinglePlace.Induction.ConjugateArtin
open SinglePlace.BaseChange LocalSegments
open CuspidalTensor

open Matrix IsDedekindDomain

attribute [local instance 4000] instDecidableEqIx

variable {L : Type u} [Field L] [NumberField L] {D E : Type u}
    {X : Space D K n} {Y : Space E L n}

open SinglePlace.Induction.IdeleOrder

theorem after_entry (v w : Place K) (g : LocalGL n v) (i j : Ix.{u} n) :
    atPlace w ((onePlace v n g).val i j) = ((atPlace w).mapMatrix (atOnePlace v g.val)) i j := rfl

theorem after_off (v : Place K) (g : LocalGL n v) (i j : Ix.{u} n) (hne : i ≠ j) :
    (onePlace v n g).val i j = insertEntry v (g.val i j) := by
  apply determine
  intro w
  change _ = atPlace w (spike v (g.val i j))
  rw [after_entry]
  rcases eq_or_ne w v with rfl | hw
  · rw [atOnePlace_eq,spike_here]
  rw [atOnePlace_ne hw,Matrix.one_apply_ne hne,spike_away hw]

theorem after_diag (v : Place K) (g : LocalGL n v) (i : Ix.{u} n) (h : g.val i i = 1) :
    (onePlace v n g).val i i = 1 := by
  apply determine
  intro w
  rw [after_entry,map_one]
  rcases eq_or_ne w v with rfl | hw
  · rw [atOnePlace_eq,h]
  rw [atOnePlace_ne hw,Matrix.one_apply_eq]

def firstSuperdiagonal {F : Type u} [CommRing F] (g : Matrix (Ix.{u} n) (Ix.{u} n) F) : F :=
  ∑ i, ∑ j, if j.down.val = i.down.val + 1 then g i j else 0

theorem after_super (v : Place K) (g : LocalGL n v) :
    firstSuperdiagonal (onePlace v n g).val = insertEntry v (firstSuperdiagonal g.val) := by
  unfold firstSuperdiagonal
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  split
  next e =>
    apply after_off
    intro h
    subst j
    exact Nat.ne_of_lt (Nat.lt_succ_self _) e
  next => exact (map_zero _).symm

/-- A single finite adelic Whittaker transformation law, with the
additive character fixed by the global trace and the integral coset. -/
def GlobalCoefficient (X : Space D K n) : Prop :=
  ∃ f : X.functions →ₗ[ULift.{u} ℂ] ULift.{u} ℂ, f ≠ 0 ∧
    ∀ (g : FiniteGL K n), (∀ i j, j < i → g.val i j = 0) → (∀ i, g.val i i = 1) →
      ∀ (x : K), firstSuperdiagonal g.val - adele K x ∈ integral K →
        ∀ y, f (X.action g y) = (phase x).val * f y

theorem GlobalCoefficient.localize (h : GlobalCoefficient X) : FourierCoefficient X := by
  obtain ⟨f,hf,e⟩ := h
  refine ⟨f,hf,fun v ↦ ⟨psiAt v,psiAt_nontrivial v,psiAt_open v,?_⟩⟩
  intro g hg hd y
  let h := onePlace v n g
  have lo (i j) (hij : j < i) : h.val i j = 0 := by
    dsimp only [h]
    rw [after_off v g i j (ne_of_gt hij),hg i j hij,map_zero]
  obtain ⟨x,hx⟩ := mod_integers (firstSuperdiagonal h.val)
  change f (X.action h y) = (psi (insertEntry v (firstSuperdiagonal g.val))).val * f y
  rw [← after_super,e h lo (fun i ↦ after_diag v g i (hd i)) x hx,psi_eq _ hx]

structure Whittaker (R : Realizations.{u}) (A : Models R) : Prop where
  fourier : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (x : (R.all K n).Rep),
    GlobalCoefficient (A.π x)
  dual : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (x : (R.all K n).Rep),
    ∃ (y : (R.all K n).Rep) (σ : A.D K n ≃ A.D K n),
      (A.π x).contains (A.π y) σ Hermitian.dual (fun _ _ ↦ 1)
  centre : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (x : (R.all K n).Rep),
    ∃ χ : ClassChar K,
      (∀ s w, twistAt χ s w = ∏ i, ((R.all K n).arch x s i).χ w) ∧
        (A.π x).central χ.fin
  twist : ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} (x : (R.all K n).Rep)
    (χ : ClassChar K), ∃ (y : (R.all K n).Rep) (a : A.D K n → (ULift.{u} ℂ)ˣ),
      (∀ s w, total ((R.all K n).arch y s) w =
        twistAt χ s w * total ((R.all K n).arch x s) w) ∧
      (A.π x).contains (A.π y) id (MulEquiv.refl _) (weight a χ.fin)
  fields : ∀ {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] {n : ℕ} (x : (R.all K n).Rep) (f : K ≃ₐ[ℚ] L)
    (hf : ∀ b, f b = algebraMap K L b),
    ∃ (y : (R.all L n).Rep) (σ : A.D L n ≃ A.D K n),
      (∀ s : Emb L, ∃ a : Equiv.Perm (Fin n), ∀ i w,
        ((R.all K n).arch x (s.comp (IsScalarTower.toAlgHom ℚ K L)) (a i)).χ w =
          ((R.all L n).arch y s i).χ w) ∧
      (A.π x).contains (A.π y) σ (moveGroup f hf n) (fun _ _ ↦ 1)
  line : ∀ {K : Type u} [Field K] [NumberField K], Nonreal K → Nonempty (R.all K 1).Rep

def CuspidalFunctions (R : Realizations.{u}) : Prop :=
  ∃ A : SingleCopies R, Whittaker R A.models

theorem CuspidalFunctions.irreducible {R : Realizations.{u}} (h : CuspidalFunctions R) :
    IrreducibleFunctions R := by
  obtain ⟨A,h⟩ := h
  exact ⟨A,⟨fun x ↦ (h.fourier x).localize,h.dual,h.centre,h.twist,h.fields,h.line⟩⟩

end CuspidalModel
end Published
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
    (Λ : LocalDictionaries d.theorems.fields.allFields.family.weilSystem) (W : Published.cuspFactors.{u}) (E₁ : Published.PerPlaceArithmetic.{u})
    (L : AtCoefficient.Demushkin.Primary.LocalPresentation.{u}) (T : Completions.SolubleCompletions.{u})
    (U : Published.CuspidalModel.CuspidalFunctions W)
    (iC : Published.PrimeCyclicPolynomials (Published.withFiniteData d.theorems.fields Λ.flags W).core.packets) (m₁ : LocalWD.SatakeChoice.Independence (Published.withFiniteData d.theorems.fields Λ.flags W).core.system)
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
    (P : Tilt.Package.{u})
    (hs : Hodge.TateFixed.Inertial.RationalSen.senOverInertia)
    (hf : ∀ (p : ℕ) [Fact p.Prime], Rational.Logarithm.Change.LocalModel.ScalarPeriods.FieldData.completedFixed p)
    (hx : Tilt.Division.density P)

variable (hΦ : (∀ (p : ℕ) [Fact p.Prime], Tilt.Laws (P.F.crystal p)) ∧ Tilt.Division.filteredSurjective P)
    (hP : Marking.Ambient.Projection.LocalIndices.Roster.CMFactors.SplitComparison.AtPrime.CanonicalPeriods (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx)))
    (hL : (Published.withFiniteData d.theorems.fields Λ.flags W).core.localAndDefinite)
    (hr : LocalWD.Polar.FinitePairs.CommonAttachment (Tilt.base P.F).rings.periods (Published.withFiniteData d.theorems.fields Λ.flags W).core.packets.spectrum)

variable (A : Potential.OverCompletions (Tilt.base P.F).rings.cris (Published.withFiniteData d.theorems.fields Λ.flags W).core.packets.spectrum)
    (S : Dwork.Binary.Elliptic.Curve.Serre.{u}) (T₀ : Dwork.Transvections.Alternatives.Published.{u})
    (g : Specialization.RadicalCover.Generic.Splitting.RegularDisc.AbhyankarSurface.{u} ∧
      CharacterPair.OddFromSamples (Tilt.full P (Hodge.TateFixed.Inertial.RationalSen.criterion_iff.mp hs) hf (Tilt.Division.recover hx)) hP.localData.solutions)
    (c' : Published.OrbitByPlaces (Published.withFiniteData d.theorems.fields Λ.flags W).core)
    (a₀ : LargeResidual.WithMaximum.{u})
    (r : BaseChange.OrdinaryDual.OrdinaryPair.OrdinaryWithLocalWitness (Published.withFiniteData d.theorems.fields Λ.flags W).core.packets.spectrum)
    (e : RealCohomology.IntegralPencil.EvenFromSamples.{u}
        (LinePaths.GeometricLine.Base.GeometricPoint.generic_gives_all
          LinePaths.GeometricLine.Base.GeometricPoint.GenericSets.affine_sites) (Tilt.base P.F).rings.cris)
    (M : Specialization.CompletedPoints.FiniteCoordinates.Approximation.{u})

include E₁ L T iC m₁ A S T₀ hs hf hx g B c' a₀ r hΦ e M U hP hL hr

theorem torsion_from_global_trace_character : Boston.Inertial.{u,u} :=
  torsion_from_single_local_occurrences d Λ W E₁ L T
    U.irreducible iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ g c' a₀ r e M

theorem away_from_global_trace_character : Boston.FiniteImage.{u,u} :=
  away_from_single_local_occurrences d Λ W E₁ L T
    U.irreducible iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ g c' a₀ r e M

theorem statements_from_global_trace_character : Boston.FullResults.{u} :=
  statements_from_single_local_occurrences d Λ W E₁ L T
    U.irreducible iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ g c' a₀ r e M

theorem witt_from_global_trace_character : Deformation.FullWittCorollary.{u} :=
  witt_from_single_local_occurrences d Λ W E₁ L T
    U.irreducible iC m₁ B P hs hf hx hΦ hP hL hr
    A S T₀ g c' a₀ r e M

end BUFM.PositiveBG

end


end
