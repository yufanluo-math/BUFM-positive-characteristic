import InertialWeights
import CoreBatch10418
import DeepSpecialization

/-! # Period vectors for subrepresentations after simultaneous specialization -/


set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open BUFM.Motion BUFM.Motion.Disc BUFM.Motion.Local BUFM.Motion.Etale
universe u v w
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
set_option linter.unusedSectionVars false
variable {k H K : Type u} [Field k] [NumberField k] [Field H] [NumberField H] [Algebra k H]
   [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharZero K]
   {m : ℕ} [NeZero m] {U : Base k m} {t : H} {ht : t^m ≠ 1}

namespace Label
open Matrix Module
open SinglePlace.Hodge SinglePlace.Hodge.TateFixed SinglePlace.Hodge.TateFixed.Inertial
open SinglePlace.Hodge.TensorLabel
open BUFM.Motion.Raise
universe u₁
variable {ℓ : ℕ} [Fact ℓ.Prime] {E J : Type u} [Field E] [CharZero E] [IsAlgClosed E]
   {κ : ℤ_[ℓ] →+* E} (D : Cp.{0} ℓ) (e : E ≃+* A ℓ)
   (he : ∀ z, e (κ z) = TateFixed.base ℓ z)
   (ha : SinglePlace.AlgebraicAt κ)
   [Fintype J] [LinearOrder J] {I : Type u₁} [Fintype I] [DecidableEq I]
   (τ : AlgebraicClosure H →+* E)
   (s : GK H →* GL J E) (d : ℤ)

def i : E →+* D.C := (emb D).comp e.toRingHom

def lifted : E →+* FieldCopy.{u} D.C := up.toRingHom.comp (i D e)

theorem surface_exists (B : CompletionData κ) : ∃ e : E ≃+* A ℓ, ∀ z, e (κ z) = TateFixed.base ℓ z := by
  obtain ⟨f,hf⟩ := TateFixed.identify B
  exact ⟨f.trans ULift.ringEquiv,fun z ↦ congrArg ULift.down (hf z)⟩

def surface (he : ∀ z, e (κ z) = TateFixed.base ℓ z)
    (ha : SinglePlace.AlgebraicAt κ) : CompletionData κ where
  C := FieldCopy.{u} D.C
  i := lifted D e
  norm z := by
    change ‖up.{u} (emb D (e (κ z)))‖ = ‖z‖
    rw [he,norm_up]
    exact D.norm z
  algebraic := ha
  dense := by
    have h : DenseRange (i D e) := by
      intro x
      apply closure_mono _ (dense D x)
      rintro _ ⟨a,rfl⟩
      exact ⟨e.symm a,congrArg (emb D) (e.apply_symm_apply _)⟩
    exact (equivalence.{u} (K:=D.C)).surjective.denseRange.comp h equivalence.continuous

def liftedAction (g : G ℓ) : FieldCopy.{u} D.C ≃+* FieldCopy.{u} D.C :=
  (up.symm.trans (operation D g)).trans up

theorem lifted_cont (g : G ℓ) : Continuous (liftedAction.{u} D g) :=
  (equivalence.{u} (K:=D.C)).continuous.comp
    ((TateFixed.action_cont D g).comp equivalence.symm.continuous)

theorem lifted_at (g : G ℓ) (z : E) :
    liftedAction D g (lifted D e z) = up (emb D (g (e z))) :=
  congrArg up (on_base D g (e z))

end Label

end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
end



set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open BUFM.Motion BUFM.Motion.Disc BUFM.Motion.Local BUFM.Motion.Etale
universe u v w
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
set_option linter.unusedSectionVars false
variable {k H K : Type u} [Field k] [NumberField k] [Field H] [NumberField H] [Algebra k H]
   [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharZero K]
   {m : ℕ} [NeZero m] {U : Base k m} {t : H} {ht : t^m ≠ 1}

namespace Label
open Matrix Module
open SinglePlace.Hodge SinglePlace.Hodge.TateFixed SinglePlace.Hodge.TateFixed.Inertial
open SinglePlace.Hodge.TensorLabel
open BUFM.Motion.Raise
universe u₁
variable {ℓ : ℕ} [Fact ℓ.Prime] {E J : Type u} [Field E] [CharZero E] [IsAlgClosed E]
   {κ : ℤ_[ℓ] →+* E} (D : Cp.{0} ℓ) (e : E ≃+* A ℓ)
   (he : ∀ z, e (κ z) = TateFixed.base ℓ z)
   (ha : SinglePlace.AlgebraicAt κ)
   [Fintype J] [LinearOrder J] {I : Type u₁} [Fintype I] [DecidableEq I]
   (τ : AlgebraicClosure H →+* E)
   (s : GK H →* GL J E) (d : ℤ)

def place : AlgebraicClosure H →+* A ℓ := e.toRingHom.comp τ

def vector (x : J → FieldCopy.{u} D.C) : J → D.C := fun j ↦ up.symm (x j)

def conjugate (g : G ℓ) := (i D e).mapMatrix (s (Leading.read (place e τ) g)).val

theorem equation {S : Finset E} {x : J → (surface D e he ha).C}
    (hx : TensorLabel.line (surface D e he ha) τ s d S x) {g : G ℓ}
    (hg : g ∈ localGroup (place e τ)) (hs : ∀ z ∈ S, g (e z) = e z) :
    conjugate D e τ s g *ᵥ (fun j ↦ operation D g (vector D x j)) =
      Leading.rational D g (-d) • vector D x := by
  let r := Leading.read (place e τ) g
  have hbase (z : ℤ_[ℓ]) : liftedAction D g (lifted D e (κ z)) = lifted D e (κ z) := by
    rw [lifted_at,he,show g (TateFixed.base ℓ z) = _ from g.commutes _]
    exact congrArg (fun a ↦ up (emb D a)) (he z).symm
  have hS (z : E) (hz : z ∈ S) : liftedAction D g (lifted D e z) = lifted D e z := by
    rw [lifted_at,hs z hz]
    rfl
  have hr (z : AlgebraicClosure H) : liftedAction D g (lifted D e (τ z)) =
      lifted D e (τ (actOn r z)) := by
    rw [lifted_at]
    unfold r
    rw [Leading.read_mem hg]
    exact congrArg (fun a ↦ up (emb D a)) (embedding_apply (place e τ) ⟨g,hg⟩ z)
  have hv := hx (liftedAction D g) (lifted_cont D g) hbase hS r hr
  have hc : χ g = epsilon H ℓ r := by
    unfold r
    rw [Leading.read_mem hg]
    exact character_embedding (place e τ) ⟨g,hg⟩
  funext j
  change J → FieldCopy.{u} D.C at x
  have h₁ := congrArg (fun y ↦ up.symm (y j)) hv
  let b := (up.{u} (K:=D.C)).symm.toRingHom
  change b (((lifted D e).mapMatrix (s r).val *ᵥ (liftedAction D g ∘ x)) j) =
    b ((lifted D e (κ (((epsilon H ℓ r)^(-d)).val))) * x j) at h₁
  rw [RingHom.map_mulVec,map_mul] at h₁
  rw [Pi.smul_apply,smul_eq_mul,Leading.rational,hc,← he]
  exact h₁

end Label

end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
end





set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open BUFM.Motion BUFM.Motion.Disc BUFM.Motion.Local BUFM.Motion.Etale
universe u v w
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
set_option linter.unusedSectionVars false
variable {k H K : Type u} [Field k] [NumberField k] [Field H] [NumberField H] [Algebra k H]
   [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharZero K]
   {m : ℕ} [NeZero m] {U : Base k m} {t : H} {ht : t^m ≠ 1}

namespace Label
open Matrix Module
open SinglePlace.Hodge SinglePlace.Hodge.TateFixed SinglePlace.Hodge.TateFixed.Inertial
open SinglePlace.Hodge.TensorLabel
open BUFM.Motion.Raise
universe u₁
variable {ℓ : ℕ} [Fact ℓ.Prime] {E J : Type u} [Field E] [CharZero E] [IsAlgClosed E]
   {κ : ℤ_[ℓ] →+* E} (D : Cp.{0} ℓ) (e : E ≃+* A ℓ)
   (he : ∀ z, e (κ z) = TateFixed.base ℓ z)
   (ha : SinglePlace.AlgebraicAt κ)
   [Fintype J] [LinearOrder J] {I : Type u₁} [Fintype I] [DecidableEq I]
   (τ : AlgebraicClosure H →+* E)
   (s : GK H →* GL J E) (d : ℤ)

theorem as_line {S : Finset E} {x : J → (surface D e he ha).C}
    (hx : TensorLabel.line (surface D e he ha) τ s d S x) :
    Leading.Line D (conjugate D e τ s) d (vector D x) := by
  obtain ⟨T,hT⟩ := Leading.germ_local (place e τ)
  refine ⟨S.image e ∪ T,fun g h ↦ equation D e he ha τ s d hx
    (hT g (fun _ hz ↦ h _ (Finset.mem_union_right _ hz))) ?_⟩
  exact fun z hz ↦ h _ (Finset.mem_union_left _ (Finset.mem_image_of_mem e hz))

def effect (B : Matrix I J (A ℓ)) : Matrix I J D.C := B.map (emb D)

theorem fixes_coeff (B : Matrix I J (A ℓ)) :
    Leading.Germ fun g ↦ ∀ i j, operation D g (effect D B i j) = effect D B i j := by
  refine ⟨Finset.univ.image (fun a : I × J ↦ B a.1 a.2),fun g h i j ↦ ?_⟩
  exact (on_base D g _).trans (congrArg (emb D)
    (h _ (Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩)))

theorem move {B : Matrix I J (A ℓ)} {g : G ℓ}
    (h : ∀ i j, operation D g (effect D B i j) = effect D B i j) (v : J → D.C) :
    (fun i ↦ operation D g ((effect D B *ᵥ v) i)) =
      effect D B *ᵥ fun j ↦ operation D g (v j) := by
  have e : (effect D B).map (operation D g).toRingHom = effect D B :=
    Matrix.ext h
  funext i
  change (operation D g).toRingHom ((effect D B *ᵥ v) i) = _
  rw [RingHom.map_mulVec,e]
  rfl

end Label

end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
end



set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open BUFM.Motion BUFM.Motion.Disc BUFM.Motion.Local BUFM.Motion.Etale
universe u v w
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
set_option linter.unusedSectionVars false
variable {k H K : Type u} [Field k] [NumberField k] [Field H] [NumberField H] [Algebra k H]
   [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharZero K]
   {m : ℕ} [NeZero m] {U : Base k m} {t : H} {ht : t^m ≠ 1}

namespace Label
open Matrix Module
open SinglePlace.Hodge SinglePlace.Hodge.TateFixed SinglePlace.Hodge.TateFixed.Inertial
open SinglePlace.Hodge.TensorLabel
open BUFM.Motion.Raise
universe u₁
variable {ℓ : ℕ} [Fact ℓ.Prime] {E J : Type u} [Field E] [CharZero E] [IsAlgClosed E]
   {κ : ℤ_[ℓ] →+* E} (D : Cp.{0} ℓ) (e : E ≃+* A ℓ)
   (he : ∀ z, e (κ z) = TateFixed.base ℓ z)
   (ha : SinglePlace.AlgebraicAt κ)
   [Fintype J] [LinearOrder J] {I : Type u₁} [Fintype I] [DecidableEq I]
   (τ : AlgebraicClosure H →+* E)
   (s : GK H →* GL J E) (d : ℤ)

variable {D e τ s d}
theorem in_lines {B : Matrix I J (A ℓ)} {T : G ℓ → Matrix I I D.C}
    (hi : ∀ g, T g * effect D B = effect D B * conjugate D e τ s g)
    {x : J → D.C} (hx : Leading.Line D (conjugate D e τ s) d x) :
    Leading.Line D T d (effect D B *ᵥ x) := by
  obtain ⟨S,hS⟩ := fixes_coeff D B
  obtain ⟨W,hW⟩ := hx
  refine ⟨S ∪ W,?_⟩
  intro g hg
  have ha := hS g fun _ h ↦ hg _ (Finset.mem_union_left _ h)
  have hb := hW g fun _ h ↦ hg _ (Finset.mem_union_right _ h)
  rw [move D ha,Matrix.mulVec_mulVec,hi,← Matrix.mulVec_mulVec,hb,mulVec_smul]

theorem coeff_lift {B : Matrix I J (A ℓ)} (hb : Function.Injective B.mulVec) :
    Function.Injective (effect D B).mulVec := by
  obtain ⟨f,hf⟩ := LinearMap.exists_leftInverse_of_injective B.mulVecLin
    (LinearMap.ker_eq_bot.mpr hb)
  let V : Matrix J I (A ℓ) := LinearMap.toMatrix' f
  have hV : V * B = 1 := by
    have h := congrArg LinearMap.toMatrix' hf
    have hm : LinearMap.toMatrix' B.mulVecLin = B := LinearMap.toMatrix'.apply_symm_apply B
    simpa only [V,LinearMap.toMatrix'_comp,hm,LinearMap.toMatrix'_id] using h
  exact fun x y h ↦ by
    have g := congrArg (V.map (emb D)).mulVec h
    unfold effect at g
    rwa [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,← Matrix.map_mul,hV,
      Matrix.map_one _ (map_zero _) (map_one _),one_mulVec,one_mulVec] at g

end Label

end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
end





set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open BUFM.Motion BUFM.Motion.Disc BUFM.Motion.Local BUFM.Motion.Etale
universe u v w
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
set_option linter.unusedSectionVars false
variable {k H K : Type u} [Field k] [NumberField k] [Field H] [NumberField H] [Algebra k H]
   [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharZero K]
   {m : ℕ} [NeZero m] {U : Base k m} {t : H} {ht : t^m ≠ 1}

namespace Label
open Matrix Module
open SinglePlace.Hodge SinglePlace.Hodge.TateFixed SinglePlace.Hodge.TateFixed.Inertial
open SinglePlace.Hodge.TensorLabel
open BUFM.Motion.Raise
universe u₁
variable {ℓ : ℕ} [Fact ℓ.Prime] {E J : Type u} [Field E] [CharZero E] [IsAlgClosed E]
   {κ : ℤ_[ℓ] →+* E} (D : Cp.{0} ℓ) (e : E ≃+* A ℓ)
   (he : ∀ z, e (κ z) = TateFixed.base ℓ z)
   (ha : SinglePlace.AlgebraicAt κ)
   [Fintype J] [LinearOrder J] {I : Type u₁} [Fintype I] [DecidableEq I]
   (τ : AlgebraicClosure H →+* E)
   (s : GK H →* GL J E) (d : ℤ)

def sits (n : I → ℕ) : Prop :=
  ∃ (B : Matrix I J (A ℓ)) (T : G ℓ → Matrix I I D.C),
  Function.Injective B.mulVec ∧ Leading.triangular D n T ∧
    ∀ g, T g * effect D B = effect D B * conjugate D e τ s g

theorem slot (hv : Vanishing D) (hf : Leading.Fixed D)
    {n : I → ℕ} (hn : Function.Injective n) (h : sits D e τ s n)
    {S T : Finset E} {x y : J → (surface D e he ha).C}
    (hx : TensorLabel.line (surface D e he ha) τ s d S x)
    (hy : TensorLabel.line (surface D e he ha) τ s d T y) (hy₀ : y ≠ 0) :
    ∃ c : E, x = (surface D e he ha).i c • y := by
  obtain ⟨B,R,hb,hr,hR⟩ := h
  have hi := coeff_lift (D:=D) hb
  have u := in_lines hR (as_line D e he ha τ s d hx)
  have v := in_lines hR (as_line D e he ha τ s d hy)
  have hz : effect D B *ᵥ vector D y ≠ 0 := by
    intro h
    have h₀ := hi (h.trans (mulVec_zero _).symm)
    apply hy₀
    exact funext fun j ↦ up.symm.injective ((congrFun h₀ j).trans (map_zero _).symm)
  obtain ⟨c,hc⟩ := Leading.proportional hr hv hf hn u v hz
  rw [← mulVec_smul] at hc
  refine ⟨e.symm c,?_⟩
  change J → FieldCopy.{u} D.C at x y
  funext j
  change x j = up.{u} (emb D (e (e.symm c))) * (y j : FieldCopy.{u} D.C)
  rw [e.apply_symm_apply]
  exact congrArg up (congrFun (hi hc) j)

end Label

end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
end




set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open BUFM.Motion BUFM.Motion.Disc BUFM.Motion.Local BUFM.Motion.Etale
universe u v w
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
set_option linter.unusedSectionVars false
variable {k H K : Type u} [Field k] [NumberField k] [Field H] [NumberField H] [Algebra k H]
   [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharZero K]
   {m : ℕ} [NeZero m] {U : Base k m} {t : H} {ht : t^m ≠ 1}

namespace Label
open Matrix Module
open SinglePlace.Hodge SinglePlace.Hodge.TateFixed SinglePlace.Hodge.TateFixed.Inertial
open SinglePlace.Hodge.TensorLabel
open BUFM.Motion.Raise
universe u₁
variable {ℓ : ℕ} [Fact ℓ.Prime] {E J : Type u} [Field E] [CharZero E] [IsAlgClosed E]
   {κ : ℤ_[ℓ] →+* E} (D : Cp.{0} ℓ) (e : E ≃+* A ℓ)
   (he : ∀ z, e (κ z) = TateFixed.base ℓ z)
   (ha : SinglePlace.AlgebraicAt κ)
   [Fintype J] [LinearOrder J] {I : Type u₁} [Fintype I] [DecidableEq I]
   (τ : AlgebraicClosure H →+* E)
   (s : GK H →* GL J E) (d : ℤ)

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    (a : Γ ≃ₜ* Aut (fibre U)) (q : Path U ht)
    (ρ : Γ →* Matrix I I ℚ_[ℓ]) (j : ℚ_[ℓ] →+* E)


def subsystem : Prop :=
  ∃ B : Matrix I J E, Function.Injective B.mulVec ∧
    ∀ g, B * (s g).val = j.mapMatrix (ρ (Paths.via a q g)) * B

theorem subsystem.elevate {s : GK H →* GL J E} {a : Γ ≃ₜ* Aut (fibre U)}
    {q : Path U ht} {ρ : Γ →* Matrix I I ℚ_[ℓ]} {j : ℚ_[ℓ] →+* E}
    (h : subsystem s a q ρ j)
    (hc : ∀ z : ℤ_[ℓ], e (j (algebraMap ℤ_[ℓ] ℚ_[ℓ] z)) = TateFixed.base ℓ z) :
    ∃ B : Matrix I J (A ℓ), Function.Injective B.mulVec ∧ ∀ g,
      B * e.toRingHom.mapMatrix (s g).val =
        (algebraMap ℚ_[ℓ] (A ℓ)).mapMatrix (ρ (Paths.via a q g)) * B := by
  obtain ⟨B,hb,hB⟩ := h
  have hr : e.toRingHom.comp j = algebraMap ℚ_[ℓ] (A ℓ) :=
    IsFractionRing.ringHom_ext (A:=ℤ_[ℓ]) hc
  refine ⟨B.map e.toRingHom,?_,?_⟩
  · intro x y hxy
    have hf (v : J → A ℓ) (i : I) :
        e.symm.toRingHom ((B.map e.toRingHom *ᵥ v) i) =
          (B *ᵥ e.symm.toRingHom ∘ v) i := by
      rw [RingHom.map_mulVec]
      have hh : (B.map e.toRingHom).map e.symm.toRingHom = B :=
        Matrix.ext fun _ _ ↦ e.symm_apply_apply _
      rw [hh]
    have h := hb (funext fun i ↦ ((hf x i).symm.trans
      ((congrArg (fun v ↦ e.symm.toRingHom (v i)) hxy).trans (hf y i))))
    exact funext fun i ↦ e.symm.injective (congrFun h i)
  · intro g
    rw [RingHom.mapMatrix_apply,← Matrix.map_mul,hB,Matrix.map_mul,← hr]
    rfl

end Label

end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
end



set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open BUFM.Motion BUFM.Motion.Disc BUFM.Motion.Local BUFM.Motion.Etale
universe u v w
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
set_option linter.unusedSectionVars false
variable {k H K : Type u} [Field k] [NumberField k] [Field H] [NumberField H] [Algebra k H]
   [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharZero K]
   {m : ℕ} [NeZero m] {U : Base k m} {t : H} {ht : t^m ≠ 1}

namespace Label
open Matrix Module
open SinglePlace.Hodge SinglePlace.Hodge.TateFixed SinglePlace.Hodge.TateFixed.Inertial
open SinglePlace.Hodge.TensorLabel
open BUFM.Motion.Raise
universe u₁
variable {ℓ : ℕ} [Fact ℓ.Prime] {E J : Type u} [Field E] [CharZero E] [IsAlgClosed E]
   {κ : ℤ_[ℓ] →+* E} (D : Cp.{0} ℓ) (e : E ≃+* A ℓ)
   (he : ∀ z, e (κ z) = TateFixed.base ℓ z)
   (ha : SinglePlace.AlgebraicAt κ)
   [Fintype J] [LinearOrder J] {I : Type u₁} [Fintype I] [DecidableEq I]
   (τ : AlgebraicClosure H →+* E)
   (s : GK H →* GL J E) (d : ℤ)

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    (a : Γ ≃ₜ* Aut (fibre U)) (q : Path U ht)
    (ρ : Γ →* Matrix I I ℚ_[ℓ]) (j : ℚ_[ℓ] →+* E)


variable {a q ρ j s e τ}

theorem subsystem.sits_near (h : subsystem s a q ρ j)
    (hc : ∀ z : ℤ_[ℓ], e (j (algebraMap ℤ_[ℓ] ℚ_[ℓ] z)) = TateFixed.base ℓ z)
    {n : I → ℕ}
    (ht' : ∃ d : Γ, Leading.triangular D n (nearby D (place e τ) a q ρ d)) :
    sits D e τ s n := by
  obtain ⟨B,hb,hB⟩ := subsystem.elevate e h hc
  obtain ⟨d,hd⟩ := ht'
  let r := algebraMap ℚ_[ℓ] (A ℓ)
  let M := r.mapMatrix (ρ d)
  refine ⟨M * B,_,?_,hd,?_⟩
  · have hu : IsUnit M := ((Group.isUnit d).map ρ).map r.mapMatrix
    intro x y hxy
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec] at hxy
    exact hb (Matrix.mulVec_injective_of_isUnit hu hxy)
  intro g
  let z := Leading.read (place e τ) g
  let X := r.mapMatrix (ρ (d * Paths.via a q z * d⁻¹))
  have hs : X * M = M * r.mapMatrix (ρ (Paths.via a q z)) := by
    dsimp only [X,M]
    rw [← map_mul,← map_mul,inv_mul_cancel_right,map_mul,map_mul]
  have h₁ : X * (M * B) = M * B * e.toRingHom.mapMatrix (s z).val := by
    rw [← Matrix.mul_assoc,hs,Matrix.mul_assoc,← hB,Matrix.mul_assoc]
  have h₂ := congrArg (fun L ↦ Matrix.map L (emb D)) h₁
  dsimp only at h₂
  rw [Matrix.map_mul,Matrix.map_mul (L:=M*B)] at h₂
  exact h₂

end Label

end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
end



set_option autoImplicit false
noncomputable section
namespace BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
open scoped TensorProduct Polynomial Classical
open Reduction Primes CategoryTheory CategoryTheory.PreGaloisCategory
open BUFM.Motion BUFM.Motion.Disc BUFM.Motion.Local BUFM.Motion.Etale
universe u v w
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 480000
set_option linter.unusedSectionVars false
variable {k H K : Type u} [Field k] [NumberField k] [Field H] [NumberField H] [Algebra k H]
   [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharZero K]
   {m : ℕ} [NeZero m] {U : Base k m} {t : H} {ht : t^m ≠ 1}

namespace Label
open Matrix Module
open SinglePlace.Hodge SinglePlace.Hodge.TateFixed SinglePlace.Hodge.TateFixed.Inertial
open SinglePlace.Hodge.TensorLabel
open BUFM.Motion.Raise
universe u₁
variable {ℓ : ℕ} [Fact ℓ.Prime] {E J : Type u} [Field E] [CharZero E] [IsAlgClosed E]
   {κ : ℤ_[ℓ] →+* E} (D : Cp.{0} ℓ) (e : E ≃+* A ℓ)
   (he : ∀ z, e (κ z) = TateFixed.base ℓ z)
   (ha : SinglePlace.AlgebraicAt κ)
   [Fintype J] [LinearOrder J] {I : Type u₁} [Fintype I] [DecidableEq I]
   (τ : AlgebraicClosure H →+* E)
   (s : GK H →* GL J E) (d : ℤ)

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    (a : Γ ≃ₜ* Aut (fibre U)) (q : Path U ht)
    (ρ : Γ →* Matrix I I ℚ_[ℓ]) (j : ℚ_[ℓ] →+* E)


variable [CompactSpace Γ] (p : Path U (initial k m))
  (R : (k →+* A ℓ) → Γ →* Matrix I I ℚ_[ℓ])
  (w : (k →+* A ℓ) → I → ℕ)

def labelled_triangle : Prop := ∃ b : I → ℕ, Function.Injective b ∧ sits D e τ s b

theorem simultaneous
    (hc : ∀ i, diagonal (viewpoint i) a p (R i))
    (hi : ∀ i, inertial_law (e:=viewpoint i) (a:=a) (p:=p) (ρ:=R i) (n:=w i))
    (hn : ∀ i, Function.Injective (w i))
    (hs : ∀ i, ∃ N, around (viewpoint i) D a p (R i) (w i) N) :
    ∃ N : ℕ, ∀ {H : Type u} [Field H] [NumberField H] [Algebra k H]
      {t : H} {ht : t^m ≠ 1}, Close ℓ N t → ∀ q : Path U ht, ∀ s : GK H →* GL J E,
      (∀ i, subsystem s a q (R i) j) →
      ∀ e : E ≃+* A ℓ, (∀ z : ℤ_[ℓ], e (j (algebraMap ℤ_[ℓ] ℚ_[ℓ] z)) = TateFixed.base ℓ z) →
      ∀ τ : AlgebraicClosure H →+* E, labelled_triangle (I:=I) D e τ s := by
  obtain ⟨N,hN⟩ := uniform D a p R w hs
  refine ⟨N,?_⟩
  intro H _ _ _ t ht hh q s h e he τ
  let f := place e τ
  let i := baseOf k f
  have h₁ := hN f (depth_of_small D f hh) q
  exact ⟨w i,hn i,(h i).sits_near D he (h₁.weights D (hc i) (hi i))⟩

end Label

end BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath
end



#print axioms BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath.Label.equation

#print axioms BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath.Label.slot

#print axioms BUFM.PositiveBG.LinePaths.GeometricLine.Base.GeometricPoint.DiscPath.Label.simultaneous

